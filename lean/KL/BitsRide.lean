-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/BitsRide.lean: the simulators of a service with roots can open slot by slot. After KL/BitsLifts. -/
import KL.BitsCores
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.ambiguousOpen false
noncomputable section
open scoped ENNReal Classical
namespace FlashProve.Compiler.Bits
open VerifiableInference Prob Later OwnSlot Function Star
local notation "RA" => RandomizedOracleAlgorithm
local notation "DA" => DeterministicOracleAlgorithm
namespace Sealed
variable {I J : Interface} {A B X C : Type} {ask : I.Ask} {piece : I.Part → ℕ → Option X} {seat : I.Package → Option ℕ} {ok : A → Prop} {served : A → List ℕ} {bit : B → ℕ → C} {most : ℕ}
  {S : ServiceSimulator I A B} (g : Sealed S ask piece seat ok served bit most)
/-- Batches without requests at the start. -/
def early (l : List I.Mode) (now : A) : Sealed (S.ahead l now) ask piece seat ok served bit most :=
  { g with
    opens τ k := g.opens τ (k + l.length)
    Ahead K := g.Ahead ((· + l.length) '' K)
    mono r x := g.mono r (Set.image_mono x)
    start n := (g.start _).bind (by
      rintro ⟨c, p, σ⟩ ⟨_, _, τ⟩ ⟨⟨⟩, ⟨⟩, r⟩
      let step σ a : PMF _ := do let y ← S.batch σ a [] now; pure (y.1, y.2.2)
      have all : ∀ l σ τ, g.Ahead ∅ ∅ ∅ σ τ → Over (inTurn step l σ) (inTurn step l τ) fun a b => a.1 = b.1 ∧ g.Ahead ∅ ∅ ∅ a.2 b.2 := fun l => by
        induction l with
        | nil => exact fun _ _ r => .pure ⟨rfl, r⟩
        | cons m l ih => exact fun _ _ r => Over.bind (R := fun a b => a.1 = b.1 ∧ g.Ahead ∅ ∅ ∅ a.2 b.2) ((g.batch m [] now r).bind fun _ _ k => .pure ⟨k.1, k.2.2⟩) fun _ _ k => (ih _ _ k.2).bind fun _ _ u => .pure ⟨congrArg₂ _ k.1 u.1, u.2⟩
      exact (all l σ τ r).bind fun _ _ k => .pure ⟨rfl, congrArg (Prod.mk p) k.1, g.mono k.2 (Set.empty_subset _) .rfl .rfl⟩)
    query := g.query
    batch := g.batch
    part k b r n := (g.part (k + l.length) b r fun ⟨_, m, e⟩ => n (Nat.add_right_cancel e ▸ m)).mono fun _ _ v a => ⟨(v a).1, g.mono (v a).2 (by rw [Set.image_insert_eq]) .rfl .rfl⟩
    few τ k := g.few τ _
    lay := g.lay }
/-- As extend, where a query may go to another input that seals no bits. -/
def extendOn (e : Extension I J) {ask' piece' seat'} (live : e.State → ℕ → Prop) (Fine : e.State → Prop) (start : ∀ c p, (e.start c p).Always (Fine ·.2))
    (query : ∀ σ y, Fine σ → (e.query σ y).AsksOnly (fun z => z = y ∨ ¬ HasUse [24, 26] z) ∧ (e.query σ y).Always (Fine ·.2))
    (batch : ∀ σ shown, ∃ w, e.batch σ shown = .done w ∧ (Fine σ → Fine w.2.2) ∧ ∀ i, ∀ s ∈ seat' (w.2.1 i), ∃ own ∈ shown.2.2, seat own.2 = some s)
    (part : ∀ σ k, e.asks σ k ask' = some ask ∧ ∀ p, ∃ q, e.part σ k ask' p = .done (q, σ) ∧ ∀ s, q.bind (piece' · s) = if live σ k then p.bind (piece · s) else none) :
    Sealed (S.extend e) ask' piece' seat' ok served bit most :=
  let up (m : S.State → S.State) (σ : e.State × S.State) := (σ.1, m σ.2)
  have off {α K Z H σ τ} {a : RA α} {P Q} (u : a.AsksOnly P) (w : a.Always Q) (n : ∀ y, P y → ∀ x ∈ Z, x ∉ Hit y) (r : g.Ahead K Z H σ τ) : Over (a.answeredBy S.query σ) (a.answeredBy S.query τ) fun x y => (x.1 = y.1 ∧ g.Ahead K Z H x.2 y.2) ∧ Q y.1 :=
    ((answered (R := g.Ahead K Z H) (fun σ τ y r v => g.query y r (n y v)) a σ τ u r).trans (supported _)).mono (by rintro _ _ ⟨y, k, rfl, m⟩; exact ⟨k, always_answered w y m⟩)
  { opens τ k s c := if live τ.1 k then raise up (g.opens τ.2 k s c) else none
    Ahead K Z H σ τ := σ.1 = τ.1 ∧ Fine τ.1 ∧ ∃ H₀, Above up H H₀ ∧ g.Ahead K Z H₀ σ.2 τ.2
    mono := fun ⟨a, f, H₀, u, r⟩ x y z => ⟨a, f, H₀, fun e m => u e (z m), g.mono r x y .rfl⟩
    start n := (g.start n).bind (by
      rintro ⟨c, p, σ⟩ ⟨_, _, τ⟩ ⟨⟨⟩, ⟨⟩, r⟩
      have any {α} : ∀ a : RA α, a.AsksOnly fun _ => True := fun a => by induction a <;> trivial
      exact (off (any _) (start c p) (fun _ _ _ m => m.elim) r).bind fun _ _ k => .pure ⟨rfl, (congrArg Prod.fst k.1.1 :), (congrArg Prod.snd k.1.1 :), k.2, ∅, nofun, k.1.2⟩)
    query := by
      rintro K Z H ⟨s, σ⟩ ⟨_, τ⟩ y ⟨⟨⟩, f, H₀, u, r⟩ n
      exact (off (query s y f).1 (query s y f).2 (fun _ e => e.elim (· ▸ n) fun n => miss_of n) r).bind fun _ _ k => .pure ⟨(congrArg Prod.fst k.1.1 :), (congrArg Prod.snd k.1.1 :), k.2, H₀, u, k.1.2⟩
    batch := by
      rintro K Z H ⟨s, σ⟩ ⟨_, τ⟩ m l a ⟨⟨⟩, f, H₀, u, r⟩
      refine (g.batch _ l a r).bind ?_
      rintro ⟨file, p, σ⟩ ⟨_, _, τ⟩ ⟨⟨⟩, ⟨⟩, r⟩
      obtain ⟨w, v, t, -⟩ := batch s (e.mode m, file, l.zipIdx.map fun request => (request.1, p request.2))
      simp only [v, RandomizedOracleAlgorithm.answeredBy, bind, pure, PMF.pure_bind]
      exact .pure ⟨rfl, rfl, rfl, t f, H₀, u, r⟩
    seats τ m l a fine v u i s w := by
      obtain ⟨y, u₀, u'⟩ := (PMF.mem_support_bind_iff ..).1 u; obtain ⟨z, u'', c⟩ := (PMF.mem_support_bind_iff ..).1 u'; cases (PMF.mem_support_pure_iff ..).1 c
      obtain ⟨_, v, -, t⟩ := batch τ.1 (e.mode m, y.1, l.zipIdx.map fun request => (request.1, y.2.1 request.2))
      erw [v] at u''; cases (PMF.mem_support_pure_iff ..).1 u''
      obtain ⟨_, m, w⟩ := t i s w; obtain ⟨j, -, rfl⟩ := List.mem_map.1 m
      exact g.seats _ _ _ _ fine y u₀ _ s w
    part := by
      rintro K Z H ⟨s, σ⟩ ⟨_, τ⟩ k b ⟨⟨⟩, f, H₀, u, r⟩ n
      simp only [ServiceSimulator.extend, (part s k).1, Option.elim_some]
      refine .of ((g.part k b r n).bind (k' := PMF.pure) ?_) rfl (PMF.bind_pure _).symm
      rintro ⟨p, σ'⟩ x v
      obtain ⟨q, w, w'⟩ := (part s k).2 p
      simp only [w, RandomizedOracleAlgorithm.answeredBy, bind, pure, PMF.pure_bind]
      refine .pure fun a => ⟨fun t => (w' t).trans ?_, rfl, f, _, u.more fun _ => by split; exacts [.inl rfl, .inr rfl], (v a).2⟩
      split; exacts [((v a).1 t).trans (raise_fst ..).symm, rfl]
    few τ k s c u := g.few τ.2 k s c (by split at u; exacts [by simpa using u, nomatch u])
    lay := by rintro K Z H ⟨s, σ⟩ ⟨_, τ⟩ x m ⟨⟨⟩, f, H₀, u, r⟩ e; obtain ⟨m₀, v, ⟨⟩⟩ := u _ e; exact ⟨rfl, f, H₀, u, g.lay r v⟩ }
end Sealed
open Ride
/-- Each input is sent to a step of a hash chain. -/
def Chained (l : List (BitString × BitString)) : Prop := ∀ e ∈ l, HasUse [2] e.2
theorem Chained.sends {l y} (k : Chained l) : (l.lookup y).getD y = y ∨ ¬ HasUse [24, 26] ((l.lookup y).getD y) := by
  cases e : l.lookup y; · exact .inl rfl
  obtain ⟨_, _, c, -⟩ := List.lookup_eq_some_iff.1 e
  exact .inr fun u => uses (k _ (c ▸ List.mem_append_right _ (.head _) :)) u
theorem then_step {α β : Type} {P : α → Prop} {Q : β → Prop} {a : DA α} {f : α → DA β} (u : a.asExperimentStep.Always P) (v : ∀ x, P x → (f x).asExperimentStep.Always Q) : (a >>= f).asExperimentStep.Always Q :=
  Eq.mpr (congrArg _ (Ride.step_bind f a)) (always_bind v u)
def Reads {α : Type} (a : Reading α) (Q : α → Prop) : Prop := ∀ file, (a file).run.asExperimentStep.Always (∀ y ∈ ·, Q y.1)
theorem Reads.bind {α β : Type} {Q : β → Prop} {a : Reading α} {f : α → Reading β} (v : ∀ x, Reads (f x) Q) : Reads (a >>= f) Q :=
  fun _ => then_step (always_any _) fun | none, _ => nofun | some x, _ => v x.1 x.2
variable {T : ServiceTypes} {G V Secrets Report ι : Type} {Tape : T.Mode → Type} {protocol : T.Mode → Protocol T.Weights G V}
  (honest : Honest protocol Secrets Tape Report) (R : ι → Rider (protocol honest.first).Name Secrets T.Randomness) (l : List ι)
theorem cut_chained (c p) : ((cutting honest R l).start c p).Always (Chained ·.2) := by
  have cut i s a b : Reads ((R i).cut s a b) (Chained ·.2) := by
    iterate 30 refine .bind fun _ => ?_
    rintro _ _ ⟨⟩
    exact List.forall_mem_cons.2 ⟨⟨2, .head _, _, rfl⟩, List.forall_mem_cons.2 ⟨⟨2, .head _, _, rfl⟩, List.forall_mem_singleton.2 ⟨2, .head _, _, rfl⟩⟩⟩
  have one f i b : (cutOne honest R c f i b).asExperimentStep.Always (Chained ·.2) := by
    iterate 4 refine then_step (always_any _) fun _ _ => ?_
    exact then_step (cut ..) fun | none, _ => nofun | some x, k => k x rfl
  have all {α β : Type} {f : α → DA β} {Q} (k : ∀ a, (f a).asExperimentStep.Always Q) : ∀ l : List α, (l.mapM f).asExperimentStep.Always (∀ y ∈ ·, Q y) := fun l => by
    induction l with
    | nil => exact nofun
    | cons a l ih => rw [List.mapM_cons]; exact then_step (k a) fun _ u => then_step ih fun _ v => List.forall_mem_cons.2 ⟨u, v⟩
  exact always_bind (fun _ k => by exact fun e m => let ⟨y, u, v⟩ := List.mem_flatMap.1 m; k y u e v) (all (fun _ => one ..) _)
variable {most : ℕ} (small : ∀ mode, (protocol mode).slots ≤ most) (some : 0 < most)
/-- **With roots, on one copy.** -/
def ridingAlone : Sealed (Ride.simulator honest R l) () openingAt seatOf (·.2.Pairwise (· ≤ ·)) (servedSlots <| Option.some ·) bitsAt most :=
  ((alone (wider honest R) (fun | .inl m => small m | .inr _ => some) _).early _ _).extendOn (cutting honest R l).remembering (fun _ _ => True) (Chained ·.2) (fun c p => always_bind (fun _ k => by exact k) (cut_chained honest R l c p))
    (fun ⟨log, _⟩ y f => by simp only [Extension.remembering]; cases log.lookup y; exacts [⟨⟨f.sends, fun _ => trivial⟩, fun _ => f⟩, ⟨trivial, f⟩])
    (fun _ shown => ⟨_, rfl, id, fun i s w => by dsimp only at w; cases e : shown.2.2[i]? <;> rw [e] at w; exacts [(nomatch w), ⟨_, List.mem_of_getElem? e, w⟩]⟩) fun _ _ => ⟨rfl, fun p => ⟨p, rfl, fun _ => (if_pos trivial).symm⟩⟩
/-- **With roots and links.** -/
def riding (later : LinkStrategies protocol Secrets Tape) (budget : LinkBudget) : Sealed (Ride.simulatorWithLinks honest R l later budget) () openingAt seatInTurn InOrder servedSlots bitsInTurn most :=
  ((linked (wider honest R) (widerLater honest R later) _ _ fun | .inl m => small m | .inr _ => some).early _ _).extendOn (cuttingWithLinks honest R l budget).remembering (fun σ k => σ.2.2[k]? = Option.some .batch) (Chained ·.2.1)
    (fun c p => always_bind (fun _ k => by exact k) (always_bind (Q := (Chained ·.2.1)) (fun _ k => by exact k) (cut_chained honest R l c _)))
    (fun ⟨log, _⟩ y f => by simp only [Extension.remembering]; cases log.lookup y; exacts [⟨⟨f.sends, fun _ => trivial⟩, fun _ => f⟩, ⟨trivial, f⟩])
    (fun _ shown => ⟨_, rfl, by dsimp only; split <;> exact id, fun i s w => by
      dsimp only at w; split at w; swap; · cases w
      dsimp only at w; cases e : shown.2.2[i]? <;> rw [e] at w; exacts [(nomatch w), ⟨_, List.mem_of_getElem? e, w⟩]⟩)
    fun _ _ => ⟨rfl, fun p => ⟨_, rfl, fun _ => by dsimp only; split <;> rfl⟩⟩
end FlashProve.Compiler.Bits
