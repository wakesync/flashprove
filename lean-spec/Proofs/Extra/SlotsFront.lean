-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Statements.SlotsLater
import Proofs.Extra.ShowTop

/-! Provers that act as a service hide also if they show requests or bits later. After ShowFront and ShowEager. -/

set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped ENNReal Classical
namespace Proofs.Core.Shared
open Statements Proofs.Prover Proofs.Joint Proofs.Core.At Proofs.Core.Hand

abbrev Either : Type := ℕ × (ProofRequest ⊕ ℕ)
abbrev twice (l : List (ℕ × ProofRequest)) : List Either := l.flatMap fun (slot, r) => [(slot, .inl r), (slot, .inr r.bits)]
abbrev paired (l : List (Bytes × Bytes)) : List (Bytes × Bytes) := l.flatMap fun (client, opening) => [(client, opening), ([], opening)]
def asker (y : Either) : Option (ClientRequest × ℕ) := y.2.getLeft?.map fun r => (Hand.ask (r, y.1), r.score)
theorem paired_map (f g : ℕ → Bytes) : ∀ l : List (ℕ × ProofRequest), paired (l.map fun x => (f x.1, g x.1)) = (twice l).map fun y => ((asker y).elim [] fun _ => f y.1, g y.1)
  | [] => rfl
  | _ :: l => congrArg (_ :: _ :: ·) (paired_map f g l)

variable {Mode A Keys K X W Pf Common Common' : Type} (mode : Common → Mode) (common : ProofStrings → Common')

def Front.either (F : Front Mode A K X W Pf) : Calls Mode A K (Common × ℕ ⊕ ℕ × Either) (Option Common' × List (Bytes × Bytes)) where
  key := F.key
  call := Sum.map (mode ·.1) fun y => (y.1, y.2.1, asker y.2, y.2.2.elim (·.bits) id)
  turn _ file strings := (some (common ((file.bind (·.getRight?)).getD (strings.getD .empty))), [])
  shown _ z := (none, (z.map (·.2)).toList)

def Front.named (F : Front Mode A K X W Pf) (named : ℕ → X × W) : Common × ℕ ⊕ ℕ × Either → List ClientRequest :=
  Sum.elim (fun y => (F.batch (named y.2).1 (named y.2).2).members.map (·.1)) fun _ => []

theorem either_turns (F : Front Mode A K X W Pf) (named earlier) : (F.either mode common).turns (F.named named) earlier = (earlier.filterMap Sum.getLeft?).map fun y => (mode y.1, F.named named (.inl y)) := by
  rw [Calls.turns, List.map_filterMap]
  exact List.filterMap_congr fun | .inl _, _ => rfl | .inr _, _ => rfl

variable {mode common} {Z : StatefulProver Keys K X Pf} {F : Front Mode A K X Z.Witness Pf} {read split} (reads : F.Reads read split mode common) {S : Service (turnFace Mode A)} {t : ℕ}
include reads

theorem either_follows {x : (Z.disclosingBitsLater read split t).Secrets} {keys h} (acts : F.Acts S x.1 keys t h) : (F.either mode common).Follows (F.named x.2) (Z.disclosingBitsLater read split t) S x keys h := by
  obtain ⟨x, named⟩ := x
  obtain ⟨All, first, turn⟩ := acts
  refine ⟨fun earlier log s τ => ∃ (l : List ((Common × ℕ) × Logged × List (Either × Bytes × Bytes))) (σ : Z.State), earlier.filterMap Sum.getLeft? = l.map (·.1) ∧ log = l.map (·.2.1) ∧ τ = (named, σ, l.map (·.2.2)) ∧
    All ((l.map (·.1)).map (named ·.2 |>.1)) s σ ∧ ∀ z ∈ l, ∀ r ∈ twice (read (named z.1.2).1).2, look z.2.2 r = z.2.1.1.map fun e => ((asker r).elim [] fun _ => (z.2.1.2 r.1).elim [] (·.slotString), e.2[r.1]?.getD []), ?_, ?_⟩
  · exact (first.map_right (g := fun b => (b.1, named, b.2, [])) fun a b k => by exact ⟨k.1, [], _, rfl, rfl, rfl, k.2, nofun⟩).cast rfl (Eq.symm (RandomizedAlgorithm.run_bind ..))
  rintro earlier _ (⟨b, name⟩ | ⟨n, slot, r⟩) ⟨⟩ s _ - ok ⟨l, σ, turns, rfl, rfl, all, old⟩
  · refine ⟨?_, nofun⟩
    rintro _ ⟨⟩
    obtain ⟨lt, e, ok⟩ := ok
    dsimp only at e ok; subst e
    rw [turns] at lt ok
    have c := turn _ _ _ s σ (by simpa using lt) ok all
    rw [← reads.mode] at c
    refine (c.map_right (g := fun b => ((some (split b.1).1, (paired (split b.1).2).drop (twice (read (named name).1).2).length), named, b.2, l.map (·.2.2) ++ [(twice (read (named name).1).2).zip (paired (split b.1).2)])) ?_).cast rfl (Eq.symm (RandomizedAlgorithm.run_bind ..))
    rintro a ⟨_, σ'⟩ ⟨e, π, ask, answered, ⟨⟩, all'⟩
    have seen := reads.seen (named name).1
    simp only [List.length_map] at ask ⊢
    rw [reads.out]
    suffices k : ∃ e', (e' = none ∨ e' = e) ∧ (e'.isSome ↔ ∃ f, a.1 = some (.inl f)) ∧ (some (common π.1), (paired π.2.1).drop (twice (read (named name).1).2).length) = (F.either mode common).turn (.inl ((read (named name).1).1, name)) a.1 (e'.map (·.1)) ∧
        ∀ r ∈ (twice (read (named name).1).2), look ((twice (read (named name).1).2).zip (paired π.2.1)) r = e'.map fun e => ((asker r).elim [] fun _ => (a.2.1 r.1).elim [] (·.slotString), e.2[r.1]?.getD []) by
      obtain ⟨e', k₁, k₂, k₃, k⟩ := k
      exact ⟨e, e', ask, k₁, k₂, k₃, l ++ [(((read (named name).1).1, name), (e', a.2.1), (twice (read (named name).1).2).zip (paired π.2.1))], σ', by simp [turns], by simp, by simp, by simpa using all', List.forall_mem_append.2 ⟨old, List.forall_mem_singleton.2 k⟩⟩
    revert answered seen
    obtain _ | y := F.seen (named name).1
    · rintro ⟨u, v⟩ (seen : _ = [])
      exact ⟨none, .inl rfl, by simp [u], by simp [Front.either, u, v], by rw [seen]; nofun⟩
    rintro ⟨⟨f, u⟩, every, rfl, v⟩ rfl
    exact ⟨_, .inr rfl, by simp [u], by rw [v, paired_map (fun i => (a.2.1 i).elim [] (·.slotString)) (every[·]?.getD [])]; simp [Front.either, u],
      fun r m => by rw [v, paired_map (fun i => (a.2.1 i).elim [] (·.slotString)) (every[·]?.getD [])]; exact lookup_zip _ m⟩
  refine ⟨nofun, ?_⟩
  rintro _ ⟨⟩
  obtain ⟨y, d, -, m⟩ := ok
  rw [turns, List.getElem?_map] at d
  obtain ⟨z, e, rfl⟩ := Option.map_eq_some_iff.1 d
  refine ⟨_, congrArg (fun o => PMF.pure ((none, Option.toList o), _)) ?_, l, σ, by simp [turns], rfl, rfl, all, old⟩
  simp only [lookUp, List.getElem?_map, e, Option.map_some, Option.bind_some, Option.map_map]
  exact old z (List.mem_of_getElem? e) _ m

/-- **Zero knowledge after given answers**, for t turns and any number of showings. -/
theorem Front.either_hides {slots score admits leak} (D : LateStand Mode A slots) {T ε n k} (backs : D.toStand.Backs S score admits leak T t (n + t) ε) (splits : Late.Splits leak admits (fun _ => id) id)
    (session : (Z.disclosingBitsLater read split t).Session n k) (keys) (acts : ∀ f, F.Acts S session.secrets.1 keys t (HashCore.ZK.ovr T f))
    (fair : ∀ earlier y u, Z.Admits session.secrets.1 earlier y u → admits (F.mode y) ((F.batch y u).members.map (·.1)) ∧ F.Serves score slots leak y u) :
    Under T (session.real keys).run (ideal ((F.either mode common).simulator Keys D) session keys).run (ε + opened n t + lateError (n + t) t) := by
  obtain ⟨own, bits, splits⟩ := splits
  have one {α} {a b : α} (e : PMF.pure a = PMF.pure b) : a = b := (PMF.mem_support_pure_iff ..).1 (e ▸ (PMF.mem_support_pure_iff ..).2 rfl)
  refine Calls.hides' _ (F.named session.secrets.2) D (bits := bits) backs session keys (fun m l a => ?_) (fun f => either_follows reads (acts f)) ?_
  · obtain ⟨_, _, _, _, _, _, _, -, -, -, told, -⟩ := backs
    have e : (l.map (·, true)).map (·.1) = l := by simp [Function.comp_def]
    obtain ⟨few, u, -⟩ := splits ⟨m, l.map (·, true)⟩ (e.symm ▸ a)
    obtain ⟨-, _, v, w, -⟩ := told ⟨m, l.map (·, true)⟩ (e.symm ▸ a)
    cases one (u.symm.trans v)
    refine ⟨by simpa using few, u.trans (congrArg PMF.pure (Prod.ext ?_ (congrArg (bits m) e)))⟩
    simp only [Late.marks, Batch.corrupted, e, List.zipIdx_map, List.filter_map, Function.comp_def, List.map_map, Prod.map, List.filter_true, id] at w ⊢
    refine List.map_congr_left fun y m => Prod.ext (Eq.symm ?_) rfl
    rw [← List.zipIdx_map_fst 0 l, List.map_map, List.zipIdx_map_fst] at w
    exact List.map_inj_left.1 w y m
  generalize session.secrets = x at fair
  obtain ⟨x, named⟩ := x
  rintro earlier (⟨b, name⟩ | ⟨n, slot, r⟩) ⟨⟩ ok <;> simp only [Calls.Fair, either_turns]
  · obtain ⟨lt, e, ok⟩ := ok
    dsimp only at e; subst e
    exact ⟨by simpa using lt, by dsimp only; rw [reads.mode]; exact (fair _ _ _ ok).1⟩
  obtain ⟨⟨b, name⟩, e, ⟨e', ok⟩, m⟩ := ok
  dsimp only at e' ok m; subst e'
  replace m : ∃ q, (slot, q) ∈ (read (named name).1).2 ∧ (r = .inl q ∨ r = .inr q.bits) := by
    obtain ⟨⟨_, q⟩, m, both⟩ := List.mem_flatMap.1 m
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq, ← and_or_left] at both
    exact ⟨q, both.1 ▸ m, both.2⟩
  obtain ⟨q, m, both⟩ := m
  obtain ⟨a, P, H, y, t₀, classes, seen, same, slot', told, fine⟩ := fair _ _ _ ok
  refine ⟨_, (List.getElem?_map ..).trans (congrArg _ e), ?_⟩
  have s := reads.seen (named name).1
  rw [seen] at s
  obtain _ | ⟨p, _⟩ := t₀; · cases (show _ = [] from s) ▸ m
  cases s
  have k := fine p _ rfl
  have u := congrArg (·.2) (one (((splits _ a).2.1.symm.trans told).trans rfl))
  obtain ⟨lt, right⟩ := k.right slot q.bits (List.mem_append_left _ (List.mem_map_of_mem m))
  simp only [reads.mode, Front.named, Sum.elim_inl, slot', same]
  simp only [Front.batch, seen, Option.map_some, Option.elim_some, members_fst, k.scored classes] at a u ⊢
  refine ⟨a, rfl, by rw [u, List.getElem?_map, List.getElem?_range lt]; rcases both with rfl | rfl <;> exact congrArg some right, ?_⟩
  rcases both with rfl | rfl <;> rintro _ ⟨⟩
  exact ⟨by simp [List.getElem?_zipIdx, k.placed _ _ m], score_ask classes (k.shown _ _ m)⟩

end Proofs.Core.Shared

namespace Proofs.Extra.Lift.Deployed
open Statements Proofs.Prover Proofs.Joint Proofs.Core.Shared Proofs.Core.At
variable {z : KeyedSystem} {E : Type}

abbrev bothAnswer (a : Answer) := ((splitAnswer a).1, paired (splitAnswer a).2)
theorem splits_twice : Splits (showing z).pass (showing z).answer (showing z).pass lifted (fun μ t => bothAnswer ((showing z).answer μ t none))
    (fun y => ((readOwn y).1, twice (readOwn y).2)) (fun π => (π.1, paired π.2)) (fun y => ((readTurn y).1, twice (readTurn y).2)) bothAnswer :=
  ⟨fun y => by cases y <;> rfl, fun y => by cases y <;> rfl, fun _ y _ e => by cases y <;> first | rfl | (cases e), fun _ y e => by cases y <;> first | rfl | cases e⟩

variable (see : (jointInterface z.iop).Published → E → (Fin z.comparisons → Answer) × (Fin z.searches → Answer))
variable {slots} (D : LateStand (jointInterface z.iop).Mode ((jointInterface z.iop).Published × E) slots)
def bothSimulator : StatefulSimulator (Keys z) Unit (z.Step × ℕ ⊕ ℕ × Either) (Option (Commitment × ProofStrings) × List (Bytes × Bytes)) :=
  (showsLater _ (fun _ c => ((), c)) (showing z).pass lifted fun μ t => bothAnswer ((showing z).answer μ t none)).simulator (((front see).either (front see).mode id).simulator (Keys z) D)

theorem both_blind (state turn name name') : (bothSimulator see D).simulateProof state (.inl (turn, name)) = (bothSimulator see D).simulateProof state (.inl (turn, name')) := by
  simp only [bothSimulator, Layer.simulator, Sum.elim_inl]
  cases (showing z).pass turn; · rfl
  exact congrArg (· >>= _) (Calls.blind _ D _ _ _ rfl rfl rfl)

/-- **Zero knowledge after given answers**, for t turns and any number of showings. -/
theorem both_under {H : z.Provers} {secrets Fits run S score admits leak T ε t n k} (backs : D.toStand.Backs S score admits leak T t (n + t) ε) (split : Late.Splits leak admits (fun _ => id) id)
    (session : ((z.prover H secrets Fits run).disclosingBitsLater readTurn splitAnswer t).Session n k) (keys)
    (plays : ∀ f, Front.Acts (Z := eager H secrets Fits run) (front see) S session.secrets.1 keys t (HashCore.ZK.ovr T f))
    (fine : ∀ earlier y u, (eager H secrets Fits run).Admits session.secrets.1 earlier y u → admits ((front see).mode y) (((front see).batch y u).members.map (·.1)) ∧ (front see).Serves score slots leak y u) :
    Under T (session.real keys).run (ideal (bothSimulator see D) session keys).run (ε + opened n t + lateError (n + t) t) := by
  refine splits_twice.under (Z := eager H secrets Fits run) (x := session.secrets.1) _ id session (fun l y u w ok e => ?_) (acts H secrets Fits _ keys t)
    (fun below e => Front.either_hides (Z := eager H secrets Fits run) (front_reads see) D backs split below keys (e ▸ plays) (e ▸ fine)) fun empty below e => ?_
  · obtain _ | ⟨i, t⟩ | _ | _ := y <;> cases e
    exact ⟨(own_turns i l).symm ▸ ok.1, ok.2⟩
  refine Calls.hides _ (fun _ => []) D (bits := fun _ _ => []) backs below keys (fun m => empty.elim ⟨m.1, none⟩) (fun f => ?_) fun _ _ _ => False.elim
  obtain ⟨_, first, -⟩ := plays f
  exact ⟨⊤, (first.map_right (g := fun b => (b.1, b.2, [])) fun _ _ k => by exact ⟨k.1, trivial⟩).cast rfl (Eq.symm (e ▸ RandomizedAlgorithm.run_bind ..)), fun _ _ _ _ _ _ _ => False.elim⟩

open Deploy in
theorem both_wraps : Wraps (fun p H s F t => (p.prover H s F).disclosingBitsLater readTurn splitAnswer t) (·.1) ⊤ Nameless :=
  later_wraps (fun _ y => ((readTurn y).1, twice (readTurn y).2)) bothAnswer (fun see => bothSimulator see) (fun _ _ see _ d => both_blind see d) fun see _ d => both_under see d

end Proofs.Extra.Lift.Deployed
