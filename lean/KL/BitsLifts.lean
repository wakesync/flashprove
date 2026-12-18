-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/BitsLifts.lean: simulators built on one that can open slot by slot can do so too. After KL/LaterWrap and KL/AskPrograms. -/
import KL.BitsGame
import KL.KeyedKitsSlot
import KL.AheadOnce
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.ambiguousOpen false
noncomputable section
open scoped ENNReal Classical
namespace FlashProve.Compiler.Bits
open VerifiableInference Prob Later OwnSlot Function Star
local notation "RA" => RandomizedOracleAlgorithm
local notation "Table" => VerifiableInference.Table
variable {I J : Interface} {A A' B X C : Type} {ask : I.Ask} {piece : I.Part → ℕ → Option X} {seat : I.Package → Option ℕ} {ok : A → Prop} {served : A → List ℕ} {bit : B → ℕ → C} {most : ℕ}
theorem always_answered {σ α : Type} {q : σ → BitString → PMF (Digest × σ)} {P : α → Prop} : ∀ {a : RA α} {s}, a.Always P → ∀ x ∈ (a.answeredBy q s).support, P x.1
  | .done _, _, k, _, m => by cases (PMF.mem_support_pure_iff ..).1 m; exact k
  | .query .., _, k, x, m | .sample .., _, k, x, m => let ⟨_, _, m⟩ := (PMF.mem_support_bind_iff ..).1 m; always_answered (k _) x m
theorem always_bind {α β : Type} {P : α → Prop} {Q : β → Prop} {f : α → RA β} (v : ∀ x, P x → (f x).Always Q) : ∀ {a : RA α}, a.Always P → (a.bind f).Always Q
  | .done _, k => v _ k
  | .query .., k | .sample .., k => fun d => always_bind v (k d)
theorem always_any {α : Type} : ∀ a : RA α, a.Always fun _ => True
  | .done _ => trivial
  | .query _ k | .sample _ k => fun d => always_any (k d)
theorem always_then {α β : Type} {Q : β → Prop} {f : α → RA β} (a : RA α) (v : ∀ x, (f x).Always Q) : (a.bind f).Always Q := always_bind (fun x _ => v x) (always_any a)
theorem always_each : ∀ {n} {α : Fin n → Type} {f : ∀ i, RA (α i)} {Q : ∀ i, α i → Prop}, (∀ i, (f i).Always (Q i)) → (RandomizedOracleAlgorithm.each f).Always fun a => ∀ i, Q i (a i)
  | 0, _, _, _, _ => finZeroElim
  | _ + 1, _, _, _, k => always_bind (fun _ a => always_bind (fun _ b => by exact Fin.cases a b) (always_each fun i => k i.succ)) (k 0)
theorem miss_of {y l} (n : ¬ HasUse l y) (sub : [24, 26] ⊆ l := by decide) {Z : Set Bytes} : ∀ x ∈ Z, x ∉ Hit y := fun _ _ ⟨⟨u, m, e⟩, _⟩ => n ⟨u, sub m, e⟩
/-- The values to set, seen from above. -/
def Above {α β : Type} (up : (α → α) → β → β) (H : Set (Bytes × (β → β))) (H₀ : Set (Bytes × (α → α))) : Prop := ∀ e ∈ H, ∃ m, (e.1, m) ∈ H₀ ∧ e.2 = up m
abbrev raise {α β : Type} (up : (α → α) → β → β) (f : Option (Bytes → X × (α → α))) : Option (Bytes → X × (β → β)) := f.map fun f x => ((f x).1, up (f x).2)
theorem raise_fst {α β : Type} (up : (α → α) → β → β) (f : Option (Bytes → X × (α → α))) (x) : (raise up f).map (· x |>.1) = f.map (· x |>.1) := by cases f <;> rfl
theorem Above.more {α β : Type} {up : (α → α) → β → β} {H H₀} (k : Above up H H₀) {x : List Bytes} {o : ℕ → Option (Bytes → X × (α → α))} {o' : ℕ → Option (Bytes → X × (β → β))} (le : ∀ s, o' s = raise up (o s) ∨ o' s = none) :
    Above up ({e ∈ H | e.1 ∉ x} ∪ {e | ∃ s, ∃ f ∈ o' s, e = (x.getD s [], (f (x.getD s [])).2)}) ({e ∈ H₀ | e.1 ∉ x} ∪ {e | ∃ s, ∃ f ∈ o s, e = (x.getD s [], (f (x.getD s [])).2)}) := by
  rintro e (⟨m, n⟩ | ⟨s, f, m, rfl⟩)
  · exact let ⟨u, v, w⟩ := k e m; ⟨u, .inl ⟨v, n⟩, w⟩
  obtain c | c := le s <;> rw [c] at m; swap; · cases m
  obtain ⟨f, m', rfl⟩ := Option.map_eq_some_iff.1 m; exact ⟨_, .inr ⟨s, f, m', rfl⟩, rfl⟩
namespace Sealed
/-- Other modes, requests and files, and another start. -/
def via {S : ServiceSimulator I A B} (g : Sealed S ask piece seat ok served bit most) {M P F : Type} {start batch} {ok' : A' → Prop} {served'}
    (first : ∀ n, Over (start n) (start n) fun a b => a.1 = b.1 ∧ a.2.1 = b.2.1 ∧ g.Ahead ∅ ∅ ∅ a.2.2 b.2.2)
    (same : ∀ m l a, ∃ m' l' a', ∃ f : I.BatchFile → F, (∀ σ, batch σ m l a = (S.batch σ m' l' a').map fun y => (f y.1, y.2)) ∧ (ok' a → ok a' ∧ served a' ⊆ served' a)) :
    Sealed (I := I.as M P F) ⟨S.State, start, S.query, batch, S.part⟩ ask piece seat ok' served' bit most :=
  { g with
    start := first
    batch m l a r := let ⟨_, _, _, f, e, _⟩ := same m l a; .of ((g.batch _ _ _ r).map fun _ _ k => by exact ⟨congrArg f k.1, k.2⟩) (e _) (e _)
    seats τ m l a fine v u i s w := by
      obtain ⟨_, _, _, _, e, k⟩ := same m l a
      obtain ⟨y, u₀, rfl⟩ := (PMF.mem_support_map_iff ..).1 (Eq.mp (congrArg (v ∈ PMF.support ·) (e τ)) u)
      exact (k fine).2 (g.seats _ _ _ _ (k fine).1 y u₀ i s w) }
def graded {S : ServiceSimulator I A B} (g : Sealed S ask piece seat ok served bit most) {L} (carrier : Carrier I.Mode L) : Sealed (S.grading carrier) ask piece seat (ok ·.2) (served ·.2) bit most :=
  g.via g.start fun m l a => ⟨_, _, _, id, fun _ => (PMF.map_id _).symm, fun k => ⟨k, List.Subset.refl _⟩⟩
def routed {S : ServiceSimulator I A B} (g : Sealed S ask piece seat ok served bit most) : Sealed (KL.routedSimulator S) ask piece seat (ok ·.2) (served ·.2) bit most :=
  g.via (batch := (KL.routedSimulator S).batch) g.start fun m l a => ⟨_, _, _, (a.1, ·), fun _ => rfl, fun k => ⟨k, List.Subset.refl _⟩⟩
/-- One of several, fixed at the start. -/
def among {κ P : Type} {S : κ → ServiceSimulator I A B} (g : ∀ c, Sealed (S c) ask piece seat ok served bit most) {start : ℕ → PMF (Commitment × P × Σ c, (S c).State)}
    (first : ∀ n, Over (start n) (start n) fun a b => a.1 = b.1 ∧ a.2.1 = b.2.1 ∧ ∃ c σ τ, a.2.2 = ⟨c, σ⟩ ∧ b.2.2 = ⟨c, τ⟩ ∧ (g c).Ahead ∅ ∅ ∅ σ τ) :
    Sealed (I := { I with Published := P }) ⟨Σ c, (S c).State, start, fun σ y => ((S _).query σ.2 y).map fun y => (y.1, ⟨σ.1, y.2⟩), fun σ m l a => ((S _).batch σ.2 m l a).map fun y => (y.1, y.2.1, ⟨σ.1, y.2.2⟩),
      fun σ k a b => ((S _).part σ.2 k a b).map fun y => (y.1, ⟨σ.1, y.2⟩)⟩ ask piece seat ok served bit most :=
  let up c (m : (S c).State → (S c).State) (σ : Σ c, (S c).State) : Σ c, (S c).State := if h : σ.1 = c then ⟨c, m (h ▸ σ.2)⟩ else σ
  { opens τ k s c := raise (up τ.1) ((g _).opens τ.2 k s c)
    Ahead K Z H σ τ := ∃ c σ' τ' H₀, σ = ⟨c, σ'⟩ ∧ τ = ⟨c, τ'⟩ ∧ Above (up c) H H₀ ∧ (g c).Ahead K Z H₀ σ' τ'
    mono := fun ⟨c, σ, τ, H₀, a, b, u, r⟩ x y z => ⟨c, σ, τ, H₀, a, b, fun e m => u e (z m), (g c).mono r x y .rfl⟩
    start n := (first n).mono fun _ _ ⟨a, b, c, σ, τ, u, v, r⟩ => ⟨a, b, c, σ, τ, ∅, u, v, nofun, r⟩
    query := by rintro K Z H _ _ y ⟨c, σ, τ, H₀, rfl, rfl, u, r⟩ n; exact ((g c).query y r n).map fun _ _ k => ⟨k.1, c, _, _, H₀, rfl, rfl, u, k.2⟩
    batch := by rintro K Z H _ _ m l a ⟨c, σ, τ, H₀, rfl, rfl, u, r⟩; exact ((g c).batch m l a r).map fun _ _ k => ⟨k.1, k.2.1, c, _, _, H₀, rfl, rfl, u, k.2.2⟩
    seats τ m l a fine v u := let ⟨y, u, e⟩ := (PMF.mem_support_map_iff ..).1 u; e ▸ (g _).seats _ _ _ _ fine y u
    part := by
      rintro K Z H _ _ k b ⟨c, σ, τ, H₀, rfl, rfl, u, r⟩ n
      refine .of (((g c).part k b r n).map (g := id) fun _ x k a => ?_) rfl (PMF.map_id _).symm
      exact ⟨fun s => ((k a).1 s).trans (raise_fst ..).symm, c, _, _, _, rfl, rfl, u.more fun _ => .inl rfl, (k a).2⟩
    few τ k s c u := (g _).few τ.2 k s c (by simpa using u)
    lay := by rintro K Z H _ _ x m ⟨c, σ, τ, H₀, rfl, rfl, u, r⟩ e; obtain ⟨m₀, v, ⟨⟩⟩ := u _ e; exact ⟨c, _, _, H₀, rfl, dif_pos rfl, u, (g c).lay r v⟩ }
def after {Y : Type} {first : RA Y} {S : Y → Table → ServiceSimulator I A B} (g : ∀ x T, Sealed (S x T) ask piece seat ok served bit most) : Sealed (ServiceSimulator.after first S) ask piece seat ok served bit most :=
  among (S := fun c : Y × Table => S c.1 c.2) (fun c => g c.1 c.2) fun n => .both fun z => ((g _ _).start n).map fun _ _ k => ⟨k.1, by rw [k.2.1], z, _, _, rfl, rfl, k.2.2⟩
def mixed {Y : Type} {law : PMF Y} {S : Y → ServiceSimulator I A B} (g : ∀ x, Sealed (S x) ask piece seat ok served bit most) : Sealed (ServiceSimulator.mixed law S) ask piece seat ok served bit most :=
  among g fun n => .both fun z => ((g _).start n).map fun _ _ k => ⟨k.1, k.2.1, z, _, _, rfl, rfl, k.2.2⟩
/-- Extensions that ask for no seal of bits and leave the openings as they are, or drop them. -/
def extend {S : ServiceSimulator I A B} (g : Sealed S ask piece seat ok served bit most) (e : Extension I J) {ask' piece' seat'} (live : e.State → ℕ → Prop) (query : ∀ σ y, (e.query σ y).AsksOnly (· = y))
    (batch : ∀ σ shown, (e.batch σ shown).AsksOnly (¬ HasUse [24, 26] ·) ∧ (e.batch σ shown).Always fun w => ∀ i, ∀ s ∈ seat' (w.2.1 i), ∃ own ∈ shown.2.2, seat own.2 = some s)
    (part : ∀ σ k, e.asks σ k ask' = some ask ∧ ∀ p, ∃ q, e.part σ k ask' p = .done (q, σ) ∧ ∀ s, q.bind (piece' · s) = if live σ k then p.bind (piece · s) else none) :
    Sealed (S.extend e) ask' piece' seat' ok served bit most :=
  let up (m : S.State → S.State) (σ : e.State × S.State) := (σ.1, m σ.2)
  have off {α K Z H σ τ} {a : RA α} {P} (u : a.AsksOnly P) (n : ∀ y, P y → ∀ x ∈ Z, x ∉ Hit y) := answered (R := g.Ahead K Z H) (fun σ τ y r v => g.query y r (n y v)) a σ τ u
  { opens τ k s c := if live τ.1 k then raise up (g.opens τ.2 k s c) else none
    Ahead K Z H σ τ := σ.1 = τ.1 ∧ ∃ H₀, Above up H H₀ ∧ g.Ahead K Z H₀ σ.2 τ.2
    mono := fun ⟨a, H₀, u, r⟩ x y z => ⟨a, H₀, fun e m => u e (z m), g.mono r x y .rfl⟩
    start n := (g.start n).bind (by
      rintro ⟨c, p, σ⟩ ⟨_, _, τ⟩ ⟨⟨⟩, ⟨⟩, r⟩
      have any {α} : ∀ a : RA α, a.AsksOnly fun _ => True := fun a => by induction a <;> first | trivial | exact ⟨trivial, ‹_›⟩ | assumption
      exact (off (any _) (fun _ _ _ m => m.elim) r).bind fun _ _ k => .pure ⟨rfl, (congrArg Prod.fst k.1 :), (congrArg Prod.snd k.1 :), ∅, nofun, k.2⟩)
    query := by
      rintro K Z H ⟨s, σ⟩ ⟨_, τ⟩ y ⟨⟨⟩, H₀, u, r⟩ n
      exact (off (query s y) (fun _ e => e ▸ n) r).bind fun _ _ k => .pure ⟨(congrArg Prod.fst k.1 :), (congrArg Prod.snd k.1 :), H₀, u, k.2⟩
    batch := by
      rintro K Z H ⟨s, σ⟩ ⟨_, τ⟩ m l a ⟨⟨⟩, H₀, u, r⟩
      refine (g.batch _ l a r).bind ?_
      rintro ⟨f, p, σ⟩ ⟨_, _, τ⟩ ⟨⟨⟩, ⟨⟩, r⟩
      exact (off (batch ..).1 (fun _ n => miss_of n) r).bind fun _ _ k => .pure ⟨(congrArg (·.1) k.1 :), (congrArg (·.2.1) k.1 :), (congrArg (·.2.2) k.1 :), H₀, u, k.2⟩
    seats τ m l a fine v u i s w := by
      obtain ⟨y, u₀, u'⟩ := (PMF.mem_support_bind_iff ..).1 u; obtain ⟨z, u'', e⟩ := (PMF.mem_support_bind_iff ..).1 u'; cases (PMF.mem_support_pure_iff ..).1 e
      obtain ⟨_, m, w⟩ := always_answered (batch ..).2 z u'' i s w; obtain ⟨j, -, rfl⟩ := List.mem_map.1 m
      exact g.seats _ _ _ _ fine y u₀ _ s w
    part := by
      rintro K Z H ⟨s, σ⟩ ⟨_, τ⟩ k b ⟨⟨⟩, H₀, u, r⟩ n
      simp only [ServiceSimulator.extend, (part s k).1, Option.elim_some]
      refine .of ((g.part k b r n).bind (k' := PMF.pure) ?_) rfl (PMF.bind_pure _).symm
      rintro ⟨p, σ'⟩ x v
      obtain ⟨q, w, w'⟩ := (part s k).2 p
      simp only [w, RandomizedOracleAlgorithm.answeredBy, bind, pure, PMF.pure_bind]
      refine .pure fun a => ⟨fun t => (w' t).trans ?_, rfl, _, u.more fun _ => by split; exacts [.inl rfl, .inr rfl], (v a).2⟩
      split; exacts [((v a).1 t).trans (raise_fst ..).symm, rfl]
    few τ k s c u := g.few τ.2 k s c (by split at u; exacts [by simpa using u, nomatch u])
    lay := by rintro K Z H ⟨s, σ⟩ ⟨_, τ⟩ x m ⟨⟨⟩, H₀, u, r⟩ e; obtain ⟨m₀, v, ⟨⟩⟩ := u _ e; exact ⟨rfl, H₀, u, g.lay r v⟩ }
theorem remembers (e : Extension I J) (k : ∀ σ y, (e.query σ y).AsksOnly (· = y)) : ∀ σ y, (e.remembering.query σ y).AsksOnly (· = y) :=
  fun ⟨log, _⟩ y => by simp only [Extension.remembering]; cases log.lookup y; exacts [asks_map _ (k ..), trivial]
theorem reseated [Inhabited I.Package] (blank : seat default = none) {l : List (ClientRequest × I.Package)} {f : I.Package → I.Package} (k : ∀ p, seat (f p) = seat p) (i : ℕ) : ∀ s ∈ seat (f (l[i]?.elim default (·.2))), ∃ own ∈ l, seat own.2 = some s := by
  rw [k]; cases e : l[i]?; exacts [by simp [blank], fun s w => ⟨_, List.mem_of_getElem? e, w⟩]
/-- First answers are kept. -/
def kept [Inhabited I.Package] {S : ServiceSimulator I A B} (g : Sealed S ask piece seat ok served bit most) (blank : seat default = none := by rfl) : Sealed (S.extend (same I).remembering) ask piece seat ok served bit most :=
  g.extend _ (fun _ _ => True) (remembers _ fun _ _ => ⟨rfl, fun _ => trivial⟩) (fun _ _ => ⟨trivial, reseated blank (f := id) fun _ => rfl⟩) fun _ _ => ⟨rfl, fun p => ⟨p, rfl, fun _ => (if_pos trivial).symm⟩⟩
def ahead [Inhabited I.Package] {W D Y : Type} {jobs : D → List (Ahead.Job W)} {made : D → List (W × Ahead.Mark) → Y} {read : I.Published → D} {n} {S : Ahead.Labels → ServiceSimulator I A B}
    (g : ∀ L, Sealed (S L) ask piece seat ok served bit most) (blank : seat default = none := by rfl) : Sealed (Ahead.simulator jobs made read n S) ask piece seat ok served bit most :=
  kept (I := I.also Y) (mixed fun L => (g L).extend (Ahead.laying L jobs made read) (fun _ _ => True) (fun es y => by simp only [Ahead.laying]; cases List.lookup y es; exacts [⟨rfl, fun _ => trivial⟩, trivial])
    (fun _ _ => ⟨trivial, reseated blank (f := id) fun _ => rfl⟩) fun _ _ => ⟨rfl, fun p => ⟨p, rfl, fun _ => (if_pos trivial).symm⟩⟩) blank
/-- The added programs ask for no seal of bits, and leave slots and openings as they are. -/
structure _root_.VerifiableInference.Recast.Leaves {M P F : Type} (R : Recast I M P F) (piece : I.Part → ℕ → Option X) (seat : I.Package → Option ℕ) : Prop where
  file : ∀ k m f, (R.file k m f).asExperimentStep.AsksOnly (¬ HasUse [24, 26] ·) ∧ (R.file k m f).asExperimentStep.Always fun z => ∀ p, seat (z.2 p) = seat p
  part : ∀ f p, piece (R.part f p) = piece p
def recast [Inhabited I.Package] {S : ServiceSimulator I A B} (g : Sealed S ask piece seat ok served bit most) {M P F : Type} {R : Recast I M P F} (leaves : R.Leaves piece seat) (blank : seat default = none := by rfl) :
    Sealed (R.simulator S) ask piece seat ok served bit most :=
  let u : Sealed (S.extend R.extension.remembering) ask piece seat ok served bit most := g.extend _ (fun σ k => k < σ.2.2.length) (remembers _ fun _ _ => ⟨rfl, fun _ => trivial⟩)
    (fun _ _ => ⟨asks_map _ (asks_map _ (leaves.file ..).1), always_bind (fun _ k => by exact k) (always_bind (fun _ k => by exact reseated blank k) (leaves.file ..).2)⟩) fun σ k => ⟨rfl, fun p => ⟨_, rfl, fun s => by
      split; exacts [by rw [List.getElem?_eq_getElem ‹_›]; cases p; exacts [rfl, congrFun (leaves.part ..) s], by rw [List.getElem?_eq_none (by omega)]; rfl]⟩⟩
  let up (m : (S.extend R.extension.remembering).State → _) (σ : (R.simulator S).State) : (R.simulator S).State := (σ.1, m σ.2)
  { opens τ k s c := raise up (u.opens τ.2 k s c)
    Ahead K Z H σ τ := σ.1 = τ.1 ∧ ∃ H₀, Above up H H₀ ∧ u.Ahead K Z H₀ σ.2 τ.2
    mono := fun ⟨a, H₀, v, r⟩ x y z => ⟨a, H₀, fun e m => v e (z m), u.mono r x y .rfl⟩
    start n := (u.start n).map fun _ _ k => ⟨k.1, by rw [k.2.1], by rw [k.2.1], ∅, nofun, k.2.2⟩
    query := by rintro K Z H ⟨s, σ⟩ ⟨_, τ⟩ y ⟨⟨⟩, H₀, v, r⟩ n; exact (u.query y r n).map fun _ _ k => ⟨k.1, rfl, H₀, v, k.2⟩
    batch := by rintro K Z H ⟨s, σ⟩ ⟨_, τ⟩ m l a ⟨⟨⟩, H₀, v, r⟩; exact (u.batch _ l a r).map fun _ _ k => ⟨k.1, k.2.1, rfl, H₀, v, k.2.2⟩
    seats τ m l a fine v w := let ⟨y, w, e⟩ := (PMF.mem_support_map_iff ..).1 w; e ▸ u.seats _ _ _ _ fine y w
    part := by
      rintro K Z H ⟨s, σ⟩ ⟨_, τ⟩ k b ⟨⟨⟩, H₀, v, r⟩ n
      refine .of ((u.part k b r n).map (g := id) fun _ x k a => ?_) rfl (PMF.map_id _).symm
      exact ⟨fun s => ((k a).1 s).trans (raise_fst ..).symm, rfl, _, v.more fun _ => .inl rfl, (k a).2⟩
    few τ k s c v := u.few τ.2 k s c (by simpa using v)
    lay := by rintro K Z H ⟨s, σ⟩ ⟨_, τ⟩ x m ⟨⟨⟩, H₀, v, r⟩ e; obtain ⟨m₀, w, ⟨⟩⟩ := v _ e; exact ⟨rfl, H₀, v, u.lay r w⟩ }
end Sealed

/-! ## Programs -/
/-- Sealed, for programs on a common table of drawn answers. -/
structure Laid (P : Program I A B) (ask : I.Ask) (piece : I.Part → ℕ → Option X) (seat : I.Package → Option ℕ) (ok : A → Prop) (served : A → List ℕ) (bit : B → ℕ → C) (most : ℕ) where
  opens : P.State → ℕ → ℕ → C → Option (Bytes → X × (P.State → P.State))
  Ahead : Set ℕ → Set Bytes → Set (Bytes × (P.State → P.State)) → P.State → P.State → Prop
  mono : ∀ {K Z H K' Z' H' σ τ}, Ahead K Z H σ τ → K ⊆ K' → Z ⊆ Z' → H' ⊆ H → Ahead K' Z' H' σ τ
  laid : ∀ {K Z H σ τ} y, Ahead K Z H σ τ → (∀ x ∈ Z, x ∉ Hit y) → P.laid σ y = P.laid τ y
  batch : ∀ {K Z H σ τ} m l a T, Ahead K Z H σ τ → Over (lazily (P.batch σ m l a) T) (lazily (P.batch τ m l a) T) fun u v => u.1.1 = v.1.1 ∧ u.1.2.1 = v.1.2.1 ∧ u.2 = v.2 ∧ Ahead K Z H u.1.2.2 v.1.2.2
  seats : ∀ τ m l a, ok a → (P.batch τ m l a).Always fun v => ∀ i, ∀ s ∈ seat (v.2.1 i), s ∈ served a
  part : ∀ {K Z H σ τ} k b T, Ahead K Z H σ τ → k ∉ K → Over (lazily (P.part σ k ask b) T) (draws (List.replicate (most + most) salt)) fun u x => u.2 = T ∧ (Unused most Z x →
    (∀ s, u.1.1.bind (piece · s) = (opens τ k s (bit b s)).map (· (x.getD s []) |>.1)) ∧
    Ahead (insert k K) (Z ∪ {a | a ∈ x}) ({e ∈ H | e.1 ∉ x} ∪ {e | ∃ s, ∃ f ∈ opens τ k s (bit b s), e = (x.getD s [], (f (x.getD s [])).2)}) u.1.2 τ)
  few : ∀ τ k s c, (opens τ k s c).isSome → s < most
  lay : ∀ {K Z H σ τ x m}, Ahead K Z H σ τ → (x, m) ∈ H → Ahead K (Z \ {x}) H σ (m τ)
theorem idle {α : Type} {a : α} {n} {R : α → List Bytes → Prop} (r : ∀ x, R a x) : Over (PMF.pure a) (draws (List.replicate n salt)) R := (unused fun x => .pure (r x)).of rfl (PMF.bind_pure _).symm
/-- The party keeps a log of the turns that it passes on, and its places follow the log. -/
structure Logs {M X : Type} (w : Wrap I M X) where
  log : w.State → List Bool
  place : ∀ s, w.place s = Kits.placed (log s)
  next : ∀ s m, log (w.next s m) = log s ++ [(w.pass s m).isLeft]
namespace Laid
variable {P : Program I A B} (g : Laid P ask piece seat ok served bit most)
/-- Nothing is open at the start. -/
abbrev Starts : Prop := P.start.Always fun x => g.Ahead ∅ ∅ ∅ x.2.2 x.2.2
def sealedFrom (starts : g.Starts) (table : Table) : Sealed (P.simulatorFrom table) ask piece seat ok served bit most :=
  let up (m : P.State → P.State) (σ : P.State × Table) := (m σ.1, σ.2)
  { opens τ k s c := raise up (g.opens τ.1 k s c)
    Ahead K Z H σ τ := σ.2 = τ.2 ∧ ∃ H₀, Above up H H₀ ∧ g.Ahead K Z H₀ σ.1 τ.1
    mono := fun ⟨a, H₀, v, r⟩ x y z => ⟨a, H₀, fun e m => v e (z m), g.mono r x y .rfl⟩
    start n := (supported _).map fun _ _ ⟨e, m⟩ => e ▸ ⟨rfl, rfl, rfl, ∅, nofun, always_answered starts _ m⟩
    query := by
      rintro K Z H ⟨σ, T⟩ ⟨τ, _⟩ y ⟨⟨⟩, H₀, v, r⟩ n
      refine (ask_over (P := P) (g.laid y r n)).mono ?_
      rintro ⟨_, _⟩ ⟨_, _⟩ ⟨e, T, ⟨⟩, ⟨⟩⟩
      exact ⟨e, rfl, H₀, v, r⟩
    batch := by rintro K Z H ⟨σ, T⟩ ⟨τ, _⟩ m l a ⟨⟨⟩, H₀, v, r⟩; exact (g.batch m l a T r).map fun _ _ k => ⟨k.1, k.2.1, k.2.2.1, H₀, v, k.2.2.2⟩
    seats τ m l a fine v w := let ⟨y, w, e⟩ := (PMF.mem_support_map_iff ..).1 w; e ▸ always_answered (g.seats _ _ _ _ fine) y w
    part := by
      rintro K Z H ⟨σ, T⟩ ⟨τ, _⟩ k b ⟨⟨⟩, H₀, v, r⟩ n
      refine .of ((g.part k b T r n).map (g := id) fun _ x k a => ?_) rfl (PMF.map_id _).symm
      exact ⟨fun s => ((k.2 a).1 s).trans (raise_fst ..).symm, k.1, _, v.more fun _ => .inl rfl, (k.2 a).2⟩
    few τ k s c v := g.few τ.1 k s c (by simpa using v)
    lay := by rintro K Z H ⟨σ, T⟩ ⟨τ, _⟩ x m ⟨⟨⟩, H₀, v, r⟩ e; obtain ⟨m₀, w, ⟨⟩⟩ := v _ e; exact ⟨rfl, H₀, v, g.lay r w⟩ }
def sealed (starts : g.Starts) : Sealed P.simulator ask piece seat ok served bit most := g.sealedFrom starts fun _ => none
/-- Another start. -/
def begun {Y : Type} (start : RA (Commitment × Y × P.State)) : Laid (I := { I with Published := Y }) ⟨P.State, P.laid, start, P.batch, P.part⟩ ask piece seat ok served bit most := { g with }
theorem count_ne {κ : Type} [DecidableEq κ] {who : List κ} {t t' : ℕ} {i} (e : who[t]? = some i) (e' : who[t']? = some i) (c : (who.take t).count i = (who.take t').count i) : t = t' := by
  have one {t t'} (e : who[t]? = some i) (lt : t < t') : (who.take t).count i < (who.take t').count i := by
    have : (who.take (t + 1)).count i ≤ (who.take t').count i := (List.take_sublist_take_left lt).count_le _
    rw [List.take_add_one, e, List.count_append] at this; simp at this; omega
  obtain lt | c | lt := lt_trichotomy t t'; exacts [absurd c (one e lt).ne, c, absurd c (one e' lt).ne']
/-- The turns below that the turns K stand for. -/
def Turns {κ : Type} [DecidableEq κ] (who : List κ) (i : κ) (K : Set ℕ) : Set ℕ := {j | ∃ t ∈ K, who[t]? = some i ∧ (who.take t).count i = j}
theorem Turns.more {κ : Type} [DecidableEq κ] {who : List κ} {i K x} : Turns who i K ⊆ Turns (who ++ [x]) i K := fun _ ⟨t, m, e, c⟩ =>
  have lt := (List.getElem?_eq_some_iff.1 e).1; ⟨t, m, (List.getElem?_append_left lt).trans e, by rw [List.take_append_of_le_length lt.le, c]⟩
theorem Turns.mono {κ : Type} [DecidableEq κ] {who : List κ} {i K K'} (le : K ⊆ K') : Turns who i K ⊆ Turns who i K' := fun _ ⟨t, m, e⟩ => ⟨t, le m, e⟩
theorem Turns.new {κ : Type} [DecidableEq κ] {who : List κ} {i K t} (e : who[t]? = some i) (n : t ∉ K) : (who.take t).count i ∉ Turns who i K ∧ insert ((who.take t).count i) (Turns who i K) ⊆ Turns who i (insert t K) :=
  ⟨fun ⟨_, m, e', c⟩ => n (count_ne e' e c ▸ m), Set.insert_subset ⟨t, .inl rfl, e, rfl⟩ (Turns.mono (Set.subset_insert ..))⟩
omit g in
/-- Side by side. -/
def all {n} {M : Fin n → Type} {P : ∀ i, Program (I.moded (M i)) A B} (g : ∀ i, Laid (P i) ask piece seat ok served bit most) : Laid (Program.all P) ask piece seat ok served bit most :=
  let up i (m : (P i).State → (P i).State) (σ : (Program.all P).State) : (Program.all P).State := (update σ.1 i (m (σ.1 i)), σ.2)
  { opens τ k s c := τ.2[k]?.bind fun i => raise (up i) ((g i).opens (τ.1 i) ((τ.2.take k).count i) s c)
    Ahead K Z H σ τ := σ.2 = τ.2 ∧ ∃ (Z₀ : Fin n → Set Bytes) (H₀ : ∀ i, _), (∀ i, Z₀ i ⊆ Z ∧ (g i).Ahead (Turns τ.2 i K) (Z₀ i) (H₀ i) (σ.1 i) (τ.1 i)) ∧ ∀ e ∈ H, ∃ i m, (e.1, m) ∈ H₀ i ∧ e.2 = up i m ∧ ∀ j ≠ i, e.1 ∉ Z₀ j
    mono := fun ⟨a, Z₀, H₀, r, v⟩ x y z => ⟨a, Z₀, H₀, fun i => ⟨(r i).1.trans y, (g i).mono (r i).2 (Turns.mono x) .rfl .rfl⟩, fun e m => v e (z m)⟩
    laid := fun y ⟨_, _, _, r, _⟩ n => congrArg (List.findSome? · _) (funext fun i => (g i).laid y (r i).2 fun x m => n x ((r i).1 m))
    batch := by
      rintro K Z H ⟨σ, who⟩ ⟨τ, _⟩ ⟨i, m⟩ l a T ⟨⟨⟩, Z₀, H₀, r, v⟩
      simp only [Program.all, lazily, answeredBy_map']
      refine ((g i).batch m l a T (r i).2).map fun _ _ k => ⟨k.1, k.2.1, k.2.2.1, rfl, Z₀, H₀, fun j => ⟨(r j).1, (g j).mono ?_ Turns.more .rfl .rfl⟩, v⟩
      by_cases c : j = i
      · subst c; simpa using k.2.2.2
      · simpa [c] using (r j).2
    seats τ m l a fine := always_bind (fun _ k => by exact k) ((g m.1).seats _ _ _ _ fine)
    part := by
      rintro K Z H ⟨σ, who⟩ ⟨τ, _⟩ k b T ⟨⟨⟩, Z₀, H₀, r, v⟩ n
      simp only [Program.all]
      rcases e : who[k]? with _ | i
      · exact idle fun x => ⟨rfl, fun _ => ⟨fun _ => rfl, rfl, Z₀, H₀, fun i => ⟨(r i).1.trans Set.subset_union_left, (g i).mono (r i).2 (Turns.mono (Set.subset_insert ..)) .rfl .rfl⟩, by
          rintro x (m | ⟨_, _, ⟨⟩, _⟩); exact v x m.1⟩⟩
      simp only [Option.elim_some, lazily, answeredBy_map', Option.bind_some]
      refine .of (((g i).part _ b T (r i).2 (Turns.new e n).1).map (g := id) fun u x w => ⟨w.1, fun a => ?_⟩) rfl (PMF.map_id _).symm
      replace w := w.2 ⟨a.1, a.2.1, fun y m z => a.2.2.1 y m ((r i).1 z), a.2.2.2⟩
      refine ⟨fun s => (w.1 s).trans (raise_fst ..).symm, rfl, update Z₀ i (Z₀ i ∪ {a | a ∈ x}), update H₀ i ({e ∈ H₀ i | e.1 ∉ x} ∪ {e | ∃ s, ∃ f ∈ (g i).opens (τ i) ((who.take k).count i) s (bit b s), e = (x.getD s [], (f (x.getD s [])).2)}), fun j => ?_, ?_⟩
      · by_cases c : j = i
        · subst c; simp only [update_self]; exact ⟨Set.union_subset_union_left _ (r j).1, (g j).mono w.2 (Turns.new e n).2 .rfl .rfl⟩
        · simp only [update_of_ne c]; exact ⟨(r j).1.trans Set.subset_union_left, (g j).mono (r j).2 (Turns.mono (Set.subset_insert ..)) .rfl .rfl⟩
      rintro y (⟨m, no⟩ | ⟨s, f, m, rfl⟩)
      · obtain ⟨j, m₀, p, q, t⟩ := v y m
        refine ⟨j, m₀, ?_, q, fun j' ne => ?_⟩
        · by_cases c : j = i; exacts [by subst c; rw [update_self]; exact .inl ⟨p, no⟩, by rwa [update_of_ne c]]
        · by_cases c : j' = i; exacts [by subst c; rw [update_self]; exact fun z => z.elim (t _ ne) no, by rw [update_of_ne c]; exact t _ ne]
      obtain ⟨f, m', rfl⟩ := Option.map_eq_some_iff.1 m
      have lt := (g i).few _ _ _ _ (Option.isSome_of_mem m')
      refine ⟨i, _, by rw [update_self]; exact .inr ⟨s, f, m', rfl⟩, rfl, fun j ne z => ?_⟩
      rw [update_of_ne ne] at z
      exact a.2.2.1 _ (by rw [List.getD_eq_getElem _ _ (by have := a.1; omega)]; exact List.getElem_mem _) ((r j).1 z)
    few τ k s c v := by obtain ⟨f, v⟩ := Option.isSome_iff_exists.1 v; obtain ⟨i, -, v⟩ := Option.bind_eq_some_iff.1 v; exact (g i).few _ _ s c (by simpa using Option.isSome_of_mem v)
    lay := by
      rintro K Z H ⟨σ, who⟩ ⟨τ, _⟩ x _ ⟨⟨⟩, Z₀, H₀, r, v⟩ e
      obtain ⟨i, m, p, ⟨⟩, t⟩ := v _ e
      refine ⟨rfl, update Z₀ i (Z₀ i \ {x}), H₀, fun j => ?_, fun y z => let ⟨j, m, a, b, c⟩ := v y z; ⟨j, m, a, b, fun j' ne => ?_⟩⟩
      · by_cases c : j = i
        · subst c; simp only [up, update_self]; exact ⟨Set.diff_subset_diff_left (r j).1, (g j).lay (r j).2 p⟩
        · simp only [up, update_of_ne c]; exact ⟨fun y m => ⟨(r j).1 m, fun z => t j c (z ▸ m)⟩, (r j).2⟩
      · by_cases d : j' = i; exacts [by subst d; rw [update_self]; exact fun z => c _ ne z.1, by rw [update_of_ne d]; exact c _ ne] }
omit g in
theorem all_fresh {n} {M : Fin n → Type} {P : ∀ i, Program (I.moded (M i)) A B} (g : ∀ i, Laid (P i) ask piece seat ok served bit most) {σ : (Program.all P).State} (e : σ.2 = []) (k : ∀ i, (g i).Ahead ∅ ∅ ∅ (σ.1 i) (σ.1 i)) : (all g).Ahead ∅ ∅ ∅ σ σ :=
  ⟨rfl, fun _ => ∅, fun _ => ∅, fun i => ⟨.rfl, (g i).mono (k i) (Set.empty_subset _) .rfl .rfl⟩, nofun⟩
omit g in
theorem all_starts {n} {M : Fin n → Type} {P : ∀ i, Program (I.moded (M i)) A B} {g : ∀ i, Laid (P i) ask piece seat ok served bit most} (k : ∀ i, (g i).Starts) : (all g).Starts :=
  always_bind (fun _ k => by exact all_fresh g rfl k) (always_each k)
/-- Behind a party that keeps a log of the turns that it passes on. -/
def before {M Y : Type} {w : Wrap I M Y} (c : Logs w) (blank : ∀ s m, ∀ no ∈ (w.pass s m).getRight?, seat no.2 = none) : Laid (Kits.before w P) ask piece seat ok served bit most :=
  let up (m : P.State → P.State) (σ : w.State × P.State) := (σ.1, m σ.2)
  { opens τ k s b := (w.place τ.1 k).bind fun j => raise up (g.opens τ.2 j s b)
    Ahead K Z H σ τ := σ.1 = τ.1 ∧ ∃ H₀, Above up H H₀ ∧ g.Ahead (Turns (c.log τ.1) true K) Z H₀ σ.2 τ.2
    mono := fun ⟨a, H₀, v, r⟩ x y z => ⟨a, H₀, fun e m => v e (z m), g.mono r (Turns.mono x) y .rfl⟩
    laid := fun y ⟨a, _, _, r⟩ n => congrArg₂ Option.or (congrArg (w.top · y) a) (g.laid y r n)
    batch := by
      rintro K Z H ⟨s, σ⟩ ⟨_, τ⟩ m l a T ⟨⟨⟩, H₀, v, r⟩
      simp only [Kits.before]
      obtain m' | no := w.pass s m
      · simp only [Sum.elim_inl, lazily, answeredBy_map']
        exact (g.batch m' l a T r).map fun _ _ k => ⟨k.1, k.2.1, k.2.2.1, rfl, H₀, v, g.mono k.2.2.2 (by rw [c.next]; exact Turns.more) .rfl .rfl⟩
      · exact .pure ⟨rfl, rfl, rfl, rfl, H₀, v, g.mono r (by rw [c.next]; exact Turns.more) .rfl .rfl⟩
    seats τ m l a fine := by
      have := blank τ.1 m; simp only [Kits.before]
      revert this; obtain m' | no := w.pass τ.1 m <;> intro e
      exacts [always_bind (fun _ k => by exact k) (g.seats _ _ _ _ fine), fun _ _ k => nomatch (e no rfl).symm.trans k]
    part := by
      rintro K Z H ⟨s, σ⟩ ⟨_, τ⟩ k b T ⟨⟨⟩, H₀, v, r⟩ n
      simp only [Kits.before, c.place, Kits.placed]
      split; swap
      · exact idle fun x => ⟨rfl, fun _ => ⟨fun _ => rfl, rfl, H₀, by rintro x (m | ⟨_, _, ⟨⟩, _⟩); exact v x m.1, g.mono r (Turns.mono (Set.subset_insert ..)) Set.subset_union_left .rfl⟩⟩
      simp only [Option.elim_some, lazily, answeredBy_map', Option.bind_some]
      refine .of ((g.part _ b T r (Turns.new ‹_› n).1).map (g := id) fun _ x k => ⟨k.1, fun a => ?_⟩) rfl (PMF.map_id _).symm
      exact ⟨fun s => ((k.2 a).1 s).trans (raise_fst ..).symm, rfl, _, v.more fun _ => .inl rfl, g.mono (k.2 a).2 (Turns.new ‹_› n).2 .rfl .rfl⟩
    few τ k s b v := by obtain ⟨f, v⟩ := Option.isSome_iff_exists.1 v; obtain ⟨i, -, v⟩ := Option.bind_eq_some_iff.1 v; exact g.few _ _ s b (by simpa using Option.isSome_of_mem v)
    lay := by rintro K Z H ⟨s, σ⟩ ⟨_, τ⟩ x m ⟨⟨⟩, H₀, v, r⟩ e; obtain ⟨m₀, w, ⟨⟩⟩ := v _ e; exact ⟨rfl, H₀, v, g.lay r w⟩ }
theorem before_fresh {M Y : Type} {w : Wrap I M Y} (c : Logs w) (blank) {σ : w.State × P.State} (e : c.log σ.1 = []) (k : g.Ahead ∅ ∅ ∅ σ.2 σ.2) : (g.before c blank).Ahead ∅ ∅ ∅ σ σ :=
  ⟨rfl, ∅, nofun, g.mono k (Set.empty_subset _) .rfl .rfl⟩
theorem before_starts {M Y : Type} {w : Wrap I M Y} (c : Logs w) (blank) (new : ∀ s, c.log (w.fresh s) = []) (starts : g.Starts) : (g.before c blank).Starts :=
  always_bind (fun x k => always_then _ fun y => by exact g.before_fresh c blank (σ := (w.fresh y.2, x.2.2)) (new _) k) starts
end Laid
end FlashProve.Compiler.Bits
