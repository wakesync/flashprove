-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Statements.Code.Batches
import Statements.ShowingLater
import Proofs.Earlier.Core
import Proofs.Extra.LiftLayer

/-! Showing later passes through a layer whose memory stays. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped ENNReal Classical
namespace Proofs.Extra.Lift
open Statements Proofs.Core.At Function
variable {Keys K X Pf K' X' Pf' M C C' D D' Item Own : Type}

theorem kept_at {α β : Type} {f : α → Option β} {a b} (e : f a = some b) : ∀ {l : List α} {n : ℕ}, l[n]? = some a → let j := ((l.take n).filterMap f).length
    (l.filterMap f)[j]? = some b ∧ (l.filterMap f).take j = (l.take n).filterMap f := fun {l n} m => by
  obtain ⟨lt, rfl⟩ := List.getElem?_eq_some_iff.1 m
  intro j
  rw [show l.filterMap f = (l.take n).filterMap f ++ b :: (l.drop (n + 1)).filterMap f by rw [← List.filterMap_cons_some e, ← List.filterMap_append, List.getElem_cons_drop, List.take_append_drop]]
  exact ⟨by simp [j], List.take_left⟩
theorem kept_length {α β γ : Type} (p : α → Option β) (f : α → β → γ) (l : List α) : (l.filterMap fun a => (p a).map (f a)).length = (l.filterMap p).length := by
  simp only [List.length_filterMap_eq_countP, Option.isSome_map]

variable (see : Keys → K → K' × M) (pass : X' → Option X) (answer : M → X' → Option Pf → Pf')
abbrev still : Layer Keys K X Pf K' X' Pf' := ⟨M, see, fun _ => pass, fun μ y π => (answer μ y π, μ)⟩

variable (down : C' → Option C) (up : M → C' → D → D') (alone : M → C' → D' × List Own)
variable (Item) in
/-- It keeps the common parts, to number the turns below. -/
abbrev showsLater : Layer Keys K (C × ℕ ⊕ ℕ × Item) (Option D × List Own) K' (C' × ℕ ⊕ ℕ × Item) (Option D' × List Own) where
  M := M × List C'
  begin keys c := ((see keys c).1, (see keys c).2, [])
  pass μ := Sum.elim (fun y => (down y.1).map fun c => .inl (c, y.2)) fun y => some (.inr (((μ.2.take y.1).filterMap down).length, y.2))
  answer μ y π := y.elim (fun y => (π.elim (some (alone μ.1 y.1).1, (alone μ.1 y.1).2) fun π => (π.1.map (up μ.1 y.1), π.2), μ.1, μ.2 ++ [y.1])) fun _ => ((none, π.elim [] (·.2)), μ)

variable (read : X → C × List Item) (split : Pf → D × List Own) (read' : X' → C' × List Item) (split' : Pf' → D' × List Own)
structure Splits : Prop where
  down : ∀ y, down (read' y).1 = (pass y).map (read · |>.1)
  items : ∀ y, (read' y).2 = (pass y).elim [] (read · |>.2)
  up : ∀ μ y π, (pass y).isSome → split' (answer μ y (some π)) = (up μ (read' y).1 (split π).1, (split π).2)
  alone : ∀ μ y, pass y = none → split' (answer μ y none) = alone μ (read' y).1

variable {pass answer down up alone read split read' split'} (k : Splits pass answer down up alone read split read' split')
  {Z : StatefulProver Keys K X Pf} {Z' : StatefulProver Keys K' X' Pf'} (ω : Z'.Witness → Z.Witness) {x' : Z'.Secrets} {x : Z.Secrets} (named : ℕ → X' × Z'.Witness) {keys : Keys} {t : ℕ}
include k

theorem Splits.acts {h} (acts : (still see pass answer).Acts (fun _ _ u => some (ω u)) x' x keys t h) {Y : StatefulProver Keys K (C × ℕ ⊕ ℕ × Item) (Option D × List Own)} {y : Y.Secrets} (w : Y.Witness)
    (φ : Z.State → List (List (Item × Own)) → Y.State) (start : (Y.start keys y).run h = ((Z.start keys x).run h).map fun a => (a.1, φ a.2 []))
    (turn : ∀ s log c name, ∀ z ∈ pass (named name).1, (Y.prove keys (φ s log) (.inl (c, name)) w).run h = ((Z.prove keys s z (ω (named name).2)).run h).map fun r =>
      ((some (split r.1).1, (split r.1).2.drop (read z).2.length), φ r.2 (log ++ [(read z).2.zip (split r.1).2])))
    (shown : ∀ s log n item, (Y.prove keys (φ s log) (.inr (n, item)) w).run h = PMF.pure ((none, (log[n]?.bind (·.lookup item)).toList), φ s log)) (calls) :
    (showsLater Item see down up alone).Acts (Z := Y) (Z' := Z'.disclosingLater read' split' t) (fun _ _ _ => some w) (x', named) y keys calls h := by
  obtain ⟨R, first, turns⟩ := acts
  let entry (a : X' × Pf') := (read' a.1).2.zip (split' a.2).2
  let above (all : List (X' × Pf')) (s : Z'.State) : (Z'.disclosingLater read' split' t).State := (named, s, all.map entry)
  let below (all : List (X' × Pf')) (s : Z.State × M) : Y.State × M × List C' := (φ s.1 (all.filterMap fun a => (pass a.1).map fun _ => entry a), s.2, all.map (read' ·.1 |>.1))
  refine ⟨fun l p q => ∃ all p₀ q₀, R all p₀ q₀ ∧ all.map (·.1) = ((l.map (·.1)).filterMap Sum.getLeft?).map (named ·.2 |>.1) ∧ p = p₀.map (above all) ∧ q = q₀.map (below all), fun _ f g next => ?_, ?_⟩
  · rw [start, PMF.bind_map]
    refine Eq.trans ?_ (first _ (fun c s => f c (above [] s)) (fun c s => g c (below [] s)) fun c p q r => (PMF.bind_map ..).symm.trans ((next c _ _ ⟨[], p, q, r, rfl, rfl, rfl⟩).trans (PMF.bind_map ..)))
    simp only [StatefulProver.disclosingLater, RandomizedAlgorithm.run_bind, RandomizedAlgorithm.run_pure, PMF.bind_bind, PMF.pure_bind]; rfl
  rintro l _ _ (⟨c, name⟩ | ⟨n, item⟩) ⟨⟩ ⟨all, p, q, r, e, rfl, rfl⟩ ⟨-, ok⟩ _ f g next
  · obtain ⟨few, (rfl : c = (read' (named name).1).1), ok⟩ := ok
    let ans π : Option D' × List Own := (some (split' π).1, (split' π).2.drop (read' (named name).1).2.length)
    have := turns all p q (named name).1 (named name).2 r ⟨by have := congrArg List.length e; simp only [List.length_map] at this; exact this ▸ few, e ▸ ok⟩ _
      (fun π s => f (ans π) (above (all ++ [((named name).1, π)]) s)) (fun π s => g (ans π) (below (all ++ [((named name).1, π)]) s)) fun π p q r =>
        (PMF.bind_map ..).symm.trans ((next _ _ _ ⟨_, p, q, r, by simp [e], rfl, rfl⟩).trans (PMF.bind_map ..))
    refine Eq.trans ?_ (this.trans ?_)
    · simp only [StatefulProver.disclosingLater, above, PMF.bind_map, comp_def, RandomizedAlgorithm.run_bind, RandomizedAlgorithm.run_pure, PMF.bind_bind, PMF.pure_bind, List.map_append]; rfl
    refine Eq.symm ((PMF.bind_map ..).trans (congrArg _ (funext fun s => ?_)))
    simp only [comp, Layer.make, Layer.route, Sum.elim_inl, k.down, below, ans, entry, List.filterMap_append, List.map_append, List.filterMap_cons, List.filterMap_nil, List.map_singleton]
    have items := k.items (named name).1
    rcases d : pass (named name).1 with _ | z <;> rw [d] at items
    · simp only [Option.map_none, Option.bind_none, Option.elim_none, PMF.pure_bind, k.alone _ _ d, items, List.length_nil, List.drop_zero, List.append_nil]
    simp only [Option.map_some, Option.bind_some, Option.elim_some, turn _ _ _ _ z d, PMF.bind_map, comp_def, k.up _ _ _ (d ▸ rfl : (pass (named name).1).isSome), items]
  obtain ⟨turn, at', -, has⟩ := ok
  obtain ⟨a, m, d⟩ : ∃ a, all[n]? = some a ∧ a.1 = (named turn.2).1 := by
    have := congrArg (·[n]?) e
    simp only [List.getElem?_map, show _ = some turn from at'] at this
    exact Option.map_eq_some_iff.1 this
  replace has : item ∈ (read' a.1).2 := d ▸ has
  obtain ⟨z, d'⟩ : ∃ z, pass a.1 = some z := Option.ne_none_iff_exists'.1 fun c => by rw [k.items, c] at has; cases has
  have look := (kept_at (f := fun a => (pass a.1).map fun _ => entry a) (b := entry a) (by rw [d']; rfl) m).1
  rw [kept_length, ← kept_length _ fun _ z => (read z).1] at look
  refine Eq.trans ?_ ((next (none, ((entry a).lookup item).toList) _ _ ⟨all, p, q, r, by simp [e], rfl, rfl⟩).trans ?_)
  · simp only [StatefulProver.disclosingLater, above, PMF.bind_map, comp_def, RandomizedAlgorithm.run_pure, PMF.pure_bind, List.getElem?_map, m, Option.map_some, Option.bind_some]
  simp only [PMF.bind_map, comp_def, Layer.make, Layer.route, Sum.elim_inr, below, Option.map_some, Option.bind_some, Option.elim_some, shown, PMF.pure_map, PMF.pure_bind, ← List.map_take, List.filterMap_map, k.down, look]

theorem Splits.fair (ok : ∀ l y u z, Z'.Admits x' l y u → pass y = some z → Z.Admits x (l.filterMap pass) z (ω u)) (blank : X) {calls calls'} (le : calls' ≤ calls) : ∃ Inv,
    (showsLater Item see down up alone).Fair (fun _ _ _ => some ()) keys ((Z'.disclosingLater read' split' t).Admits (x', named))
      ((Z.disclosingLater read split t).Admits (x, fun n => ((pass (named n).1).getD blank, ω (named n).2))) calls' calls Inv := by
  let lower (y : C' × ℕ) := (down y.1).map (·, y.2)
  have fine (l : List (C' × ℕ)) (all : ∀ y ∈ l, y.1 = (read' (named y.2).1).1) y z (e : pass (named y).1 = some z) (a : Z'.Admits x' (l.map (named ·.2 |>.1)) (named y).1 (named y).2) :
      Z.Admits x ((l.filterMap lower).map fun y => (pass (named y.2).1).getD blank) ((pass (named y).1).getD blank) (ω (named y).2) := by
    rw [e, List.map_filterMap, List.filterMap_congr (g := pass ∘ fun y => (named y.2).1) fun y m => by
      simp only [lower, all y m, k.down, comp]; cases d : pass (named y.2).1 <;> simp [d], ← List.filterMap_map]
    exact ok _ _ _ _ a e
  refine ⟨fun _ μ l' l => let turns := (l'.map (·.1)).filterMap Sum.getLeft?; μ.2 = turns.map (·.1) ∧ (l.map (·.1)).filterMap Sum.getLeft? = turns.filterMap lower ∧ ∀ y ∈ turns, y.1 = (read' (named y.2).1).1,
    fun _ => ⟨rfl, rfl, nofun⟩, ?_, ?_⟩
  · rintro c μ l' l (y | y) u ⟨a, b, d⟩ - fair e; swap; · cases e
    replace e : lower y = none := by simpa [lower] using e
    simp only [List.map_append, List.filterMap_append, List.map_singleton, List.filterMap_cons, Sum.getLeft?_inl, List.filterMap_nil, e, List.append_nil, Sum.elim_inl]
    exact ⟨by rw [a], b, List.forall_mem_append.2 ⟨d, List.forall_mem_singleton.2 fair.2.1⟩⟩
  rintro c μ l' l (⟨y, name⟩ | ⟨n, item⟩) u z ⟨a, b, d⟩ few few' fair e <;> refine ⟨by omega, ?_⟩
  · obtain ⟨y₀, e', rfl⟩ := Option.map_eq_some_iff.1 e
    obtain ⟨lt, (rfl : y = (read' (named name).1).1), fair⟩ := fair
    obtain ⟨z, e₁, rfl⟩ := Option.map_eq_some_iff.1 ((k.down _).symm.trans e')
    refine ⟨⟨(), rfl, b ▸ (List.length_filterMap_le ..).trans_lt lt, by simp only [e₁, Option.getD_some], b ▸ fine _ d name z e₁ fair⟩, fun π => ?_⟩
    simp only [List.map_append, List.filterMap_append, List.map_singleton, List.filterMap_cons, Sum.getLeft?_inl, List.filterMap_nil, lower, k.down, e₁, Option.map_some, Sum.elim_inl]
    exact ⟨by rw [a], by rw [b], List.forall_mem_append.2 ⟨d, List.forall_mem_singleton.2 rfl⟩⟩
  cases e
  obtain ⟨⟨y, name⟩, at', ⟨(rfl : y = (read' (named name).1).1), fair⟩, (has : item ∈ (read' (named name).1).2)⟩ := fair
  obtain ⟨z, e₁⟩ : ∃ z, pass (named name).1 = some z := Option.ne_none_iff_exists'.1 fun c => by rw [k.items, c] at has; cases has
  have look := kept_at (f := lower) (b := ((read z).1, name)) (by simp only [lower, k.down, e₁, Option.map_some]) at'
  simp only [lower, kept_length] at look
  refine ⟨⟨(), rfl, ((read z).1, name), ?_, ⟨by simp only [e₁, Option.getD_some], ?_⟩, by simpa only [k.items, e₁, Option.getD_some, Option.elim_some] using has⟩, fun π => by simpa only [List.map_append, List.filterMap_append, List.map_singleton, List.filterMap_cons, Sum.getLeft?_inr, List.filterMap_nil, List.append_nil, Sum.elim_inr] using And.intro a ⟨b, d⟩⟩
  · rw [a, b, ← List.map_take, List.filterMap_map (g := down)]; exact look.1
  · rw [a, b, ← List.map_take, List.filterMap_map]; erw [look.2]; exact fine _ (fun y m => d y (List.mem_of_mem_take m)) name z e₁ fair

omit k in
variable (Z C Item D Own) in
/-- It starts, and admits nothing. -/
def idle : StatefulProver Keys K (C × ℕ ⊕ ℕ × Item) (Option D × List Own) :=
  ⟨Z.Secrets, Unit, Z.State × List (List (Item × Own)), fun keys x => Z.start keys x >>= fun a => pure (a.1, a.2, []), fun _ s y _ => pure ((none, y.elim (fun _ => []) fun y => (s.2[y.1]?.bind (·.lookup y.2)).toList), s), ⊥⟩

omit k in
theorem Layer.under {L : Layer Keys K X Pf K' X' Pf'} {n j j' Inv witness} (session : Z'.Session n j') (fair : L.Fair witness keys (Z'.Admits session.secrets) (Z.Admits x) j' j Inv) (acts : ∀ h, L.Acts witness session.secrets x keys j' h)
    {S T ε} (each : ∀ below : Z.Session n j, below.secrets = x → Under T (below.real keys).run (ideal S below keys).run ε) : Under T (session.real keys).run (ideal (L.simulator S) session keys).run ε := fun E => by
  have event {α β γ : Type} {p : PMF α} {q : PMF (β × γ)} {P : α → Prop} {E : Set β} (e : p.map P = q.map (·.1 ∈ E)) : (q.map (·.1)).toOuterMeasure E = p.toOuterMeasure {a | P a} := by
    have := congrArg (PMF.toOuterMeasure · {won | won}) e.symm
    simp only [PMF.toOuterMeasure_map_apply] at this ⊢; exact this
  let play := Layer.play session fair
  simp only [fun h => (congrArg (PMF.toOuterMeasure · E) (Layer.play_real session fair (acts h))).trans (event (play.real_pad keys h E)),
    fun h => (congrArg (PMF.toOuterMeasure · E) (Layer.play_ideal session fair S)).trans (event (play.ideal_pad S keys h E))]
  exact each (play.pad E).session rfl _

omit named in
/-- **Zero knowledge after given answers passes through the layer.** -/
theorem Splits.under {n j} (session : (Z'.disclosingLater read' split' t).Session n j) (ok : ∀ l y u z, Z'.Admits session.secrets.1 l y u → pass y = some z → Z.Admits x (l.filterMap pass) z (ω u))
    (acts : ∀ h, (still see pass answer).Acts (fun _ _ u => some (ω u)) session.secrets.1 x keys t h) {S T ε}
    (each : ∀ below : (Z.disclosingLater read split t).Session n j, below.secrets.1 = x → Under T (below.real keys).run (ideal S below keys).run ε)
    (none : IsEmpty X → ∀ below : (idle C D Item Own Z).Session n j, below.secrets = x → Under T (below.real keys).run (ideal S below keys).run ε) :
    Under T (session.real keys).run (ideal ((showsLater Item see down up alone).simulator S) session keys).run ε := by
  obtain empty | ⟨⟨blank⟩⟩ := isEmpty_or_nonempty X; swap
  · obtain ⟨Inv, fair⟩ := k.fair see ω session.secrets.2 (keys := keys) (t := t) ok blank (le_refl j)
    refine Layer.under (Z := Z.disclosingLater read split t) session fair (fun h => k.acts see ω _ (acts h) (Y := Z.disclosingLater read split t) () (_, ·, ·) (RandomizedAlgorithm.run_bind ..) (fun s log c name z (e : _ = _) => ?_) (fun _ _ _ _ => rfl) j)
      fun below e => each below (congrArg (·.1) e)
    simp only [StatefulProver.disclosingLater, e, Option.getD_some]; exact RandomizedAlgorithm.run_bind ..
  have no y : pass y = .none := Option.eq_none_iff_forall_ne_some.2 empty.elim
  refine Layer.under (Z := idle C D Item Own Z) (Inv := ⊤) session ⟨fun _ => trivial, fun _ _ _ _ _ _ _ _ _ _ => trivial, ?_⟩
    (fun h => k.acts see ω _ (acts h) (Y := idle C D Item Own Z) () Prod.mk (RandomizedAlgorithm.run_bind ..) (fun _ _ _ _ => empty.elim) (fun _ _ _ _ => rfl) j) (none empty)
  obtain ⟨_, named⟩ := session.secrets
  rintro c μ l' l (⟨y, name⟩ | ⟨n, item⟩) u z - - - fair e
  · obtain ⟨-, (rfl : y = (read' (named name).1).1), -⟩ := fair
    simp [k.down, no] at e
  obtain ⟨_, -, -, has⟩ := fair
  simp [k.items, no] at has

end Proofs.Extra.Lift
