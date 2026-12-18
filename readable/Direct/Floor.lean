-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- What the descent needs of the pages under it. The same statements serve soundness and completeness. -/
import Direct.Twins.Descent
import Direct.Unmade
import Direct.Again
import Direct.Logic
import Direct.Limbs
set_option linter.unusedSectionVars false
noncomputable section
namespace Readable.Direct
open Finset
variable [Setting]
abbrev OV := StateT Oracles.V V
abbrev DV := StateT QueryState.V (StateT IndexState.V OV)
abbrev SV := StateT Stages.V (StateT Binary.V DV)
abbrev FV := StateT Descent.V SV
abbrev fromD {β} (m : DV β) : SV β := StateT.lift (StateT.lift m)
abbrev fromO {β} (m : OV β) : SV β := fromD (StateT.lift (StateT.lift m))
abbrev fromP {β} (m : V β) : SV β := fromO (StateT.lift m)
/-- A way to judge steps under the descent, on states of its own. -/
class Walk where
  W : Type
  go : ∀ {β}, SV β → W → (β → W → Prop) → Prop
  mono : ∀ {β} {m : SV β} {w Q Q'}, go m w Q → (∀ b w', Q b w' → Q' b w') → go m w Q'
  pure : ∀ {β} {b : β} {w Q}, Q b w → go (pure b) w Q
  bind : ∀ {α β} {m : SV α} {f : α → SV β} {w Q}, go m w (fun a w' => go (f a) w' Q) → go (m >>= f) w Q
  fail : ∀ {β w Q}, go (fromP V.fail : SV β) w Q
export Walk (W go)
variable [Walk] {α β : Type} {d : Descent.V} {w : W} {l : List α}
def Goes (m : FV β) (d : Descent.V) (w : W) (Q : β → Descent.V → W → Prop) : Prop := go (m d) w fun p => Q p.1 p.2
namespace Goes
variable {Q : β → Descent.V → W → Prop}
theorem mono {m : FV β} {Q'} (h : Goes m d w Q) (g : ∀ b d' w', Q b d' w' → Q' b d' w') : Goes m d w Q' := Walk.mono h fun _ => g _ _
theorem pure {b} (h : Q b d w) : Goes (pure b) d w Q := Walk.pure h
theorem bind {m : FV α} {f : α → FV β} (h : Goes m d w fun a d' w' => Goes (f a) d' w' Q) : Goes (m >>= f) d w Q := Walk.bind h
theorem «then» {m : FV α} {f : α → FV β} {P} (h : Goes m d w P) (g : ∀ a d' w', P a d' w' → Goes (f a) d' w' Q) : Goes (m >>= f) d w Q := (h.mono g).bind
theorem map {m : FV α} {f : α → β} (h : Goes m d w fun a => Q (f a)) : Goes (f <$> m) d w Q := by
  rw [← bind_pure_comp]; exact h.then fun _ _ _ => pure
theorem lift {m : SV β} (h : go m w fun b => Q b d) : Goes (StateT.lift m) d w Q := Walk.bind (Walk.mono h fun _ _ q => Walk.pure q)
theorem fail : Goes (StateT.lift (fromP V.fail)) d w Q := lift Walk.fail
theorem require {b : Prop} {Q} (h : b → Q () d w) : Goes (StateT.lift (fromP (V.require b))) d w Q := by
  by_cases c : b
  · rw [show V.require b = Pure.pure () from funext₂ fun _ _ => if_pos c]; exact pure (h c)
  · rw [show V.require b = V.fail from funext₂ fun _ _ => if_neg c]; exact fail
theorem liftPure {b} (h : Q b d w) : Goes (StateT.lift (fromP (Pure.pure b))) d w Q := pure h
theorem get {Q} (h : Q d d w) : Goes StateT.get d w Q := Walk.pure h
theorem modifyGet {f : Descent.V → β × Descent.V} (h : Q (f d).1 (f d).2 w) : Goes (StateT.modifyGet f) d w Q := Walk.pure h
theorem ite {c} [Decidable c] {m m' : FV β} (h : c → Goes m d w Q) (g : ¬ c → Goes m' d w Q) : Goes (if c then m else m') d w Q := by split <;> simp [*]
theorem foldlM {b : β} {f : β → α → FV β} (I : List α → β → Descent.V → W → Prop) (start : I [] b d w)
    (step : ∀ done a rest b d w, l = done ++ a :: rest → I done b d w → Goes (f b a) d w (I (done ++ [a]))) : Goes (l.foldlM f b) d w (I l) := by
  suffices ∀ rest done b d w, l = done ++ rest → I done b d w → Goes (rest.foldlM f b) d w (I l) from this l [] b d w rfl start
  intro rest; induction rest with
  | nil => exact fun done b d w e h => pure (by simpa [e] using h)
  | cons a rest ih => exact fun done b d w e h => (step _ _ _ _ _ _ e h).then fun _ _ _ => ih _ _ _ _ (by simp [e])
/-- A loop, which may break into Q. -/
theorem forIn {b : β} {f : α → β → FV (ForInStep β)} (I : List α → β → Descent.V → W → Prop) (start : I [] b d w)
    (step : ∀ done a rest b d w, l = done ++ a :: rest → I done b d w → Goes (f a b) d w fun
      | .yield b => I (done ++ [a]) b | .done b => Q b) (fin : ∀ b d w, I l b d w → Q b d w) : Goes (forIn l b f) d w Q := by
  suffices ∀ rest done b d w, l = done ++ rest → I done b d w → Goes (ForIn.forIn rest b f) d w Q from this l [] b d w rfl start
  intro rest; induction rest with
  | nil => exact fun done b d w e h => pure (fin b d w (by simpa [e] using h))
  | cons a rest ih =>
    intro done b d w e h; rw [List.forIn_cons]
    exact (step _ _ _ _ _ _ e h).then fun r _ _ q => by cases r; exacts [pure q, ih _ _ _ _ (by simp [e]) q]
theorem mapM {f : α → FV β} (I : List α → List β → Descent.V → W → Prop) (start : I [] [] d w)
    (step : ∀ done a rest bs d w, l = done ++ a :: rest → I done bs d w → Goes (f a) d w fun b => I (done ++ [a]) (bs ++ [b])) :
    Goes (l.mapM f) d w (I l) := by
  suffices ∀ rest done bs d w, l = done ++ rest → I done bs d w → Goes (rest.mapM f) d w fun cs => I l (bs ++ cs) from this l [] [] d w rfl start
  intro rest; induction rest with
  | nil => exact fun done b d w e h => pure (by simpa [e] using h)
  | cons a rest ih =>
    intro done b d w e h; rw [List.mapM_cons]
    exact (step _ _ _ _ _ _ e h).then fun _ _ _ q => (ih (done ++ [a]) _ _ _ (by simp [e]) q).then fun _ _ _ u => pure (by simpa using u)
theorem mapM_each {f : α → FV β} (I : Descent.V → W → Prop) (R : α → β → Prop) (start : I d w)
    (step : ∀ a ∈ l, ∀ d w, I d w → Goes (f a) d w fun b d' w' => R a b ∧ I d' w') : Goes (l.mapM f) d w fun bs d' w' => List.Forall₂ R l bs ∧ I d' w' :=
  mapM (fun l bs d w => List.Forall₂ R l bs ∧ I d w) ⟨.nil, start⟩ fun _ a _ _ _ _ e h =>
    (step a (by simp [e]) _ _ h.2).mono fun _ _ _ q => ⟨List.rel_append h.1 (.cons q.1 .nil), q.2⟩
theorem forM {f : α → FV PUnit} (I : List α → Descent.V → W → Prop) (start : I [] d w)
    (step : ∀ done a rest d w, l = done ++ a :: rest → I done d w → Goes (f a) d w fun _ => I (done ++ [a])) : Goes (l.forM f) d w fun _ => I l := by
  suffices ∀ rest done d w, l = done ++ rest → I done d w → Goes (rest.forM f) d w fun _ => I l from this l [] d w rfl start
  intro rest; induction rest with
  | nil => exact fun done d w e h => pure (by simpa [e] using h)
  | cons a rest ih => exact fun done d w e h => (step _ _ _ _ _ e h).then fun _ _ _ => ih _ _ _ (by simp [e])
end Goes
/-- Steps over binds, reads and writes of the descent's state, requires and failures. -/
macro "goes" : tactic => `(tactic| repeat (with_reducible_and_instances first
  | exact Goes.fail | refine Goes.bind ?_ | refine Goes.map ?_ | refine Goes.pure ?_ | refine Goes.liftPure ?_ | refine Goes.get ?_
  | refine Goes.modifyGet ?_ | refine Goes.require fun _ => ?_ | dsimp only [LiftSem.lift, ThrowSem.fail, id]))

/-- What a higher page adds to the running claim, by the tables' meanings. -/
abbrev Rider := Tabs F → F
def _root_.Readable.Summand.V.total (s : Summand.V) (y : Operands) : Rider := fun θ => overAll (s.dims.map (·.size)) fun is =>
  (s.known.map fun q => q.2 (q.1.map (is[·]!))).prod * (s.unknown.mapIdx fun j q => y j θ (q.1.map (is[·]!)) ^ q.2).prod
def _root_.Readable.Summand.V.rest (s : Summand.V) (r : Reduced.V) (y : Operands) : Rider := fun θ => (s.unknown.mapIdx fun j q =>
  r.coefs[j]! * overAll (q.1.map (s.dims[·]!.size)) fun is => (q.1.zipWith (Reduced.eq.V r) is).prod * y j θ is).sum
/-- By first round, size and 1 for lanes: the weights that a move can leave. -/
abbrev Drawn := ℕ × ℕ × ℕ → Option (ℕ → F)
/-- What a move leaves of a summand has these weights. -/
structure Leaves' (D : Drawn) (rounds : ℕ) (s : Summand.V) (r : Reduced.V) : Prop where
  (weights : s.dims.length ≤ r.weights.length) (points : s.dims.length ≤ r.points.length) (coefs : r.coefs.length = s.unknown.length)
  drawn : ∀ i x, (Summand.placed.V s rounds).dims[i]? = some x →
    ∃ u ∈ D (if x.size = 1 then 0 else x.first, x.size, (s.lanes == some i).toNat), ∀ j < x.size, Reduced.eq.V r i j = u j
  eq : ∀ i x, (Summand.placed.V s rounds).dims[i]? = some x → s.lanes ≠ some i → ∀ j < x.size, Reduced.eq.V r i j = eqAtV r.points[i]! j
/-- Arrays on axes with these keys, whose rounds are apart, vanish if they do so under the weights. -/
def Drawn.Shows {J : Type} (D : Drawn) (keys : List (ℕ × ℕ × ℕ)) (a : J → Values) : Prop :=
  (keys.flatMap fun k => Dim.rounds ⟨k.2.1, k.1⟩).Nodup → ∀ us : List (ℕ → F), keys.map D = us.map some →
    (∀ j, overAll (keys.map (·.2.1)) (fun is => (us.zipWith (· ·) is).prod * a j is) = 0) → ∀ j is, InBox is (keys.map (·.2.1)) → a j is = 0
/-- The ring's term on tensors y(card, run, row, column). -/
def ringTerm (ys : List Readable.Whole) (y : Operands) (x : CoinV × List (ℕ → F) × LeafV × LeafV) : Rider := fun θ =>
  (ys.mapIdx fun i a => ∑ card ∈ range Setting.parameters.cards, ∑ run ∈ range a.runs, ∑ row ∈ range a.rows, ∑ column ∈ range a.columns,
    x.1 card * x.2.1[i]! run * x.2.2.1 [row] * x.2.2.2 [column] * y i θ [card, run, row, column]).sum
/-- Row values with their meanings. -/
abbrev Readings := List (SecretV × (Tabs F → Values))
abbrev Order := Readings → W → Rider → Prop
variable (I I' : Order)
/-- I K w r: the state w is in order, if r is added to its claim, and has these row values. With luck, coins may be spent on other events. -/
structure Floor (lucky : Prop) : Prop where
  quiet : ∀ {β} {m : V β} {Q w r K}, Makes m Q → I K w r → go (fromP m) w fun b w' => Q b ∧ I K w' r
  known : ∀ {c w K} {r : Rider}, I K w (fun θ => r θ + c) → go (fromP (V.addKnown c)) w fun _ w' => I K w' r
  rows : ∀ {t p q w r K}, I K w r → go (rowValues.V t p q) w fun z w' => I ((z, t.slab.read Setting.parameters.cards (p · * q ·)) :: K) w' r
  claim : ∀ {z m f w K} {r : Rider}, (z, m) ∈ K → IsLinearMap F f → I K w (fun θ => r θ + f (m θ)) → go (fromP (V.claim z f 1)) w fun _ w' => I K w' r
  forget : ∀ {w r K}, I K w r → I [] w r
  defer : ∀ {x : TermV} {w K} {r : Rider}, x.Good → I K w (fun θ => r θ + x.val θ [] 0) → go (fromD (deferTerm.V x)) w fun _ w' => I K w' r
  foretell : ∀ {key x w r K}, I K w r → go (fromP (V.foretell key x)) w fun _ w' => I K w' r ∧ (lucky → Setting.future key = x)
  endToss : ∀ {w r K}, I K w r → go (fromP V.endToss) w fun _ w' => I K w' r
  vector : ∀ {J : Type} {n w r K} (a : J → ℕ → F), I K w r → go (fromP (eqCoins.V n 64)) w fun x w' => I K w' r ∧
    (lucky → (∀ j, ∑ i ∈ range n, x.1 [i] * a j i = 0) → ∀ j, ∀ i < n, a j i = 0)
  move : ∀ {J w K} {r : Rider} {ss : List Summand.V} {y : ℕ → Operands} (keys) (a : J → Values), (∀ s ∈ ss, s.veilsAll = false) →
    I K w (fun θ => r θ + (ss.mapIdx fun n s => s.total (y n) θ).sum) →
    go (fromP (V.operands y)) w fun _ w₁ => go (fromO (move.V ss none false 1)) w₁ fun x w' => ∃ D : Drawn,
      List.Forall₂ (Leaves' D x.point.length) ss x.left ∧ (lucky → D.Shows keys a) ∧
      I K w' fun θ => r θ + ((ss.zip x.left).mapIdx fun n q => q.1.rest q.2 (y n) θ).sum
/-- A last coin takes R into the claim. -/
def Joins (R : Rider) : Prop := ∀ w r {K}, I K w r → go (fromP (V.coins 1 (degreeRisk 1))) w fun k w' => I' K w' fun θ => r θ + k 0 * R θ
def Rings (ys : List Readable.Whole) (y : Operands) : Prop := ∀ w r {K}, I K w r → go (fromP (V.operands fun _ => y)) w fun _ w₁ =>
  go (fromO (ringTest.V ys)) w₁ fun x w' => x.2.1.length = ys.length ∧ I' K w' fun θ => r θ + ringTerm ys y x θ
/-- What takes claims on a commitment. -/
def Takes (commitment : ℕ) (take : ℕ → ArrV → ArrV → Option ArrV → OV Unit) : Prop := ∀ part (a b : ArrV) n m w (r : Rider) {K l},
  a.shape = [Setting.parameters.cards, n] → b.shape = [m] → I K w (fun θ => r θ + ∑ card ∈ range Setting.parameters.cards, ∑ i ∈ range n,
    ∑ j ∈ range m, a [card, i] * b [j] * limbed l (θ commitment) part (m * (n * card + i) + j)) → go (fromO (take part a b l)) w fun _ w' => I K w' r
/-- A claim on a tensor of the commitment, and what takes such claims if the tensors lie in tiles. -/
def ClaimOn (commitment : ℕ) (x : TermV) : Prop := let f := x.factors.head!; x.Good ∧
  (∃ part rows line, f.1.kind = .weight commitment part rows line) ∧ Atom.secret.V f.1 ∧ (TermOf.secrets.V x).length = 1 ∧ f.2.Nodup
def TakesTiled (commitment : ℕ) (take : TermV → OV Unit) : Prop := ∀ x w (r : Rider) {K}, ClaimOn commitment x →
  I K w (fun θ => r θ + x.val θ [] 0) → go (fromO (take x)) w fun _ w' => I K w' r
structure Taking (d : Descent.V) : Prop where
  rows : ∀ c, ∀ q ∈ d.commitments c, Takes I c (takeRows.V q)
  tiles : ∀ c, ∀ q ∈ d.commitments c, ∀ T ∈ Registered.tree.V q, TakesTiled I c (Tree.claim.V T)
/-- Ways only move brackets. -/
def KeepsValue (ways : List TermV → V (List TermV)) : Prop :=
  ∀ ts, (∀ t ∈ ts, t.Good) → Makes (ways ts) fun us => (∀ u ∈ us, u.Good) ∧ ∀ θ, owed θ us = owed θ ts
omit [Walk] in
theorem keeps_pure : KeepsValue pure := fun _ h => .pure ⟨h, fun _ => rfl⟩
instance : Fact (KeepsValue pure) := ⟨keeps_pure⟩

def _root_.Readable.Descent.V.owed (d : Descent.V) : Rider := fun θ => Readable.owed θ (d.waiting ++ d.large) + d.constants.sum
def _root_.Readable.Descent.V.readings (d : Descent.V) : Readings := d.shared.map fun x => (x.2.2.2, x.1.table.slab.read Setting.parameters.cards
  (TermOf.vector.V x.2.1 x.1.along · false * TermOf.vector.V x.2.2.1 x.1.lanes · false))
structure _root_.Readable.Descent.V.Fine (d : Descent.V) : Prop where
  (waiting : ∀ t ∈ d.waiting, t.Good) (large : ∀ t ∈ d.large, t.Good)
  vectors : ∀ v ∈ d.vectors, v.Good ∧ ∃ e, v.kind = .known e
  shared : ∀ x ∈ d.shared, (x.2.1.Good ∧ AllShown x.2.1.factors) ∧ x.2.2.1.Good ∧ AllShown x.2.2.1.factors
  ways : KeepsValue d.ways = KeepsValue pure
/-- The descent's state is in order, if r is added to the claim. -/
def StandsOn (d : Descent.V) (w : W) (r : Rider) : Prop :=
  d.Fine ∧ Taking I d ∧ I d.readings w fun θ => r θ + d.owed θ
/-- Only terms have changed. -/
def _root_.Readable.Descent.V.Like (d d' : Descent.V) : Prop := ∃ a b c e, d' = { d with waiting := a, large := b, constants := c, shared := e }
/-- m takes x into the claim. -/
def Adds (m : FV Unit) (x : Rider) : Prop :=
  ∀ d w (r : Rider), StandsOn I d w (fun θ => r θ + x θ) → Goes m d w fun _ d' w' => d.Like d' ∧ StandsOn I d' w' r
end Readable.Direct
