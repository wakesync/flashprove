-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The move, and the form of an opening's steps. -/
import Modular.Sumcheck
import Modular.Pool
set_option linter.unusedSectionVars false
noncomputable section
namespace Readable.Direct.Mod.Sumcheck
open KL Finset
attribute [local irreducible] prime
variable [Setting] {ss : List Summand.V} {x : Summand.V} {n least : ℕ} {bare : Bool}

def roundsOf (ss : List Summand.V) (least : ℕ) : ℕ := (ss.map Summand.rounds.V).foldl max least
/-- The summands with their axes in the rounds that bind them. -/
def placed (ss : List Summand.V) (least : ℕ) : List Summand.V := ss.map (Summand.placed.V · (roundsOf ss least))
def degreesOf (ss : List Summand.V) (bare : Bool) (least : ℕ) : Degrees := degrees.V (roundsOf ss least) (placed ss least) bare
theorem placed_same : let y := Summand.placed.V x n
    y.unknown = x.unknown ∧ y.lanes = x.lanes ∧ y.veilsAll = x.veilsAll ∧ Summand.masked.V y = Summand.masked.V x := by
  unfold Summand.placed.V; split_ifs <;> exact ⟨rfl, rfl, rfl, rfl⟩
/-- A product of numbers gains an axis. -/
theorem placed_cases : let y := Summand.placed.V x n
    y.known = x.known ∧ y.dims.map (·.size) = x.dims.map (·.size) ∨ Summand.masked.V x ∧
    y.known = ([x.dims.length], fun i => if i.head! = 0 then 1 else 0) :: x.known ∧ y.dims.map (·.size) = x.dims.map (·.size) ++ [2] := by
  unfold Summand.placed.V; split_ifs with _ h
  · left; cases x.dims <;> simp
  · simp
  · right; simpa using h
  refine .inl ⟨rfl, List.ext_getElem (by simp) fun i _ _ => ?_⟩
  simp only [List.getElem_map, List.getElem_mapIdx]; split <;> rfl
theorem placed_size {a : ℕ} (h : a < x.dims.length) : (Summand.placed.V x n).dims[a]!.size = x.dims[a]!.size := by
  have (l : List Dim) : l[a]!.size = (l.map (·.size))[a]! := by by_cases h : a < l.length <;> simp [h]; rfl
  rw [this, this]; rcases placed_cases (x := x) (n := n) with e | e
  exacts [by rw [e.2], by rw [e.2.2, snoc_old (by simpa)]]
theorem overAll_snoc (f : Values) : ∀ ns, overAll (ns ++ [n]) f = overAll ns fun is => ∑ j ∈ range n, f (is ++ [j])
  | [] => rfl
  | _ :: ns => sum_congr rfl fun _ _ => overAll_snoc _ ns
def Axes (x : Summand.V) : Prop := ∀ q ∈ Summand.operands.V x, ∀ a ∈ q.1, a < x.dims.length
theorem Axes.unknown (h : Axes x) {i} (m : i ∈ range x.unknown.length) : ∀ a ∈ x.unknown[i]!.1, a < x.dims.length :=
  h _ (List.mem_append_right _ (by simp [mem_range.1 m]))
theorem value_placed (h : Axes x) (Y) : (Summand.placed.V x n).value Y = x.value Y := by
  rcases placed_cases (x := x) (n := n) with e | ⟨-, e⟩ <;> simp only [Summand.V.value, placed_same, e]
  refine (overAll_snoc ..).trans (overAll_length _ fun is len => ?_)
  rw [List.length_map] at len
  simp only [← len, List.map_cons, List.map_nil, snoc_new, sum_range_succ, sum_range_zero, List.prod_cons, List.head!_cons, if_true, one_ne_zero,
    if_false, zero_mul, one_mul, zero_add, add_zero]
  exact congrArg₂ _ (congrArg _ (List.map_congr_left fun q m => congrArg _ (List.map_congr_left fun a k =>
    snoc_old (len ▸ h (q.1, 1) (List.mem_append_left _ (List.mem_map_of_mem m)) a k) _)))
    (prod_congr rfl fun i m => by rw [List.map_congr_left fun a k => snoc_old (len ▸ h.unknown m a k) _])
theorem owed_placed (h : Axes x) (y : Reduced.V) (Y) : y.owed (Summand.placed.V x n) Y = y.owed x Y := by
  simp only [Reduced.V.owed, Summand.V.under, Summand.V.sizes, placed_same]
  exact sum_congr rfl fun i m => by rw [List.map_congr_left fun a k => placed_size (h.unknown m a k)]
theorem placed_at {i} (h : i < ss.length) : (placed ss least)[i]! = Summand.placed.V ss[i]! (roundsOf ss least) := by simp [placed, h]
/-- What move requires. -/
def Fits (ss : List Summand.V) (bare : Bool) (least : ℕ) : Prop := ∀ x ∈ placed ss least,
  Summand.fits.V x (degreesOf ss bare least) (!bare) ∧ (x.lanes.isSome → 8 ≤ (degreesOf ss bare least).at' 4)
theorem Fits.steep (h : Fits ss bare least) (lanes : ∃ x ∈ ss, x.lanes.isSome) {a} (lt : a < 5) : 8 ≤ (degreesOf ss bare least).at' a := by
  obtain ⟨x, m, e⟩ := lanes
  have m := List.mem_map_of_mem (f := (Summand.placed.V · (roundsOf ss least))) m
  rw [← (placed_same (n := roundsOf ss least)).2.1] at e
  obtain ⟨i, hi⟩ := Option.isSome_iff_exists.1 e
  have := ((fits_within (h _ m).1).2 i hi).1
  by_cases four : a = 4; · exact four ▸ (h _ m).2 e
  rw [Degrees.at', if_neg (by omega), if_pos (show a < steepRounds from lt)]
  exact le_of_le_of_eq (by decide) (if_pos (List.any_eq_true.2 ⟨_, m, e⟩)).symm

theorem veiled_none : (ss.mapIdx fun n x => Summand.veiled.V x fun i => decide (64 * n + i + 1 ∈ ([] : List ℕ))).unzip = (ss, ss.map fun _ => []) := by
  have (x : Summand.V) : Summand.veiled.V x (fun _ => false) = (x, []) := by
    have e : (Summand.arrays.V x).zipIdx.map (fun q => (q.1.1, q.1.2.entry)) = x.known := List.ext_getElem (by simp [Summand.arrays.V]) (by simp [Summand.arrays.V])
    simp [Summand.veiled.V, List.partition_eq_filter_filter, Function.comp_def, e]
  simp only [List.not_mem_nil, decide_false, this, List.unzip_eq_map]; exact Prod.ext (List.ext_getElem (by simp) (by simp)) (List.ext_getElem (by simp) (by simp))
theorem unveiled_none {left : List Reduced.V} (h : left.length = ss.length) :
    (left.zipWith (fun x => Reduced.unveiled.V x) (ss.map fun _ => [])).unzip = (left, ss.map fun _ => 0) := by
  rw [List.unzip_eq_map]; exact Prod.ext (List.ext_getElem (by simp [h]) (by simp [Reduced.unveiled.V])) (List.ext_getElem (by simp [h]) (by simp [Reduced.unveiled.V]))
theorem wp_nothing [Judge] {s Q} (h : Q () s) : wp (V.addKnown (ss.map fun _ => 0).sum) s Q := fun _ _ a => a _ _ (by simpa using h)
theorem axes_of (h : ss.all fun s => !s.unknown.isEmpty && (Summand.operands.V s).all (·.1.all (· < s.dims.length))) : ∀ x ∈ ss, Axes x :=
  fun x m => by simpa only [Axes, List.all_eq_true, decide_eq_true_eq] using (Bool.and_eq_true_iff.1 (List.all_eq_true.1 h x m)).2
/-- A move takes masks and runs the sum-check on the placed summands. -/
theorem wp_move {bits alive o s Q} (h : (∀ x ∈ ss, Axes x) → Fits ss bare least → let g := degreesOf ss bare least
    wp (if bare then pure none else some <$> masks.V [g.masks + padsOf.V (placed ss least)]) (o, s) fun m p =>
      wp (sumcheck.V g (placed ss least) m (bits.getD lateParameters.work) 0 (degreeRisk alive)) p.2 fun out s' =>
        out.left.length = (placed ss least).length ∧ Q out (p.1, s')) :
    wp (moveAlive.V alive ss bits bare least) ((o, s) : Oracles.V × State) Q := by
  refine wp_bind (wp_lift (wp_require fun axes => ?_))
  extract_lets +onlyGivenNames rounds zs
  refine wp_bind (wp_lift (wp_pure ?_))
  simp -zeta only [veiled_none]
  extract_lets +onlyGivenNames g
  refine wp_bind (wp_lift (wp_require fun fits => ?_))
  replace h := h (axes_of axes) fun x m => show Summand.fits.V x g _ ∧ (_ → _ ≤ g.at' 4) by
    simpa [Option.isSome_iff_ne_none, imp_iff_not_or] using List.all_eq_true.1 fits x m
  extract_lets jp
  have go m (p : Oracles.V × State) (h : wp (sumcheck.V (degreesOf ss bare least) (placed ss least) m (bits.getD lateParameters.work) 0 (degreeRisk alive)) p.2
      fun out s' =>
        out.left.length = (placed ss least).length ∧ Q out (p.1, s')) : wp (jp m) p Q := wp_bind (wp_lift (wp_ghost (wp_bind (wp_lift (wp_pure (wp_bind (wp_lift (wp_mono h fun out s' q =>
    by rw [unveiled_none (ss := zs) q.1]; exact wp_bind (wp_lift (wp_nothing (wp_ite nofun fun _ => wp_pure q.2)))))))))))
  cases bare <;> exact wp_then h go

/-- What a move at the point r leaves of these summands. -/
structure Moved (eps : F) (ss : List Summand.V) (r : List CoinV) (left : List Reduced.V) : Prop where
  drawn : ∀ k ∈ r, k.size = 1 ∧ k.Drawn
  left : List.Forall₂ (fun x y => let z := Summand.placed.V x r.length
    IsLeft eps z r y ∧ z.Within r.length ∧ Summand.rounds.V x ≤ r.length ∧
      ∃ g padded, Degrees.rounds g = r.length ∧ Summand.fits.V z g padded) ss left
/-- Y n i are the values of unknown operand i of summand n. -/
def valueAll (ss : List Summand.V) (Y : ℕ → ℕ → Values) : F := ∑ n ∈ range ss.length, ss[n]!.value (Y n)
def owedAll (ss : List Summand.V) (Y : ℕ → ℕ → Values) (left : List Reduced.V) : F := ∑ n ∈ range ss.length, left[n]!.owed ss[n]! (Y n)
variable {μ : Meanings} {o : Oracles.V} {s : State} {bits : Option ℕ} {alive : ℕ} {eps : F}
theorem wp_someMasks [Judge] {n} (fine : s.Fine) (pools : o.Fine) : wpS (if bare then pure none else some <$> masks.V [n]) o s fun m o' s' =>
    o.Still o' ∧ Gains s s' 0 ∧ m.isSome = !bare ∧ ∀ x ∈ m, IsLinearMap F x.entry := by
  cases bare; swap; · exact wp_pure ⟨rfl, .refl fine, rfl, nofun⟩
  exact wp_map (wp_mono (wp_masks fine) fun x _ ⟨a, b, y, m, e, _⟩ => ⟨a, b, rfl, by rintro _ ⟨⟩; exact e ▸ (pools y m).part⟩)
theorem Ended.moved {out} (fits : Fits ss bare least) (h : Ended (degreesOf ss bare least) (placed ss least) 0 eps out) : Moved eps ss out.point out.left := by
  have len : out.point.length = roundsOf ss least := h.point.1
  refine ⟨h.point.2, List.forall₂_iff_zip.2 (len ▸ (List.forall₂_iff_zip.1 (List.forall₂_map_left_iff.1 h.left)).imp_right fun a x y m => ?_)⟩
  have m' := (List.of_mem_zip m).1
  refine ⟨a m, fits_within (fits _ (List.mem_map_of_mem m')).1, ?_, _, _, rfl, (fits _ (List.mem_map_of_mem m')).1⟩
  rw [roundsOf, List.foldl_max]; exact le_max_of_le_right (List.le_max?_getD_of_mem (List.mem_map_of_mem m'))
/-- After a move, in which all other terms have gained c. -/
structure After (ss : List Summand.V) (least : ℕ) (o : Oracles.V) (s : State) (c : F) (out : Outcome.V) (o' : Oracles.V) (s' : State) : Prop where
  (still : o.Still o') (rounds : out.point.length = roundsOf ss least) (moved : ∃ eps, Moved eps ss out.point out.left)
  gains : ∃ δ, Gains (s.scale c) s' δ
variable [Large] (fine : s.Fine) (pools : o.Fine) (plain : ∀ x ∈ ss, x.veilsAll = false)
include fine pools plain
/-- **The move.** -/
theorem spec_move (μ r) (Y : ℕ → ℕ → Values) : wpS (move.V ss bits bare least) o s fun out o' s' => ∃ c, After ss least o s c out o' s' ∧
    (s'.worth μ + c * r + owedAll ss Y out.left = 0 → s.worth μ + r + valueAll ss Y = 0) := by
  refine wp_move fun axes fits => wp_mono (wp_someMasks fine pools) fun m p ⟨still, g₁, has, lin⟩ => ?_
  have len : (placed ss least).length = ss.length := List.length_map _
  have axis n (h : n < ss.length) := axes ss[n]! (by simp [h])
  refine wp_mono (wp_sumcheck_dense g₁.fine lin (fun x h => has ▸ (fits x h).1) μ r Y (L := fun _ _ _ => True) fun _ _ _ => luck_sure) ?_
  rintro out s' ⟨eps, ended, -, -, ⟨δ, g⟩, sound⟩
  refine ⟨ended.left.length_eq.symm, _, ⟨still, ended.point.1, ⟨_, ended.moved fits⟩, _, (g₁.scale _).trans g⟩, ?_⟩
  rwa [len, sum_congr rfl fun n k => by rw [placed_at (mem_range.1 k), owed_placed (axis n (mem_range.1 k))],
    sum_congr (s₁ := range ss.length) (f := fun n => (placed ss least)[n]!.value (Y n)) rfl fun n k => by rw [placed_at (mem_range.1 k),
      value_placed (axis n (mem_range.1 k))], g₁.worth, Pi.zero_apply, add_zero] at sound
/-- The same with free luck in place of the claim's. -/
theorem wp_move_nonzero {G} (low : Low (roundsOf ss least) (fun a => if ss.any (·.lanes.isSome) ∧ a < 5 then 8 else 1) G)
    {ρ₀} (zero : ∀ a, roundsOf ss least ≤ a → ρ₀ a = 0) (ne : G ρ₀ ≠ 0) :
    wpS (move.V ss bits bare least) o s fun out o' s' => (∃ c, After ss least o s c out o' s') ∧ G (pointOf out.point) ≠ 0 := by
  refine wp_move fun axes fits => wp_mono (wp_someMasks fine pools) fun m p ⟨still, g₁, has, lin⟩ => wp_mono (wp_sumcheck_nonzero g₁.fine lin
    (fun x h => fits_within (fits x h).1) G (fun pos a lt ρ => shallow_mono (low a lt ρ) ?_) ρ₀ zero ne) ?_
  · dsimp only; split <;> rename_i e; exacts [fits.steep (List.any_eq_true.1 e.1) e.2, pos _ lt]
  exact fun out s' ⟨_, ended, _, ⟨δ, g⟩, h⟩ => ⟨ended.left.length_eq.symm, ⟨_, still, ended.point.1, ⟨_, ended.moved fits⟩, _, (g₁.scale _).trans g⟩, h⟩
end Readable.Direct.Mod.Sumcheck
