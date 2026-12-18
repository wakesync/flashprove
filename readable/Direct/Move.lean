-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The move, and the form of an opening's steps. -/
import Direct.Sumcheck
import Direct.Sheet
set_option linter.unusedSectionVars false
noncomputable section
namespace Readable.Direct.Sumcheck
open KL Finset
attribute [local irreducible] prime
variable [Setting] {ss : List Summand.V} {x : Summand.V} {n least : ℕ} {bare : Bool}

def roundsOf (ss : List Summand.V) (least : ℕ) : ℕ := (ss.map Summand.rounds.V).foldl max least
/-- The summands with their axes in the rounds that bind them. -/
def placed (ss : List Summand.V) (least : ℕ) : List Summand.V := ss.map (Summand.placed.V · (roundsOf ss least))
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
theorem sum_places {α} [Inhabited α] (l : List α) (f : α × ℕ → F) : (l.zipIdx.map f).sum = ∑ i ∈ range l.length, f (l[i]!, i) := by
  rw [← List.ofFn_getElem (xs := l.zipIdx), List.map_ofFn, List.sum_ofFn, ← List.length_zipIdx (l := l) (i := 0), sum_range]
  exact sum_congr rfl fun i _ => by have := i.2; simp at this; simp [this]
abbrev Veiled := Summand.V × List (List ℕ × ArrV)
/-- Some known operands of z count as unknown. -/
structure Veils (z : Summand.V) (v : Veiled) : Prop where
  is : v.1 = { z with known := v.1.known, unknown := z.unknown ++ v.2.map (·.1, 1) }
  perm : (v.2.map (fun q => (q.1, q.2.entry)) ++ v.1.known).Perm z.known
  (shape : ∀ q ∈ v.2, q.2.shape = z.sizes q.1) (none : v.2 = [] → v.1 = z) (some : z.unknown ≠ [])
theorem veils_veiled {p} (h : x.unknown ≠ []) : Veils x (Summand.veiled.V x p) := by
  unfold Summand.veiled.V
  generalize e : List.zipIdx _ _ = z
  have fst : z.map (·.1) = Summand.arrays.V x := e ▸ List.zipIdx_map_fst ..
  have all : z.map (fun q => (q.1.1, q.1.2.entry)) = x.known := by
    simpa [Summand.arrays.V, Function.comp_def] using congrArg (List.map fun q => (q.1, q.2.entry)) fst
  simp only [List.partition_eq_filter_filter]
  refine ⟨by simp, by simpa only [← all, Function.comp_def, List.map_map, List.map_append] using (List.filter_append_perm _ z).map fun q => (q.1.1, q.1.2.entry), fun q m => ?_, fun u => ?_, h⟩
  · obtain ⟨_, -, rfl⟩ := List.mem_map.1 (fst ▸ List.map_subset _ (List.filter_subset_self _) m); rfl
  · replace u := List.map_eq_nil_iff.1 u
    rw [u, List.filter_eq_self.2 fun q m => by simpa only [Function.comp, Bool.not_eq_true', Bool.not_eq_true] using List.filter_eq_nil_iff.1 u q m, all]; simp
namespace Veils
variable {z : Summand.V} {v : Veiled} (h : Veils z v) (Y : ℕ → Values)
include h
theorem unknown : v.1.unknown = z.unknown ++ v.2.map (·.1, 1) := congrArg (·.unknown) h.is
theorem same : v.1.dims = z.dims ∧ v.1.lanes = z.lanes ∧ v.1.kept = z.kept := by rw [h.is]; exact ⟨rfl, rfl, rfl⟩
theorem sizes : v.1.sizes = z.sizes := by unfold Summand.V.sizes; rw [h.same.1]
theorem old {i} (m : i ∈ range z.unknown.length) : v.1.filled v.2 Y i = Y i ∧ v.1.unknown[i]! = z.unknown[i]! := by
  simp [Summand.V.filled, h.unknown, mem_range.1 m, List.getElem?_append_left]
theorem new {i} (m : i ∈ range v.2.length) : v.1.filled v.2 Y (z.unknown.length + i) = v.2[i]!.2.entry ∧ v.1.unknown[z.unknown.length + i]! = (v.2[i]!.1, 1) := by
  simp [Summand.V.filled, h.unknown, mem_range.1 m]
theorem length : v.1.unknown.length = z.unknown.length + v.2.length := by simp [h.unknown]
theorem value : v.1.value (v.1.filled v.2 Y) = z.value Y := by
  simp only [Summand.V.value, h.same.1, h.length, prod_range_add]; congr; funext is
  rw [← (h.perm.map _).prod_eq, List.map_append, List.prod_append, prod_congr rfl fun i m => by rw [(h.old Y m).1, (h.old Y m).2],
    prod_congr (s₁ := range v.2.length) rfl fun i m => by rw [(h.new Y m).1, (h.new Y m).2, pow_one], ← prod_zipIdx v.2 fun q => q.1.2 (q.1.1.map (is[·]!))]
  rw [mul_left_comm, mul_comm, mul_comm (List.prod _), List.map_map]; congr 3
  exact (List.map_map (f := Prod.fst) (g := fun q : List ℕ × ArrV => q.2 (q.1.map (is[·]!)))).symm.trans (by rw [List.zipIdx_map_fst]; rfl)
variable {g padded r y} (fit : Summand.fits.V v.1 g padded)
include fit
theorem fitted : z.kept = false ∧ z.unknown ≠ [] ∧ (∀ q ∈ z.unknown, 0 < q.2) ∧ ∀ i ∈ z.lanes, z.dims[i]!.first = 0 := by
  obtain ⟨kept, -, -, -, ops, -, lanes, -⟩ := of_decide_eq_true fit
  exact ⟨by simpa [h.same] using kept, h.some, fun q c => (ops q (List.mem_append_right _ (h.unknown ▸ List.mem_append_left _ c))).1,
    fun i c => by rw [h.same.2.1, h.same.1, Option.mem_def.1 c] at lanes; exact (of_decide_eq_true lanes).2⟩
theorem count : 0 < z.unknown.length ∧ z.unknown.length ≤ (z.unknown.map (·.2)).sum :=
  ⟨List.length_pos_iff.2 h.some, by simpa using List.length_le_sum_of_one_le (z.unknown.map (·.2)) (List.forall_mem_map.2 (h.fitted fit).2.2.1)⟩
theorem masked (ne : v.2 ≠ []) : Summand.masked.V v.1 := by
  have := h.count fit; have := List.length_pos_iff.2 ne
  simp [Summand.masked.V, h.same, (h.fitted fit).1, h.unknown, Function.comp_def]; omega
variable (left : IsReduced v.1 r y)
include left
theorem coefs : y.coefs.length - v.2.length = z.unknown.length := by
  by_cases m : Summand.masked.V v.1; · rw [left.masked m, h.length]; omega
  have e := not_not.1 (mt (h.masked fit) m); have := h.count fit
  rw [left.single m, e]; rw [h.none e] at m; simp [Summand.masked.V, (h.fitted fit).1] at m ⊢; omega
theorem coef {i} (m : i ∈ range z.unknown.length) : Reduced.coef.V (Reduced.unveiled.V y v.2).1 i = Reduced.coef.V y i := by
  simp [Reduced.unveiled.V, Reduced.coef.V, h.coefs fit left, mem_range.1 m]
theorem isLeft : IsLeft z r (Reduced.unveiled.V y v.2).1 := by
  have : (Reduced.unveiled.V y v.2).1.coefs.length = z.unknown.length := by have := h.coefs fit left; simp [Reduced.unveiled.V]; omega
  refine ⟨h.same.1 ▸ left.points, h.same.1 ▸ left.length, ?_, fun m => this.trans ?_, fun _ => this⟩
  · have := left.weights; rw [h.is] at this; exact this
  · have := h.count fit; simp [Summand.masked.V, (h.fitted fit).1] at m; omega
theorem owed : y.owed v.1 (v.1.filled v.2 Y) = (Reduced.unveiled.V y v.2).2 + (Reduced.unveiled.V y v.2).1.owed z Y := by
  simp only [Reduced.V.owed, Summand.V.under, h.length, sum_range_add, h.sizes]
  rw [add_comm]; refine congrArg₂ _ ?_ (sum_congr rfl fun i m => by rw [(h.old Y m).1, (h.old Y m).2, h.coef fit left m]; rfl)
  simp only [Reduced.unveiled.V, h.coefs fit left, List.mapIdx_eq_zipIdx_map, sum_places]
  refine sum_congr rfl fun i m => ?_
  rw [(h.new Y m).1, (h.new Y m).2, h.shape _ (by simp [mem_range.1 m]), ← overAll_mul]
  exact congrArg _ (funext fun _ => by ring)
end Veils
variable {vs : List Veiled}
def degreesOf (ss : List Summand.V) (bare : Bool) (least : ℕ) (vs : List Veiled) : Degrees := degrees.V (roundsOf ss least) (vs.map (·.1)) bare
/-- What move requires. -/
structure Fits (ss : List Summand.V) (bare : Bool) (least : ℕ) (vs : List Veiled) : Prop where
  (axes : ∀ x ∈ ss, Axes x) (veils : List.Forall₂ Veils (placed ss least) vs)
  fits : ∀ x ∈ vs.map (·.1), Summand.fits.V x (degreesOf ss bare least vs) (!bare) ∧ (x.lanes.isSome → 8 ≤ (degreesOf ss bare least vs).at' 4)
def unveiled (out : Outcome.V) (vs : List Veiled) : List Reduced.V × List F := (out.left.zipWith (Reduced.unveiled.V · ·) (vs.map (·.2))).unzip
namespace Fits
variable (h : Fits ss bare least vs)
include h
theorem length : vs.length = ss.length := h.veils.length_eq.symm.trans (List.length_map _)
theorem at' {n} (lt : n < ss.length) : Veils (placed ss least)[n]! vs[n]! ∧ (vs.map (·.1))[n]! = vs[n]!.1 ∧ (vs.map (·.2))[n]! = vs[n]!.2 ∧
    Summand.fits.V vs[n]!.1 (degreesOf ss bare least vs) (!bare) := by
  have a := h.length ▸ lt; have b := h.veils.length_eq ▸ a
  exact ⟨by simpa [a, b] using h.veils.get b a, by simp [a], by simp [a], (h.fits _ (List.mem_map_of_mem (by simp [a]))).1⟩
theorem steep (lanes : ∃ x ∈ ss, x.lanes.isSome) {a} (lt : a < 5) : 8 ≤ (degreesOf ss bare least vs).at' a := by
  obtain ⟨x, m, e⟩ := lanes
  obtain ⟨n, k, rfl⟩ := List.getElem_of_mem m
  have m : vs[n]!.1 ∈ vs.map (·.1) := List.mem_map_of_mem (by simp [h.length, k])
  rw [← getElem!_pos ss n k, ← (placed_same (n := roundsOf ss least)).2.1, ← placed_at k, ← (h.at' k).1.same.2.1] at e
  obtain ⟨i, hi⟩ := Option.isSome_iff_exists.1 e
  have := ((fits_within (h.fits _ m).1).2 i hi).1
  by_cases four : a = 4; · exact four ▸ (h.fits _ m).2 e
  rw [Degrees.at', if_neg (by omega), if_pos (show a < steepRounds from lt)]
  exact le_of_le_of_eq (by decide) (if_pos (List.any_eq_true.2 ⟨_, m, e⟩)).symm
end Fits
theorem veils_all {p : ℕ → ℕ → Bool} (some : ∀ x ∈ ss, x.unknown ≠ []) :
    List.Forall₂ Veils (placed ss least) ((placed ss least).mapIdx fun n x => Summand.veiled.V x (p n)) :=
  List.forall₂_of_length_eq_of_get (by simp) fun i lt _ => by
    simpa [placed] using veils_veiled (placed_same.1.trans_ne (some _ (List.getElem_mem _)))
theorem wp_unveil [Judge] {o : Oracles.V} {s c} {all} [Decidable all] {out : Outcome.V} {Q} (h : wp (V.addKnown c) s fun _ s' => Q out (o, s')) :
    wp (StateT.lift (V.addKnown c) >>= fun _ => if all then StateT.lift (V.absorb >>= fun _ => pure ()) >>= fun _ => pure out else pure out : StateT Oracles.V V _) (o, s) Q :=
  wp_bind (wp_lift (wp_mono h fun _ _ q => wp_ite (fun _ => wp_bind (wp_lift (wp_bind (wp_absorb fun _ _ _ => wp_pure (wp_pure (Q := Q) q))))) fun _ => wp_pure q))

/-- A move takes masks and runs the sum-check on the placed summands. -/
theorem wp_move {bits alive o s Q} (h : ∀ vs, Fits ss bare least vs → let g := degreesOf ss bare least vs
    wp (if bare then pure none else some <$> masks.V [g.masks + padsOf.V (vs.map (·.1))]) (o, s) fun m p =>
      wp (sumcheck.V g (vs.map (·.1)) m (bits.getD Setting.parameters.work) 0 (degreeRisk alive)) p.2 fun out s' =>
        wp (V.addKnown (unveiled out vs).2.sum) s' fun _ s' => Q { out with left := (unveiled out vs).1 } (p.1, s')) :
    wp (moveAlive.V alive ss bits bare least) ((o, s) : Oracles.V × State) Q := by
  refine wp_bind (wp_lift (wp_require fun axes => ?_))
  simp only [List.all_eq_true, decide_eq_true_eq, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff] at axes
  refine wp_bind (wp_lift (wp_choice fun l => ?_))
  generalize e : List.mapIdx _ _ = vs
  have veils : List.Forall₂ Veils (placed ss least) vs := e ▸ veils_all fun x m => (axes x m).1
  simp -zeta only [List.unzip_eq_map (l := vs)]
  extract_lets +onlyGivenNames g
  refine wp_bind (wp_lift (wp_require fun fits => ?_))
  replace h := h vs ⟨fun x m => (axes x m).2, veils, fun x m => show Summand.fits.V x g _ ∧ (_ → _ ≤ g.at' 4) by
    simpa [Option.isSome_iff_ne_none, imp_iff_not_or] using List.all_eq_true.1 fits x m⟩
  extract_lets jp
  cases bare <;> exact wp_then h fun _ _ h => wp_bind (wp_lift (wp_ghost (wp_bind (wp_lift (wp_pure (wp_bind (wp_lift (wp_mono h fun _ _ => wp_unveil))))))))

/-- What a move at the point r leaves of these summands. -/
structure Moved (ss : List Summand.V) (r : List CoinV) (left : List Reduced.V) : Prop where
  drawn : ∀ k ∈ r, k.size = 1 ∧ k.Drawn
  left : List.Forall₂ (fun x y => let z := Summand.placed.V x r.length
    IsLeft z r y ∧ z.Within r.length ∧ Summand.rounds.V x ≤ r.length ∧
      z.kept = false ∧ z.unknown ≠ [] ∧ (∀ q ∈ z.unknown, 0 < q.2) ∧ ∀ i ∈ z.lanes, z.dims[i]!.first = 0) ss left
/-- Its coefficient is a multilinear form that isn't 0. -/
def Lively (x : Summand.V) : Prop := ¬ Summand.masked.V x ∧ x.known.length ≤ 1 ∧ x.lanes = none ∧ ∃ Y, x.value Y ≠ 0
/-- Y n i are the values of unknown operand i of summand n. -/
def valueAll (ss : List Summand.V) (Y : ℕ → ℕ → Values) : F := ∑ n ∈ range ss.length, ss[n]!.value (Y n)
def owedAll (ss : List Summand.V) (Y : ℕ → ℕ → Values) (left : List Reduced.V) : F := ∑ n ∈ range ss.length, left[n]!.owed ss[n]! (Y n)
/-- Only pools and new sheets differ. -/
def Still (o o' : Oracles.V) : Prop := Quiet o o' ∧ o'.promised = o.promised ∧ o'.valued = o.valued ∧ o'.stack = o.stack ∧
  ∀ i < o.sheets.size, o'.sheets[i]? = o.sheets[i]?
variable {μ : Meanings} {o : Oracles.V} {s : State} {bits : Option ℕ} {alive : ℕ}
theorem spec_someMasks {n} : Spec (if bare then pure none else some <$> masks.V [n]) μ o s 0 0 fun m _ o' _ =>
    Still o o' ∧ m.isSome = !bare ∧ ∀ x ∈ m, IsLinearMap F x.entry := fun r fine => by
  cases bare
  · refine wp_map (spec_masks.use r fine fun x μ' _ _ l f ⟨a, b, d, e, g, ⟨ι, h⟩, _⟩ k => ⟨μ', l, f, ⟨⟨a, b, d, e, g⟩, rfl, ?_⟩, k⟩)
    rintro _ ⟨⟩; exact ⟨fun _ _ => funext fun _ => by simp [h], fun _ _ => funext fun _ => by simp [h]⟩
  · exact wp_pure ⟨μ, later_refl, fine, ⟨⟨by simp [Quiet], rfl, rfl, rfl, fun _ _ => rfl⟩, rfl, nofun⟩, fun h => ⟨h, trivial⟩⟩
abbrev filled (vs : List Veiled) (n : ℕ) : (ℕ → Values) → ℕ → Values := Summand.V.filled (vs.map Prod.fst)[n]! (vs.map (·.2))[n]!
theorem Fits.value (fits : Fits ss bare least vs) (Y : ℕ → ℕ → Values) : valueAll (vs.map (·.1)) (fun n => filled vs n (Y n)) = valueAll ss Y := by
  rw [valueAll, List.length_map, fits.length]
  exact sum_congr rfl fun n k => let ⟨a, b, c, _⟩ := fits.at' (mem_range.1 k); by
    rw [filled, b, c, a.value, placed_at (mem_range.1 k), value_placed (fits.axes _ (by simp [mem_range.1 k]))]
section
variable {out : Outcome.V} (fits : Fits ss bare least vs) (h : Ended (degreesOf ss bare least vs) (vs.map (·.1)) 0 out)
include fits h
theorem Ended.count : out.left.length = ss.length := h.left.length_eq.symm.trans ((List.length_map _).trans fits.length)
theorem Ended.unveiled {n} (lt : n < ss.length) : IsReduced vs[n]!.1 out.point out.left[n]! ∧
    (unveiled out vs).1[n]! = (Reduced.unveiled.V out.left[n]! vs[n]!.2).1 ∧ (unveiled out vs).2[n]! = (Reduced.unveiled.V out.left[n]! vs[n]!.2).2 :=
  ⟨(fits.at' lt).2.1 ▸ h.at (by simpa [fits.length]), by simp [Sumcheck.unveiled, h.count fits, fits.length, lt]⟩
theorem Ended.moved : Moved ss out.point (Sumcheck.unveiled out vs).1 := by
  have len : out.point.length = roundsOf ss least := h.point.1
  refine ⟨h.point.2, List.forall₂_of_length_eq_of_get (by simp [Sumcheck.unveiled, h.count fits, fits.length]) fun n lt lt' => ?_⟩
  obtain ⟨a, -, -, b⟩ := fits.at' lt; obtain ⟨c, d, -⟩ := h.unveiled fits lt
  have := fits_within b; rw [a.is] at this
  simp only [List.get_eq_getElem, ← getElem!_pos, len, d, ← placed_at lt]
  refine ⟨a.isLeft b c, this, ?_, a.fitted b⟩
  rw [roundsOf, List.foldl_max]; exact le_max_of_le_right (List.le_max?_getD_of_mem (List.mem_map_of_mem (by simp [lt])))
theorem Ended.owed (Y : ℕ → ℕ → Values) : owedAll (vs.map (·.1)) (fun n => filled vs n (Y n)) out.left =
    (Sumcheck.unveiled out vs).2.sum + owedAll ss Y (Sumcheck.unveiled out vs).1 := by
  have := sum_places (Sumcheck.unveiled out vs).2 (·.1)
  rw [List.zipIdx_map_fst, show List.length _ = ss.length by simp [Sumcheck.unveiled, h.count fits, fits.length]] at this
  rw [this, owedAll, owedAll, ← sum_add_distrib, List.length_map, fits.length]
  refine sum_congr rfl fun n k => ?_
  obtain ⟨a, b, c, d⟩ := fits.at' (mem_range.1 k); obtain ⟨e, f, g⟩ := h.unveiled fits (mem_range.1 k)
  rw [filled, b, c, a.owed _ d e, f, g, placed_at (mem_range.1 k), owed_placed (fits.axes _ (by simp [mem_range.1 k]))]
end
/-- **The move.** The listed summands keep a coefficient that isn't 0. -/
theorem spec_moveAlive (Y : ℕ → ℕ → Values) (I : List ℕ) (few : I.length ≤ alive) (lively : ∀ n ∈ I, n < ss.length ∧ Lively ss[n]!) :
    Spec (moveAlive.V alive ss bits bare least) μ o s (valueAll ss Y) (fun out _ => owedAll ss Y out.left) fun out _ o' _ =>
      Still o o' ∧ out.point.length = roundsOf ss least ∧ Moved ss out.point out.left ∧ ∀ n ∈ I, Reduced.coef.V out.left[n]! 0 ≠ 0 := by
  refine fun r fine => wp_move fun vs fits => spec_someMasks.use (r + valueAll ss Y) fine fun m μ' o' s₁ l f ⟨still, has, lin⟩ back => ?_
  have fit n (h : n < ss.length) (e : vs[n]!.2 = []) := (fits.at' h).1.none e ▸ (fits.at' h).2.2.2
  have axis n (h : n < ss.length) := fits.axes ss[n]! (by simp [h])
  let G (n : ℕ) ρ := if vs[n]!.2 = [] then (placed ss least)[n]!.factor ρ (roundsOf ss least) else 0
  refine wp_mono (wp_sumcheck_dense f.state.1 lin (fun x h => has ▸ (fits.fits x h).1) μ' (o'.worth μ' + r) (fun n => filled vs n (Y n))
    (L := fun b h x => ∀ n ∈ I, Lives (roundsOf ss least) (G n) b h x) fun b h lt => ?_) ?_
  · refine (Pr_mono fun _ h => by push Not at h; exact h).trans ((Pr_list I _ (fun _ => degreeRisk 1) fun n k => luck_lives (d := fun _ => 1) (G := G n)
      (fun a lt ρ => ?_) b h lt).trans (up_mono ?_))
    · by_cases e : vs[n]!.2 = [] <;> simp only [G, e, if_true, if_false]; swap; · exact .const _
      refine shallow_mono (shallow_factor (fit n (lively n k).1 e) lt ρ) ?_
      obtain ⟨lt, plain, one, lanes, -⟩ := lively n k
      rw [← ((placed_cases (n := roundsOf ss least)).resolve_right (plain ·.1)).1, ← placed_at lt] at one
      rw [← (placed_same (n := roundsOf ss least)).2.1, ← placed_at lt] at lanes
      generalize (placed ss least)[n]! = z at one lanes
      have has q (h : Summand.has.V z q a) : a ∈ Summand.bound.V z := by
        obtain ⟨i, -, h⟩ := List.any_eq_true.1 h
        by_cases lt : i < z.dims.length
        · exact List.mem_flatMap.2 ⟨_, by simp [lt], of_decide_eq_true h⟩
        · rw [getElem!_neg z.dims i lt] at h; cases h
      have no (q : List ℕ) : Summand.has.V z (q.filter (Summand.alongNodes.V z q)) a = false := by simp [Summand.has.V, Summand.alongNodes.V, lanes]
      generalize z.known = l at one
      obtain _ | ⟨q, _ | _⟩ := l <;> simp [no] at one ⊢ <;> split_ifs <;> simp_all
    · simp only [List.map_const', List.sum_replicate, nsmul_eq_mul, degreeRisk, Nat.cast_one, one_mul, ← mul_div_assoc, mul_comm slack]; gcongr
  rintro out s' ⟨ended, had, -, ⟨δ, g⟩, sound⟩
  refine wp_mono (wp_addKnown g.fine) fun _ s'' g' => ?_
  replace g := g.trans g'
  refine ⟨μ', later_trans l (fine_gains f g).2, (fine_gains f g).1, ⟨still, ended.point.1, ended.moved fits, fun n k => ?_⟩,
    fun h => ⟨(add_zero (r + _)).subst (back ⟨?_, (owes_gains f g).1 h.2⟩).1, trivial⟩⟩
  · obtain ⟨lt, plain, -, -, Z, ne⟩ := lively n k
    obtain ⟨a, -, -, b⟩ := fits.at' lt; obtain ⟨c, d, -⟩ := ended.unveiled fits lt
    have pos := (a.count b).1
    rw [d, a.coef b c (mem_range.2 pos)]
    by_cases e : vs[n]!.2 = []; swap
    · exact c.alive (a.masked b e) _ (by have := a.coefs b c; rw [Reduced.coef.V, getElem!_pos _ 0 (by omega)]; simp)
    rw [a.none e] at c; replace had a m := had a m n k; simp only [G, e, if_true] at had
    rw [← value_placed (n := roundsOf ss least) (axis n lt), ← placed_at lt, ← cube_product (fit n lt e) Z 0 0] at ne
    obtain ⟨v, hv, ne⟩ := exists_ne_zero_of_sum_ne_zero ne
    rw [Reduced.coef.V, c.plain (by rwa [placed_at lt, placed_same.2.2.2]), ended.point.1]
    exact mul_ne_zero (inv_ne_zero ended.ne) (ended.lives had (fun a m => by
      rw [corner, Nat.div_eq_of_lt ((mem_range.1 hv).trans_le (Nat.pow_le_pow_right two_pos m))]; simp) (left_ne_zero_of_mul ne))
  have := h.1; rw [g'.worth] at this
  rw [show ∑ n ∈ _, _ = _ from ended.owed fits Y, show ∑ n ∈ _, _ = _ from fits.value Y] at sound
  simp only [Pi.zero_apply]; linear_combination sound (by linear_combination this)
theorem spec_move (Y : ℕ → ℕ → Values) : Spec (move.V ss bits bare least) μ o s (valueAll ss Y) (fun out _ => owedAll ss Y out.left)
    fun out _ o' _ => Still o o' ∧ out.point.length = roundsOf ss least ∧ Moved ss out.point out.left := fun r h =>
  wp_mono (spec_moveAlive Y [] le_rfl nofun r h) fun _ _ ⟨μ', a, b, d, e⟩ => ⟨μ', a, b, ⟨d.1, d.2.1, d.2.2.1⟩, e⟩
/-- The same with free luck in place of the claim's. -/
theorem wp_move_free (fine : o.Fine μ s) (ok : List F → Prop) (start : ok []) (step : ∀ l, l.length < roundsOf ss least → ok l →
    ∃ p : Polynomial F, p ≠ 0 ∧ p.natDegree ≤ (if (∃ x ∈ ss, x.lanes.isSome) ∧ l.length < 5 then 8 else 1) ∧ ∀ x, p.eval x ≠ 0 → ok (l ++ [x])) :
    wpS (moveAlive.V alive ss bits bare least) o s fun out o' s' => ∃ μ', o.Later μ s μ' o' s' ∧ o'.Fine μ' s' ∧ Still o o' ∧
      out.point.length = roundsOf ss least ∧ Moved ss out.point out.left ∧ ok (out.point.map (·.val 0)) := by
  refine wp_move fun vs fits => spec_someMasks.use 0 fine fun m μ' o' s₁ l f ⟨still, has, lin⟩ _ => wp_mono (wp_sumcheck_free f.state.1 lin
    (fun x h => fits_within (fits.fits x h).1) ok start fun pos l lt h => (step l lt h).imp fun _ => .imp_right (.imp_left fun e => le_trans e ?a)) ?b
  case a => split <;> rename_i e; exacts [fits.steep e.1 e.2, pos _ lt]
  exact fun out s' ⟨ended, _, ⟨δ, g⟩, h⟩ => wp_mono (wp_addKnown g.fine) fun _ _ g' => have g := g.trans g'
    ⟨μ', later_trans l (fine_gains f g).2, (fine_gains f g).1, still, ended.point.1, ended.moved fits, h⟩
theorem wp_move_nonzero (fine : o.Fine μ s) {G} (low : Low (roundsOf ss least) (fun a => if ss.any (·.lanes.isSome) ∧ a < 5 then 8 else 1) G)
    {ρ₀} (zero : ∀ a, roundsOf ss least ≤ a → ρ₀ a = 0) (ne : G ρ₀ ≠ 0) :
    wpS (moveAlive.V alive ss bits bare least) o s fun out o' s' => ∃ μ', o.Later μ s μ' o' s' ∧ o'.Fine μ' s' ∧ Still o o' ∧
      out.point.length = roundsOf ss least ∧ Moved ss out.point out.left ∧ G (pointOf out.point) ≠ 0 := by
  refine wp_move fun vs fits => spec_someMasks.use 0 fine fun m μ' o' s₁ l f ⟨still, has, lin⟩ _ => wp_mono (wp_sumcheck_nonzero f.state.1 lin
    (fun x h => fits_within (fits.fits x h).1) G (fun pos a lt ρ => shallow_mono (low a lt ρ) ?_) ρ₀ zero ne) ?_
  · dsimp only; split <;> rename_i e; exacts [fits.steep (List.any_eq_true.1 e.1) e.2, pos _ lt]
  exact fun out s' ⟨ended, _, ⟨δ, g⟩, h⟩ => wp_mono (wp_addKnown g.fine) fun _ _ g' => have g := g.trans g'
    ⟨μ', later_trans l (fine_gains f g).2, (fine_gains f g).1, still, ended.point.1, ended.moved fits, h⟩

/-- **A step of an opening**, with the values Y of its operands. After any move it takes on what is owed, but for back. -/
structure Steps (step : List Summand.V × (List Reduced.V → StateT Oracles.V V Unit)) (Y : ℕ → ℕ → Values) (alive : Bool)
    (μ : Meanings) (o : Oracles.V) (s : State) (back : List Reduced.V → F := 0) : Prop where
  lively : alive → step.1 ≠ [] ∧ Lively step.1[0]!
  after : ∀ μ' o' s', o.Later μ s μ' o' s' → ∀ r left, Moved step.1 r left → (alive → Reduced.coef.V left[0]! 0 ≠ 0) →
    Spec (step.2 left) μ' o' s' (owedAll step.1 Y left) (fun _ _ => back left) fun _ μ'' o'' _ => μ'' = μ' ∧ Quiet o' o''
/-- An action that makes a step. -/
def Makes (m : StateT Oracles.V V (List Summand.V × (List Reduced.V → StateT Oracles.V V Unit))) (μ : Meanings) (o : Oracles.V) (s : State)
    (taken : F) (facts : Oracles.V → Prop) : Prop := ∀ r, o.Fine μ s → wpS m o s fun step o' s' => ∃ μ' Y alive,
  o.Later μ s μ' o' s' ∧ o'.Fine μ' s' ∧ facts o' ∧ Steps step Y alive μ' o' s' ∧ (o'.Holds μ' s' (r + valueAll step.1 Y) → o.Holds μ s (r + taken))
end Readable.Direct.Sumcheck
