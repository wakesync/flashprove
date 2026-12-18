-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Summands as polynomials: their values at a point, their sums over the cube and their degrees. -/
import Direct.Twins.Sumcheck
import Direct.Gives
import Direct.IndexBits
import KL.CompleteCube
set_option linter.unusedSectionVars false
noncomputable section
namespace Readable.Direct.Sumcheck
open KL Finset Function
variable [Setting] [Judge]


variable {s : Summand.V} {g : Degrees} {padded : Bool} {r : List CoinV} {n : ℕ}
theorem eqAtV_take {first n} (h : ∀ b < n, first + b < r.length) (i) : eqAtV ((r.drop first).take n) i = eqOn (pointOf r) first n i := by
  have len : ((r.drop first).take n).length = n := by
    rw [List.length_take, List.length_drop]; cases n with | zero => simp | succ n => have := h n n.lt_succ_self; omega
  rw [eqAtV, eqOn, prod_eq_multiset_prod, range_val, Multiset.range, Multiset.map_coe, Multiset.prod_coe]
  congr 1
  refine List.ext_getElem (by simp [len]) fun b h1 h2 => ?_
  have := h b (by simpa using h2)
  simp [pointOf, this]
theorem eqAtV_point {d : Dim} (h : ∀ a ∈ d.rounds, a < r.length) (i) :
    eqAtV (Dim.point.V d r) i = eqOn (pointOf r) d.first (log2 d.size) i :=
  eqAtV_take (fun b hb => h _ (List.mem_range'_1.2 ⟨by omega, by omega⟩)) i
theorem gives_eqArray : Gives (eqArray.V r n) fun w => w.shape = [n] ∧ ∀ i < n, w [i] = if n = 1 then 1 else eqAtV r i :=
  gives_ite (fun e => gives_pure ⟨e ▸ rfl, fun _ _ => (if_pos e).symm⟩) fun e => gives_define.bind fun _ h =>
    gives_pure ⟨congrArg (·.shape) h, fun i hi => (congrArg (·.entry [i]) h).trans ((held_one _ hi).trans (if_neg e).symm)⟩
theorem forall₂_range {β} {p : ℕ → β → Prop} {l} (h : List.Forall₂ p (List.range n) l) : l.length = n ∧ ∀ i (hi : i < l.length), p i l[i] :=
  have len : l.length = n := by simpa using h.length_eq.symm
  ⟨len, fun i hi => by simpa using h.get (i := i) (by simpa [← len]) hi⟩
theorem gives_laneWeights (h : 5 ≤ r.length) : Gives (laneWeights.V r) fun w => w.shape = [32] ∧ ∀ i < 32, w [i] = laneF (pointOf r) i := by
  unfold laneWeights.V; extract_lets along
  have one (nodes first bits) (le : first + bits ≤ 5) : Gives (along nodes ((r.drop first).take bits)) fun w =>
      ∀ j < nodes.length, w j = alongF nodes (pointOf r) first bits j := by
    refine (gives_mapM (r := fun l (x : LeafV) => ∀ j < nodes.length, x [j] = ∑ i ∈ range nodes.length, eqOn (pointOf r) first bits i * nodeFactor nodes l j i)
      fun l _ => (gives_mapM fun j _ => gives_constants _).bind fun rows hr => gives_define.bind fun f hf => gives_define.mono fun x hx j hj => ?_).bind
      fun all ha => gives_pure fun j hj => ?_
    · obtain ⟨len, hr⟩ := forall₂_range hr
      refine (congrArg (·.entry [j]) hx).trans ((held_one _ hj).trans (sum_congr rfl fun i hi => ?_))
      have hi := mem_range.1 hi
      rw [eqAtV_take fun b _ => by omega, hf, held_two _ hj hi, List.mapIdx_eq_ofFn, List.sum_ofFn, sum_eq_single ⟨j, by omega⟩]
      · simp [hr, constantsF_at, hi]
      all_goals simp +contextual [Fin.ext_iff, eq_comm]
    · obtain ⟨len, ha⟩ := forall₂_range ha
      rw [alongF, ← Fin.prod_univ_fun_getElem, ← congrArg range len, prod_range]
      exact prod_congr rfl fun l _ => (ha l l.2 j hj).trans (by rw [← len])
  refine (one nodes4 3 2 le_rfl).bind fun high hh => (one nodes8 0 3 (by omega)).bind fun low hl => gives_define.mono fun w hw =>
    ⟨congrArg (·.shape) hw, fun i hi => (congrArg (·.entry [i]) hw).trans ((held_one _ hi).trans ?_)⟩
  rw [laneF, ← hh _ (show _ < 4 by omega), ← hl _ (show _ < 8 by omega), sum_eq_single (i / 8), sum_eq_single (i % 8), if_pos (by omega), one_mul]
  · intro b _ ne; rw [if_neg (by omega), zero_mul, zero_mul]
  · simp; omega
  · refine fun b _ ne => sum_eq_zero fun c m => ?_
    rw [if_neg (by have := mem_range.1 m; omega), zero_mul, zero_mul]
  · simp; omega

/-! ## Corners -/
theorem cube_prod : ∀ (n) (f : ℕ → F → F), cubeOf n (fun ρ => ∏ a ∈ range n, f a (ρ a)) = ∏ a ∈ range n, (f a 0 + f a 1)
  | 0, _ => by simp [cubeOf]
  | n + 1, f => by
    have up (i j a) (h : j < 2) : corner (2 * i + j) (a + 1) = corner i a := by
      rw [corner, corner, pow_succ', ← Nat.div_div_eq_div_mul, show (2 * i + j) / 2 = i by omega]
    rw [cubeOf, pow_succ, sum_range_mul, prod_range_succ', ← cube_prod n fun a => f (a + 1), cubeOf, sum_mul]
    refine sum_congr rfl fun i _ => ?_
    simp only [sum_range_succ, range_zero, sum_empty, zero_add, prod_range_succ', up i 0 _ two_pos, up i 1 _ one_lt_two]
    simp [corner, mul_add]
theorem corner_sq (v a) : corner v a ^ 2 - corner v a = 0 := by
  rcases Nat.mod_two_eq_zero_or_one (v / 2 ^ a) with h | h <;> simp [corner, h]
theorem eqOn_corner {v first n i} (h : i < 2 ^ n) : eqOn (corner v) first n i = if i = v / 2 ^ first % 2 ^ n then 1 else 0 := by
  have bit {b} (hb : b < n) : v / 2 ^ first % 2 ^ n / 2 ^ b % 2 = v / 2 ^ (first + b) % 2 := by
    simp only [← Nat.toNat_testBit, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, hb, decide_true, Bool.true_and, add_comm]
  split
  · subst_vars
    refine prod_eq_one fun b hb => ?_
    rw [bit (mem_range.1 hb), corner]
    rcases Nat.mod_two_eq_zero_or_one (v / 2 ^ (first + b)) with h | h <;> simp [h]
  · rename_i ne
    by_contra no
    refine ne (bits_eq h (Nat.mod_lt _ (by positivity)) fun b hb => ?_)
    have := prod_ne_zero_iff.1 no b (mem_range.2 hb)
    rw [bit hb]; rw [corner] at this
    rcases Nat.mod_two_eq_zero_or_one (v / 2 ^ (first + b)) with h | h <;> rcases Nat.mod_two_eq_zero_or_one (i / 2 ^ b) with g | g <;> simp_all
theorem alongF_corner {nodes v first bits j} (len : List.length nodes = 2 ^ bits) (hj : j < 2 ^ bits) (ok : ∀ j < 2 ^ bits, ∀ i < 2 ^ bits,
      (∏ l ∈ range (2 ^ bits), nodeFactor nodes l j i) % prime = if j = i then 1 else 0) :
    alongF nodes (corner v) first bits j = if j = v / 2 ^ first % 2 ^ bits then 1 else 0 := by
  have lt : v / 2 ^ first % 2 ^ bits < 2 ^ bits := Nat.mod_lt _ (by positivity)
  have := congrArg (Int.cast : ℤ → F) (ok j hj _ lt)
  rw [ZMod.intCast_mod, Int.cast_prod] at this
  rw [alongF, len, prod_congr rfl fun l _ => sum_congr rfl fun i hi => by rw [eqOn_corner (mem_range.1 hi)]]
  simpa [lt] using this
theorem laneF_corner {v i} (h : i < 32) : laneF (corner v) i = eqOn (corner v) 0 5 i := by
  rw [laneF, alongF_corner rfl (by omega) (by decide +kernel), alongF_corner rfl (by omega) (by decide +kernel), eqOn_corner h]
  split_ifs <;> first | omega | simp
theorem overAll_delta {α} {size k : α → ℕ} {w : α → ℕ → F} : ∀ (as : List α) (x : Values), (∀ a ∈ as, ∀ i < size a, w a i = if i = k a then 1 else 0) →
    overAll (as.map size) (fun is => x is * (as.zipWith w is).prod) = if ∀ a ∈ as, k a < size a then x (as.map k) else 0
  | [], _, _ => by simp [overAll]
  | a :: as, x, h => by
    simp only [List.map_cons, overAll, List.zipWith_cons_cons, List.prod_cons, ← mul_assoc]
    rw [sum_congr rfl fun i hi => by
      rw [overAll_delta as _ fun b m => h b (.tail _ m), h a (.head _) i (mem_range.1 hi)]]
    by_cases e : ∀ a ∈ as, k a < size a; swap; simp [e]
    simp [eq_true e]
theorem sum_overAll {ι} (S : Finset ι) (c : ι → F) : ∀ (ns) (f : ι → Values), ∑ v ∈ S, c v * overAll ns (f v) = overAll ns fun is => ∑ v ∈ S, c v * f v is
  | [], _ => rfl
  | n :: ns, f => by simp only [overAll, mul_sum, ← sum_overAll S c ns]; exact sum_comm
theorem overAll_length : ∀ (ns) {f g : Values}, (∀ is, is.length = ns.length → f is = g is) → overAll ns f = overAll ns g
  | [], _, _, h => h _ rfl
  | _ :: ns, _, _, h => sum_congr rfl fun _ _ => overAll_length ns fun _ e => h _ (congrArg (· + 1) e)
theorem byRounds : ∀ (ds : List Dim) (is : List ℕ), is.length = ds.length → (ds.flatMap (·.rounds)).Nodup → ∃ f : ℕ → F → F, (∀ a, f a 0 + f a 1 = 1) ∧
    ∀ ρ, (ds.zipWith (fun d => eqOn ρ d.first (log2 d.size)) is).prod = ((ds.flatMap (·.rounds)).map fun a => f a (ρ a)).prod
  | [], _, _, _ => ⟨fun _ x => x, by simp, by simp⟩
  | d :: ds, i :: is, len, apart => by
    obtain ⟨-, rest, dis⟩ := List.nodup_append.1 apart
    obtain ⟨f, one, h⟩ := byRounds ds is (by simpa using len) rest
    refine ⟨fun a x => if a ∈ d.rounds then if i / 2 ^ (a - d.first) % 2 = 1 then x else 1 - x else f a x, fun a => ?_, fun ρ => ?_⟩
    · dsimp only; split_ifs <;> simp [one]
    rw [List.zipWith_cons_cons, List.prod_cons, h, List.flatMap_cons, List.map_append, List.prod_append]
    congr 1
    · rw [List.map_congr_left fun a m => if_pos m, Dim.rounds, List.range'_eq_map_range, List.map_map]
      simp only [comp_def, Nat.add_sub_cancel_left]; rfl
    · exact congrArg _ (List.map_congr_left fun a m => (if_neg fun e => dis a e a m rfl).symm)
theorem cube_eqs {ds : List Dim} {is : List ℕ} (len : is.length = ds.length) (apart : (ds.flatMap (·.rounds)).Nodup) (lt : ∀ a ∈ ds.flatMap (·.rounds), a < n) :
    cubeOf n (fun ρ => (∏ a ∈ range n with a ∉ ds.flatMap (·.rounds), ρ a) * (ds.zipWith (fun d => eqOn ρ d.first (log2 d.size)) is).prod) = 1 := by
  obtain ⟨f, one, h⟩ := byRounds ds is len apart
  generalize ds.flatMap (·.rounds) = B at *
  refine Eq.trans (congrArg _ (funext fun ρ => ?_)) ((cube_prod n fun a x => if a ∈ B then f a x else x).trans (prod_eq_one fun a _ => by split <;> simp [one]))
  rw [h, prod_ite, mul_comm, ← List.prod_toFinset _ apart]
  congr 2; ext a; simpa using lt a
theorem cube_product (fits : Summand.fits.V s g padded) (Y : ℕ → Values) (pad : ℕ → F) (a : ℕ) :
    cubeOf g.rounds (fun ρ => s.product ρ g.rounds fun i => s.operand ρ Y i + (ρ a ^ 2 - ρ a) * pad i) = s.value Y := by
  obtain ⟨kept, -, apart, lt, ops, cover, lanes, -⟩ := of_decide_eq_true fits
  let Ψ (is : List ℕ) := (s.known.map fun q => q.2 (q.1.map (is[·]!))).prod * ∏ i ∈ range s.unknown.length, Y i (s.unknown[i]!.1.map (is[·]!)) ^ s.unknown[i]!.2
  have key (v) : s.product (corner v) g.rounds (s.operand (corner v) Y) = (∏ a ∈ range g.rounds with a ∉ Summand.bound.V s, corner v a) *
      overAll (s.dims.map (·.size)) fun is => Ψ is * (s.dims.zipWith (fun d => eqOn (corner v) d.first (log2 d.size)) is).prod := by
    let k (d : Dim) := v / 2 ^ d.first % 2 ^ log2 d.size
    have eq (d : Dim) (i) (hi : i < d.size) : eqOn (corner v) d.first (log2 d.size) i = if i = k d then 1 else 0 := eqOn_corner (hi.trans_le (le_log2 _))
    have under (axes x) (c : ℕ → Prop) [DecidablePred c] (hc : ∀ a, c a → s.lanes = some a) :
        s.under axes x (fun a i => if c a then laneF (corner v) i else s.eq (corner v) a i) =
          if ∀ a ∈ axes, k s.dims[a]! < s.dims[a]!.size then x (axes.map (k s.dims[·]!)) else 0 := overAll_delta axes x fun a _ i hi => by
      rw [← eq _ i hi]; split; swap; rfl
      rw [hc a ‹_›] at lanes
      obtain ⟨size, first⟩ := of_decide_eq_true lanes
      rw [size, first, laneF_corner (size ▸ hi), show log2 32 = 5 from log2_pow 5]
    have mem {i} (h : i ∈ range s.unknown.length) : s.unknown[i]! ∈ s.unknown := by simp [mem_range.1 h]
    rw [overAll_delta _ _ fun d _ => eq d, Summand.V.product, Summand.V.factor, if_neg (by simpa using kept), mul_assoc]
    unfold Summand.V.operand Summand.V.weight
    simp only [under _ _ _ fun _ => id, fun q : List ℕ × Values => under q.1 q.2 (Summand.alongNodes.V s q.1 · = true) fun _ h => (of_decide_eq_true h).1]
    congr 1; split
    · rename_i all
      have (q) (hq : q ∈ Summand.operands.V s) (x : Values) : (if ∀ a ∈ q.1, k s.dims[a]! < s.dims[a]!.size then x (q.1.map (k s.dims[·]!)) else 0) =
          x (q.1.map ((s.dims.map k)[·]!)) := by
        rw [if_pos fun a m => all _ (by simp [(ops q hq).2.2 a m])]
        exact congrArg _ (List.map_congr_left fun a m => by simp [(ops q hq).2.2 a m])
      exact congrArg₂ _ (congrArg _ (List.map_congr_left fun q m => this (q.1, 1) (List.mem_append_left _ (List.mem_map_of_mem m)) _))
        (prod_congr rfl fun i m => by rw [this _ (List.mem_append_right _ (mem m))])
    · rename_i no
      obtain ⟨d, m, far⟩ : ∃ d ∈ s.dims, ¬ k d < d.size := by simpa using no
      obtain ⟨a, ha, rfl⟩ := List.getElem_of_mem m
      obtain ⟨q, hq, has⟩ := List.any_eq_true.1 ((cover (s.dims[a], a) (by simp [List.mem_zipIdx_iff_getElem?])).resolve_left fun e =>
        far ((Nat.mod_lt _ (by positivity)).trans_eq e.symm))
      have zero : ¬ ∀ a ∈ q.1, k s.dims[a]! < s.dims[a]!.size := fun h => far (by simpa [ha] using h a (of_decide_eq_true has))
      rcases List.mem_append.1 hq with m | m
      · obtain ⟨q, m', rfl⟩ := List.mem_map.1 m
        exact mul_eq_zero_of_left (List.prod_eq_zero (List.mem_map.2 ⟨q, m', if_neg zero⟩)) _
      · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem m
        refine mul_eq_zero_of_right _ (prod_eq_zero (mem_range.2 hi) ?_)
        rw [getElem!_pos s.unknown i hi, if_neg zero, zero_pow (ops _ hq).1.ne']
  simp only [cubeOf, corner_sq, zero_mul, add_zero, key, sum_overAll]
  refine overAll_length _ fun is len => ?_
  simp only [mul_left_comm _ (Ψ is), ← mul_sum]
  exact (congrArg _ (cube_eqs (by simpa using len) apart lt)).trans (mul_one _)

/-! ## Degrees -/
theorem shallow_mono {d d'} {f : F → F} (h : Shallow d f) (le : d ≤ d') : Shallow d' f := h.imp fun _ => .imp_left (·.trans le)
theorem shallow_id : Shallow 1 fun x : F => x := ⟨.X, by simp, by simp⟩
theorem shallow_neg {d} {f : F → F} (h : Shallow d f) : Shallow d fun x => -f x := by simpa using (Shallow.const (d := 0) (-1)).mul h
theorem shallow_sum {ι d} (S : Finset ι) {f : ι → F → F} (h : ∀ i ∈ S, Shallow d (f i)) : Shallow d fun x => ∑ i ∈ S, f i x := by
  induction S using Finset.cons_induction with
  | empty => exact .const _
  | cons a S _ ih => simpa only [sum_cons] using (h a (by simp)).add (ih fun i m => h i (by simp [m]))
theorem shallow_prod {ι} (S : Finset ι) {d : ι → ℕ} {f : ι → F → F} (h : ∀ i ∈ S, Shallow (d i) (f i)) :
    Shallow (∑ i ∈ S, d i) fun x => ∏ i ∈ S, f i x := by
  induction S using Finset.cons_induction with
  | empty => exact .const _
  | cons a S _ ih => simpa only [sum_cons, prod_cons] using (h a (by simp)).mul (ih fun i m => h i (by simp [m]))
theorem shallow_pow {d} {f : F → F} (h : Shallow d f) (e) : Shallow (e * d) fun x => f x ^ e := by simpa using shallow_prod (range e) fun _ _ => h
theorem shallow_at (ρ : ℕ → F) (a b) : Shallow (if b = a then 1 else 0) fun x => update ρ a x b := by
  simp only [update_apply]; split; exacts [shallow_id, .const _]
theorem shallow_eqOn (ρ : ℕ → F) (a first n i) : Shallow (if a ∈ List.range' first n then 1 else 0) fun x => eqOn (update ρ a x) first n i := by
  refine shallow_mono (shallow_prod _ (d := fun b => if first + b = a then 1 else 0) fun b _ => ?_) ?_
  · by_cases e : i / 2 ^ b % 2 = 1 <;> simp only [e, if_true, if_false]
    exacts [shallow_at .., by simpa only [sub_eq_add_neg] using (Shallow.const 1).add (shallow_neg (shallow_at ..))]
  · split
    · rw [← card_filter]; exact card_le_one.2 fun _ a _ b => by simp at a b; omega
    · rename_i h; exact (sum_eq_zero fun b m => if_neg fun e => h (by simp at m ⊢; omega)).le
theorem shallow_laneF (ρ : ℕ → F) (a i) : Shallow (if a ∈ List.range' 0 5 then 8 else 0) fun x => laneF (update ρ a x) i := by
  have this (nodes first bits j) : Shallow (∑ _ ∈ range (List.length nodes), ((if a ∈ List.range' first bits then 1 else 0) + 0)) fun x => alongF nodes (update ρ a x) first bits j := shallow_prod _ fun l _ => shallow_sum _ fun i _ =>
    (shallow_eqOn ρ a first bits i).mul (.const (d := 0) _)
  refine shallow_mono ((this ..).mul (this ..)) ?_
  simp only [sum_const, card_range, List.mem_range'_1, smul_eq_mul, show nodes4.length = 4 from rfl, show nodes8.length = 8 from rfl]
  split_ifs <;> omega
theorem shallow_overAll {d} : ∀ (ns) {f : F → Values}, (∀ is, Shallow d (f · is)) → Shallow d fun x => overAll ns (f x)
  | [], _, h => h _
  | _ :: ns, _, h => shallow_sum _ fun _ _ => shallow_overAll ns fun _ => h _
theorem shallow_zip {d : ℕ → ℕ} {w : F → ℕ → ℕ → F} (h : ∀ a i, Shallow (d a) (w · a i)) :
    ∀ as is : List ℕ, Shallow (as.map d).sum fun x => (as.zipWith (w x) is).prod
  | [], _ => by simpa using Shallow.const 1
  | _ :: _, [] => by simpa using Shallow.const 1
  | a :: as, i :: is => by simpa using (h a i).mul (shallow_zip h as is)
theorem shallow_under (fits : Summand.fits.V s g padded) (a : ℕ) (ρ : ℕ → F) (q) (hq : q ∈ Summand.operands.V s) (y) (c : ℕ → Bool) (hc : ∀ a, c a → s.lanes = some a) :
      Shallow (if Summand.has.V s (q.1.filter c) a then 8 else if Summand.has.V s q.1 a then 1 else 0) fun x =>
        s.under q.1 y fun b i => if c b then laneF (update ρ a x) i else s.eq (update ρ a x) b i := by
    obtain ⟨kept, -, apart, -, ops, -, lanes, deg⟩ := of_decide_eq_true fits
    refine shallow_mono (shallow_overAll _ fun is => (Shallow.const (d := 0) _).mul
      (shallow_zip (d := fun b => if a ∈ s.dims[b]!.rounds then if c b then 8 else 1 else 0) (fun b i => ?_) _ _)) ?_
    · by_cases e : c b <;> simp only [e, if_true, if_false, Bool.false_eq_true]; swap; · exact shallow_eqOn ..
      rw [hc b e] at lanes
      obtain ⟨size, first⟩ := of_decide_eq_true lanes
      rw [Dim.rounds, size, first, show log2 32 = 5 from log2_pow 5]; exact shallow_laneF ..
    rw [zero_add, ← List.sum_toFinset _ (ops q hq).2.1]
    by_cases some : ∃ b ∈ q.1, a ∈ s.dims[b]!.rounds
    · obtain ⟨b, m, has⟩ := some
      rw [sum_eq_single b (fun b' m' ne => if_neg fun has' => ?_) (by simp [m]), if_pos has, if_pos (c := Summand.has.V s q.1 a = true) (List.any_eq_true.2 ⟨b, m, decide_eq_true has⟩)]
      · split
        · exact (if_pos (List.any_eq_true.2 ⟨b, List.mem_filter.2 ⟨m, ‹_›⟩, decide_eq_true has⟩)).ge
        · split <;> omega
      have l := (ops q hq).2.2 b m; have l' := (ops q hq).2.2 b' (List.mem_toFinset.1 m')
      have := List.pairwise_iff_getElem.1 (List.nodup_flatMap.1 apart).2
      rw [getElem!_pos s.dims b l] at has; rw [getElem!_pos s.dims b' l'] at has'
      rcases lt_or_gt_of_ne ne with o | o
      exacts [this _ _ l' l o has' has, this _ _ l l' o has has']
    · exact (sum_eq_zero fun b m => if_neg fun has => some ⟨b, List.mem_toFinset.1 m, has⟩).trans_le (Nat.zero_le _)
theorem shallow_factor (fits : Summand.fits.V s g padded) {a} (ha : a < g.rounds) (ρ) : Shallow ((if a ∈ Summand.bound.V s then 0 else 1) + (s.known.map fun q =>
    if Summand.has.V s (q.1.filter (Summand.alongNodes.V s q.1)) a then 8 else if Summand.has.V s q.1 a then 1 else 0).sum) fun x => s.factor (update ρ a x) g.rounds := by
  have under := shallow_under fits a ρ; have kept := (of_decide_eq_true fits).1
  unfold Summand.V.factor
  simp only [show s.kept = false by simpa using kept, Bool.false_eq_true, if_false]
  refine .mul (shallow_mono (shallow_prod _ fun b _ => shallow_at ρ a b) ?_) ?_
  · rw [sum_ite_eq']; split_ifs <;> simp_all
  · have all (q) (m : q ∈ s.known) := under (q.1, 1) (List.mem_append_left _ (List.mem_map_of_mem m)) q.2 (Summand.alongNodes.V s q.1) fun _ h => (of_decide_eq_true h).1
    generalize s.known = l at all
    induction l with
    | nil => exact .const _
    | cons q l ih => exact (all q (.head _)).mul (ih fun q m => all q (.tail _ m))
theorem low_product (fits : Summand.fits.V s g padded) (Y : ℕ → Values) (pad : ℕ → F) (h : ¬ (padded ∧ Summand.masked.V s) → pad = 0) :
    Low g.rounds g.at' fun ρ => s.product ρ g.rounds fun i => s.operand ρ Y i + (ρ (g.rounds - 1) ^ 2 - ρ (g.rounds - 1)) * pad i := fun a ha ρ => by
  obtain ⟨kept, -, apart, -, ops, -, lanes, deg⟩ := of_decide_eq_true fits
  refine shallow_mono ?_ (of_decide_eq_true (List.all_eq_true.1 deg a (List.mem_range.2 ha)))
  have under := shallow_under fits a ρ
  refine .mul (shallow_factor fits ha ρ) ?_
  · have each (f : List ℕ × ℕ → ℕ) : (s.unknown.map f).sum = ∑ i ∈ range s.unknown.length, f s.unknown[i]! := by
      rw [← Fin.sum_univ_fun_getElem, sum_range]; simp
    rw [each]
    refine shallow_prod _ fun i m => shallow_pow (.add (shallow_mono ?_ (le_max_left ..)) (shallow_mono ?_ (le_max_right ..))) _
    · unfold Summand.V.operand Summand.V.weight
      simpa only [decide_eq_true_eq] using under _ (List.mem_append_right _ (by simp [mem_range.1 m] : s.unknown[i]! ∈ _)) (Y i) (s.lanes = some ·) fun _ => of_decide_eq_true
    by_cases e : padded ∧ Summand.masked.V s; swap; · simpa [h e] using Shallow.const 0
    have x := shallow_at ρ a (g.rounds - 1)
    simp only [sub_eq_add_neg (_ ^ 2 : F)]
    refine shallow_mono (((shallow_pow x 2).add (shallow_mono (shallow_neg x) (by omega))).mul (.const (d := 0) _)) ?_
    simp only [e, true_and, and_true, decide_eq_true_eq]; split_ifs <;> omega
end Readable.Direct.Sumcheck
