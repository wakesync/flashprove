-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The vacancies that the text states are those of the function. -/
import Mixed.CommitVacant
import Mixed.FormatWords
import Mixed.Laid
set_option linter.unusedSectionVars false
noncomputable section
namespace Readable.Mixed
open KL KL.Spec KL.Nemotron Direct Model Bfloat Format List
open KL.Bf16 hiding Shape
open KL.Bf16.Mix
theorem exists_flat {shape n} (h : n < KL.volume shape) : ∃ l, In l shape ∧ KL.flat shape l = n := by
  have lt : n < (box shape).length := box_length shape ▸ h
  have m := mem_box.1 (getElem_mem lt)
  exact ⟨_, m, (getElem?_inj (box_length shape ▸ KL.flat_lt m) (box_nodup shape)).1 ((box_flat m).trans (getElem?_eq_getElem lt).symm)⟩
theorem vacant_one {u : ℕ → ℕ → Direct.F} {W : Spec.World} {i key} {ixs : List Spec.Ix} (h : Limbs u (W.weights i key) (ixs.map (·.top)))
    (free : (ixVars (ixs ++ [.on [Axis.limb 4]])).Nodup ∧ ∀ x ∈ ixs, x matches .on _) {v} {z : Spec.Ex} (is : ∀ e, (z.val W e : Direct.F) = v) :
    (∀ n < KL.volume (ixs.map (·.top)), ∀ l < 4, v * u n l = 0) ↔
      ∀ e, Ok e → Spec.prime ∣ (z * .leaf ⟨.weight, i, key⟩ (ixs ++ [.on [Axis.limb 4]])).val W e := by
  have k e : Spec.prime ∣ (z * .leaf ⟨.weight, i, key⟩ (ixs ++ [.on [Axis.limb 4]])).val W e ↔
      v * W.weights i key (vals e (ixs ++ [.on [Axis.limb 4]])) = 0 := by
    rw [← sub_zero (Ex.val ..), ← Once.cast_eq, Ex.val_mul, Int.cast_mul, is, Int.cast_zero]; rfl
  simp only [k]
  refine ⟨fun a e o => ?_, fun a n lt l m => ?_⟩
  · have b := vals_le o (forall₂_refl (ixs.map (·.top))); have c : e (Axis.limb 4) < 4 := Nat.lt_succ_of_le (o _)
    rw [show vals e _ = vals e ixs ++ [e (Axis.limb 4)] by simp [vals], h _ b _ c]; exact a _ (KL.flat_lt b) _ c
  obtain ⟨is, b, rfl⟩ := exists_flat lt
  obtain ⟨e, o, c⟩ := exists_vals (l := is ++ [l]) free.1 (forall_mem_append.2 ⟨free.2, by simp⟩)
    (map_append ▸ rel_append b (.cons (Nat.le_of_lt_succ m) .nil))
  rw [← h _ b _ m, ← c]; exact a e o
variable [M : Mixed]
abbrev stackKept := (oracles.map (·.2)).zip (layout oracles)
def vacantKeys := [["q", "k", "v", "awake"], ["scan_z", "scan_x", "scan_bc", "scan_x_bias", "scan_bc_bias"],
  ["gate", "up", "routed_gate", "routed_up"], ["shared_up", "picked_up"]]
theorem vacant_shapes (ok : Bfloat.supported) (i) : (∀ key ∈ vacantKeys.flatten, ∃ q ∈ kinds i, q.1 = key) ∧ ∀ q ∈ kinds i, q.1 ∈ vacantKeys.flatten →
    (ixVars (q.2 ++ [.on [Axis.limb 4]])).Nodup ∧ ∀ x ∈ q.2, x matches .on _ := by
  have h : M.frame.hidden i = 0 := by have := of_decide_eq_true ok; simp_all [Frame.hidden]
  simp [vacantKeys, Plan.shapes, Sizes.plan, Bf16.shapes, h, firstShapes, expertShapes, Scan.part, Experts.part, Scan.shapes, Scan.matrices, Experts.shapes,
    ixVars, each, channel, Scan.channels, Scan.sides, Experts.fellows]
  and_intros <;> exact fun e => nomatch congrArg Var.name e
variable [Setting] (fit : Fit) {numbers advice weight given} (N : WeightsNamed stackKept numbers advice weight given)
include fit N
theorem named_atom {i j : ℕ} {o x k} (a : oracles[i]? = some o) (b : o.2[j]? = some x) (c : (layout oracles)[i]? = some k) :
    ∃ n ∈ numbers, ((o.2, k), n) ∈ stackKept.zip numbers ∧ IsTensor n (x, j) (x.name, weight x.name) := by
  have m : (o.2, k) ∈ stackKept := mem_of_getElem? (i := i) (by simp [getElem?_zip_eq_some, a, c])
  obtain ⟨⟨_, n⟩, u, e⟩ := mem_map.1 (map_fst_zip N.length.ge ▸ m :); cases e
  exact ⟨n, (of_mem_zip u).2, u, (N.each _ u (x, j) (mem_zipIdx_iff_getElem?.2 b)).2⟩
theorem lays {w θ} (h : Holding (stackFrame oracles) stackKept numbers w θ) : Lays w fun name => (weight name).limb θ := fun i j o x k a b c n _ l _ => by
  obtain ⟨_, -, m, -, g, -, p⟩ := named_atom fit N a b c
  beta_reduce; rw [Atom.V.limb, g.reads, headD, h _ m, p, held_units.1]; rfl
theorem named_weight {name n sizes} (m : (name, n, sizes ++ [4]) ∈ Bfloat.weightNames kinds more) :
    ∃ o ∈ numbers, (weight name).Weight o ∧ Readable.volume (weight name).axes = KL.volume (tops sizes) := by
  obtain ⟨-, o, a, x, b, rfl : x.name = name⟩ := (fitted fit.1).found rfl m
  obtain ⟨i, u, rfl⟩ := getElem_of_mem a; obtain ⟨j, b⟩ := getElem?_of_mem b
  have k := getElem?_eq_getElem (u.trans_le all_laid); have a := getElem?_eq_getElem u
  obtain ⟨o, c, -, -, g, e, -⟩ := named_atom fit N a b k
  exact ⟨o, c, g, by rw [e, Direct.volume_append, (limbs_read fit a b k m).1]⟩
theorem tenants_weight (ok : Bfloat.supported) : (∃ o, (weight "all/tenants").Weight o) ∧
    M.cards * (Atom.rowsOnCard.V (weight "all/tenants")).1 = Readable.volume tenants.rows ∧ 2 * layers ≤ Readable.volume tenants.rows := by
  obtain ⟨o, a, b⟩ : ∃ o ∈ oracles, tenants ∈ o.2 := by simp [oracles, Bfloat.oracles]
  obtain ⟨i, u, rfl⟩ := getElem_of_mem a; obtain ⟨j, b⟩ := getElem?_of_mem b
  obtain ⟨o, -, -, -, g, e, -⟩ := named_atom fit N (getElem?_eq_getElem u) b (getElem?_eq_getElem (u.trans_le all_laid))
  have c : M.cards = 8 := by have := of_decide_eq_true ok; simp_all
  obtain ⟨rows, _, k, d⟩ := g.kind
  refine ⟨⟨o, g⟩, ?_, by simp [tenants, axis, Readable.volume, roundUp, ceilDiv, c]; omega⟩
  simp only [Atom.rowsOnCard.V]; erw [k]; dsimp only at *; erw [Nat.mul_div_cancel' d]; erw [e] at d ⊢
  obtain _ | _ | rows := rows <;> simp [tenants, axis, Readable.volume, Outline.cards, c] at d ⊢
theorem vacant_home (ok : Bfloat.supported) {θ} {W : Spec.World} (F : Flat W.weights fun name => (weight name).limb θ) {i} (h : i < layers) keys (sub : keys ⊆ vacantKeys.flatten) bit (lt : bit < 2 * layers) (other : Bool) T :
    (∀ key ∈ keys, let a := weight s!"layer{i}/{key}"; ∀ n < Readable.volume a.axes, ∀ l < 4, vacantAt (weight "all/tenants") θ bit other.toNat * a.limb θ n l = 0) ↔
    ∀ a ∈ Home.once ⟨i, bit, other, (kinds i).filter (·.1 ∈ keys), T⟩, ∀ e, Ok e → Spec.prime ∣ a.val W e := by
  have many := (tenants_weight fit N ok).2.2
  have b e : ((Bf16.Whole.counted 0 "all/tenants" [.num bit] 0).val W e : Direct.F) = inUnitsOf 0 ((weight "all/tenants").limb θ bit) := by
    rw [Bf16.Whole.counted, Ex.val_upTo, Int.cast_sum]
    refine Finset.sum_congr rfl fun l m => ?_
    have := F.ends _ (mem_append_right _ (.head _)) [bit] (.cons (Nat.le_sub_one_of_lt (lt.trans_le many)) .nil) l (Finset.mem_range.1 m)
    rw [show KL.flat _ [bit] = bit by simp [KL.flat, tops, KL.volume]] at this
    rw [← this, ← cast_worth]; simp [vals, World.weights]
  have k q (m : q ∈ kinds i) (u : q.1 ∈ keys) := vacant_one (F.layer i h q m) ((vacant_shapes ok i).2 q m (sub u))
    (v := vacantAt (weight "all/tenants") θ bit other.toNat) (z := Home.vacant ⟨i, bit, other, [], T⟩ (Bf16.Whole.counted 0 "all/tenants" [.num bit] 0))
    fun e => by cases other <;> simp [Home.vacant, vacantAt, b]
  have size q (m : q ∈ kinds i) : Readable.volume (weight s!"layer{i}/{q.1}").axes = KL.volume (q.2.map (·.top)) := by
    obtain ⟨_, -, -, e⟩ := named_weight fit N (named_layer h m); rw [e, tops, map_map]; rfl
  rw [Home.once, forall_mem_map]
  refine ⟨fun a q m => have m := mem_filter.1 m; have u := of_decide_eq_true m.2; (k q m.1 u).1 (size q m.1 ▸ a _ u), fun a key u => ?_⟩
  obtain ⟨q, m, rfl⟩ := (vacant_shapes ok i).1 key (sub u)
  dsimp only; rw [size q m]; exact (k q m u).2 (a q (mem_filter.2 ⟨m, decide_eq_true u⟩))
theorem vacates_iff (ok : Bfloat.supported) {θ T} (F : Flat T fun name => (weight name).limb θ) : Vacates (vacancies.V weight) (weight "all/tenants") θ ↔ Vacated T := by
  suffices all : ∀ W : Spec.World, W.weights = T → (Vacates (vacancies.V weight) (weight "all/tenants") θ ↔
      Rules.Hold { zero := (M.sizes.homes M.frame).flatMap (·.once) } W) from
    ⟨fun a W e => (all W e).1 a, fun a => (all (fun n => T n.layer n.key) rfl).2 (a _ rfl)⟩
  rintro W rfl; have one := @vacant_home _ _ fit _ _ _ _ N ok θ W F
  rw [hold_iff, and_iff_left nofun, Vacates, vacancies.V, Sizes.homes, forall_mem_flatMap, forall_mem_flatMap, forall_mem_flatMap]
  refine forall₂_congr fun i h => ?_
  have h := mem_range.1 h
  simp only [zipIdx_cons, zipIdx_nil, forall_mem_flatMap, forall_mem_cons (p := fun _ : _ × ℕ => _), forall_mem_cons (p := fun _ : Home => _), forall_mem_map]
  exact and_congr (one h _ (by decide) _ (by omega) false _) (and_congr (one h _ (by decide) _ (by omega) true _)
    (and_congr (one h _ (by decide) _ (by omega) false _) (and_congr (one h _ (by decide) _ (by omega) true _) (by simp))))
theorem vacant_atoms (ok : Bfloat.supported) {q} (m : q ∈ vacancies.V weight) : (∃ o ∈ numbers, q.1.Weight o) ∧ q.2.1 < 2 * layers ∧ q.2.2 < 2 := by
  obtain ⟨i, h, m⟩ := mem_flatMap.1 m; obtain ⟨x, u, m⟩ := mem_flatMap.1 m; obtain ⟨key, k, rfl⟩ := mem_map.1 m; clear m
  obtain ⟨q, v, rfl⟩ := (vacant_shapes ok i).1 key (mem_flatten.2 ⟨_, fst_mem_of_mem_zipIdx u, k⟩)
  have := mem_range.1 h; have : x.2 < 4 := by simpa using snd_lt_of_mem_zipIdx u
  exact ⟨(named_weight fit N (named_layer (mem_range.1 h) v)).imp fun _ => .imp_right And.left, by dsimp only; omega, Nat.mod_lt _ two_pos⟩
theorem lodged (ok : Bfloat.supported) : Vacating (stackFrame oracles) stackKept (Vacated <| weightsIn ·) numbers weight :=
  have ⟨bits, room, many⟩ := tenants_weight fit N ok; have each q := vacant_atoms fit N ok (q := q)
  ⟨⟨bits, fun q m => ⟨(each q m).1.imp fun _ => And.right, (each q m).2.1.trans_le (many.trans room.ge), (each q m).2.2⟩⟩,
    fun q m => (each q m).1.imp fun _ => .imp_right (·.reads), fun _ _ h => vacates_iff fit N ok (flat fit (lays fit N h))⟩
end Readable.Mixed
