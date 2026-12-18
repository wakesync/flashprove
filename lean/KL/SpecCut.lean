-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/SpecCut.lean: rules without the tensors that aren't laid. -/
import KL.SpecParts
import KL.SpecTotal
namespace KL.Spec
open Finset Function

/-- Known entries are put in, and what is 0 falls. -/
def Ex.put (z : Nm → List Ix → Option ℤ) : Ex → Ex
  | .leaf n l => (z n l).elim (.leaf n l) .num
  | .add a b => match a.put z, b.put z with | .num x, .num y => .num (x + y) | .num 0, y => y | x, .num 0 => x | x, y => .add x y
  | .mul a b => match a.put z with | .num 0 => .num 0 | x => match x, b.put z with | .num x, .num y => .num (x * y) | _, .num 0 => .num 0 | x, y => .mul x y
  | .sum v a => match a.put z with | .num 0 => .num 0 | x => .sum v x
  | a => a
def Ex.has (p : Nm → Bool) : Ex → Bool | .leaf n _ => p n | .add a b | .mul a b => a.has p || b.has p | .sum _ a => a.has p | _ => false
def Puts (z : Nm → List Ix → Option ℤ) (W : World) : Prop := ∀ n l c e, z n l = some c → Ok e → W n (vals e l) = c
theorem Ex.put_val {z W} (h : Puts z W) (a : Ex) : ∀ {e}, Ok e → (a.put z).val W e = a.val W e := by
  induction a with intro e he
  | leaf n l => rw [put]; cases k : z n l; exacts [rfl, (h _ _ _ e k he).symm]
  | add _ _ a b => rw [val, ← a he, ← b he, put]; split <;> simp [val, *]
  | mul _ _ a b => rw [val, ← a he, ← b he, put]; split; · simp [val, *]
                   split <;> simp [val, *]
  | sum v b a => rw [val, ← sum_congr rfl fun i m => a (he.update (v := v) (Nat.le_of_lt_succ (mem_range.1 m))), put]; split <;> simp [val, *]
  | _ => rfl
theorem Ex.has_not {p} {W W' : World} (h : ∀ n, ¬p n → W' n = W n) (a : Ex) : ∀ e, ¬a.has p → a.val W' e = a.val W e := by
  induction a with intro e k
  | leaf n l => simp only [val, h n k]
  | add _ _ a b | mul _ _ a b => simp only [has, Bool.or_eq_true, not_or] at k; simp only [val, a e k.1, b e k.2]
  | sum v b a => exact sum_congr rfl fun _ _ => a _ k
  | _ => rfl

/-- The weights that aren't laid with their shapes, and such cells with the numbers that stand for them, by the first index. -/
structure Cut where
  weights : Array (Nm × List ℕ) := #[]
  /-- Untrusted. -/
  place : Nm → ℕ := 0
  cells : Nm → Option (List ℤ) := fun _ => none
namespace Cut
variable (K : Cut)
def cell (n : Nm) : Option (List ℤ) := if n.kind = .cell then (K.cells n).filter (·.all (|·| ≤ 2 ^ 100)) else none
def lacks (n : Nm) : Bool := (K.cell n).isSome
def shape (n : Nm) : Option (List ℕ) := if n.kind = .weight then (K.weights[K.place n]?.filter (·.1 = n)).map (·.2) else none
def empty (n : Nm) (l : List Ix) : Bool := (K.shape n).any (List.Forall₂ (· ≤ ·) (l.map Ix.top) ·)
def bare (n : Nm) (l : List Ix) : Option ℤ := if K.empty n l then some 0 else none
def value (n : Nm) (l : List Ix) : Option ℤ := K.bare n l <|> (K.cell n).bind fun v => if v = [] then some 0 else match l with | .num k :: _ => some (v.getD k 0) | _ => none
def touched (a : Ex) : Bool := a.has fun n => K.lacks n ∨ (K.shape n).isSome
def ex (a : Ex) : Ex := if K.touched a then a.put K.value else a
def rules (R : Rules) : Rules := ⟨R.zero.filterMap fun a => let b := K.ex a; if b = .num 0 then none else some b,
  R.bits.filter (¬K.lacks ·.1.table), R.within.filter fun q => ¬(K.lacks q.1 ∨ K.empty q.1 q.2.1 ∧ q.2.2.1 ≤ 0 ∧ 0 ≤ q.2.2.2)⟩
def axes (s : List ℕ) : List Var := s.mapIdx fun i n => ⟨n, 100 + i⟩
/-- These weights are 0. -/
def zeros : List Ex := K.weights.toList.map fun q => .leaf q.1 (Nemotron.each (axes q.2)) + 0
/-- The numbers keep the rules that fall, and the others read no such cell. -/
def sound (R : Rules) : Bool := R.zero.all (fun a => ¬(K.ex a).has K.lacks) ∧ R.bits.all (fun q => (K.cell q.1.table).all (· = [])) ∧ R.within.all fun q => (K.cell q.1).all fun v => (0 :: v).all fun x => q.2.2.1 ≤ x ∧ x ≤ q.2.2.2
/-- A rule that stays reads such a cell only where a rule makes it 0. -/
def whole (R : Rules) : Bool := let l := R.zero.filter K.touched; let naught := (l.map (·.put K.bare)).filter (· matches .leaf ..)
  l.all fun a => let b := K.ex a; b = .num 0 ∨ b = (a.put K.bare).put fun n x => if K.lacks n ∧ .leaf n x ∈ naught then some 0 else none
def plainData (D : Data) : Bool := D.all (·.1.kind ≠ .cell)
def takes (D : Data) (R : Rules) : Bool := ¬K.weights.isEmpty ∧ plainData D ∧ K.sound R ∧ K.whole R
def once (D : Data) (R : Rules) : Rules := if K.takes D R then { zero := K.zeros } ++ K.rules R else R
def tabs (D : Data) (l : List Tab) : List Tab := if K.weights.isEmpty ∨ ¬plainData D then l else
  (l.filter (¬K.lacks ·.cell.table)).map fun t => if K.sound t.own ∧ ∀ n ∈ t.cell.table :: t.inner, n.kind = .cell then { t with own := K.rules t.own } else t
def lean (a : Ex) : Ex := if K.weights.isEmpty then a else a.put K.bare
def promised (R : Rules) : Rules := if K.weights.isEmpty then R else { K.rules R with zero := (R.zero.map K.lean).filter fun a => a ≠ .num 0 ∧ ¬a.has K.lacks }
def fits (M : Body) (B : Batch) (R : Rules) : Bool := K.takes (M.data B) R ∧ (¬K.lacks embedded ∧ ¬K.lacks M.outName) ∧ ∀ i < M.probes, ¬K.lacks (M.probedName i) ∧ ¬(K.lean (M.cappedEx B i)).has K.lacks
def batch (M : Body) (B : Batch) : Rules := let R := M.rules B; if K.fits M B R then K.rules R else R
def see (W : World) : World := fun n l => (K.cell n).elim (W n l) (·.getD (l.headD 0) 0)
def Zero (w : Tensors) : Prop := Puts K.bare (ofWeights w)
variable {K} {W : World} {R : Rules} {e : Env} {D : Data}
theorem see_eq (n) (h : ¬K.lacks n) : K.see W n = W n := by funext l; rw [see, Option.not_isSome_iff_eq_none.1 h]; rfl
theorem lacks_not {n : Nm} (h : n.kind ≠ .cell) : ¬K.lacks n := by simp [lacks, cell, h]
theorem see_weights : (K.see W).weights = W.weights := funext₂ fun _ _ => see_eq _ (lacks_not nofun)
theorem Zero.puts (h : K.Zero W.weights) : Puts K.bare W := fun ⟨k, _, _⟩ l c e z he => by
  obtain rfl : k = .weight := by by_contra c; simp [bare, empty, shape, c] at z
  exact h _ l c e z he
theorem zero_of (small : ∀ n l, 2 * |W n l| < prime) (h : ∀ a ∈ K.zeros, ∀ e, Ok e → prime ∣ a.val W e) : K.Zero W.weights := fun n l c e z he => by
  unfold bare at z; split_ifs at z with y; cases z
  obtain ⟨s, a, b⟩ := (Option.any_eq_true ..).1 y; unfold shape at a; split_ifs at a with k
  replace a := Option.map_eq_some_iff.1 a; obtain ⟨q, a, rfl⟩ := a; obtain ⟨a, c⟩ := Option.filter_eq_some_iff.1 a; cases of_decide_eq_true c
  obtain ⟨x, o, p⟩ := exists_env (vs := axes q.2) (l := vals e l) (List.nodup_iff_injective_get.2 fun a b c => Fin.ext (by simpa [axes] using congrArg Var.name c))
    (by rw [show tops (axes q.2) = q.2 from List.ext_getElem (by simp [tops, axes]) (by simp [tops, axes])]; exact vals_le he (of_decide_eq_true b))
  have := h _ (List.mem_map_of_mem (Array.mem_toList_iff.2 (Array.mem_of_getElem? a))) x o
  obtain ⟨⟨_, _, _⟩, _⟩ := q; cases k
  rw [Ex.val_add, Ex.val_leaf, Nemotron.vals_each, p] at this
  exact eq_of_small (y := 0) (by simpa) (small ..) (by simp)
theorem based (h : Based D W) (k : plainData D) : Based D (K.see W) := ⟨fun n l => by
  unfold see; cases c : K.cell n; · exact h.small n l
  unfold cell at c; split_ifs at c; have := List.all_eq_true.1 (Option.filter_eq_some_iff.1 c).2
  rename_i v _; rw [Option.elim, List.getD_eq_getElem?_getD, prime_val]; cases y : v[l.headD 0]?; · simp
  have := of_decide_eq_true (this _ (List.mem_of_getElem? y)); simp only [Option.getD]; omega, fun q m => see_eq _ (lacks_not (of_decide_eq_true (List.all_eq_true.1 k q m))) ▸ h.data q m⟩
theorem ex_val (z : K.Zero W.weights) {a} (c : ¬(K.ex a).has K.lacks) (he : Ok e) : (K.ex a).val W e = a.val (K.see W) e := by
  rw [← Ex.has_not see_eq _ e c, ex]; split; swap; · rfl
  refine Ex.put_val (fun n l c e y he => ?_) a he
  unfold value at y; cases b : K.bare n l <;> simp only [b, Option.orElse_eq_orElse, Option.orElse_none, Option.orElse_some] at y; swap; · exact Zero.puts (see_weights.symm ▸ z) n l c e (b.trans y) he
  obtain ⟨v, u, y⟩ := Option.bind_eq_some_iff.1 y; rw [see, u]
  split_ifs at y with k; · cases y; simp [k]
  split at y <;> cases y; rfl
theorem seen_at (z : K.Zero W.weights) (c : K.sound R) (he : Ok e) (h : (K.rules R).At W e) : R.At (K.see W) e := by
  simp only [sound, decide_eq_true_eq, List.all_eq_true, Option.all_eq_true] at c
  refine ⟨fun a m => ?_, fun q m k hk => ?_, fun q m => ?_⟩
  · rw [← ex_val z (c.1 a m) he]; by_cases y : K.ex a = .num 0; exacts [y ▸ dvd_zero _, h.zero _ (List.mem_filterMap.2 ⟨a, m, if_neg y⟩)]
  · by_cases y : K.lacks q.1.table; swap; · rw [Cell.bits, see_eq _ y]; exact h.bits q (List.mem_filter.2 ⟨m, by simpa using y⟩) k hk
    obtain ⟨v, y⟩ := Option.isSome_iff_exists.1 y; cases c.2.1 q m v y; simp [Cell.bits, see, y]
  by_cases y : K.lacks q.1
  · obtain ⟨v, y⟩ := Option.isSome_iff_exists.1 y; rw [see, y, Option.elim, List.getD_eq_getElem?_getD]
    refine c.2.2 q m v y _ ?_; generalize List.headD _ 0 = j; cases u : v[j]?; exacts [.head _, .tail _ (List.mem_of_getElem? u)]
  rw [see_eq _ y]; by_cases u : K.empty q.1 q.2.1 ∧ q.2.2.1 ≤ 0 ∧ 0 ≤ q.2.2.2
  · rw [z.puts _ _ 0 e (if_pos u.1) he]; exact u.2
  exact h.within q (List.mem_filter.2 ⟨m, decide_eq_true (not_or.2 ⟨y, u⟩)⟩)
theorem kept (z : K.Zero W.weights) (small : ∀ n l, 2 * |W n l| < prime) (c : K.whole R) (h : R.Hold W) : (K.rules R).Hold W := fun e he => by
  refine ⟨fun b m => ?_, fun q m => (h e he).bits q (List.mem_of_mem_filter m), fun q m => (h e he).within q (List.mem_of_mem_filter m)⟩
  replace m := List.mem_filterMap.1 m; obtain ⟨a, m, y⟩ := m; dsimp only at y; split_ifs at y with n; cases y
  by_cases t : K.touched a; swap; · rw [ex, if_neg t]; exact (h e he).zero a m
  rw [(of_decide_eq_true (List.all_eq_true.1 c a (List.mem_filter.2 ⟨m, t⟩))).resolve_left n, Ex.put_val (fun n l c e y he => ?_) _ he, Ex.put_val z.puts _ he]; · exact (h e he).zero a m
  split_ifs at y with k; cases y
  obtain ⟨x, u, v⟩ := List.mem_map.1 (List.mem_of_mem_filter k.2)
  have := (h e he).zero x (List.mem_of_mem_filter u); rw [← Ex.put_val z.puts _ he, v] at this
  exact eq_of_small (y := 0) (by simpa using this) (small ..) (by simp)
theorem lean_val (z : K.Zero W.weights) (a) (he : Ok e) : (K.lean a).val W e = a.val W e := by unfold lean; split; exacts [rfl, a.put_val z.puts he]
theorem once_seen (b : Based D W) (h : (K.once D R).Hold W) : R.Passes D W.weights := by
  unfold once at h; split_ifs at h with c; swap; · exact ⟨W, b, rfl, h⟩
  have c := of_decide_eq_true c
  exact ⟨K.see W, based b c.2.1, see_weights, fun e he => seen_at (zero_of b.small fun a m e he => (h e he).zero a (List.mem_append_left _ m)) c.2.2.1 he ⟨fun a m => (h e he).zero a (List.mem_append_right _ m), (h e he).bits, (h e he).within⟩⟩
theorem once_kept (s : K.zeros ⊆ R.zero) (b : Based D W) (h : R.Hold W) : (K.once D R).Hold W := by
  unfold once; split_ifs with c; swap; · exact h
  have k := kept (zero_of b.small fun a m e he => (h e he).zero a (s m)) b.small (of_decide_eq_true c).2.2.2 h
  exact fun e he => ⟨List.forall_mem_append.2 ⟨fun a m => (h e he).zero a (s m), (k e he).zero⟩, (k e he).bits, (k e he).within⟩
theorem tabs_one {l E} {F : Tensors → Prop} (z : ∀ w, F w → K.Zero w) (p : plainData E) (h : ∀ t ∈ l, t.One (D ++ E) F) : ∀ t ∈ K.tabs D l, t.One (D ++ E) F := by
  unfold tabs; split_ifs with c; · exact h
  refine List.forall_mem_map.2 fun t m => ?_; obtain ⟨m, n⟩ := List.mem_filter.1 m; split_ifs with k; swap; · exact h t m
  replace p : plainData (D ++ E) := List.all_append.trans (Bool.and_eq_true_iff.2 ⟨not_not.1 (not_or.1 c).2, p⟩)
  intro W W' e he b b' f same r r' j hj
  have w : W'.weights = W.weights := funext₂ fun _ _ => same _ fun m => nomatch k.2 _ m
  simpa only [Cell.bits, see_eq _ (of_decide_eq_true n)] using h t m (K.see W) (K.see W') e he (based b p) (based b' p) (see_weights.symm ▸ f) (fun n m => by unfold see; rw [same n m])
    (seen_at (z _ f) k.1 he r) (seen_at (w ▸ z _ f) k.1 he r') j hj
theorem promised_kept (z : K.Zero W.weights) (h : R.Hold W) : (K.promised R).Hold W := fun e he => by
  unfold promised; split; · exact h e he
  exact ⟨fun a m => by obtain ⟨b, k, rfl⟩ := List.mem_map.1 (List.mem_of_mem_filter m); exact lean_val z b he ▸ (h e he).zero b k, fun q m => (h e he).bits q (List.mem_of_mem_filter m), fun q m => (h e he).within q (List.mem_of_mem_filter m)⟩
variable {M : Body} {B : Batch}
theorem batch_kept (z : K.Zero W.weights) (b : Based D W) (h : (M.rules B).Hold W) : (K.batch M B).Hold W := by
  unfold batch; dsimp only; split_ifs with c; exacts [kept z b.small (of_decide_eq_true (of_decide_eq_true c).1).2.2.2 h, h]
/-- **A world for the rules that stay extends to one for all rules.** -/
theorem batch_seen {E} (z : K.Zero W.weights) (p : plainData E) (b : Based (M.data B ++ E) W) (h : (K.batch M B).Hold W) : ∃ U, (Based (M.data B ++ E) U ∧ U.weights = W.weights ∧ (M.rules B).Hold U) ∧
    (U embedded = W embedded ∧ U M.outName = W M.outName) ∧ ∀ i < M.probes, U (M.probedName i) = W (M.probedName i) ∧ ∀ e, Ok e → (M.cappedEx B i).val U e = (K.lean (M.cappedEx B i)).val W e := by
  unfold batch at h; dsimp only at h; split_ifs at h with c; swap; · exact ⟨W, ⟨b, rfl, h⟩, ⟨rfl, rfl⟩, fun i _ => ⟨rfl, fun e he => (lean_val z _ he).symm⟩⟩
  obtain ⟨t, n, k⟩ := of_decide_eq_true c; replace t := of_decide_eq_true t
  exact ⟨K.see W, ⟨based b (List.all_append.trans (Bool.and_eq_true_iff.2 ⟨t.2.1, p⟩)), see_weights, fun e he => seen_at z t.2.2.1 he (h e he)⟩, ⟨see_eq _ n.1, see_eq _ n.2⟩,
    fun i m => ⟨see_eq _ (k i m).1, fun e he => (lean_val (see_weights.symm ▸ z) _ he).symm.trans (Ex.has_not see_eq _ e (k i m).2)⟩⟩
theorem layout_plain (L) : plainData (B.layout L) := by unfold Batch.layout; split <;> simp [plainData]
end Cut
end KL.Spec
