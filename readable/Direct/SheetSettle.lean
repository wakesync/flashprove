-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The page Sheet: what a commitment settles, and the weights on a sheet. -/
import Direct.SheetFrame
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical
namespace Readable.Direct
open KL Finset
variable [Setting] {μ : Meanings} {o : Oracles.V} {s : State} {sheet : Sheet}
local notation "c" => cardCount
variable {y : SheetState.V} {α β : Type}
theorem sum_partition (l : List α) (p) (g : α → F) : (l.map g).sum = ((l.partition p).1.map g).sum + ((l.partition p).2.map g).sum := by
  rw [List.partition_eq_filter_filter, ← List.sum_append, ← List.map_append]; exact ((List.filter_append_perm p l).map g).sum_eq.symm
theorem sum_map_sub (l : List α) (f g : α → F) : (l.map fun a => f a - g a).sum = (l.map f).sum - (l.map g).sum := by
  induction l <;> simp [*]; ring
theorem mem_partition {l : List α} {p x} : (x ∈ (l.partition p).1 ↔ x ∈ l ∧ p x) ∧ (x ∈ (l.partition p).2 ↔ x ∈ l ∧ ¬ p x) := by simp
def settledStack (key : ℕ) (z : Stack.V) : Stack.V := let q := z.promised.partition (·.2.1.key = key)
  { z with promised := q.2, valued := z.valued ++ q.1.map fun x => (x.1, x.2.1) }
def settled (key : ℕ) (o : Oracles.V) : Oracles.V := let q := o.promised.partition (·.values.key = key)
  { o with promised := q.2, valued := o.valued ++ q.1, stack := (o.stack.toList.map (settledStack key)).toArray }
/-- The meanings of a committed sheet and of the arrays that its cards share. -/
def Meant [Decoding] (μ : Meanings) (y : SheetState.V) : Prop := μ y.all.key = y.value ∧ ∀ q ∈ y.dealt, let n := q.1.shape[1]!
  μ q.2.key = fun l => if l.Forall₂ (· < ·) [c * n] then q.1.at μ 1 [l[0]! / n, l[0]! % n] else 0
theorem meant_exists [Decoding] (apart : (keys y).Nodup) (own : ∀ q ∈ y.dealt, q.1.key = y.all.key) :
    ∃ μ', Meant μ' y ∧ ∀ k ∉ keys y, μ' k = μ k := by
  obtain ⟨a, b⟩ := List.nodup_cons.1 apart
  refine ⟨fun k => if k = y.all.key then y.value else if h : ∃ q ∈ y.dealt, q.2.key = k then let n := h.choose.1.shape[1]!
    fun l => if l.Forall₂ (· < ·) [c * n] then h.choose.1.entry (y.value · ^ 1) [l[0]! / n, l[0]! % n] else 0 else μ k,
    ⟨if_pos rfl, fun q m => ?_⟩, fun k m => ?_⟩
  · have h : ∃ q' ∈ y.dealt, q'.2.key = q.2.key := ⟨q, m, rfl⟩
    simp only [if_neg fun e : q.2.key = y.all.key => a (List.mem_map.2 ⟨q, m, e⟩), dif_pos h, SecretV.at, own q m, if_true,
      List.inj_on_of_nodup_map b h.choose_spec.1 m h.choose_spec.2]
  · simp only [keys, List.mem_cons, List.mem_map, not_or] at m; simp only [if_neg m.1, dif_neg m.2]
theorem settled_fine [Decoding] {key} (h : o.Fine μ s) (m : s.Fixed key) : (settled key o).Fine μ s := by
  have sub x (u : x ∈ (settled key o).promised ++ (settled key o).valued) : x ∈ o.promised ++ o.valued := by simp [settled] at u ⊢; tauto
  have each {p : Stack.V → Prop} (a : ∀ z ∈ o.stack, p (settledStack key z)) : ∀ z ∈ (settled key o).stack, p z := by simpa [settled] using a
  refine { h with openings := ⟨fun x u => h.openings.1 x ?_, fun x u => h.openings.2.1 x (sub x u), fun x u => ?_, h.openings.2.2.2⟩
                  stack := ⟨each fun z u => ⟨?_, (h.stack.1 z u).2⟩, h.stack.2⟩
                  named := ⟨fun x u => h.named.1 x (mem_partition.2.1 u).1, each fun z u q v => h.named.2 z u q (mem_partition.2.1 v).1⟩ }
  · exact List.mem_append.2 ((List.mem_append.1 u).imp_left (sub x))
  · have := h.openings.2.2.1 x; simp [settled] at u this; rcases u with u | ⟨-, rfl⟩ | u <;> simp [*]
  · have g := (h.stack.1 z u).1
    refine { g with values := ⟨fun x v => ?_, fun q v => g.values.2 q (mem_partition.2.1 v).1⟩, live := fun l => (g.live l).imp_right fun a b => a (b.imp_right ?_) }
    · simp only [settledStack, List.map_append, List.mem_append, List.map_map, List.mem_map, mem_partition] at v
      rcases v with (v | ⟨q, ⟨a, b⟩, rfl⟩) | v
      exacts [g.values.1 x (by simp [v]), ⟨(g.values.2 q a).1, (g.values.2 q a).2, (of_decide_eq_true b).symm ▸ m⟩, g.values.1 x (by simp [v])]
    · exact mt fun e => by simp_all [settledStack]
theorem settled_owes [Decoding] {key} (h : (settled key o).Owes μ s) : o.Owes μ s :=
  ⟨fun x u => h.valued x (by simp [settled] at u ⊢; tauto), fun z u =>
    (h.stack (settledStack key z) (by simpa [settled] using ⟨z, u, rfl⟩)).imp_left fun a q v => a q (List.mem_append_left _ v), h.bounded⟩
/-- The terms that move to the rows' values. -/
def moved (key : ℕ) (o : Oracles.V) (μ : Meanings) : F :=
  ((o.promised.partition (·.values.key = key)).1.map fun x => (x.onRows.map fun q =>
    ∑ card ∈ range c, ∑ row ∈ range q.1, q.2 row * x.onCard card * x.values.at μ 1 [card, row]).sum).sum +
  (o.stack.toList.map fun z => ((z.promised.partition (·.2.1.key = key)).1.map fun q =>
    ∑ card ∈ range c, ∑ row ∈ range q.1.rows, q.2.2 [q.1.rows * card + row] * q.2.1.at μ 1 [card, row]).sum).sum
theorem settled_worth [Decoding] {key μ₀ s₀} (fine : o.Fine μ₀ s₀) (h : (settled key o).Owes μ s) :
    (settled key o).worth μ + moved key o μ = o.worth μ := by
  have a : ((settled key o).rowClaims.map fun x => x.worth (settled key o).stack[x.place.1]!) = o.rowClaims.map fun x => x.worth o.stack[x.place.1]! :=
    List.map_congr_left fun x _ => by by_cases e : x.place.1 < o.stack.size <;> simp [settled, e]; rfl
  have b : ((settled key o).tileClaims.map fun x => x.worth (stackRows (settled key o).stack[x.place.1]!)) = o.tileClaims.map fun x => x.worth (stackRows o.stack[x.place.1]!) :=
    List.map_congr_left fun x _ => by by_cases e : x.place.1 < o.stack.size <;> simp [settled, e]; rfl
  rw [Oracles.V.worth, Oracles.V.worth, a, b, moved, sum_partition o.promised (·.values.key = key),
    List.map_congr_left (l := (o.promised.partition _).1) (g := (·.worth)) fun x u => ?_,
    List.map_congr_left (l := o.stack.toList) (g := fun z => z.worth - (settledStack key z).worth) fun z u => ?_]
  · simp only [settled, List.map_map, Function.comp_def, sum_map_sub]; ring
  · rw [Stack.V.worth, sum_partition z.promised (·.2.1.key = key), List.map_congr_left fun q v => sum_congr rfl fun card a => sum_congr rfl fun row b =>
      congrArg _ ((h.stack (settledStack key z) (by simpa [settled] using ⟨z, by simpa using u, rfl⟩)).1 (q.1, q.2.1)
        (List.mem_append_right _ (List.mem_map_of_mem v)) card (mem_range.1 a) row (mem_range.1 b))]
    exact eq_sub_of_add_eq (add_left_comm ..)
  · refine congrArg _ (List.map_congr_left fun q v => sum_comm.trans (sum_congr rfl fun row b => ?_))
    have := h.valued x (List.mem_append_left _ (List.mem_append_right _ u)) row
      ((mem_range.1 b).trans_le ((fine.openings.1 x (by simp [(mem_partition.1.1 u).1])).rows q v))
    rw [sub_eq_zero.1 this, mul_sum]; simp only [mul_assoc]
variable [Judge]
/-- Loops of steps of P inside O. -/
theorem wp_forGainsO {σ} {o : σ} {l : List α} {f : α → PUnit → StateT σ V (ForInStep PUnit)} (δ : α → Meanings → F) (fine : s.Fine)
    (h : ∀ a ∈ l, ∀ s : State, s.Fine → wp (f a ()) (o, s) fun b p => b = .yield () ∧ p.1 = o ∧ Gains s p.2 (δ a)) :
    wp (forIn l () f) (o, s) fun _ p => p.1 = o ∧ Gains s p.2 fun μ => (l.map (δ · μ)).sum := by
  refine wp_for (fun done (p : σ × State) => p.1 = o ∧ Gains s p.2 fun μ => (done.map (δ · μ)).sum) ⟨rfl, .refl fine⟩ ?_
  rintro done a rest ⟨_, s'⟩ e ⟨rfl, g⟩
  exact wp_mono (h a (by simp [e]) s' g.fine) fun _ _ q => ⟨q.1, q.2.1, (g.trans q.2.2).congr (by simp)⟩
theorem wp_mapGainsO {σ} {o : σ} {l : List α} {f : α → StateT σ V β} (out : α → β) (δ : α → Meanings → F) (fine : s.Fine)
    (h : ∀ a ∈ l, ∀ s : State, s.Fine → wp (f a) (o, s) fun b p => b = out a ∧ p.1 = o ∧ Gains s p.2 (δ a)) :
    wp (l.mapM f) (o, s) fun bs p => bs = l.map out ∧ p.1 = o ∧ Gains s p.2 fun μ => (l.map (δ · μ)).sum := by
  refine wp_mapM (fun done bs (p : σ × State) => bs = done.map out ∧ p.1 = o ∧ Gains s p.2 fun μ => (done.map (δ · μ)).sum) ⟨rfl, rfl, .refl fine⟩ ?_
  rintro done a rest _ ⟨_, s'⟩ e ⟨rfl, rfl, g⟩
  exact wp_mono (h a (by simp [e]) s' g.fine) fun _ _ q => ⟨by simp [q.1], q.2.1, (g.trans q.2.2).congr (by simp)⟩
/-- The sheet y has become f y, with its oracle. -/
theorem wp_settle [Decoding] {f : SheetState.V → SheetState.V} (h₀ : o.Fine μ s) (m : o.sheets[sheet.number]? = some y)
    (same : ∀ y, (f y).all = y.all ∧ (f y).maskedWeights = y.maskedWeights ∧ (f y).grain = y.grain) (dealt : (f y).dealt = y.dealt) :
    let o₁ := { o with sheets := o.sheets.modify sheet.number f }
    wp (Sheet.settle.V sheet) (o₁, s) fun _ p => p.1 = settled y.all.key o₁ ∧ (∀ k, k ∈ p.2.pending ↔ k ∈ s.pending ∧ k ∉ keys y) ∧
      (∀ k ∈ keys y, k ∈ s.pending ∧ p.2.Fixed k) ∧ (∀ μ, p.2.worth μ = s.worth μ + moved y.all.key o μ) ∧
      ∀ [Decoding] μ μ', o.Fine μ s → (∀ k ∉ keys y, μ' k = μ k) → Meant μ' (f y) → (f y).answered.Fine → (f y).oracle.rows ≠ 0 →
        (if (f y).last then (f y).oracle.code.length = (f y).size ∧ 3 * c ≤ (f y).oracle.rows ∧ (f y).oracle.code.points = 2
          else (f y).oracle.code.length = c * (f y).columns ∧ (f y).size = (f y).oracle.rows * (f y).columns) →
        Stays μ s μ' p.2 ∧ o.Later μ s μ' p.1 p.2 ∧ p.1.Fine μ' p.2 ∧
          (p.1.Owes μ' p.2 → o.Owes μ s ∧ p.2.worth μ' + p.1.worth μ' = s.worth μ + o.worth μ) := by
  intro o₁; unfold Sheet.settle.V; refine wp_bind (wp_state_of fun y' m' _ => ?_)
  obtain rfl : f y = y' := Option.some.inj ((modified m f).symm.trans m')
  rw [(same y).1, dealt]
  wp_use wp_for (fun done p => p.1 = o₁ ∧ p.2.Fine ∧ p.2.count = s.count ∧ (∀ μ, p.2.worth μ = s.worth μ) ∧
    (∀ k, k ∈ p.2.pending ↔ k ∈ s.pending ∧ k ∉ done.map SecretV.key) ∧ ∀ k ∈ done.map SecretV.key, k ∈ s.pending) ⟨rfl, h₀.state.1, rfl, fun _ => rfl, by simp, nofun⟩ ?_
  · rintro done x rest ⟨_, t⟩ - ⟨rfl, a, b, d, e, g⟩; wp_use wp_fix a
    rintro _ t' ⟨a', d', u, b', e'⟩
    exact wp_pure ⟨rfl, rfl, a', b'.trans b, fun μ => (d' μ).2.trans (d μ), fun k => by simp [e', e, and_assoc], by simpa [or_imp, forall_and] using ⟨by simpa using g, ((e _).1 u).1⟩⟩
  rintro _ ⟨_, t⟩ ⟨rfl, fine, count, worth, pending, was⟩
  rw [show List.map SecretV.key _ = keys y by simp] at pending was
  wp_use wp_forGainsO _ fine fun x u s fine => wp_then (wp_forGainsO _ fine fun q _ s fine => wp_bind (wp_lift (wp_mono (wp_claim fine ?_)
    fun _ _ g => wp_pure ⟨rfl, rfl, g.1⟩))) fun _ _ g => wp_pure ⟨rfl, g⟩
  · have := (h₀.openings.1 x (by simp [show x ∈ o.promised from (mem_partition.1.1 u).1])).values.1.linear; unfold SecretV.Linear at this; linear
  rintro _ ⟨_, t'⟩ ⟨rfl, g⟩
  wp_use wp_mapGainsO (settledStack y.all.key) _ g.fine fun z u s fine => wp_then (wp_forGainsO _ fine fun q v s fine =>
    wp_bind (wp_lift (wp_mono (wp_claim fine ?_) fun _ _ g => wp_pure ⟨rfl, rfl, g.1⟩))) fun _ _ g => wp_pure ⟨rfl, g⟩
  · have := ((h₀.stack.1 z (by simpa using u)).1.values.2 q (mem_partition.1.1 v).1).1.linear; unfold SecretV.Linear at this; linear
  rintro _ ⟨_, s'⟩ ⟨rfl, rfl, g'⟩; wp_step
  have G := g.trans g'; have named := keys_named (h₀.sheets.1 y (Array.mem_of_getElem? m))
  have now k (u : k ∈ keys y) : s'.Fixed k := G.keeps k ⟨count ▸ (named k u).2, fun v => ((pending k).1 v).2 u⟩
  have keeps k (u : s.Fixed k) : s'.Fixed k := G.keeps k ⟨count ▸ u.1, fun v => u.2 ((pending k).1 v).1⟩
  have gain μ : s'.worth μ = s.worth μ + moved y.all.key o μ := (G.worth μ).trans (congrArg (· + _) (worth μ))
  refine ⟨rfl, G.pending ▸ pending, fun k u => ⟨was k u, now k u⟩, gain, fun μ μ' h old meant a b d => ?_⟩
  have kept : Keeps μ s μ' s' := fun k u => ⟨keeps k u, old k fun v => u.2 (was k v)⟩
  have K : Stays μ s μ' s' := ⟨count_le h keeps, fun k _ => kept k⟩
  have u := h.sheets.1 y (Array.mem_of_getElem? m)
  have one : o₁.Fine μ' s' := K.modify h G.fine (fun k v => (h.pending k ((pending k).1 (G.pending ▸ v)).1).imp_right K.named) m
    ⟨(same y).1 ▸ ⟨u.all.1, u.all.2.1, u.all.2.2.1, K.named u.all.2.2.2⟩, fun q v => by
      obtain ⟨a, b, d, e, i, n, j, l, -⟩ := u.dealt q (dealt ▸ v)
      exact ⟨a, (same y).1 ▸ b, d, e, K.named i, n, j, l, fun _ => ⟨now _ (.tail _ (List.mem_map.2 ⟨q, dealt ▸ v, rfl⟩)), by simpa [j] using meant.2 q v⟩⟩,
      fun _ => (same y).1 ▸ now _ (.head _), fun _ => ⟨a, b, meant.1, d⟩⟩
    (fun k a b v => ⟨a, fun w => v.2 (G.pending ▸ (pending k).2 ⟨w, b⟩)⟩) (fun v => absurd (was _ (.head _)) v.2)
    (by rw [keys, (same y).1, dealt]; exact ⟨keys_nodup h m, fun _ => .inl⟩)
  refine ⟨K, later_trans (later_modify (o' := o₁) kept (fun k v => old k fun w => Nat.not_odd_iff_even.2 (named k w).1 v) ⟨_, f, rfl, same⟩)
    ⟨.refl, fun _ _ => rfl, by simp [Function.comp_def, settledStack, o₁, ← Array.toList_inj], fun _ => rfl, fun _ y v => ⟨y, v, rfl, rfl, rfl⟩⟩,
    settled_fine one (now _ (.head _)), fun v => ⟨K.owes h (Iff.mp owes_of (settled_owes v)), ?_⟩⟩
  rw [gain, h.state.1.worth kept, ← K.worth h, add_assoc, add_comm (moved ..)]; exact congrArg _ (settled_worth one v)
theorem exact_weights : Exact (Sheet.weights.V sheet) o s 0
    (fun W μ => ∑ card ∈ range c, ∑ i ∈ range o.sheets[sheet.number]!.size, W [card, i] * μ (key o sheet) [card, i])
    fun W o' s' => W.shape = [c, o.sheets[sheet.number]!.size] ∧ s.Fixed (key o sheet) ∧ sheet.number < o.sheets.size ∧
      (s'.pending = s.pending ∧ o.lasting.all (·.sheet ≠ sheet.number)) ∧ o' = { o with
                    sheets := o.sheets.modify sheet.number ({ · with dealt := [] }), pool := o.pool.filter (·.sheet.number ≠ sheet.number)
                    spare := o.spare.filter (·.sheet.number ≠ sheet.number) } := by
  intro D μ₀ h₀; unfold Sheet.weights.V key; refine wp_bind (wp_state_of fun y m e => ?_); rw [e]
  have u₀ := h₀.sheets.1 y (Array.mem_of_getElem? m)
  wp_steps; rename_i free
  refine wp_mono (wp_fixed h₀.state.1) ?_; rintro _ t ⟨g, now⟩
  have was : s.Fixed y.all.key := ⟨u₀.all.2.2.2, g.pending ▸ now.2⟩
  wp_use wp_for (fun _ p => p.1 = o ∧ ∃ δ, Gains s p.2 δ ∧ ∀ [Decoding] μ, y.Fine μ s → δ μ = 0) ⟨rfl, _, g, fun _ _ => rfl⟩ ?_
  · rintro done q rest ⟨_, t⟩ cut ⟨rfl, δ, g, zero⟩
    have v : q ∈ y.dealt := by simp [cut]
    wp_use wp_weightsOn g.fine; rintro W t' ⟨shape, g', -, all⟩; wp_steps; rename_i w _ hw
    refine wp_mono (wp_claim g'.fine (by have := (u₀.dealt q v).1.linear; unfold SecretV.Linear at this; linear)) ?_
    refine fun _ _ g'' => wp_pure ⟨rfl, rfl, _, (g.trans g').trans g''.1, fun μ u => ?_⟩
    obtain ⟨-, -, -, -, -, n, a, b, d⟩ := u.dealt q v
    rw [b] at all shape
    simp +zetaDelta only [Pi.add_apply, zero μ u, pow_one, (d was).2, all, a, overAll_cons, overAll_nil, sum_range_mul, zero_add, neg_add_eq_zero]
    refine sum_congr rfl fun i hi => sum_congr rfl fun j hj => ?_
    have hi := mem_range.1 hi; have hj : j < n := mem_range.1 hj
    rw [hw _ (by rw [shape]; simp; nlinarith)]
    simp [Nat.mul_add_div (show 0 < n by omega), Nat.div_eq_of_lt hj, Nat.mod_eq_of_lt hj]
  rintro _ ⟨_, t⟩ ⟨rfl, δ, g, zero⟩; wp_step; refine wp_change ?_
  wp_use wp_weightsOn g.fine; rintro W s' ⟨shape, g', -, all⟩; wp_steps; rename_i w ws hw; intro _ μ h
  have G := g.trans g'; obtain ⟨h', later⟩ := fine_gains h G
  have u := h.sheets.1 y (Array.mem_of_getElem? m); have u' := h'.sheets.1 y (Array.mem_of_getElem? m)
  refine ⟨later_trans later (later_modify .refl (fun _ _ => rfl)),
    { Stays.refl.modify (f := ({ · with dealt := [] })) h' G.fine h'.pending m { u' with dealt := nofun } (fun _ _ _ => id) (fun _ => ⟨rfl, rfl, rfl⟩)
      (by simp) with pools := fun x v => h.pools x ?_ }, ⟨ws.trans shape, was, (Array.getElem?_eq_some_iff.1 m).1, ⟨G.pending, free⟩, rfl⟩,
    fun r => .trans (and_congr .rfl owes_of) ((holds_gains h G).trans (iff_of_eq (congrArg _ ?_)))⟩
  · simp at v ⊢; tauto
  · have e : (fun l => μ y.all.key l ^ 1) = fun l => if List.Forall₂ (· < ·) l [c, y.size] then μ y.all.key l else 0 := by
      funext l; rw [(u.committed was).2.2.1, SheetState.V.value]; split <;> simp [*]
    simp only [Pi.add_apply, zero μ u, e, all, overAll_cons, overAll_nil, add_zero, zero_add, Pi.zero_apply, add_assoc, add_eq_left, add_neg_eq_zero]
    exact sum_congr rfl fun i hi => sum_congr rfl fun j hj => by rw [hw _ (by simpa [shape] using ⟨mem_range.1 hi, mem_range.1 hj⟩)]
end Readable.Direct
