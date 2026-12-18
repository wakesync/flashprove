-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/ReachBody.lean: a body on dealt slots, seen from the ends, which have whole requests spread over the cards (functions/menu/long_ends.py). -/
import KL.ReachMenu
namespace KL.Reach
open Finset Function Spec Nemotron Deal
/-- A request of 256 n spans has n chunks. -/
@[reducible] def dealOf (B : Batch) : Deal := ⟨B.spans / 256⟩
def whole (B : Batch) : Prop := @Deal.ok (dealOf B) ∧ B.cards = 1 ∧ B.packed = false ∧ B.spans % 256 = 0 ∧ B.spans / 256 * B.slots = 16
instance (B) : Decidable (whole B) := by unfold whole; infer_instance
@[simps] def otherSpan : Var := ⟨255, 204⟩
@[simps] def holder : Var := ⟨7, 205⟩
section
variable (B : Batch)
@[simps] def heldSpan : Var := ⟨B.spans / 8 - 1, 206⟩
@[simps] def asker : Var := ⟨B.slots - 1, 207⟩
@[simps] def along : Var := ⟨B.spans - 1, 208⟩
/-- For each span of the ends, by card, request and span: its number among the slots' spans. -/
def seatOf (k : ℕ) : ℕ := let _ := dealOf B; let own := B.spans / 8; let σ := own * (k / own / B.slots) + k % own; 256 * (2 * cardOf (k / own % B.slots) (σ / 256) + slotOf (σ / 256)) + σ % 256
def seating : Data := [(⟨.data, 0, "deal/seat"⟩, [4095, 4095], fun l => if l.getD 1 0 = seatOf B (l.headD 0) then 1 else 0)]
/-- 1 if span σ of request ρ lies in the span u of the slot (a, s). -/
def seat (ρ σ a s u : Var) : Ex := (Ex.tie (var σ) (radix [holder, heldSpan B]) * .leaf ⟨.data, 0, "deal/seat"⟩ [.on [holder, ρ, heldSpan B], .on [a, s, u]]).sums [holder, heldSpan B]
def spreadOut (x : Ex) : Ex := (seat B B.slot B.span other otherSlot otherSpan * x).sums [other, otherSlot, otherSpan]
def moved (n m : Nm) (c : Var) : Ex := .leaf n (tok B [c]) - spreadOut B (.leaf m [.on [other], .on [otherSlot], .on [otherSpan, pos], .on [c]])
def dealtName : Nm := ⟨.cell, 0, "dealt/embedded"⟩
def dealtOut (c : Var) : Ex := .leaf dealtName (tok room [c]) - (seat B (asker B) (along B) room.card room.slot room.span * .leaf embedded [.on [B.card], .on [asker B], .on [along B, pos], .on [c]]).sums [asker B, along B]
end
def aside : Var → Var := Equiv.swap room.card other ∘ Equiv.swap room.slot otherSlot ∘ Equiv.swap room.span otherSpan
def renamed : Nm → Nm := Equiv.swap embedded dealtName
def spreadName : Nm := ⟨.cell, 0, "head/spread"⟩
/-- Only Lean names these. -/
def viewName (i : ℕ) : Nm := ⟨.cell, i, "view/x"⟩
/-- M has the function, N the rules by the deal. -/
def spread (M : Body) (N : Deal → Body) : Body := { M with
  outName := spreadName, probedName := viewName
  cappedEx B i := spreadOut B ((((N (dealOf B)).cappedEx room i).as renamed).to aside)
  data B := (N (dealOf B)).data room ++ seating B
  tabs B := ((N (dealOf B)).tabs room).map (·.as renamed)
  rules B := .all [((N (dealOf B)).rules room).as renamed, {zero := dealtOut B M.channel :: moved B spreadName M.outName M.inputs :: (List.range M.probes).map fun i => moved B (viewName i) (M.probedName i) M.channel}] }
def spreadHonest (H : Deal → Body.Honest) : Body.Honest := { H ⟨2⟩ with keys := ["dealt/embedded", "head/spread", "view/x"] ++ (H ⟨2⟩).keys, promised B := ((H (dealOf B)).promised room).as renamed }

theorem val_to {s : Var → Var} (inj : Injective s) (top : ∀ v, (s v).top = v.top) {W} : ∀ (a : Ex) (e), (a.to s).val W e = a.val W (e ∘ s)
  | .num _, _ => rfl
  | .leaf n ixs, e => congrArg (W n) ((List.map_map ..).trans (List.map_congr_left fun x _ => by
    obtain vs | _ := x; swap; · rfl
    show (radix (vs.map s)).val e = (radix vs).val (e ∘ s)
    have k (l : List Var) : tops (l.map s) = tops l := by simp [tops, comp_def, top]
    clear * - k; induction vs <;> simp_all))
  | .tie a b, e => by simp [Ex.to, Aff.val, Aff.to, comp_def]
  | .add a b, e | .mul a b, e => by simp only [Ex.to, Ex.val, val_to inj top a, val_to inj top b]
  | .sum v a, e => by simp only [Ex.to, Ex.val, val_to inj top a, top, update_comp_eq_of_injective _ inj]
theorem aside_is : Injective aside ∧ (∀ v, (aside v).top = v.top) ∧ aside room.card = other ∧ aside room.slot = otherSlot ∧ aside room.span = otherSpan ∧ aside pos = pos := by
  have k {a b : Var} (h : a.top = b.top) (v) : (Equiv.swap a b v).top = v.top := by rw [Equiv.swap_apply_def]; split_ifs <;> simp_all
  exact ⟨(Equiv.injective _).comp ((Equiv.injective _).comp (Equiv.injective _)), fun v => (k (a := room.card) (b := other) rfl _).trans ((k (a := room.slot) (b := otherSlot) rfl _).trans (k (a := room.span) (b := otherSpan) rfl _)), by decide, by decide, by decide, by decide⟩
variable {B : Batch} {W : World} {e : Env} (hB : whole B)
include hB
theorem val_seat (hW : Based (seating B) W) (he : Ok e) {ρ σ a s u : Var} (t : ρ.top = B.slots - 1 ∧ σ.top = B.spans - 1 ∧ a.top = 7 ∧ s.top = 1 ∧ u.top = 255) (k : ∀ v ∈ [ρ, σ, a, s, u], v.name ≠ 205 ∧ v.name ≠ 206) :
    let _ := dealOf B; (seat B ρ σ a s u).val W e = if e a = cardOf (e ρ) (e σ / 256) ∧ e s = slotOf (e σ / 256) ∧ e u = e σ % 256 then 1 else 0 := by
  intro D
  obtain ⟨ok, -, -, h1, h2⟩ := hB
  have := he ρ; have := he σ; have := he a; have := he s; have := he u
  simp only [List.forall_mem_cons] at k
  have z : 0 < B.spans / 8 ∧ 8 * (B.spans / 8) = B.spans ∧ 0 < B.slots ∧ B.slots * (B.spans / 8) = 512 := by rcases ok with h | h | h | h <;> change B.spans / 256 = _ at h <;> rw [h] at h2 <;> rw [show B.spans / 8 = 32 * (B.spans / 256) by omega, h] <;> omega
  generalize hm : B.spans / 8 = m at z
  have d := Nat.div_add_mod (e σ) m; have l := Nat.mod_lt (e σ) z.1; have q : e σ / m < 8 := Nat.div_lt_of_lt_mul (by omega)
  have sl : slotOf (e σ / 256) ≤ 1 := by unfold slotOf; split <;> omega
  have x := hW.data _ (.head _) [m * (B.slots * (e σ / m) + e ρ) + e σ % m, 512 * e a + (256 * e s + e u)] (.cons (by
    have : m * (B.slots * (e σ / m) + e ρ + 1) ≤ m * (B.slots * 8) := Nat.mul_le_mul_left _ (by have := Nat.mul_le_mul_left B.slots (show e σ / m + 1 ≤ 8 from q); rw [mul_add] at this; omega)
    rw [← mul_assoc, mul_comm m B.slots, z.2.2.2, mul_add, mul_one] at this; omega) (.cons (by omega) .nil))
  simp only [seatOf, hm, List.headD_cons, List.getD_cons_succ, List.getD_cons_zero, Nat.mul_add_div z.1, Nat.div_eq_of_lt l, Nat.mul_add_mod, Nat.mod_eq_of_lt l, add_zero, Nat.mul_add_div z.2.2.1, Nat.div_eq_of_lt (show e ρ < B.slots by omega), Nat.mod_eq_of_lt (show e ρ < B.slots by omega), d] at x
  simp only [seat, Ex.sums_cons, Ex.sums_nil, Ex.val_sum, Ex.val_mul, Ex.val_tie]
  rw [sum_eq_single (e σ / m) (fun j _ y => sum_eq_zero fun i hi => ?_) (by simp; omega), sum_eq_single (e σ % m) (fun i hi y => ?_) (by simp [hm]; omega)]
  · simp [Ix.val, k, t, hm, Nat.sub_add_cancel z.1, Nat.sub_add_cancel z.2.2.1, d]
    rw [show B.slots * m * (e σ / m) + (m * e ρ + e σ % m) = m * (B.slots * (e σ / m) + e ρ) + e σ % m by ring, x]; exact if_congr (by omega) rfl rfl
  all_goals refine mul_eq_zero_of_left (if_neg fun w => y ?_) _; simp [k, hm, Nat.sub_add_cancel z.1] at w hi
  · rw [w, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
  · rw [w, Nat.mul_add_div z.1, Nat.div_eq_of_lt (by omega)]; rfl
theorem row_lt (he : Ok e) : let _ := dealOf B; (n * e B.slot < 16 ∧ row B e / 8192 < n) ∧ row B e / 8192 = e B.span / 256 ∧ row B e % 8192 = 32 * (e B.span % 256) + e pos := by
  obtain ⟨ok, -, -, h1, h2⟩ := hB; have a : _ ≤ B.slots - 1 := he B.slot; have : _ ≤ B.spans - 1 := he B.span; have : _ ≤ 31 := he pos
  show (B.spans / 256 * _ < _ ∧ _ < B.spans / 256) ∧ _
  rcases ok with h | h | h | h <;> change B.spans / 256 = _ at h <;> rw [h] at h2 ⊢ <;> unfold row <;> omega
/-- The place on the slots. -/
def there (B : Batch) (e : Env) : Env := let _ := dealOf B; update (update (update e other (cardOf (e B.slot) (e B.span / 256))) otherSlot (slotOf (e B.span / 256))) otherSpan (e B.span % 256)
theorem there_ok (he : Ok e) : Ok (there B e) := by
  let _ := dealOf B; have r := row_lt hB he; have z := seated (ρ := e B.slot) hB.1 (r.2.1 ▸ r.1.2)
  exact ((he.update (z.2.2.2 r.1.1)).update z.2.2.1).update (Nat.le_of_lt_succ (Nat.mod_lt _ (by omega)))
theorem val_spread (hW : Based (seating B) W) (he : Ok e) (x : Ex) : (spreadOut B x).val W e = x.val W (there B e) := by
  have a := there_ok hB he other; have b := there_ok hB he otherSlot; have c := there_ok hB he otherSpan
  simp only [spreadOut, Ex.sums_cons, Ex.sums_nil, Ex.val_sum, Ex.val_mul]
  rw [sum_congr rfl fun i hi => sum_congr rfl fun j hj => sum_congr rfl fun k hk => by
    rw [val_seat hB hW (((he.update (Nat.le_of_lt_succ (mem_range.1 hi))).update (Nat.le_of_lt_succ (mem_range.1 hj))).update (Nat.le_of_lt_succ (mem_range.1 hk))) ⟨rfl, rfl, rfl, rfl, rfl⟩ (by simp)]]
  simp [there] at a b c
  simp [ite_and, there, Nat.lt_succ_iff, a, b, c]
theorem val_moved (hW : Based (seating B) W) (he : Ok e) (n m : Nm) {c : Var} (hc : 4 ≤ c.name ∧ c.name < 200) : let _ := dealOf B; let j := row B e / 8192
    (moved B n m c).val W e = W n [e B.card, e B.slot, row B e, e c] - W m [cardOf (e B.slot) j, slotOf j, row B e % 8192, e c] := by
  have r := (row_lt hB he).2
  simp [moved, val_spread hB hW he, there, r, show c.name ≠ 200 by omega, show c.name ≠ 201 by omega, show c.name ≠ 204 by omega]
theorem request_in {a} (ha : a ≤ 7) : @request (dealOf B) a < B.slots := by
  have q := @request_lt (dealOf B) a hB.1 ha; obtain ⟨ok, -, -, -, h2⟩ := hB; change B.spans / 256 * _ < _ at q
  rcases ok with h | h | h | h <;> change B.spans / 256 = _ at h <;> rw [h] at h2 q <;> omega
theorem val_dealt (hW : Based (seating B) W) (he : Ok e) {c : Var} (hc : 4 ≤ c.name ∧ c.name < 200) : let _ := dealOf B
    (dealtOut B c).val W e = W dealtName [e room.card, e room.slot, row room e, e c] - W embedded [0, request (e room.card), clock e, e c] := by
  intro D
  have p := place he; have ok := hB.1; have a := request_lt ok p.1; have b := chunk_lt (a := e room.card) (s := e room.slot) ok; have st := Deal.seat (a := e room.card) ok p.2.1
  obtain ⟨-, h0, -, h1, h2⟩ := id hB; have : _ ≤ 255 := he room.span; have z : e B.card = 0 := by have := he B.card; simp [Batch.card, h0] at this ⊢; omega
  change B.spans / 256 * _ < _ at a; change (_ < B.spans / 256) ∧ _ at b
  simp only [dealtOut, Ex.val_sub, Ex.sums_cons, Ex.sums_nil, Ex.val_sum, Ex.val_mul]
  rw [sum_congr rfl fun i hi => sum_congr rfl fun j hj => by rw [val_seat hB hW ((he.update (Nat.le_of_lt_succ (mem_range.1 hi))).update (Nat.le_of_lt_succ (mem_range.1 hj))) ⟨rfl, rfl, rfl, rfl, rfl⟩ (by simp)],
    sum_eq_single (request (e room.card)) (fun i hi y => sum_eq_zero fun j hj => ?_) (fun n => absurd (mem_range.2 (by have := request_in hB p.1; simp; omega)) n),
    sum_eq_single (256 * chunk (e room.card) (e room.slot) + e room.span) (fun j hj y => ?_) (by simp; omega)]
  · simp [show c.name ≠ 207 by omega, show c.name ≠ 208 by omega, z, Nat.mul_add_div, Nat.div_eq_of_lt (Nat.lt_succ_of_le this), Nat.mod_eq_of_lt (Nat.lt_succ_of_le this), st, clock, time, row]; congr 3; ring_nf
  all_goals refine mul_eq_zero_of_left (if_neg fun w => y ?_) _; simp at w hj
  · have := (seated (ρ := request (e room.card)) (j := j / 256) ok (show _ < B.spans / 256 by omega)).2.1; rw [← w.1, ← w.2.1] at this; omega
  · rw [w.1, (seated (j := j / 256) ok (show _ < B.spans / 256 by omega)).1]
theorem there_at (he : Ok e) {n} (h : row B e < n) : let _ := dealOf B; let e' := there B e ∘ aside; let j := row B e / 8192
    At (e B.slot) n e' ∧ clock e' = row B e ∧ e' room.card = cardOf (e B.slot) j ∧ e' room.slot = slotOf j ∧ row room e' = row B e % 8192 := by
  intro D e' j
  obtain ⟨-, t, a1, a2, a3, a4⟩ := aside_is; have r := row_lt hB he; have z := seated (ρ := e B.slot) hB.1 r.1.2
  have k : e' room.card = cardOf (e B.slot) j ∧ e' room.slot = slotOf j ∧ row room e' = row B e % 8192 := by simp [e', j, row.eq_1 room, a1, a2, a3, a4, there, r.2]
  have c : clock e' = row B e := by rw [clock, k.1, k.2.1, k.2.2, time, z.2.1, Nat.div_add_mod]
  exact ⟨⟨fun v => t v ▸ there_ok hB he _, k.1 ▸ z.1, c ▸ h⟩, c, k⟩
omit hB
theorem small_eq {x y : ℤ} (h : prime ∣ x - y) (hx : 2 * |x| < prime) (hy : 2 * |y| < prime) : x = y := sub_eq_zero.1 (zero_of_small h (by have := abs_sub x y; omega))
theorem renamed_off {n : Nm} (h : n.kind ≠ .cell ∨ n.key ≠ "embedded" ∧ n.key ≠ "dealt/embedded") : renamed n = n := Equiv.swap_apply_of_ne_of_ne (by rintro rfl; simp [embedded] at h) (by rintro rfl; simp [dealtName] at h)
theorem weights_renamed : World.weights (W ∘ renamed) = W.weights := funext₂ fun _ _ => congrArg W (renamed_off (.inl nofun))
variable {M : Body} {N : Deal → Body}
/-- N has M's function, and names and axes are apart. -/
structure Alike (M : Body) (N : Body) : Prop where
  same : N = { M with cappedEx := N.cappedEx, data := N.data, tabs := N.tabs, rules := N.rules }
  data : ∀ q ∈ N.data room, q.1.kind = .data
  axes : (4 ≤ M.channel.name ∧ M.channel.name < 200) ∧ 4 ≤ M.inputs.name ∧ M.inputs.name < 200
  names : renamed M.outName = M.outName ∧ ∀ i, renamed (M.probedName i) = M.probedName i
theorem based_renamed {D D'} (k : ∀ q ∈ D, q.1.kind = .data) (h : Based (D ++ D') W) : Based D (W ∘ renamed) := (h.mono (List.subset_append_left ..)).as fun q m => renamed_off (.inl (by rw [k q m]; nofun))
include hB
/-- **The ends may take whole requests.** -/
theorem spread_forced (A : Alike M (N (dealOf B))) (h : @Deals (dealOf B) (N (dealOf B))) : (spread M N).Forced B := by
  let _ := dealOf B
  obtain ⟨h1, h2, h3⟩ := h; rw [A.same] at h1 h2 h3
  refine ⟨h1, List.forall_mem_map.2 fun t m W W' e he b b' f same k k' => h2 t m (W ∘ renamed) (W' ∘ renamed) e he (based_renamed A.data b) (based_renamed A.data b') (weights_renamed ▸ f)
    (fun n m => same _ fun c => m ((List.mem_map_of_injective (Equiv.injective _) (l := _ :: _)).1 c)) (Rules.at_as.1 k) (Rules.at_as.1 k'), fun W u e n he b f r hn hu => ?_⟩
  rw [row_eq]; intro t ht
  have hS := b.mono (List.subset_append_right ..); have z e he := (r.of_all (.tail _ (.head _)) e he).zero
  have c0 : e B.card = 0 := by have := he B.card; simp [Batch.card, hB.2.1] at this ⊢; omega
  obtain ⟨a, a1, a2, a3, a4⟩ := there_at hB he ht
  have all := h3 (W ∘ renamed) u _ n _ a (based_renamed A.data b) (weights_renamed ▸ f) (fun e he => Rules.at_as.1 (r.of_all (.head _) e he)) (.of fun e' x s k y H c hc => by
    have H' := H.update M.channel hc A.axes.1.1; have := z _ H'.ok _ (.head _); have q := y.request; have w := y.row
    rw [val_dealt hB hS H'.ok A.axes.1, clock, H'.card, H'.slot, H'.row, update_self] at this; rw [clock, H.card, H.slot, H.row] at w; rw [H.card] at q
    have v := hu _ w c hc; rw [c0, ← q] at v
    exact ⟨(small_eq this (b.small ..) (b.small ..)).trans v.1, v.2⟩)
  simp only [a1, a2, a3, a4] at all
  simp only [weights_renamed, comp, A.names, List.cons_append, List.nil_append] at all
  have mv {n m c j} (hc : 4 ≤ c.name ∧ c.name < 200) (hj : j ≤ c.top) (k : moved B n m c ∈ dealtOut B M.channel :: moved B spreadName M.outName M.inputs :: (List.range M.probes).map fun i => moved B (viewName i) (M.probedName i) M.channel) : W n [e B.card, e B.slot, t, j] = W m [cardOf (e B.slot) (t / 8192), slotOf (t / 8192), t % 8192, j] := by
    have := z _ (he.update hj) _ k
    rw [val_moved hB hS (he.update hj) _ _ hc, row_update (by omega) (by omega), update_self, update_other (by simp; omega), update_other (by simp; omega)] at this
    exact small_eq this (b.small ..) (b.small ..)
  exact ⟨fun c hc => (all.1 c hc).imp_left (mv A.axes.2 hc (.tail _ (.head _))).trans, fun c hc i hi => have y := all.2 c hc i hi
    ⟨(mv A.axes.1 hc (.tail _ (.tail _ (List.mem_map.2 ⟨i, List.mem_range.2 hi, rfl⟩)))).trans y.1, y.2.1, ((val_spread hB hS he _).trans ((val_to aside_is.1 aside_is.2.1 ..).trans (Ex.val_as ..))).trans y.2.2.1, y.2.2.2⟩⟩
theorem spread_total {H : Deal → Body.Honest} (A : Alike M (N (dealOf B))) (h : @Serves (dealOf B) (N (dealOf B)) (H (dealOf B))) (same : H (dealOf B) = { H ⟨2⟩ with promised := (H (dealOf B)).promised }) (most : M.most ≤ 2 ^ 26)
    (keys : (∀ k ∈ ["embedded", "dealt/embedded", "head/spread", "view/x"], k ∉ (H ⟨2⟩).keys) ∧ Keyed (H ⟨2⟩).keys M.outName ∧ ∀ i, Keyed (H ⟨2⟩).keys (M.probedName i)) : (spread M N).Total (spreadHonest H) B := by
  let _ := dealOf B
  obtain ⟨h1, h2, h3, h4⟩ := h; rw [A.same, same] at h1 h2 h3 h4
  refine ⟨h1, h2, fun w u v hu => ?_, fun w u t v _ _ => h4 w u t v⟩
  obtain ⟨V, small, fill⟩ := h3 w (u 0) v (hu 0)
  let back (m : Nm) (l : List ℕ) := V m [cardOf (l.getD 1 0) (l.getD 2 0 / 8192), slotOf (l.getD 2 0 / 8192), l.getD 2 0 % 8192, l.getD 3 0]
  simp only [List.forall_mem_cons] at keys
  refine ⟨fun n l => if n.key = "dealt/embedded" then u 0 (request (l.getD 0 0)) (time (l.getD 0 0) (l.getD 1 0) (l.getD 2 0)) (l.getD 3 0) else if n.key = "head/spread" then back M.outName l else if n.key = "view/x" then back (M.probedName n.layer) l else V n l,
    fun n l => ?_, fun W is b hw rows => ?_⟩
  · dsimp only; split_ifs <;> first | exact small .. | (have := hu 0 (request (l.getD 0 0)) (time (l.getD 0 0) (l.getD 1 0) (l.getD 2 0)) (l.getD 3 0); change _ ≤ (M.most : ℤ) at this; rw [prime_val]; omega)
  have old (n) (k : Keyed (H ⟨2⟩).keys n) : W n = V n ∧ renamed n = n := ⟨(is n ⟨k.1, List.mem_append_right _ k.2⟩).trans (funext fun l => by
    have o {s} (h : s ∉ (H ⟨2⟩).keys) : n.key ≠ s := fun x => h (x ▸ k.2)
    simp only [o keys.1.2.1, o keys.1.2.2.1, o keys.1.2.2.2.1, if_false]), renamed_off (.inr ⟨fun x => keys.1.1 (x ▸ k.2), fun x => keys.1.2.1 (x ▸ k.2)⟩)⟩
  have d (l) : W dealtName l = _ := (congrFun (is dealtName ⟨rfl, .head _⟩) l).trans (if_pos rfl)
  have hS := b.mono (List.subset_append_right ..)
  obtain ⟨x, y⟩ := fill (W ∘ renamed) (fun n k => (congrArg W (old n k).2).trans (old n k).1) (based_renamed A.data b) (weights_renamed.trans hw) fun a _ s _ r _ c _ => d _
  refine ⟨.all (List.forall_mem_cons.2 ⟨fun e he => Rules.at_as.2 (x e he), List.forall_mem_singleton.2 fun e he => ⟨List.forall_mem_cons.2 ⟨?_, List.forall_mem_cons.2 ⟨?_, List.forall_mem_map.2 fun i _ => ?_⟩⟩, nofun, nofun⟩⟩), fun e he => Rules.at_as.2 (y e he)⟩
  · have l := (clock_lt hB.1 he).1; obtain ⟨-, h0, -, h1, h2⟩ := id hB
    change _ < 8192 * (B.spans / 256) at l
    rw [val_dealt hB hS he A.axes.1, d, rows 0 (by omega) _ (request_in hB (place he).1) (clock e) (by omega) (e M.channel) (he _)]; simp [clock]
  · rw [val_moved hB hS he _ _ A.axes.2, is spreadName ⟨rfl, by simp [spreadHonest, spreadName]⟩, (old _ keys.2.1).1]; simp [spreadName, back]
  · rw [val_moved hB hS he _ _ A.axes.1, is (viewName i) ⟨rfl, by simp [spreadHonest, viewName]⟩, (old _ (keys.2.2 i)).1]; simp [viewName, back]
end KL.Reach
