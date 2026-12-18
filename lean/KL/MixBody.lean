-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/MixBody.lean: the frame with all kinds pays a body's debts, if its further kinds pay theirs. -/
import KL.MixHeads
import KL.MixGated
set_option exponentiation.threshold 900
namespace KL.Bf16.Mix
open Finset Function Spec Ends Nemotron Dy
open Ints (Here)
variable {K : Plan} {B : Batch} {S : Starts} {W L : World} {T : Tensors} {w : Layer} {i a s o τ : ℕ} {x : Dy} {X : ℕ → ℕ → ℚ} {ps : List Part} {e : Env} {nb ne na : ℕ} {q : Manner} {sb : Bool}

theorem further_val {t d} (h : ∀ P ∈ ps, (P.updateEx B i x).val L e = P.update w X t d) : (furtherEx B i x ps).val L e = further w ps X t d := by
  unfold furtherEx further; induction ps with
  | nil => exact val_zero
  | cons P _ ih => rw [List.forall_mem_cons] at h; simp only [List.map_cons, List.foldr_cons, val_add, List.sum_cons, h.1, ih h.2]
theorem further_point {n} (h : ∀ P ∈ ps, (P.updateEx B i x).point ≤ n) : (furtherEx B i x ps).point ≤ n := by
  unfold furtherEx; induction ps with
  | nil => exact Nat.zero_le _
  | cons P _ ih => rw [List.forall_mem_cons] at h; exact max_le h.1 (ih h.2)
theorem further_le {t d} (h : ∀ P ∈ ps, |P.update w X t d| ≤ 2 ^ 272) : |further w ps X t d| ≤ ps.length * 2 ^ 272 := by
  unfold further; induction ps with
  | nil => simp
  | cons P _ ih => rw [List.forall_mem_cons] at h; rw [List.map_cons, List.sum_cons]; exact (add_le h.1 (ih h.2)).trans_eq (by simp only [List.length_cons]; push_cast; ring)
theorem fill_parts {Q : Part → World → Prop} : ∀ {ps : List Part}, (∀ P ∈ ps, FillAt i P.tags (Q P)) → FillAt i (ps.flatMap (·.tags)) (∀ P ∈ ps, Q P ·)
  | [], _ => fun _ => (Fills.none fun _ => nofun).fill
  | _ :: _, h => ((h _ (.head _)).and (fill_parts fun P m => h P (.tail _ m))).imp fun W => (List.forall_mem_cons (p := (Q · W))).2
namespace Plan
abbrev frame (K : Plan) (B : Batch) (nb ne na : ℕ) (q : Manner) (st : Bool) : Bf16.Whole := ⟨K.Z, B, nb, ne, na, q, st⟩
/-- The worlds of a layer. -/
structure Stage [Reach] (K : Plan) (B : Batch) (S : Starts) (W L : World) (i : ℕ) (w : Layer) : Prop extends Set K.Z B S W L i w where
  woken : Woken K.Z i L w
  ground : ∀ P ∈ K.parts, ∀ norm given x, (normRules K.Z B i norm given x).Hold L → P.Ground K.Z B norm given S W L i w x
variable (h : K.Forced B)
include h
theorem fits (F : K.core.Format (K.frame B nb ne na q sb) T) (hi : i < K.Z.layers) (same : ∀ q ∈ (K.shapes i), ∀ e, Ok e → w q.1 (vals e q.2) = numbers T i q.1 (vals e q.2)) :
    (∀ e, Ok e → w "awake" [e K.Z.head] = 0 ∨ w "awake" [e K.Z.head] = 1) ∧ ∀ P ∈ K.parts, P.Fit w := by
  have sets (q) (m : q ∈ K.bits i :: K.parts.flatMap (·.sets i)) := F.1 q (List.mem_append_right _ (List.mem_flatMap.2 ⟨i, List.mem_range.2 hi, m⟩))
  refine ⟨fun e he => ?_, fun P m => ((List.mem_append.1 m).elim (h.2.1 P · |>.fits) (h.2.2 P · |>.fits)) T i w (fun q k => sets q (.tail _ (List.mem_flatMap.2 ⟨P, m, k⟩)))
    (F.2.imp fun _ k => ⟨⟨k.1.1, nofun⟩, k.2.1, (k.2.2.of_all (.tail _ (.head _))).of_all (List.mem_flatMap.2 ⟨i, List.mem_range.2 hi, .tail _ (List.mem_map_of_mem (f := (·.once i)) m)⟩)⟩) fun q k => same q (List.mem_append_right _ (.tail _ (List.mem_flatMap.2 ⟨P, m, k⟩)))⟩
  have := (sets _ (.head _)).bit he ⟨rfl, rfl, rfl⟩; have u := same _ (List.mem_append_right _ (.head _)) e he
  simp only [bits, vals_each, List.map] at this u; rw [u, numbers_eq]; rcases this with c | c <;> rw [c] <;> norm_num
theorem stage (hB : B.broad) (hS : B.admits S) (D : Based (K.core.data B ++ B.layout S) W) (b : Beside (K.core.long B) W L) (F : K.core.Format (K.frame B nb ne na q sb) W.weights) (hi : i < K.Z.layers) (sp : (spelledOut i (K.shapes i)).Hold L)
    (same : ∀ q ∈ (K.shapes i), ∀ e, Ok e → w q.1 (vals e q.2) = numbers W.weights i q.1 (vals e q.2)) : @Stage B.reach K B S W L i w := letI := B.reach
  have all q m e he := (spelled_out b sp q m e he).trans (same q m e he).symm; have f := fits h F hi same; have D' := (Model.based_append D).1
  have C : Set K.Z B S W L i w := ⟨⟨hB.tiled, (Model.based_append D').1, ⟨(Model.based_append D).2, hS⟩, b.same⟩, h.1, ⟨b.same, fun q m => b.data q (List.mem_append_left _ m)⟩, fun q m => all q (List.mem_append_left _ m)⟩
  ⟨C, fun e he => ⟨by simpa using all _ (List.mem_append_right _ (.head _)) e he, f.1 e he⟩, fun P m _ _ _ n => ⟨C, D'.mono fun _ k => List.mem_append_right _ (List.mem_flatMap.2 ⟨P, m, k⟩),
    ⟨b.same, fun q k => b.data q (List.mem_append_right _ (List.mem_flatMap.2 ⟨P, m, k⟩))⟩, f.2 P m, fun q k => all q (List.mem_append_right _ (.tail _ (List.mem_flatMap.2 ⟨P, m, k⟩))), n⟩⟩
section
variable [Reach] (C : K.Stage B S W L i w) (st : B.start S a s (o + τ) = o)
include C st
theorem middle_sum (R : ∀ R ∈ headRules K.Z B i (streamEx K.Z B i), R.Hold L) (R' : ∀ P ∈ K.mixers, (P.rules B i (streamEx K.Z B i)).Hold L) (hx : ∀ r ≤ τ, ∀ e, Here B a s (o + r) e → (streamEx K.Z B i).val L e = X r (e K.Z.d))
    (H : Here B a s (o + τ) e) : (K.middleSum B i).val L e = X τ (e K.Z.d) + (attended K.Z w X τ (e K.Z.d) + further w K.mixers X τ (e K.Z.d)) := by
  rw [middleSum, val_add, val_add, hx τ le_rfl e H, attended_forced C.toSet R C.woken st hx e H, further_val fun P m => (h.2.1 P m).forces S W L i w _ a s o τ X (C.ground P (List.mem_append_left _ m) _ _ _ (R _ (.head _))) (R' P m) st hx e H]
theorem added_sum (lone : K.Z.hidden i = 0) (R : ∀ R ∈ gatedRules K.Z B i, R.Hold L) (R' : ∀ P ∈ K.seconds, (P.rules B i (middles K.Z B i).value).Hold L) (hx : ∀ r ≤ τ, ∀ e, Here B a s (o + r) e → (middles K.Z B i).value.val L e = X r (e K.Z.d))
    (H : Here B a s (o + τ) e) : (K.addedSum B i).val L e = X τ (e K.Z.d) + (gatedSum K.Z w (X τ) (e K.Z.d) + further w K.seconds X τ (e K.Z.d)) := by
  rw [addedSum, val_add, val_add, hx τ le_rfl e H, gated_forced lone C.toBasis R (hx τ le_rfl) e H, further_val fun P m => (h.2.2 P m).forces S W L i w _ a s o τ X (C.ground P (List.mem_append_right _ m) _ _ _ (R _ (.head _))) (R' P m) st hx e H]
end
/-- **The body's rules force the function.** -/
theorem forced (lone : ∀ i, K.Z.hidden i = 0) (hB : B.broad) : K.core.Forced (K.frame B nb ne na q sb) where
  tabs D := List.forall_mem_append.2 ⟨List.forall_mem_cons.2 ⟨Site.coded_one (List.mem_of_getElem? (i := 12) rfl) (by decide +kernel), fun t m => codedTabs_one t (List.mem_of_mem_take m)⟩, List.forall_mem_flatMap.2 fun P m => ((List.mem_append.1 m).elim (h.2.1 P · |>.tabs) (h.2.2 P · |>.tabs)) D _⟩
  plates := List.forall_mem_append.2 ⟨List.forall_mem_cons.2 ⟨by exact (single_one (X' := 0) (by listed) (by decide +kernel) (absurd · (by decide))).wide, fun t m => (plates_one t ((List.mem_append.1 m).elim List.mem_of_mem_take List.mem_of_mem_drop)).wide⟩, List.forall_mem_flatMap.2 fun P m => (List.mem_append.1 m).elim (h.2.1 P · |>.plates) (h.2.2 P · |>.plates)⟩
  powers := .head _
  short w u i t y A F hy := by
    have p : 0 ≤ A := (abs_nonneg _).trans (hy 0 h.1.1); have : (K.Z.width : ℚ) ≤ 2 ^ 14 := by exact_mod_cast h.1.2.1.le
    have k {i key gain} (c) (m : ((K.frame B nb ne na q sb).among i (gain, each [K.Z.d])).Holds w) (g : gain ∉ ["turn_q", "turn_k"]) (x) : |∑ c ∈ range K.Z.width, normed K.Z (numbers w i key) (numbers w i gain) x c * y c| ≤ 2 ^ 142 * A :=
      have n := F.frame.norms h.1.2.1 c
      (normed_le (u := fun l => y (l.headD 0)) (l := []) (A := 2 ^ 128 * A) ⟨zero_le_one.trans n.1, n.2.1.trans (by have := h.1.1; norm_cast; simp only; omega), le_trans (by positivity) n.2.2.1⟩ (by positivity) fun d hd =>
        mul_le (by simpa [g, -List.mem_cons] using Bf16.Whole.among_le h.1.2.1 m (ok_zero.update (v := K.Z.d) (Nat.le_sub_one_of_lt hd))) (hy d hd)).trans (by nlinarith)
    show |∑ c ∈ _, K.probed _ _ _ _ c * _| ≤ _; unfold probed; split_ifs with c
    exacts [k (.inl ⟨c, .inl rfl⟩) (F.frame.layer c (by simp [Bf16.shapes])) (by simp) _, k (.inr ⟨rfl, rfl⟩) (F.frame.last (.tail _ (.head _))) (by simp) _]
  forces S W L u e n hA he based F b R hn hu := by
    dsimp -zeta only [frame] at hA he based b R hn hu ⊢
    intro o ht; letI := B.reach
    obtain ⟨τ, hτ⟩ : ∃ τ, row B e = o + τ := Nat.exists_eq_add_of_le start_le
    rw [show row B e - o = τ by omega]
    have lay (i) (hi : i < K.Z.layers) (k) {x} (m : _[k]? = some x := by rfl) := (R.of_all (.tail _ (.tail _ (List.mem_map.2 ⟨i, List.mem_range.2 hi, rfl⟩)))).of_all (List.mem_of_getElem? (i := k) m)
    have C (i) (hi : i < K.Z.layers) := stage h hB hA based b F hi (lay i hi 0) fun _ _ _ _ => rfl
    have st (r) (m : r ≤ τ) : B.start S (e B.card) (e B.slot) (o + r) = o := start_between (t := row B e) (by omega) (by omega)
    have all (i) : i ≤ K.Z.layers → ∀ r ≤ τ, ∀ e', Here B (e B.card) (e B.slot) (o + r) e' → (streamEx K.Z B i).val L e' = K.stream (numbers W.weights) (fun r => u (o + r)) i r (e' K.Z.d) := by
      induction i with
      | zero => exact fun _ r _ e' H => by reals [streamEx, H.tok]; exact hu _ (by omega) _ (by have := H.ok K.Z.d; have := h.1.1; simp at *; omega)
      | succ i ih => exact fun hi r m e' H => (stored (lay i hi 6 rfl e' H.ok) (List.mem_of_getElem? (i := 12) rfl)).trans (congrArg _ (added_sum h (C i hi) (st r m) (lone i) (fun _ => (lay i hi 4).of_all)
          (fun _ k => (lay i hi 5 rfl).of_all (List.mem_map_of_mem k)) (fun r' m' e' H => (stored (lay i hi 3 rfl e' H.ok) (.tail _ (.head _))).trans (congrArg _ (middle_sum h (C i hi) (st r' (by omega))
            (fun _ => (lay i hi 1).of_all) (fun _ k => (lay i hi 2 rfl).of_all (List.mem_map_of_mem k)) (fun r _ => ih (by omega) r (by omega)) H))) H))
    intro i hi
    have H : Here B (e B.card) (e B.slot) (o + τ) e := ⟨he, rfl, rfl, hτ⟩
    have b' : Beside (longData K.Z B) W L := ⟨b.same, fun q m => b.data q (List.mem_append_left _ m)⟩
    show (probedEx ..).val .. = K.probed ..; unfold probedEx probed; split_ifs with c
    · exact normed_forced b' h.1.1 ((lay i c 1).of_all (.head _)) (all i hi τ le_rfl) ((C i c).weights ("numbers1", _) (by simp [Bf16.shapes, each])) ((C i c).weights ("gain1", _) (by simp [Bf16.shapes, each])) e H
    · obtain rfl : i = K.Z.layers := by omega
      exact normed_forced b' h.1.1 (R.of_all (.tail _ (.head _))) (all _ hi τ le_rfl) (spelled_out b (R.of_all (.head _)) _ (.head _)) (spelled_out b (R.of_all (.head _)) _ (.tail _ (.head _))) e H
variable (k : K.Total B)
include k
theorem layer_fill [Reach] (lone : K.Z.hidden i = 0) (zero : K.Z.hidden 0 = 0) (hw : Sized K.Z w) (hd : Switched w) (fit : ∀ P ∈ K.parts, P.Fit w) {U : ℕ → ℕ → ℕ → ℕ → ℕ → ℚ} (hU : ∀ a s o r d, Short (U a s o r d)) : let o := B.start S; FillAt i K.layerTags fun L => ∀ W, L.weights = T → ((spelledOut i (K.shapes i)).Hold L → K.Stage B S W L i w) →
    (∀ a s t e, Here B a s t e → (streamEx K.Z B i).val L e = U a s (o a s t) (t - o a s t) (e K.Z.d)) → ((K.layerRules B i).Hold L ∧ (K.layerMore B i).Hold L) ∧
      ∀ a s t e, Here B a s t e → (outputs K.Z B i).value.val L e = K.added w (K.middle w (U a s (o a s t))) (t - o a s t) (e K.Z.d) := by
  intro o
  obtain ⟨-, -, few, few', -⟩ := of_decide_eq_true k.1
  let X a s t := U a s (o a s t) (t - o a s t); let Y a s t := K.middle w (U a s (o a s t)) (t - o a s t)
  refine ((weights_named T (K.shapes 0) (l' := K.shapes i) (by simp [shapes, Bf16.shapes, lone, show K.Z.hidden 0 = 0 from zero])).and ((heads_fill S h.1 hw (X := X) fun _ _ _ _ => hU ..).and ((fill_parts fun P m => (k.2.1 P m).fill S w i X hw.toPlain (fit P (List.mem_append_left _ m)) fun _ _ _ _ => hU ..).and
    ((single_fill (table := "middle") (kind := "stream") (ixs := tok B [K.Z.d]) (.tail _ (.head _)) (fun | [a, s, t, d] => X a s t d + (attended K.Z w (U a s (o a s t)) (t - o a s t) d + further w K.mixers (U a s (o a s t)) (t - o a s t) d) | _ => 0) fun _ => false).and
    ((gated_fill lone h.1 hw.toPlain hd (X := Y) fun _ _ _ _ => nearest_short _).and ((fill_parts fun P m => (k.2.2 P m).fill S w i Y hw.toPlain (fit P (List.mem_append_right _ m)) fun _ _ _ _ => nearest_short _).and
    (coded_fill (table := "x") (kind := "stream") (ixs := tok B [K.Z.d]) (List.mem_of_getElem? (i := 12) rfl) fun | [a, s, t, d] => Y a s t d + (gatedSum K.Z w (Y a s t) d + further w K.seconds (K.middle w (U a s (o a s t))) (t - o a s t) d) | _ => 0))))))).imp ?_
  rintro L ⟨sp, hd, mx, md, gt, sc, out⟩ W same C hx
  replace sp := sp same; replace C := C sp
  have xp : (streamEx K.Z B i).point = 133 := by cases i <;> rfl
  have le {a s t} : o a s t ≤ t := start_le
  have back {y : Dy} {V : ℕ → ℕ → ℕ → ℕ → ℕ → ℚ} (hy : ∀ a s t e, Here B a s t e → y.val L e = V a s (o a s t) (t - o a s t) (e K.Z.d)) (a s t r) (m : r ≤ t - o a s t) (e) (H : Here B a s (o a s t + r) e) : y.val L e = V a s (o a s t) r (e K.Z.d) := by
    have := @le a s t; rw [hy _ _ _ e H, show o a s (o a s t + r) = o a s t from start_between (Nat.le_add_right ..) (by omega), Nat.add_sub_cancel_left]
  have at' {a s t e} (H : Here B a s t e) : B.start S a s (o a s t + (t - o a s t)) = o a s t ∧ Here B a s (o a s t + (t - o a s t)) e := by rw [Nat.add_sub_cancel' le]; exact ⟨rfl, H⟩
  have big {y z : ℚ} {ps : List Part} {V t d} (hy : Short y) (hz : |z| ≤ 2 ^ 272) (n : ps.length ≤ 4) (u : ∀ P ∈ ps, |P.update w V t d| ≤ 2 ^ 272) : valueEntry.Fits (y + (z + further w ps V t d)) ∧ wideEntry.Fits (y + (z + further w ps V t d)) :=
    have := (add_le hy.2 (add_le hz (further_le u))).trans (show _ ≤ (2 : ℚ) ^ (276 : ℕ) by have : (ps.length : ℚ) ≤ 4 := (by exact_mod_cast n); linarith); ⟨⟨this, by simp [valueEntry]⟩, this, by simp [wideEntry]⟩
  replace hd := List.forall_mem_append.1 (hd W _ xp C.toSet C.woken hx)
  replace mx P m := mx P m W _ xp (C.ground P (List.mem_append_left _ m) _ _ _ (hd.1 _ (.head _))) hx
  have ms {a s t e} (H : Here B a s t e) := middle_sum h C (at' H).1 hd.1 (mx · · |>.1) (back hx a s t) (at' H).2
  replace md {a s t e} (H : Here B a s t e) := md e (K.middleSum B i) (max_le (xp.trans_le (by decide)) (max_le (show 266 ≤ 547 by decide) (further_point fun P m => (k.2.1 P m).point _ _ xp))) (by rw [H.tok]; exact ms H) (by
    rw [H.tok]; exact And.left <| big (hU ..) ((sum_le (A := 128 * (2 ^ 128 * 2 ^ 128)) (fun _ _ => sum_le (fun _ _ => mul_le (by split; exacts [(nearest_short _).2, by simp]) (hw.short ..).2) le_rfl) h.1.2.2.2.1.le).trans (by norm_num)) few fun P m => (k.2.1 P m).size _ _ _ _ hw.toPlain (fit P (List.mem_append_left _ m)))
  have mv a s t e (H : Here B a s t e) : (middles K.Z B i).value.val L e = Y a s t (e K.Z.d) := (stored (md H).1 (.tail _ (.head _))).trans (congrArg _ (ms H))
  replace gt := List.forall_mem_append.1 (gt W C.toBasis mv)
  replace sc P m := sc P m W _ rfl (C.ground P (List.mem_append_right _ m) _ _ _ (gt.1 _ (.head _))) mv
  have as {a s t e} (H : Here B a s t e) := added_sum h C (at' H).1 lone gt.1 (sc · · |>.1) (back (V := fun a s o => K.middle w (U a s o)) mv a s t) (at' H).2
  have n1 := h.1.2.2.2.2.2.2.1.le
  replace out {a s t e} (H : Here B a s t e) := out e (K.addedSum B i) (max_le (show 133 ≤ 266 by decide) (max_le (show 266 ≤ 266 by decide) (further_point fun P m => (k.2.2 P m).point _ _ rfl))) (by rw [H.tok]; exact as H) (by
    rw [H.tok]; exact And.right <| big (nearest_short _) ((add_le (sum_le (fun _ _ => mul_le (nearest_short _).2 (hw.short ..).2) n1) (sum_le (fun _ _ => mul_le (nearest_short _).2 (hw.short ..).2) n1)).trans (by norm_num)) few' fun P m => (k.2.2 P m).size _ _ _ _ hw.toPlain (fit P (List.mem_append_right _ m)))
  refine ⟨⟨.all ?_, .all ?_⟩, fun a s t e H => (stored (out H).1 (List.mem_of_getElem? (i := 12) rfl)).trans (congrArg _ (as H))⟩ <;> simp only [List.forall_mem_cons]
  · exact ⟨sp, .all hd.1, .all (List.forall_mem_map.2 (mx · · |>.1)), fun _ he => (md (here he)).1, .all gt.1, .all (List.forall_mem_map.2 (sc · · |>.1)), fun _ he => (out (here he)).1, nofun⟩
  refine ⟨.all hd.2, .all (List.forall_mem_map.2 (mx · · |>.2)), fun _ he => (md (here he)).2.1, fun _ he => (md (here he)).tights, .all gt.2, .all (List.forall_mem_map.2 (sc · · |>.2)), fun _ he => Site.hashed_of (out (here he)).2,
    fun e he => ⟨⟨nofun, nofun, nofun⟩, nofun, ?_, nofun⟩, nofun⟩
  have z := zeros (hd.1 _ (List.mem_of_getElem? (i := 3) rfl) e he); have A := C.woken e he
  obtain ⟨g, -, m⟩ := hw.sources _ (Nat.lt_of_le_sub_one h.1.2.2.1 (he K.Z.head))
  simp only [List.forall_mem_cons, val_sub, sub_eq_zero, A.1, C.weights ("sources", each [K.Z.head, K.Z.source]) (by simp [Bf16.shapes]) e he, vals_each, List.map, m _ (Nat.lt_of_le_sub_one h.1.2.2.2.2.1 (he K.Z.source))] at z ⊢
  rw [z.2.2.1, z.2.2.2.2.2.2.1]; exact ⟨by split <;> simp, by rcases A.2 with c | c <;> simp [c], nofun⟩
/-- **The body is total.** -/
theorem total (lone : ∀ i, K.Z.hidden i = 0) (hB : B.broad) : K.core.Total (K.frame B nb ne na q sb) where
  reads := (of_decide_eq_true k.1).2.1.2
  plain q m := of_decide_eq_true (List.all_eq_true.1 (of_decide_eq_true k.1).2.2.2.2.2.1 q m)
  apart := (of_decide_eq_true k.1).1.2
  keys := List.forall_mem_append.2 ⟨by simp [core, longData, Words.data, powers, wordData, stepData, onSteps, or_imp, forall_and, -Prod.exists, -Prod.forall],
    List.forall_mem_flatMap.2 fun P m q u => List.mem_append_right _ (List.mem_flatMap.2 ⟨P, m, ((List.mem_append.1 m).elim (k.2.1 P · |>.keys) (k.2.2 P · |>.keys)) q u⟩)⟩
  point := by show (probedEx ..).point ≤ _; rw [probedEx, if_neg (lt_irrefl _)]; cases K.Z.layers <;> exact le_rfl
  grid w u i t c hu := by
    have s : Grid 133 (K.stream (numbers w) u i t c) := by cases i; exacts [hu .., (nearest_short _).1]
    show Grid _ (K.probed ..); unfold probed; split_ifs <;> exact (s.mul (q := 148) ⟨(_ : ℕ), rfl⟩).mul (q := 133) ⟨_, rfl⟩
  whole := lone
  spare := ⟨nofun, fun _ _ => rfl⟩
  blank W l _ := by
    obtain ⟨-, ⟨n, -⟩, -, -, -, -, z⟩ := of_decide_eq_true k.1; replace z := of_decide_eq_true z
    have l' (i) (m : i < K.Z.layers) := l.mono (b' := K.plainer i) fun _ u => List.mem_flatMap.2 ⟨i, List.mem_range.2 m, u⟩
    have p (i) (m : i < K.Z.layers) P (u : P ∈ K.parts) := ((List.mem_append.1 u).elim (k.2.1 P · |>.blank) (k.2.2 P · |>.blank)) W i ((l' i m).mono fun _ y => .tail _ (List.mem_flatMap.2 ⟨P, u, y⟩))
    refine ⟨List.forall_mem_flatMap.2 fun i m => List.forall_mem_cons.2 ⟨fun e _ => ⟨0, by norm_num, ?_⟩, List.forall_mem_flatMap.2 fun P u => (p i (List.mem_range.1 m) P u).1⟩,
      (Fills.layers (Q := fun i V => i < K.Z.layers → _) fun i => if c : i < K.Z.layers then (Fills.list (fun P u => (p i c P u).2) n).imp fun _ y _ => y else .none fun _ y => absurd y c).imp fun V y s =>
      .all (List.forall_mem_flatMap.2 fun i m => List.forall_mem_cons.2 ⟨fun e _ => ⟨?_, nofun, nofun⟩, List.forall_mem_map.2 fun P u => y i (List.mem_range.1 m) P u s⟩)⟩
    · have : W.weights i "awake" = 0 := (l' i (List.mem_range.1 m)).zero (.head _) (by simp [Frame.head, Axis.limb])
      simp [bits, Among.has, Spec.limbed, limbOf, this]
    unfold narrowed; dsimp only; split; swap; · nofun
    refine List.forall_mem_map.2 fun x u => ?_
    obtain ⟨⟨_, _, _⟩, a, rfl, rfl, d⟩ := z i (List.mem_range.1 m) x u
    have : V ⟨.weight, i, x.1⟩ = 0 := (congrFun₂ s ..).trans ((l' i (List.mem_range.1 m)).zero a d)
    simp [Bf16.Whole.counted, this]
  fill S T u hS F hu := by
    obtain ⟨⟨n, -⟩, -, -, -, few, -⟩ := of_decide_eq_true k.1; letI := B.reach
    have O : Fitted K.Z T := F.frame.fitted h.1 few
    have same (i) (hi : i < K.Z.layers) : ∀ q ∈ (K.shapes i), ∀ e, Ok e → trimmed T i q.1 (vals e q.2) = numbers T i q.1 (vals e q.2) := by
      have sets (q) (m : q ∈ K.bits i :: K.parts.flatMap (·.sets i)) := F.1 q (List.mem_append_right _ (List.mem_flatMap.2 ⟨i, List.mem_range.2 hi, m⟩))
      refine List.forall_mem_append.2 ⟨(O.layers i hi).2, List.forall_mem_cons.2 ⟨fun e he => if_pos ?_, List.forall_mem_flatMap.2 fun P m q y e he => if_pos ?_⟩⟩
      · have := (sets _ (.head _)).number he; simp only [bits] at this; push_cast at this; rw [if_neg (by simp), abs_le]; constructor <;> linarith [this.1, this.2]
      have := (sets _ (.tail _ (List.mem_flatMap.2 ⟨P, m, List.mem_map_of_mem y⟩))).number he; have z := ((List.mem_append.1 m).elim (k.2.1 P · |>.small) (k.2.2 P · |>.small)) q y
      rw [if_neg z.1]; exact abs_le.2 ⟨le_trans (by exact_mod_cast z.2.1) this.1, this.2.trans (by exact_mod_cast z.2.2)⟩
    let R (i a s o) := K.stream (trimmed T) (fun r => u a s (o + r)) i
    have short (i a s o t d) : Short (R i a s o t d) := by cases i; exacts [hu .., nearest_short _]
    refine (((weights_fill (i := 0) T (lastShapes K.Z)).and (norm_fill (B := B) ⟨h.1.1, h.1.2.1⟩ "last/norm" "last/numbers" O.last.1 fun a s t => short K.Z.layers a s (B.start S a s t) (t - B.start S a s t))).fill n.of_append_left |>.append
      (FillAt.layers (Q := fun i L => i < K.Z.layers → _) (fun i => if c : i < K.Z.layers then (layer_fill h k (S := S) (T := T) (lone i) (lone 0) (O.layers i c).1.1 ((O.layers i c).1.2 (lone i)) (fits h F c (same i c)).2 (short i)).imp fun _ p _ => p
        else fun _ => (Fills.none fun _ x => absurd x c).fill) n.of_append_right) fun _ a b => List.disjoint_of_nodup_append n a b).mono (fun _ => id) ?_
    rintro L ⟨⟨lw, ln⟩, p⟩ W based b rfl h0
    have eq : L.weights = W.weights := funext₂ fun _ _ => b.same _ (by simp)
    replace p i hi := p i hi W eq fun sp => stage h hB hS based b F hi sp (same i hi)
    have all (i) (hi : i ≤ K.Z.layers) : ∀ a s t e, Here B a s t e → (streamEx K.Z B i).val L e = R i a s (B.start S a s t) (t - B.start S a s t) (e K.Z.d) := by
      induction i with
      | zero => exact fun a s t e H => (h0 a s t e H).trans (congrArg (u a s · _) (Nat.add_sub_cancel' start_le).symm)
      | succ i ih => exact (p i hi (ih (by omega))).2
    have q (i) (m : i ∈ List.range K.Z.layers) := (p i (List.mem_range.1 m) (all i (List.mem_range.1 m).le)).1
    exact ⟨.all (List.forall_mem_cons.2 ⟨lw eq, List.forall_mem_cons.2 ⟨ln W _ ⟨b.same, fun q m => b.data q (List.mem_append_left _ m)⟩ (fun e he => (spelled_out b (lw eq) _ (.head _) e he).trans (O.last.2 e he).symm) (all _ le_rfl), List.forall_mem_map.2 (q · · |>.1)⟩⟩),
      .all (List.forall_mem_cons.2 ⟨fun e he => ⟨⟨nofun, nofun, nofun⟩, nofun, List.forall_mem_singleton.2 (by rw [h0 _ _ _ e (here he)]; exact_mod_cast (hu ..).2), nofun⟩, List.forall_mem_map.2 (q · · |>.2)⟩)⟩
end Plan
end KL.Bf16.Mix
