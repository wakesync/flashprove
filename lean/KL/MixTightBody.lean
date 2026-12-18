-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/MixTightBody.lean: a frame by kinds pays a body's debts, if its further kinds pay theirs. -/
import KL.MixFilled
set_option exponentiation.threshold 900
namespace KL.Bf16.Mix
open Finset Function Spec Ends Nemotron Dy
open Ints (Here)
variable {K : Tight} {Z : Frame} {B : Batch} {S : Starts} {W L : World} {T : Tensors} {w : Layer} {i a s o τ : ℕ} {x : Dy} {X : ℕ → ℕ → ℚ} {e : Env} {k : Kind} {E : Entry} {nb ne na : ℕ} {q : Manner} {sb : Bool}

theorem nothing : ({} : Both).Hold L := fun _ _ => exactly_of (l := []) nofun
def Stores (E : Entry) : Prop := E = streamEntry ∨ E = valueEntry ∨ E = wideEntry
theorem Kind.stores : Stores k.first ∧ Stores k.second := by unfold Kind.first Kind.second Stores; split_ifs <;> simp
theorem Stores.forced {m} (h : Stores E) (r : ((store Z B i E m).rules x).At L e) : (store Z B i streamEntry m).value.val L e = nearest (x.val L e) := by
  rcases h with rfl | rfl | rfl <;> exact (stored r (by listed) :)
theorem Stores.fill {m} (h : Stores E) (Y : List ℕ → ℚ) : FillAt i (storeTags m) fun L => ∀ a s t e (y : Dy), Here B a s t e → y.point ≤ E.point → y.val L e = Y [a, s, t, e Z.d] → |Y [a, s, t, e Z.d]| ≤ 2 ^ 276 →
    ((store Z B i E m).rules y).At L e ∧ (storeMore (store Z B i E m) m).At L e := by
  have f {y : ℚ} (c : |y| ≤ 2 ^ 276) : E.Fits y := by rcases h with rfl | rfl | rfl <;> exact ⟨c, by simp [streamEntry, valueEntry, wideEntry]⟩
  have n : E ∈ entries ∧ siteTags streamEntry = siteTags E ∧ codedTags streamEntry = codedTags E := by rcases h with rfl | rfl | rfl <;> exact ⟨by listed, rfl, rfl⟩
  unfold storeTags; rw [n.2.1, n.2.2]; cases m
  · exact (coded_fill (ixs := tok B [Z.d]) n.1 Y).imp fun L p a s t e y H c v b => (p e y c (by rw [H.tok]; exact v) (by rw [H.tok]; exact f b)).imp_right Site.hashed_of
  · exact (single_fill (ixs := tok B [Z.d]) n.1 Y fun _ => false).imp fun L p a s t e y H c v b => have := p e y c (by rw [H.tok]; exact v) (by rw [H.tok]; exact f b); ⟨this.1, both_of this.2.1 this.tights⟩
theorem fill_if {c : Bool} {u v : Tags} {Q : Bool → World → Prop} (h : FillAt i u (Q true)) (h' : FillAt i v (Q false)) : FillAt i (if c then u else v) (Q c) := by cases c; exacts [h', h]
theorem fill_none {Q : World → Prop} (h : ∀ L, Q L) : FillAt i [] Q := fun _ => (Fills.none h).fill
namespace Tight
def Forced (K : Tight) (B : Batch) : Prop := (K.ok B ∧ K.Spare ∧ ∀ i, K.Z.hidden i = 0) ∧ K.full.Forced B ∧ K.scan.Total K.Z B "norm1" "numbers1" 547 ∧ K.experts.Total K.Z B "norm2" "numbers2" 266
theorem kept {c} : K.gone ⟨c, i, "embedded"⟩ = false ∧ K.gone ⟨c, i, "last/numbers"⟩ = false ∧ K.gone ⟨c, i, "last/gain"⟩ = false := by simp [gone, lacks_eq, secondKeys, headKeys, gatedKeys, scanKeys, manyKeys]
theorem under : (K.plan k).mixers ⊆ K.full.mixers ∧ (K.plan k).seconds ⊆ K.full.seconds := by simp only [full, plan]; constructor <;> split <;> simp
theorem under_parts : (K.plan k).parts ⊆ K.full.parts := fun _ m => (List.mem_append.1 m).elim (List.mem_append_left _ <| under.1 ·) (List.mem_append_right _ <| under.2 ·)
theorem under_shapes : (K.plan k).shapes i ⊆ K.full.shapes i := List.append_subset.2 ⟨List.subset_append_left .., fun _ m => List.mem_append_right _ ((List.mem_cons.1 m).elim (· ▸ .head _) fun m =>
  let ⟨P, a, b⟩ := List.mem_flatMap.1 m; .tail _ (List.mem_flatMap.2 ⟨P, under_parts a, b⟩))⟩
theorem mem_seen (hi : i < K.Z.layers) : K.kind i ∈ K.seen := List.mem_dedup.2 (List.mem_map_of_mem (List.mem_range.2 hi))
theorem within (m : k ∈ K.seen) : (K.plan k).mixers.Sublist K.every.mixers ∧ (K.plan k).seconds.Sublist K.every.seconds := by
  simp only [every, plan]; constructor <;> split_ifs with c d <;> first | rfl | exact List.nil_sublist _ | exact absurd (List.any_eq_true.2 ⟨k, m, c⟩) d
theorem part_mem (m : k ∈ K.seen) {P} (u : P ∈ (K.plan k).parts) : P ∈ K.every.parts := ((within m).1.append (within m).2).subset u
theorem stream_point : ∀ i, (streamEx K.Z B i).point = 133 | 0 => rfl | _ + 1 => rfl
theorem short (t d) : Short (K.middle k w X t d) ∧ Short (K.added k w (K.middle k w X) t d) := ⟨nearest_short _, by unfold added; split <;> exact nearest_short _⟩
theorem first_norm [Reach] (R : ∀ R ∈ K.firstRules B i k x, R.Hold L) : (normRules K.Z B i "norm1" "numbers1" x).Hold L := (R _ (.head _)).of_all (by split_ifs <;> exact .head _)
theorem gated_reads (c : k.gates) : K.middleEx B i k = (middles K.Z B i).value := by rw [middleEx, show k.halves = true by simp [Kind.halves, c]]; rfl
variable (h : K.Forced B)
include h
theorem Forced.whole (F : K.core.Format (K.frame B nb ne na q sb) T) : K.full.core.Format (K.frame B nb ne na q sb) (K.filled T) := Tight.whole h.1.2.1 h.1.1 h.2.1.1 h.1.2.2 h.2.2 F
theorem Forced.every : K.every.Forced B := ⟨h.2.1.1, fun P m => h.2.1.2.1 P (under.1 m), fun P m => h.2.1.2.2 P (under.2 m)⟩
theorem stage (hB : B.broad) (hS : B.admits S) (D : Based (K.core.data B ++ B.layout S) W) (b : Beside (K.core.long B) W L) (F : K.core.Format (K.frame B nb ne na q sb) T) (hi : i < K.Z.layers)
    (same : ∀ q ∈ K.full.shapes i, ∀ e, Ok e → w q.1 (vals e q.2) = numbers (K.filled T) i q.1 (vals e q.2)) (all : ∀ q ∈ (K.at i).shapes i, ∀ e, Ok e → (weights i q.1 q.2).val L e = w q.1 (vals e q.2)) : @Plan.Stage B.reach (K.at i) B S W L i w := letI := B.reach
  have f := Plan.fits h.2.1 (h.whole F) hi same; have D' := (Model.based_append D).1
  have C : Set K.Z B S W L i w := ⟨⟨hB.tiled, (Model.based_append D').1, ⟨(Model.based_append D).2, hS⟩, b.same⟩, h.2.1.1, ⟨b.same, fun q m => b.data q (List.mem_append_left _ m)⟩, fun q m => all q (List.mem_append_left _ m)⟩
  ⟨C, fun e he => ⟨by simpa using all _ (List.mem_append_right _ (.head _)) e he, f.1 e he⟩, fun P m _ _ _ n => have u := part_mem (mem_seen hi) m; ⟨C, D'.mono fun _ k => List.mem_append_right _ (List.mem_flatMap.2 ⟨P, u, k⟩),
    ⟨b.same, fun q k => b.data q (List.mem_append_right _ (List.mem_flatMap.2 ⟨P, u, k⟩))⟩, f.2 P (under_parts m), fun q k => all q (List.mem_append_right _ (.tail _ (List.mem_flatMap.2 ⟨P, m, k⟩))), n⟩⟩
section
variable [Reach] (C : (K.plan k).Stage B S W L i w) (st : B.start S a s (o + τ) = o) (hx : ∀ r ≤ τ, ∀ e, Here B a s (o + r) e → x.val L e = X r (e K.Z.d)) (H : Here B a s (o + τ) e)
include C st hx H
theorem mixed_sum (R : ∀ R ∈ (K.firstRules B i k x).take 2, R.Hold L) : (K.mixedEx B i k x).val L e = K.mixed k w X τ (e K.Z.d) := by
  have u := R _ (.head _)
  rw [mixedEx, mixed, val_add, val_add, hx τ le_rfl e H, further_val fun P n => (h.2.1.2.1 P (under.1 n)).forces S W L i w _ a s o τ X
    (C.ground P (List.mem_append_left _ n) _ _ _ (u.of_all (by split_ifs <;> exact .head _))) ((R _ (.tail _ (.head _))).of_all (List.mem_map_of_mem n)) st hx e H]
  split_ifs at u ⊢; exacts [by rw [attended_forced (Z := K.Z) C.toSet (fun _ => u.of_all) C.woken st hx e H], by rw [val_zero]]
theorem halved_sum (c : k.halves) (y : k.gates → x = (middles K.Z B i).value) (R : ∀ R ∈ (K.secondRules B i k x).take 2, R.Hold L) : (K.halvedEx B i k x).val L e = K.halved k w X τ (e K.Z.d) := by
  rw [secondRules, if_pos c] at R; have u := R _ (.head _)
  rw [halvedEx, halved, val_add, val_add, hx τ le_rfl e H, further_val fun P n => (h.2.1.2.2 P (under.2 n)).forces S W L i w _ a s o τ X
    (C.ground P (List.mem_append_right _ n) _ _ _ (u.of_all (by split_ifs with g; exacts [y g ▸ .head _, .head _]))) ((R _ (.tail _ (.head _))).of_all (List.mem_map_of_mem n)) st hx e H]
  split_ifs at u ⊢ with g; exacts [by rw [gated_forced (Z := K.Z) (h.1.2.2 i) C.toBasis (fun _ => u.of_all) (y g ▸ hx τ le_rfl) e H], by rw [val_zero]]
theorem middle_is (R : ∀ R ∈ K.firstRules B i k x, R.Hold L) : (K.middleEx B i k).val L e = K.middle k w X τ (e K.Z.d) :=
  (Kind.stores.1.forced (R _ (.tail _ (.tail _ (.head _))) e H.ok)).trans (congrArg _ (mixed_sum h C st hx H fun r n => R r (List.mem_of_mem_take n)))
theorem added_is (y : x = K.middleEx B i k) (R : ∀ R ∈ K.secondRules B i k x, R.Hold L) : (outputs K.Z B i).value.val L e = K.added k w X τ (e K.Z.d) := by
  unfold added; split_ifs with c
  · exact (Kind.stores.2.forced (m := false) (x := K.halvedEx B i k x) (R _ (by rw [secondRules, if_pos c]; exact .tail _ (.tail _ (.head _))) e H.ok)).trans (congrArg _ (halved_sum h C st hx H c (fun g => y.trans (gated_reads g)) fun r n => R r (List.mem_of_mem_take n)))
  rw [← hx τ le_rfl e H, y, middleEx, Bool.eq_false_iff.2 c]; rfl
end
/-- **The body's rules force the function.** -/
theorem forced (hB : B.broad) : K.core.Forced (K.frame B nb ne na q sb) where
  tabs D := List.forall_mem_append.2 ⟨List.forall_mem_cons.2 ⟨Site.coded_one (.tail _ (.head _)) (by decide +kernel), fun t m => codedTabs_one t (List.mem_of_mem_drop m)⟩, List.forall_mem_append.2
    ⟨List.forall_mem_cons.2 ⟨Site.coded_one (List.mem_of_getElem? (i := 12) rfl) (by decide +kernel), fun t m => codedTabs_one t (List.mem_of_mem_take m)⟩, List.forall_mem_flatMap.2 fun P m => ((List.mem_append.1 m).elim (h.every.2.1 P · |>.tabs) (h.every.2.2 P · |>.tabs)) D _⟩⟩
  plates := List.forall_mem_append.2 ⟨fun t m => (plates_one t (List.mem_of_mem_drop (List.mem_of_mem_take m))).wide, (Plan.forced (nb := nb) (ne := ne) (na := na) (q := q) (sb := sb) h.every h.1.2.2 hB).plates⟩
  powers := .head _
  short w u i t y A F hy := (Plan.forced h.2.1 h.1.2.2 hB).short _ u i t y A (h.whole F) hy
  forces S W V u e n hA he based F b R hn hu := by
    dsimp -zeta only [frame] at hA he based b R hn hu ⊢
    intro o ht; letI := B.reach
    obtain ⟨-, -, reads, data, seen, -⟩ := ok_is h.1.1
    let L : World := fun n l => if n.kind = .long ∧ K.gone n then Spec.limbed fun j => K.filled W.weights n.layer n.key (l ++ [j]) else V n l
    have same (n) (c : (!K.gone n) = true) : L n = V n := funext fun _ => if_neg (by simp at c; simp [c])
    replace R := R.alike same reads
    replace b : Beside (K.core.long B) W L := ⟨fun n c => (funext fun _ => if_neg (c ·.1)).trans (b.same n c), fun q m l c => (congrFun (same _ (data q m)) _).trans (b.data q m l c)⟩
    obtain ⟨τ, hτ⟩ : ∃ τ, row B e = o + τ := Nat.exists_eq_add_of_le start_le
    rw [show row B e - o = τ by omega]
    have lay (i) (hi : i < K.Z.layers) := List.forall_mem_cons.1 fun r => (R.of_all (.tail _ (.tail _ (List.mem_map.2 ⟨i, List.mem_range.2 hi, rfl⟩)))).of_all (R := r)
    have out {i l} (sp : (spelledOut i l).Hold L) (q) (m : q ∈ l) (c : K.gone ⟨.weight, i, q.1⟩ = false) (e) (he : Ok e) : (weights i q.1 q.2).val L e = numbers (K.filled W.weights) i q.1 (vals e q.2) := by
      rw [spelled_out b sp q m e he, numbers_eq, numbers_eq, filled_has c]
    have C (i) (hi : i < K.Z.layers) := stage h hB hA based b F hi (fun _ _ _ _ => rfl) fun q m e he => by
      cases c : K.gone ⟨.weight, i, q.1⟩; · exact out (lay i hi).1 q (List.mem_filter.2 ⟨m, by simp [(Bool.or_eq_false_iff.1 c).1]⟩) c e he
      rw [weights, val_long, numbers_eq]; exact congrArg (fun x : ℤ => (x : ℚ) / _) (if_pos ⟨rfl, c⟩)
    have one (i) (hi : i < K.Z.layers) := (List.forall_mem_append.1 (lay i hi).2).1
    have st (r) (m : r ≤ τ) : B.start S (e B.card) (e B.slot) (o + r) = o := start_between (t := row B e) (by omega) (by omega)
    have all (i) : i ≤ K.Z.layers → ∀ r ≤ τ, ∀ e', Here B (e B.card) (e B.slot) (o + r) e' → (streamEx K.Z B i).val L e' = K.stream (numbers (K.filled W.weights)) (fun r => u (o + r)) i r (e' K.Z.d) := by
      induction i with
      | zero => exact fun _ r _ e' H => by reals [streamEx, H.tok, same ⟨.long, 0, "embedded"⟩ (by rw [kept.1]; rfl)]; exact hu _ (by omega) _ (Nat.lt_of_le_sub_one h.2.1.1.1 (H.ok K.Z.d))
      | succ i ih => exact fun hi r m e' H => added_is h (C i hi) (st r m) (fun r' m' e' H => middle_is h (C i hi) (st r' (by omega)) (fun r _ => ih (by omega) r (by omega)) H (one i hi)) H rfl (List.forall_mem_append.1 (lay i hi).2).2
    intro i (hi : i ≤ K.Z.layers)
    have H : Here B (e B.card) (e B.slot) (o + τ) e := ⟨he, rfl, rfl, hτ⟩
    have b' : Beside (longData K.Z B) W L := ⟨b.same, fun q m => b.data q (List.mem_append_left _ m)⟩
    refine (show _ = (probedEx K.Z B i).val L e by rw [Dy.val, Dy.val, Ex.val_congr _ e fun n m => same n (seen i hi n m)]; rfl).trans ?_
    show _ = K.full.probed ..; unfold probedEx Plan.probed; rw [← stream_eq h.1.2.1 h.1.1 _ i hi]; split_ifs with c
    · exact normed_forced b' h.2.1.1.1 (first_norm (one i c)) (all i hi τ le_rfl) ((C i c).weights ("numbers1", _) (by simp [Bf16.shapes, each])) ((C i c).weights ("gain1", _) (by simp [Bf16.shapes, each, plan])) e H
    · obtain rfl : i = K.Z.layers := by omega
      have y := out (i := 0) (l := lastShapes K.Z) (R.of_all (.head _))
      exact normed_forced b' h.2.1.1.1 (numbers := "last/numbers") (R.of_all (.tail _ (.head _))) (all _ hi τ le_rfl) (y _ (.head _) kept.2.1 :) (y _ (.tail _ (.head _)) kept.2.2 :) e H
end Tight
end KL.Bf16.Mix
