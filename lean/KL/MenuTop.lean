-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/MenuTop.lean: the menu's body is forced if its families are. -/
import KL.MenuTidy
namespace KL.Menu
open Finset Function Spec Nemotron
open Ints (three)
variable {fs : List Family} {W : World} {e : Env} {B : Batch} {F : Family} {f : Form} {i : ℕ}

theorem Form.val (ok : f.ok) {t : Cell} (b : Bits (t.bits W e) 14) : (f.on t).val W e = f.of (spell (t.bits W e) 0 14) := by
  simp only [Form.on, of, Ex.val_add, Ex.val_num, Cell.val_form]
  exact congrArg _ (weigh_congr _ fun k hk => by rw [b.bit_spell (n := 14) (hk.trans_le (of_decide_eq_true ok).1), zero_add])
theorem Form.le (ok : f.ok) (c) : |f.of c| ≤ 2 ^ 15 := by
  have := of_decide_eq_true ok; have := weigh_le (first := 0) (bit_bits c 14) f.2 (by omega); rw [of, abs_le]; omega
theorem pick_ok {l : List Form} (h : ∀ f ∈ l, f.ok) (j) : (pick l j).ok := by
  rw [pick, List.getD_eq_getElem?_getD]; cases e : l[j]?; exacts [rfl, h _ (List.mem_of_getElem? e)]
theorem val_forms {v : Var} (h : e v ≤ 2) (l t) : (formsOn v l t).val W e = ((pick l (e v)).on t).val W e := by simp [formsOn, Nat.lt_succ_of_le h]
theorem width_le (w) : width w ≤ 8192 := (card_filter_le ..).trans_eq (card_range _)
variable [Depth]
theorem heads_ok (ok : ok fs) (m : F ∈ fs) : F.head.length ≤ 3 ∧ (F.ownHead.isSome → F.head.length = 1) := by simp only [Menu.ok, decide_eq_true_eq, List.all_eq_true] at ok; exact (ok.2.2.2 F m).1.2.1
theorem forms_ok (ok : ok fs) (m : F ∈ fs) : F.x.ok ∧ (∀ j, (pick F.features j).ok) ∧ ∀ j, (pick F.head j).ok := by
  simp only [Menu.ok, decide_eq_true_eq, List.all_eq_true, List.cons_append, List.forall_mem_cons, List.forall_mem_append] at ok
  exact (ok.2.2.2 F m).1.1.imp_right fun h => ⟨pick_ok h.1, pick_ok h.2⟩
omit [Depth] in
theorem small_if {c} [Decidable c] (ok : f.ok) (a) : |if c then f.of a else 0| ≤ 2 ^ 15 := by split; exacts [Form.le ok a, by simp]
theorem data_sub (m : F ∈ fs) {D} : tileData B ++ F.data B ++ D ⊆ (body fs).data B ++ D := ((List.sublist_flatten_of_mem (List.mem_map_of_mem (f := (·.data B)) m)).append_left _ |>.append_right _).subset
theorem input_le (ok : ok fs) (m : F ∈ fs) {w code j c} (h : ∀ x ∈ F.ownHead, c < width w → |F.headAt w (alive w code) c| ≤ 2 ^ 15) : |if c < width w then F.input w code j c else 0| ≤ 2 ^ 15 := by
  unfold Family.input; split_ifs with a b; exacts [h _ (Option.get_mem b) a, by simp, Form.le ((forms_ok ok m).2.2 j) _, by simp]
theorem feature_le (ok : ok fs) (m : F ∈ fs) (s : F.Steady) {w j c code} (T : F.Tidy w) (q : F.Format w) (hj : j ≤ 2) : |if c < width w then F.feature w j c code else 0| ≤ 2 ^ 15 := by
  split; swap; · simp
  have a := Form.le ((forms_ok ok m).2.1 j) code; have := width_le w
  simp only [Menu.ok, decide_eq_true_eq, List.all_eq_true] at ok
  unfold Family.feature; split; · exact a
  rcases s _ ‹_› w T q c (by simp; omega) with z | z <;> rw [z]
  exacts [by simpa [pick] using a, by simpa using (ok.2.2.2 F m).2.2.2 _ ‹_› j (by omega)]
variable (ok : ok fs) (C : Chosen fs W.weights F) (he : Ok e)
include C he
theorem val_wide : wide.on.val W e = if e channel < width W.weights then 1 else 0 := by simpa [Mask.on, World.weights, width, wide, Mask.name] using (C.tidy F C.mem).width.1.2 _ (he channel)
include ok
/-- What the rules on a stream equate x, the features and the head's input with. -/
theorem val_rules (b : Bits ((stream B i).bits W e) 14) : let as (f : Form) := if e channel < width W.weights then f.of (spell ((stream B i).bits W e) 0 14) else 0
    (wide.on * byFamily fs (·.x.on (stream B i))).val W e = as F.x ∧ (wide.on * byFamily fs (featuresOn B i)).val W e = if e channel < width W.weights then F.feature W.weights (e three) (e channel) (spell ((stream B i).bits W e) 0 14) else 0 := by
  have k := forms_ok ok C.mem
  have : (featuresOn B i F).val W e = F.feature W.weights (e three) (e channel) (spell ((stream B i).bits W e) 0 14) := by
    have := (val_forms (he three) ..).trans (Form.val (k.2.1 _) b)
    unfold featuresOn Family.feature; split <;> simp [*, pick, World.weights, show e three < 3 from Nat.lt_succ_of_le (he three)]
  simp only [Ex.val_mul, val_wide C he, val_byFamily, C.own, this, Form.val k.1 b]
  split_ifs <;> simp
theorem val_head (H : F.Headed B) {L code} (D : Based (tileData B ++ F.data B ++ B.layout L) W) (q : F.Format W.weights) (r : (F.rules B 0).Hold W) (S : F.Streamed B W)
    (is : ∀ c < width W.weights, spell ((stream B layers).bits W (update e channel c)) 0 14 = code c) : let y := if e channel < width W.weights then F.input W.weights code (e byte) (e channel) else 0
    (bytes.on * wide.on * byFamily fs (headOn B)).val W e = y ∧ y * bytes.on.val W e = y ∧ |y| ≤ 2 ^ 15 := by
  have y : bytes.on.val W e = _ := (by simp [Mask.on, World.weights, bytes, Mask.name] : _ = _).trans (C.bytes _ (he byte))
  replace H x m := H x m L W e D (C.tidy F C.mem) q ((C.deep.2 0 (Nat.zero_le _)).trans (if_pos (Nat.zero_le _))) r S he
  rw [show alive _ _ = alive W.weights code from funext fun c => if_ctx_congr .rfl (is c) fun _ => rfl] at H
  refine and_assoc.1 ⟨?_, input_le ok C.mem fun x m l => (H x m l).2⟩
  have one := (heads_ok ok C.mem).2; have := is (e channel)
  simp only [Ex.val_mul, val_wide C he, val_byFamily, C.own, y, headOn, Family.input, update_eq_self] at this ⊢
  cases u : F.ownHead
  · simp only [Option.elim, val_forms (he byte), Form.val ((forms_ok ok C.mem).2.2 _) (S _ le_rfl e he).1]
    split_ifs <;> simp_all [pick, Form.of, weigh]
  · by_cases l : e channel < width W.weights <;> by_cases z : e byte = 0 <;> simp [l, z, one (by simp [u])]
    exact (H _ u l).1
omit C he
/-- **The menu's debts for soundness, under any layout.** -/
theorem packs (forced : ∀ F ∈ fs, F.Forced B) : (body fs).Packs B where
  format W D h := have p : (common fs).Passes [] W.weights := ⟨W, ⟨D.small, nofun⟩, rfl, h.of_all (.head _)⟩
    ⟨p, fun F m => (forced F m).format W (D.mono fun _ a => List.mem_flatMap.2 ⟨F, m, a⟩) ((chosen ok p).choose_spec.tidy F m) (h.of_all (.tail _ (List.mem_map_of_mem m)))⟩
  one L _ := List.forall_mem_flatMap.2 fun i hi => List.forall_mem_flatMap.2 fun F m t ht W W' e he p p' q =>
    (forced F m).one L i (Nat.le_of_lt_succ (List.mem_range.1 hi)) t ht W W' e he (p.mono (data_sub m)) (p'.mono (data_sub m)) ⟨(chosen ok q.1).choose_spec.tidy F m, q.2 F m⟩
  forces L W u e n _ he D q hold hn hu := by
    obtain ⟨F, C⟩ := chosen ok q.1
    have k := forms_ok ok C.mem
    have layer (i) (hi : i ≤ layers) := hold.of_all (.tail _ (List.mem_map_of_mem (List.mem_range.2 (Nat.lt_succ_of_le hi))))
    have bits (i hi e he) : Bits ((stream B i).bits W e) 14 := ((layer i hi).of_all (.head _) e he).bitsOf (.head _)
    have zero (i hi e he) := ((layer i hi).of_all (.head _) e he).zero
    have S : F.Streamed B W := fun i hi e he => have v := val_rules ok C he (bits i hi e he)
      ⟨bits i hi e he, eq_of_small (by simpa only [Ex.val_sub, v.1] using zero i hi e he _ (.head _)) (D.small ..) ((small_if k.1 _).trans (by norm_num)),
        eq_of_small (by simpa only [Ex.val_sub, v.2, pick] using zero i hi e he _ (.tail _ (.head _))) (D.small ..) ((feature_le ok C.mem (forced F C.mem).steady (C.tidy F C.mem) (q.2 F C.mem) (he three)).trans (by norm_num))⟩
    have all := (forced F C.mem).forces L W u _ _ n _ ⟨he _, he _, hn⟩ (D.mono (data_sub C.mem)) (C.tidy F C.mem) (q.2 F C.mem) C.deep
      (fun i hi => (layer i hi).of_all (.tail _ (List.mem_map_of_mem (f := (·.rules B i)) C.mem))) S hu
    rw [row_eq]; intro t o v ht
    have here : In B _ _ n e := ⟨he, rfl, rfl, ht⟩
    have code {e'} (h : In B (e B.card) (e B.slot) n e') (r : row B e' = t) (live : e' channel < width W.weights) (i) (hi : i ≤ layers) :
        spell ((stream B i).bits W e') 0 14 = F.code W.weights v (min i (depth W.weights)) (t - o) (e' channel) := by
      induction i with
      | zero => simpa only [r, zero_min] using (all _ h 0 (Nat.zero_le _)).1 live
      | succ i ih =>
        by_cases c : i < depth W.weights; · simpa only [r, min_eq_left (Nat.succ_le_of_lt c)] using (all _ h _ c).1 live
        have z := zero _ hi _ h.ok _ (List.mem_append_right _ (.head _)); have := (bits _ hi _ h.ok).spell 0 14; have := (bits i (by omega) _ h.ok).spell 0 14
        simp only [Ex.val_mul, Ex.val_sub, Cell.val_number, val_wide C h.ok, show (word (i + 1) skips).val W e' = _ from C.skip i hi, c, live, if_true, if_false, one_mul, Nat.add_sub_cancel] at z
        have := zero_of_le z; rw [min_eq_right (by omega), ← min_eq_right (not_lt.1 c), ← ih (by omega)]; omega
    simp only [body, formed, caps, C.own]
    refine ⟨fun c hc => ?_, fun c hc i hi => ⟨?_, (small_if k.1 _).trans (by norm_num), ?_⟩⟩
    · have h := (here.update (v := byte) (i := c / 8192) (by simp at hc ⊢; omega)).update (v := channel) (i := c % 8192) (by simp; omega)
      have z := (hold.of_all (.head _) _ h.ok).zero _ (.head _)
      have y := val_head ok C h.ok (forced F C.mem).head (code := F.code W.weights v (depth W.weights) (t - o)) (D.mono (data_sub C.mem)) (q.2 F C.mem) ((layer 0 (Nat.zero_le _)).of_all (.tail _ (List.mem_map_of_mem (f := (·.rules B 0)) C.mem))) S
        fun j l => by simpa [C.deep.1] using code (h.update (v := channel) (i := j) (by have := width_le W.weights; simp; omega)) (by simp [t]) (by simpa) _ le_rfl
      rw [Ex.val_sub, y.1] at z
      replace y := y.2.2; simp only [update_self, update_of_ne (show byte ≠ channel by decide)] at y z
      exact ⟨eq_of_small (by simpa [headEx, Batch.token, Nat.div_add_mod, ← row.eq_1] using z) (D.small ..) (y.trans (by norm_num)), y.trans (by norm_num)⟩
    · have h := here.update hc; have z := (S i (by omega) _ h.ok).2.1
      rw [if_ctx_congr .rfl (fun l => by rw [code h (by simp [t]) l _ (by omega)]) fun _ => rfl] at z
      simpa [x] using z
    have quiet (G) (m : G ∈ fs) := (forced G m).quiet W e (C.tidy G m)
    have each (j) (hj : j ≤ layers) : ((F.nowEx B j).val W e = if j ≤ depth W.weights then F.now W.weights v j (t - o) else 0) ∧ ((F.laterEx B j).val W e = if j ≤ depth W.weights then F.later W.weights v j (t - o) else 0) ∧
        (0 ≤ (F.nowEx B j).val W e ∧ (F.nowEx B j).val W e < 64) ∧ 0 ≤ (F.laterEx B j).val W e ∧ (F.laterEx B j).val W e < 64 := by
      split_ifs with c
      · obtain ⟨-, a, b⟩ := all e here j c; exact ⟨a.1, b.1, a.1 ▸ a.2, b.1 ▸ b.2⟩
      · simp [quiet F C.mem j hj ((C.deep.2 j hj).trans (if_neg c))]
    have a := each i (by omega); have b := each (i - 1) (by omega)
    rw [Ex.val_total, List.map_map, List.map_congr_left (g := fun G => G.on 0 W.weights "family" * (G.nowEx B i + if i = 0 then 0 else G.laterEx B (i - 1)).val W e) fun G m => ?_, show List.sum _ = _ from C.own _, Ex.val_add, ← a.1]
    · obtain _ | i := i; · simp; omega
      simp only [Nat.add_sub_cancel] at b; simp [← b.2.1]; omega
    obtain z | z := (C.tidy G m).lead 0 (Nat.zero_le _); swap; · simp [z.2]
    have off (j hj) := quiet G m j hj (((C.tidy G m).lead j hj).resolve_right fun y => absurd (z.symm.trans y.2) (by decide))
    simp [show G.on 0 W.weights "family" = 0 from z, off i (by omega), off (i - 1) (by omega), apply_ite (Ex.val W · e)]
end KL.Menu
