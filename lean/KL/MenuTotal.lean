-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/MenuTotal.lean: the menu's body is filled if its families are. -/
import KL.MenuTop
import KL.ModelHonest
namespace KL.Menu
open Finset Function Spec Nemotron
open Ints (three)
variable [Depth] (fs : List Family) {W : World} {w : Tensors} {B : Batch} {F : Family}
def honest : Body.Honest := ⟨(body fs).Format, ["stream", "stream/x", "stream/features", "head/input"] ++ fs.flatMap (·.keys), commonKeys fs ++ fs.flatMap (·.onceKeys),
  fun B => .all (deeper fs B :: (List.range (layers + 1)).flatMap fun i => fs.map (·.promised B i)), 2 ^ 23⟩
def apart : Prop := (["stream", "stream/x", "stream/features", "head/input"] :: fs.map (·.keys)).Pairwise (∀ k ∈ ·, k ∉ ·) ∧ (commonKeys fs :: fs.map (·.onceKeys)).Pairwise (∀ k ∈ ·, k ∉ ·) ∧ (common fs).reads (commonKeys fs) [] ∧ (both fs).all (·.reads [] [])
instance : Decidable (apart fs) := by unfold apart; infer_instance
variable {fs}
omit [Depth] in
theorem off_rest {a : List String} {l : List Family} {k : Family → List String} (h : (a :: l.map k).Pairwise (∀ k ∈ ·, k ∉ ·)) (x) (m : x ∈ a) (n : x ∈ l.flatMap k) : False :=
  let ⟨_, f, y⟩ := List.mem_flatMap.1 n; (List.pairwise_cons.1 h).1 _ (List.mem_map_of_mem f) x m y
omit [Depth] in
theorem fills_all {k : Family → List String} {Q : Family → World → Prop} : ∀ {l : List Family}, (∀ F ∈ l, Fills (Keyed (k F)) (Q F)) → (l.map k).Pairwise (∀ k ∈ ·, k ∉ ·) → Fills (Keyed (l.flatMap k)) (∀ F ∈ l, Q F ·)
  | [], _, _ => .none nofun
  | _ :: _, h, n => ((h _ (.head _)).append (fills_all (fun r m => h r (.tail _ m)) n.of_cons) (off_rest n)).imp fun W => (List.forall_mem_cons (p := (Q · W))).2
variable (ok : ok fs) (total : ∀ F ∈ fs, F.Total B)
include ok total
/-- **The menu's debts for completeness, under any layout.** -/
theorem packsTotal (hB : suits B) (a : apart fs) : (body fs).PacksTotal (honest fs) B where
  format _ h := h
  once w q :=
    ((q.1.fills a.2.2.1).append (fills_all (fun F m => (total F m).once w ((chosen ok q.1).choose_spec.tidy F m) (q.2 F m)) a.2.1.of_cons) (off_rest a.2.1)).imp
      fun W p D r => .all (List.forall_mem_cons.2 ⟨p.1 ⟨D.small, nofun⟩ r, List.forall_mem_map.2 fun F m => p.2 F m (D.mono fun _ a => List.mem_flatMap.2 ⟨F, m, a⟩) r⟩)
  short w u t q hu ht := by
    obtain ⟨F, C⟩ := chosen ok q.1
    have this (c) : |(body fs).out w u t c| ≤ 2 ^ 15 := by
      simp only [body, C.own]; exact input_le ok C.mem fun x m => (total F C.mem).small x m w u _ (C.tidy F C.mem) (q.2 F C.mem) C.deep hu t (by rw [hB.sizes.2.1] at ht; omega) _
    refine (sum_le_card_nsmul _ _ _ fun c _ => sq_le_sq' (abs_le.1 (this c)).1 (abs_le.1 (this c)).2).trans ?_
    rw [card_range, nsmul_eq_mul]; exact (by decide : ((inputs.top + 1 : ℕ) : ℤ) * (2 ^ 15) ^ 2 ≤ ((2 ^ 23 : ℕ) : ℤ) ^ 2)
  batch L w u _ q hu := by
    obtain ⟨F, C⟩ := chosen ok q.1
    have k := forms_ok ok C.mem
    let K (i a s t c) := F.code w (fun r => u a s (B.start L a s t + r)) (min i (depth w)) (t - B.start L a s t) c
    let as (f : Form) (i) (l : List ℕ) (c) := if c < width w then f.of (K i (l.getD 0 0) (l.getD 1 0) (l.getD 2 0) c) else 0
    refine ((Ends.Model.fills_keys _ fun key i l => if key = "stream" then bit (if l.getD 4 0 < width w then K i (l.getD 1 0) (l.getD 2 0) (l.getD 3 0) (l.getD 4 0) else 0) (l.headD 0) else if key = "stream/x" then as F.x i l (l.getD 3 0)
      else if key = "stream/features" then (if l.getD 4 0 < width w then F.feature w (l.getD 3 0) (l.getD 4 0) (K i (l.getD 0 0) (l.getD 1 0) (l.getD 2 0) (l.getD 4 0)) else 0) else if l.getD 3 0 % 8192 < width w then F.input w (K i (l.getD 0 0) (l.getD 1 0) (l.getD 2 0)) (l.getD 3 0 / 8192) (l.getD 3 0 % 8192) else 0).append
      (fills_all (Q := fun G W => Based (tileData B ++ G.data B ++ B.layout L) W → _ → _ → F.Streamed B W → _ → ∀ i ≤ layers, (G.rules B i).Hold W ∧ (G.promised B i).Hold W) (fun G m => (C.others G m).elim
        (fun e => ((total F C.mem).live L w u _ (C.tidy F C.mem) (q.2 F C.mem) C.deep hu).mono (by rw [e]; exact fun _ => id) fun _ p D a b c d => by rw [e] at D ⊢; exact p D a b c d) fun z => ((total G m).off w (C.tidy G m) (q.2 G m) z).imp fun _ p _ r _ _ _ => p r) a.1.of_cons) (off_rest a.1)).imp ?_
    rintro W ⟨p, r⟩ D rfl rows
    simp only [List.forall_mem_cons, String.reduceEq, if_true, if_false] at p
    obtain ⟨p1, p2, p3, p4, -⟩ := p
    replace p1 (i e) : (stream B i).bits W e = bit (if e channel < width W.weights then K i (e B.card) (e B.slot) (row B e) (e channel) else 0) :=
      funext fun j => (p1 i _ (by rw [bit, abs_le]; omega)).trans (by simp [stream])
    have bits (i e) : Bits ((stream B i).bits W e) 14 := p1 i e ▸ bit_bits _ _
    have code (i e) (he : Ok e) (live : e channel < width W.weights) : spell ((stream B i).bits W e) 0 14 = K i (e B.card) (e B.slot) (row B e) (e channel) := by
      have := ((total F C.mem).range _ (fun r => u (e B.card) (e B.slot) (B.start L (e B.card) (e B.slot) (row B e) + r)) _ (C.tidy F C.mem) (q.2 F C.mem) C.deep (fun _ _ => hu ..)
        (row B e - B.start L (e B.card) (e B.slot) (row B e)) (by have := he B.span; have := he pos; have := hB.1.2.2.2.1; simp [row] at *; omega)).1 _ (min_le_right i _) _ live
      rw [p1, if_pos live, spell_bit, Int.emod_eq_of_lt this.1 this.2]
    have is {f : Form} (i e) (he : Ok e) (l) : as f i (e B.card :: e B.slot :: row B e :: l) (e channel) = if e channel < width W.weights then f.of (spell ((stream B i).bits W e) 0 14) else 0 :=
      if_ctx_congr .rfl (fun l => by rw [code i e he l]; rfl) fun _ => rfl
    have S : F.Streamed B W := fun i _ e he => ⟨bits i e, (p2 i _ ((small_if k.1 _).trans (by norm_num))).trans (by simpa using is i e he _), (p3 i _ ((feature_le ok C.mem (total F C.mem).steady (C.tidy F C.mem) (q.2 F C.mem) (by simpa using he three)).trans (by norm_num))).trans (by by_cases l : e channel < width W.weights; exacts [by rw [code i e he l]; simp, by simp [l]])⟩
    replace r (G m) := r G m (D.mono (data_sub m)) rfl rows S fun i _ => code i
    have two (e he x) (m : x ∈ both fs) : prime ∣ x.val W e :=
      have ⟨V, b, y, z⟩ := q.1; Ex.reads_eq b ⟨D.small, nofun⟩ y.symm (keys := []) nofun x (List.all_eq_true.1 a.2.2.2 x m) he ▸ (z.of_all (.head _) e he).zero x (by simp [m])
    have deep : (deeper fs B).Hold W := fun e he => ⟨List.forall_mem_append.2 ⟨List.forall_mem_map.2 fun i _ => by
      rw [Ex.val_sub, Ex.val_mul, val_wide C he, show Ex.val W (.leaf (stream B i).table (_ :: (stream B i).ixs)) e = (stream B i).bits W e _ from rfl, p1]; split_ifs <;> simp [bit], List.forall_mem_flatMap.2 fun i hi => List.forall_mem_flatMap.2 fun G m => List.forall_mem_flatMap.2 fun p hp => List.forall_mem_map.2 fun q hq => by
      have t (p) (hp : p ∈ G.inside) := two e he _ (List.mem_append_right _ (List.mem_append_left _ (List.mem_flatMap.2 ⟨i, hi, List.mem_flatMap.2 ⟨G, m, List.mem_map_of_mem hp⟩⟩)))
      have u := t p hp; have v := t q (List.mem_filter.1 hq).1
      simp only [Family.partOf, Ex.val_sub, Ex.val_mul, of_decide_eq_true (List.mem_filter.1 hq).2] at u v ⊢
      exact ((u.mul_right (1 - (G.switch (i + 1) q.2).val W e)).add (v.mul_left ((G.switch (i + 1) p.1).val W e))).trans (dvd_of_eq (by ring))⟩, nofun, nofun⟩
    refine ⟨.all (List.forall_mem_cons.2 ⟨fun e he => ⟨List.forall_mem_append.2 ⟨?_, two e he⟩, nofun, nofun⟩, List.forall_mem_map.2 fun i hi => ?_⟩),
      .all (List.forall_mem_cons.2 ⟨deep, List.forall_mem_flatMap.2 fun i hi => List.forall_mem_map.2 fun G m => (r G m i (Nat.le_of_lt_succ (List.mem_range.1 hi))).2⟩)⟩
    · have v := val_head ok C he (total F C.mem).head (code := K layers (e B.card) (e B.slot) (row B e)) (D.mono (data_sub C.mem)) (q.2 F C.mem) (r F C.mem 0 (Nat.zero_le _)).1 S
        fun j l => by simpa using code layers _ (he.update (v := channel) (i := j) (by have := width_le W.weights; simp; omega)) (by simpa)
      have : e channel ≤ 8191 := he channel
      have h := p4 layers [e B.card, e B.slot, row B e, 8192 * e byte + e channel]
      simp only [List.getD_cons_succ, List.getD_cons_zero, show (8192 * e byte + e channel) / 8192 = e byte by omega, show (8192 * e byte + e channel) % 8192 = e channel by omega] at h
      replace h : (headEx B).val W e = _ := (by simp [headEx, headInput, Ends.Model.cell, Batch.token, ← row.eq_1] : _ = _).trans (h (v.2.2.trans (by norm_num)))
      simp only [headRules, List.forall_mem_cons, Ex.val_sub, v.1, Ex.val_mul (headEx B), h, v.2.1, val_wide C he]
      split_ifs <;> simp
    have hi := Nat.le_of_lt_succ (List.mem_range.1 hi)
    refine .all (List.forall_mem_cons.2 ⟨fun e he => ⟨List.forall_mem_append.2 ⟨?_, ?_⟩, List.forall_mem_singleton.2 (bits i e), nofun⟩, List.forall_mem_map.2 fun G m => (r G m i hi).1⟩)
    · have v := val_rules ok C he (bits i e); have s := S i hi e he
      simp only [List.forall_mem_cons, Ex.val_sub, v.1, v.2, Ex.val_mul (x B i), s.2.1, s.2.2, val_wide C he, pick]
      split_ifs <;> simp
    obtain _ | i := i; · nofun
    simp only [Nat.succ_ne_zero, if_false, List.forall_mem_singleton, Ex.val_mul, Ex.val_sub, Cell.val_number, val_wide C he, show (word (i + 1) skips).val W e = _ from C.skip i hi]
    split_ifs with c l m <;> try (simp; done)
    rw [code _ e he m, code _ e he m]
    simp [K, min_eq_right (not_lt.1 c), min_eq_right (Nat.le_succ_of_le (not_lt.1 c))]
omit total in
/-- No sum of the head passes its bound, or that of the cap. -/
theorem logit_of (q : (body fs).Format w) {u t v} (range' : ∀ F, Chosen fs w F → 4096 * F.length w (F.code w u (depth w) t) ≤ F.squares.val (ofWeights w) (fun _ => 0) ∨ capped w = 1 ∧ w 0 "model/head_cap" [0] * F.length w (F.code w u (depth w) t) ≤ 4 ^ 36) (hv : v ≤ line.top) : let x := ∑ c ∈ range (inputs.top + 1), (body fs).out w u t c * w 0 "head/lines" [v, c]
    (|w 0 "model/gain" [0] * x| ≤ if w 0 "head/unused" [v] = 1 then 0 else (logit : ℤ)) ∧ (∀ G ∈ fs, G.on 0 w "family" = 1 → G.squares.val (ofWeights w) (fun _ => 0) = 0 → x = 0) ∨ capped w = 1 ∧ |x| ≤ if w 0 "head/unused" [v] = 1 then 0 else 2 ^ 36 := by
  obtain ⟨F, C⟩ := chosen ok q.1
  have T := C.tidy F C.mem; have s := range' F C; have cap := (T.words ("head_cap", 44) (by simp [numbers])).1; have l := C.lines v hv; have g := C.logit
  have e : ∑ c ∈ range (inputs.top + 1), (body fs).out w u t c ^ 2 = F.length w (F.code w u (depth w) t) := by
    have le := width_le w; have few := (heads_ok ok C.mem).1
    rw [show inputs.top + 1 = 3 * 8192 from rfl, sum_range_mul, sum_congr rfl fun j _ => (sum_congr rfl (g := fun c => if c < width w then F.input w (F.code w u (depth w) t) j c ^ 2 else 0) fun c hc => ?_).trans
      ((sum_filter ..).symm.trans (sum_congr (s₂ := range (width w)) (by ext; simp; omega) fun _ _ => rfl))]
    · unfold Family.input Family.length; split; · simp [sum_range_succ]
      generalize F.head = h at few
      rcases h with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | _⟩⟩⟩ <;> simp [sum_range_succ, show ∀ x, Form.of (0, []) x = 0 from fun _ => rfl, add_assoc] at few ⊢
    · have := mem_range.1 hc
      simp [body, C.own, show (8192 * j + c) / 8192 = j by omega, Nat.mod_eq_of_lt this]
  have a := sum_nonneg (s := range (inputs.top + 1)) fun c _ => sq_nonneg ((body fs).out w u t c)
  have key (G M : ℤ) (pos : 0 ≤ M) (h : G ^ 2 * w 0 "model/head_cap" [0] * F.length w (F.code w u (depth w) t) ≤ M ^ 2) :
      |G * ∑ c ∈ range (inputs.top + 1), (body fs).out w u t c * w 0 "head/lines" [v, c]| ≤ if w 0 "head/unused" [v] = 1 then 0 else M := by
    simp only [mul_sum, ← mul_assoc]
    refine cauchy (by split <;> simp [pos]) ?_
    simp only [mul_pow, ← mul_sum, String.reduceAppend] at cap ⊢
    have n := sq_nonneg G
    refine (mul_le_mul_of_nonneg_left l.1 (mul_nonneg n a)).trans ?_
    split_ifs with z; · simp [z]
    rw [e] at a ⊢; generalize inputs.top + 1 = N at *; nlinarith [mul_nonneg (mul_nonneg (mul_nonneg n a) cap) l.2]
  refine s.imp (fun s => ⟨key _ _ (by simp) ?_, fun G m up z => by
    obtain rfl := (C.others G m).resolve_right (by omega)
    simpa using key 1 0 le_rfl (by rw [e] at a; simp [show G.length w (G.code w u (depth w) t) = 0 by omega])⟩) (.imp_right fun s => by simpa only [one_mul] using key 1 _ (by simp) (by linarith))
  have := mul_le_mul_of_nonneg_left s (mul_nonneg (sq_nonneg (w 0 "model/gain" [0])) cap)
  simp only [String.reduceAppend] at this; linarith
theorem logit_le (q : (body fs).Format w) {u t v} (hu : ∀ t c, |u t c| ≤ (most : ℤ)) (ht : t < 32 * B.spans) (hv : v ≤ line.top) : let x := ∑ c ∈ range (inputs.top + 1), (body fs).out w u t c * w 0 "head/lines" [v, c]
    (|w 0 "model/gain" [0] * x| ≤ if w 0 "head/unused" [v] = 1 then 0 else (logit : ℤ)) ∧ (∀ G ∈ fs, G.on 0 w "family" = 1 → G.squares.val (ofWeights w) (fun _ => 0) = 0 → x = 0) ∨ capped w = 1 ∧ |x| ≤ if w 0 "head/unused" [v] = 1 then 0 else 2 ^ 36 :=
  logit_of ok q (fun F C => ((total F C.mem).range w u _ (C.tidy F C.mem) (q.2 F C.mem) C.deep hu t ht).2) hv
end KL.Menu
