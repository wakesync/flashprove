-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/ReachMenu.lean: what a family owes if requests are dealt over slots, and the body that follows (after MenuTop, MenuTotal and MenuParts). -/
import KL.ReachDeal
import KL.MenuTotal
import KL.MenuParts
namespace KL.Reach
open Finset Function Spec Nemotron Menu
open Ints (three)
variable [Deal]
/-- The row of the request at a place. -/
def clock (e : Env) : ℕ := Deal.time (e room.card) (e room.slot) (row room e)
/-- A place of request ρ, on a row under n. -/
structure At (ρ n : ℕ) (e : Env) : Prop where
  ok : Ok e
  request : Deal.request (e room.card) = ρ
  row : clock e < n
/-- P holds at each place (a, s, r) of request ρ whose row t is under n. -/
def Each (ρ n : ℕ) (P : (a s r t : ℕ) → Prop) : Prop := ∀ a ≤ 7, ∀ s ≤ 1, ∀ r < 8192, Deal.request a = ρ → Deal.time a s r < n → P a s r (Deal.time a s r)
def Fed (W : World) (most top ρ n : ℕ) (u : ℕ → ℕ → ℤ) : Prop := Each ρ n fun a s r t => ∀ c ≤ top, W embedded [a, s, r, c] = u t c ∧ |u t c| ≤ (most : ℤ)
/-- All slots have the rows of their requests. -/
def Filled (W : World) (top : ℕ) (u : ℕ → ℕ → ℕ → ℤ) : Prop := ∀ a ≤ 7, ∀ s ≤ 1, ∀ r < 8192, ∀ c ≤ top, W embedded [a, s, r, c] = u (Deal.request a) (Deal.time a s r) c
variable {ρ n : ℕ} {e : Env} {W : World} {w : Tensors}
theorem clock_update {v : Var} {i} (hv : 4 ≤ v.name) : clock (update e v i) = clock e := by
  rw [clock, update_other (by simp; omega), update_other (by simp; omega), row_update (by omega) (by omega), clock]
theorem At.update (h : At ρ n e) {v : Var} {i} (hi : i ≤ v.top) (hv : 4 ≤ v.name := by simp) : At ρ n (update e v i) :=
  ⟨h.ok.update hi, by rw [update_other (by simp; omega), h.request], by rw [clock_update hv]; exact h.row⟩
omit [Deal] in
theorem place (he : Ok e) : e room.card ≤ 7 ∧ e room.slot ≤ 1 ∧ row room e < 8192 := by have : _ ≤ 255 := he room.span; have : _ ≤ 31 := he pos; exact ⟨he _, he _, by unfold row; omega⟩
theorem Each.at {P} (h : Each ρ n P) (he : At ρ n e) : P (e room.card) (e room.slot) (row room e) (clock e) := h _ (place he.ok).1 _ (place he.ok).2.1 _ (place he.ok).2.2 he.request he.row
theorem Each.of {P : ℕ → ℕ → ℕ → ℕ → Prop} (h : ∀ e a s r, At ρ n e → Ints.Here room a s r e → P a s r (Deal.time a s r)) : Each ρ n P := fun a ha s hs r hr x y => by
  have H : Ints.Here room a s r (update (update (update (update (fun _ => 0) room.card a) room.slot s) room.span (r / 32)) pos (r % 32)) :=
    ⟨(((ok_zero.update ha).update hs).update (by simp; omega)).update (by simp; omega), by simp, by simp, by simp [row]; omega⟩
  exact h _ a s r ⟨H.ok, H.card.symm ▸ x, by rwa [clock, H.card, H.slot, H.row]⟩ H
theorem clock_lt (ok : Deal.ok) (he : Ok e) : clock e < 8192 * Deal.n ∧ 8192 * Deal.n ≤ 2 ^ 17 := by
  have := Deal.chunk_lt (a := e room.card) (s := e room.slot) ok; have := (place he).2.2; unfold clock Deal.time; omega

variable [Depth]
section
variable (F : Family)
/-- **What a family owes for soundness.** -/
structure Dealt : Prop where
  format : ∀ W, Based F.onceData W → F.Tidy W.weights → F.once.Hold W → F.Format W.weights
  one : ∀ i ≤ layers, ∀ t ∈ F.tabs room i, t.One (Menu.tileData room ++ F.data room) fun w => F.Tidy w ∧ F.Format w
  forces : ∀ W (u : ℕ → ℕ → ℤ) ρ n d, Based (Menu.tileData room ++ F.data room) W → F.Tidy W.weights → F.Format W.weights → F.Deep W.weights d →
    (∀ i ≤ layers, (F.rules room i).Hold W) → F.Streamed room W → Fed W most channel.top ρ n u → ∀ e, At ρ n e → let t := clock e; ∀ i ≤ d,
      (e channel < width W.weights → spell ((stream room i).bits W e) 0 14 = F.code W.weights u i t (e channel)) ∧
      ((F.nowEx room i).val W e = F.now W.weights u i t ∧ 0 ≤ F.now W.weights u i t ∧ F.now W.weights u i t < 64) ∧
      (F.laterEx room i).val W e = F.later W.weights u i t ∧ 0 ≤ F.later W.weights u i t ∧ F.later W.weights u i t < 64
  quiet : ∀ (W : World) e, F.Tidy W.weights → ∀ i ≤ layers, F.on i W.weights (F.lead i) = 0 → (F.nowEx room i).val W e = 0 ∧ (F.laterEx room i).val W e = 0
  plain : F.ownHead = none ∧ F.fixed = none := by exact ⟨rfl, rfl⟩
/-- **What a family owes for completeness.** -/
structure Served : Prop where
  once : ∀ w, F.Tidy w → F.Format w → Fills (Keyed F.onceKeys) fun W => Based F.onceData W → W.weights = w → F.once.Hold W
  range : ∀ w u d, F.Tidy w → F.Format w → F.Deep w d → (∀ t c, |u t c| ≤ (most : ℤ)) → ∀ t < 2 ^ 17, (∀ i ≤ d, ∀ c < width w, 0 ≤ F.code w u i t c ∧ F.code w u i t c < 2 ^ 14) ∧
    4096 * F.length w (F.code w u d t) ≤ F.squares.val (ofWeights w) (fun _ => 0)
  live : ∀ w (u : ℕ → ℕ → ℕ → ℤ) d, F.Tidy w → F.Format w → F.Deep w d → (∀ ρ t c, |u ρ t c| ≤ (most : ℤ)) → Fills (Keyed F.keys) fun W =>
    Based (Menu.tileData room ++ F.data room) W → W.weights = w → Filled W channel.top u → F.Streamed room W →
    (∀ i ≤ layers, ∀ e, Ok e → e channel < width w → spell ((stream room i).bits W e) 0 14 = F.code w (u (Deal.request (e room.card))) (min i d) (clock e) (e channel)) →
    ∀ i ≤ layers, (F.rules room i).Hold W ∧ (F.promised room i).Hold W
  off : ∀ w, F.Tidy w → F.Format w → F.on 0 w "family" = 0 → Fills (Keyed F.keys) fun W => W.weights = w → ∀ i ≤ layers, (F.rules room i).Hold W ∧ (F.promised room i).Hold W
  plain : F.ownHead = none ∧ F.fixed = none := by exact ⟨rfl, rfl⟩
end
omit [Depth] in
/-- **What a body owes**, on the slots. -/
structure Deals (M : Body) : Prop where
  format : ∀ W, Based M.onceData W → M.once.Hold W → M.Format W.weights
  one : ∀ t ∈ M.tabs room, t.One (M.data room) M.Format
  forces : ∀ W (u : ℕ → ℕ → ℤ) ρ n e, At ρ n e → Based (M.data room) W → M.Format W.weights → (M.rules room).Hold W → Fed W M.most M.channel.top ρ n u → let t := clock e; let l := [e room.card, e room.slot, row room e]
    (∀ c ≤ M.inputs.top, W M.outName (l ++ [c]) = M.out W.weights u t c ∧ |M.out W.weights u t c| ≤ 2 ^ 15 + 7) ∧
      ∀ c ≤ M.channel.top, ∀ i < M.probes, W (M.probedName i) (l ++ [c]) = M.probed W.weights u i t c ∧ |M.probed W.weights u i t c| ≤ 2 ^ 15 + 7 ∧
        (M.cappedEx room i).val W e = M.capped W.weights u i t ∧ 0 ≤ M.capped W.weights u i t ∧ M.capped W.weights u i t < 2 ^ 7
omit [Depth] in
structure Serves (M : Body) (H : Body.Honest) : Prop where
  format : ∀ w, H.Valid w → M.Format w
  once : ∀ w, H.Valid w → Fills (Keyed H.onceKeys) fun W => Based M.onceData W → W.weights = w → M.once.Hold W
  batch : ∀ w (u : ℕ → ℕ → ℕ → ℤ), H.Valid w → (∀ ρ t c, |u ρ t c| ≤ (M.most : ℤ)) → Fills (Keyed H.keys) fun W => Based (M.data room) W → W.weights = w → Filled W M.channel.top u → (M.rules room).Hold W ∧ (H.promised room).Hold W
  short : ∀ w u t, H.Valid w → ∑ c ∈ range (M.inputs.top + 1), M.out w u t c ^ 2 ≤ (H.length : ℤ) ^ 2

variable {fs : List Family} {F : Family}
omit [Deal] in
theorem headed (h : F.ownHead = none ∧ F.fixed = none) : F.Headed room ∧ F.Steady := ⟨fun _ m => (by rw [h.1] at m; cases m), fun _ m => (by rw [h.2] at m; cases m)⟩
omit [Deal] in
theorem data_in (m : F ∈ fs) : Menu.tileData room ++ F.data room ⊆ (body fs).data room := by simpa using data_sub (B := room) (D := []) m
omit [Deal] [Depth] in
theorem laid {D} (h : Based D W) : Based (D ++ room.layout fun _ _ _ => false) W := by rwa [show (room.layout fun _ _ _ => false) = [] from rfl, List.append_nil]
variable (ok : ok fs)
include ok
theorem deals (forced : ∀ F ∈ fs, Dealt F) : Deals (body fs) where
  format W D h := have p : (common fs).Passes [] W.weights := ⟨W, ⟨D.small, nofun⟩, rfl, h.of_all (.head _)⟩
    ⟨p, fun F m => (forced F m).format W (D.mono fun _ a => List.mem_flatMap.2 ⟨F, m, a⟩) ((chosen ok p).choose_spec.tidy F m) (h.of_all (.tail _ (List.mem_map_of_mem m)))⟩
  one := List.forall_mem_flatMap.2 fun i hi => List.forall_mem_flatMap.2 fun F m t ht W W' e he p p' q =>
    (forced F m).one i (Nat.le_of_lt_succ (List.mem_range.1 hi)) t ht W W' e he (p.mono (data_in m)) (p'.mono (data_in m)) ⟨(chosen ok q.1).choose_spec.tidy F m, q.2 F m⟩
  forces W u ρ n e here D q hold hu := by
    obtain ⟨F, C⟩ := chosen ok q.1
    have k := forms_ok ok C.mem; have pl := headed (forced F C.mem).plain
    have layer (i) (hi : i ≤ layers) := hold.of_all (.tail _ (List.mem_map_of_mem (List.mem_range.2 (Nat.lt_succ_of_le hi))))
    have bits (i hi e he) : Bits ((stream room i).bits W e) 14 := ((layer i hi).of_all (.head _) e he).bitsOf (.head _)
    have zero (i hi e he) := ((layer i hi).of_all (.head _) e he).zero
    have S : F.Streamed room W := fun i hi e he => have v := val_rules ok C he (bits i hi e he)
      ⟨bits i hi e he, eq_of_small (by simpa only [Ex.val_sub, v.1] using zero i hi e he _ (.head _)) (D.small ..) ((small_if k.1 _).trans (by norm_num)),
        eq_of_small (by simpa only [Ex.val_sub, v.2, pick] using zero i hi e he _ (.tail _ (.head _))) (D.small ..) ((feature_le ok C.mem pl.2 (C.tidy F C.mem) (q.2 F C.mem) (he three)).trans (by norm_num))⟩
    have all := (forced F C.mem).forces W u ρ n _ (D.mono (data_in C.mem)) (C.tidy F C.mem) (q.2 F C.mem) C.deep
      (fun i hi => (layer i hi).of_all (.tail _ (List.mem_map_of_mem (f := (·.rules room i)) C.mem))) S hu
    intro t l
    have code {e'} (h : At ρ n e') (r : clock e' = t) (live : e' channel < width W.weights) (i) (hi : i ≤ layers) :
        spell ((stream room i).bits W e') 0 14 = F.code W.weights u (min i (depth W.weights)) t (e' channel) := by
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
      have y := val_head ok C h.ok pl.1 (code := F.code W.weights u (depth W.weights) t) (laid (D.mono (data_in C.mem))) (q.2 F C.mem) ((layer 0 (Nat.zero_le _)).of_all (.tail _ (List.mem_map_of_mem (f := (·.rules room 0)) C.mem))) S
        fun j l => by simpa [C.deep.1] using code (h.update (v := channel) (i := j) (by have := width_le W.weights; simp; omega)) (by simp [t, clock_update]) (by simpa) _ le_rfl
      rw [Ex.val_sub, y.1] at z
      replace y := y.2.2; simp only [update_self, update_of_ne (show byte ≠ channel by decide)] at y z
      exact ⟨eq_of_small (by simpa [l, headEx, Batch.token, Nat.div_add_mod, ← row.eq_1] using z) (D.small ..) (y.trans (by norm_num)), y.trans (by norm_num)⟩
    · have h := here.update hc; have z := (S i (by omega) _ h.ok).2.1
      rw [if_ctx_congr .rfl (fun l => by rw [code h (by simp [t, clock_update]) l _ (by omega)]) fun _ => rfl] at z
      simpa [x, l] using z
    have quiet (G) (m : G ∈ fs) := (forced G m).quiet W e (C.tidy G m)
    have each (j) (hj : j ≤ layers) : ((F.nowEx room j).val W e = if j ≤ depth W.weights then F.now W.weights u j t else 0) ∧ ((F.laterEx room j).val W e = if j ≤ depth W.weights then F.later W.weights u j t else 0) ∧
        (0 ≤ (F.nowEx room j).val W e ∧ (F.nowEx room j).val W e < 64) ∧ 0 ≤ (F.laterEx room j).val W e ∧ (F.laterEx room j).val W e < 64 := by
      split_ifs with c
      · obtain ⟨-, a, b⟩ := all e here j c; exact ⟨a.1, b.1, a.1 ▸ a.2, b.1 ▸ b.2⟩
      · simp [quiet F C.mem j hj ((C.deep.2 j hj).trans (if_neg c))]
    have a := each i (by omega); have b := each (i - 1) (by omega)
    rw [Ex.val_total, List.map_map, List.map_congr_left (g := fun G => G.on 0 W.weights "family" * (G.nowEx room i + if i = 0 then 0 else G.laterEx room (i - 1)).val W e) fun G m => ?_, show List.sum _ = _ from C.own _, Ex.val_add, ← a.1]
    · obtain _ | i := i; · simp; omega
      simp only [Nat.add_sub_cancel] at b; simp [← b.2.1]; omega
    obtain z | z := (C.tidy G m).lead 0 (Nat.zero_le _); swap; · simp [z.2]
    have off (j hj) := quiet G m j hj (((C.tidy G m).lead j hj).resolve_right fun y => absurd (z.symm.trans y.2) (by decide))
    simp [show G.on 0 W.weights "family" = 0 from z, off i (by omega), off (i - 1) (by omega), apply_ite (Ex.val W · e)]
theorem serves (fair : Deal.ok) (total : ∀ F ∈ fs, Served F) (a : apart fs) : Serves (body fs) (honest fs) where
  format _ h := h
  once w q :=
    ((q.1.fills a.2.2.1).append (fills_all (fun F m => (total F m).once w ((chosen ok q.1).choose_spec.tidy F m) (q.2 F m)) a.2.1.of_cons) (off_rest a.2.1)).imp
      fun W p D r => .all (List.forall_mem_cons.2 ⟨p.1 ⟨D.small, nofun⟩ r, List.forall_mem_map.2 fun F m => p.2 F m (D.mono fun _ a => List.mem_flatMap.2 ⟨F, m, a⟩) r⟩)
  short w u t q := by
    obtain ⟨F, C⟩ := chosen ok q.1
    have this (c) : |(body fs).out w u t c| ≤ 2 ^ 15 := by
      simp only [body, C.own]; exact input_le ok C.mem fun x m => by rw [(total F C.mem).plain.1] at m; cases m
    refine (sum_le_card_nsmul _ _ _ fun c _ => sq_le_sq' (abs_le.1 (this c)).1 (abs_le.1 (this c)).2).trans ?_
    rw [card_range, nsmul_eq_mul]; exact (by decide : ((inputs.top + 1 : ℕ) : ℤ) * (2 ^ 15) ^ 2 ≤ ((2 ^ 23 : ℕ) : ℤ) ^ 2)
  batch w u q hu := by
    obtain ⟨F, C⟩ := chosen ok q.1
    have k := forms_ok ok C.mem; have pl := headed (total F C.mem).plain
    let K (i a s t c) := F.code w (u (Deal.request a)) (min i (depth w)) (Deal.time a s t) c
    let as (f : Form) (i) (l : List ℕ) (c) := if c < width w then f.of (K i (l.getD 0 0) (l.getD 1 0) (l.getD 2 0) c) else 0
    refine ((Ends.Model.fills_keys _ fun key i l => if key = "stream" then bit (if l.getD 4 0 < width w then K i (l.getD 1 0) (l.getD 2 0) (l.getD 3 0) (l.getD 4 0) else 0) (l.headD 0) else if key = "stream/x" then as F.x i l (l.getD 3 0)
      else if key = "stream/features" then (if l.getD 4 0 < width w then F.feature w (l.getD 3 0) (l.getD 4 0) (K i (l.getD 0 0) (l.getD 1 0) (l.getD 2 0) (l.getD 4 0)) else 0) else if l.getD 3 0 % 8192 < width w then F.input w (K i (l.getD 0 0) (l.getD 1 0) (l.getD 2 0)) (l.getD 3 0 / 8192) (l.getD 3 0 % 8192) else 0).append
      (fills_all (Q := fun G W => Based (Menu.tileData room ++ G.data room) W → _ → _ → F.Streamed room W → _ → ∀ i ≤ layers, (G.rules room i).Hold W ∧ (G.promised room i).Hold W) (fun G m => (C.others G m).elim
        (fun e => ((total F C.mem).live w u _ (C.tidy F C.mem) (q.2 F C.mem) C.deep hu).mono (by rw [e]; exact fun _ => id) fun _ p D a b c d => by rw [e] at D ⊢; exact p D a b c d) fun z => ((total G m).off w (C.tidy G m) (q.2 G m) z).imp fun _ p _ r _ _ _ => p r) a.1.of_cons) (off_rest a.1)).imp ?_
    rintro W ⟨p, r⟩ D rfl rows
    simp only [List.forall_mem_cons, String.reduceEq, if_true, if_false] at p
    obtain ⟨p1, p2, p3, p4, -⟩ := p
    replace p1 (i e) : (stream room i).bits W e = bit (if e channel < width W.weights then K i (e room.card) (e room.slot) (row room e) (e channel) else 0) :=
      funext fun j => (p1 i _ (by rw [bit, abs_le]; omega)).trans (by simp [stream])
    have bits (i e) : Bits ((stream room i).bits W e) 14 := p1 i e ▸ bit_bits _ _
    have code (i e) (he : Ok e) (live : e channel < width W.weights) : spell ((stream room i).bits W e) 0 14 = K i (e room.card) (e room.slot) (row room e) (e channel) := by
      have := ((total F C.mem).range _ (u (Deal.request (e room.card))) _ (C.tidy F C.mem) (q.2 F C.mem) C.deep (fun _ _ => hu ..) (clock e) ((clock_lt fair he).1.trans_le (clock_lt fair he).2)).1 _ (min_le_right i _) _ live
      rw [p1, if_pos live, spell_bit]; exact Int.emod_eq_of_lt this.1 this.2
    have is {f : Form} (i e) (he : Ok e) (l) : as f i (e room.card :: e room.slot :: row room e :: l) (e channel) = if e channel < width W.weights then f.of (spell ((stream room i).bits W e) 0 14) else 0 :=
      if_ctx_congr .rfl (fun l => by rw [code i e he l]; rfl) fun _ => rfl
    have S : F.Streamed room W := fun i _ e he => ⟨bits i e, (p2 i _ ((small_if k.1 _).trans (by norm_num))).trans (by simpa using is i e he _), (p3 i _ ((feature_le ok C.mem pl.2 (C.tidy F C.mem) (q.2 F C.mem) (by simpa using he three)).trans (by norm_num))).trans (by by_cases l : e channel < width W.weights; exacts [by rw [code i e he l]; simp, by simp [l]])⟩
    replace r (G m) := r G m (D.mono (data_in m)) rfl rows S fun i _ => code i
    have two (e he x) (m : x ∈ both fs) : prime ∣ x.val W e :=
      have ⟨V, b, y, z⟩ := q.1; Ex.reads_eq b ⟨D.small, nofun⟩ y.symm (keys := []) nofun x (List.all_eq_true.1 a.2.2.2 x m) he ▸ (z.of_all (.head _) e he).zero x (by simp [m])
    have deep : (deeper fs room).Hold W := fun e he => ⟨List.forall_mem_append.2 ⟨List.forall_mem_map.2 fun i _ => by
      rw [Ex.val_sub, Ex.val_mul, val_wide C he, show Ex.val W (.leaf (stream room i).table (_ :: (stream room i).ixs)) e = (stream room i).bits W e _ from rfl, p1]; split_ifs <;> simp [bit], List.forall_mem_flatMap.2 fun i hi => List.forall_mem_flatMap.2 fun G m => List.forall_mem_flatMap.2 fun p hp => List.forall_mem_map.2 fun q hq => by
      have t (p) (hp : p ∈ G.inside) := two e he _ (List.mem_append_right _ (List.mem_append_left _ (List.mem_flatMap.2 ⟨i, hi, List.mem_flatMap.2 ⟨G, m, List.mem_map_of_mem hp⟩⟩)))
      have u := t p hp; have v := t q (List.mem_filter.1 hq).1
      simp only [Family.partOf, Ex.val_sub, Ex.val_mul, of_decide_eq_true (List.mem_filter.1 hq).2] at u v ⊢
      exact ((u.mul_right (1 - (G.switch (i + 1) q.2).val W e)).add (v.mul_left ((G.switch (i + 1) p.1).val W e))).trans (dvd_of_eq (by ring))⟩, nofun, nofun⟩
    refine ⟨.all (List.forall_mem_cons.2 ⟨fun e he => ⟨List.forall_mem_append.2 ⟨?_, two e he⟩, nofun, nofun⟩, List.forall_mem_map.2 fun i hi => ?_⟩),
      .all (List.forall_mem_cons.2 ⟨deep, List.forall_mem_flatMap.2 fun i hi => List.forall_mem_map.2 fun G m => (r G m i (Nat.le_of_lt_succ (List.mem_range.1 hi))).2⟩)⟩
    · have v := val_head ok C he pl.1 (code := K layers (e room.card) (e room.slot) (row room e)) (laid (D.mono (data_in C.mem))) (q.2 F C.mem) (r F C.mem 0 (Nat.zero_le _)).1 S
        fun j l => by simpa using code layers _ (he.update (v := channel) (i := j) (by have := width_le W.weights; simp; omega)) (by simpa)
      have : e channel ≤ 8191 := he channel
      have h := p4 layers [e room.card, e room.slot, row room e, 8192 * e byte + e channel]
      simp only [List.getD_cons_succ, List.getD_cons_zero, show (8192 * e byte + e channel) / 8192 = e byte by omega, show (8192 * e byte + e channel) % 8192 = e channel by omega] at h
      replace h : (headEx room).val W e = _ := (by simp [headEx, headInput, Ends.Model.cell, Batch.token, ← row.eq_1] : _ = _).trans (h (v.2.2.trans (by norm_num)))
      simp only [headRules, List.forall_mem_cons, Ex.val_sub, v.1, Ex.val_mul (headEx room), h, v.2.1, val_wide C he]
      split_ifs <;> simp
    have hi := Nat.le_of_lt_succ (List.mem_range.1 hi)
    refine .all (List.forall_mem_cons.2 ⟨fun e he => ⟨List.forall_mem_append.2 ⟨?_, ?_⟩, List.forall_mem_singleton.2 (bits i e), nofun⟩, List.forall_mem_map.2 fun G m => (r G m i hi).1⟩)
    · have v := val_rules ok C he (bits i e); have s := S i hi e he
      simp only [List.forall_mem_cons, Ex.val_sub, v.1, v.2, Ex.val_mul (x room i), s.2.1, s.2.2, val_wide C he, pick]
      split_ifs <;> simp
    obtain _ | i := i; · nofun
    simp only [Nat.succ_ne_zero, if_false, List.forall_mem_singleton, Ex.val_mul, Ex.val_sub, Cell.val_number, val_wide C he, show (word (i + 1) skips).val W e = _ from C.skip i hi]
    split_ifs with c l m <;> try (simp; done)
    rw [code _ e he m, code _ e he m]
    simp [K, min_eq_right (not_lt.1 c), min_eq_right (Nat.le_succ_of_le (not_lt.1 c))]
omit ok

/-! ## In parts -/
variable {K : Parts} {ms ax} (c : parted K F room)
include c
local notation "G" => F.inParts K ms ax
theorem based_at {U : World} (S : K.Shows (has K F) W U) (small : (∀ n l, 2 * |W n l| < prime) → ∀ n l, 2 * |U n l| < prime) (b : Based (Menu.tileData room ++ (G).data room) W) : Based (Menu.tileData room ++ F.data room) U :=
  (based_seen (ms := ms) (ax := ax) c S small (laid b)).mono (List.subset_append_left ..)
attribute [local irreducible] Mask.live Parts.place in
theorem Dealt.inParts (h : Dealt F) : Dealt (G) := have k := of_decide_eq_true c; {
  plain := by simp only [Family.inParts, h.plain, Option.map_none, and_self]
  format W b T r := have s := shows (U := K.see W) T; h.format (K.see W) (based_own s Parts.small (fun q m => k.1.2.2.2.2.1 q (List.mem_append_right _ m)) b) (tidy_seen c T) (Parts.hold k.1.1 s k.2.1.1 r)
  quiet W e T i hi z := by
    have s := shows (U := K.see W) T; have x := (k.2.2 i hi).2.2.1
    exact (h.quiet (K.see W) e (tidy_seen c T) i hi ((lead_seen c i).trans z)).imp (Parts.val_plain k.1.1 s (of_decide_eq_true x.1) e).trans (Parts.val_plain k.1.1 s (of_decide_eq_true x.2) e).trans
  forces W u ρ n d b T f D r S hu e he := by
    have z := shows (U := K.see W) T
    have := h.forces (K.see W) u ρ n d (based_at c z Parts.small b) (tidy_seen c T) f (deep_seen c D) (fun i hi => Parts.hold k.1.1 z (k.2.2 i hi).2.1.1 (r i hi)) (streamed_seen c z S) (by rw [Fed, embedded, cell_seen c z 0]; exact hu) e he
    intro t i hi
    have y := (k.2.2 i (hi.trans D.1)).2.2.1
    replace this := this i hi
    rw [← Parts.val_plain k.1.1 z (of_decide_eq_true y.1), ← Parts.val_plain k.1.1 z (of_decide_eq_true y.2), bits_seen c z, weights_seen z, width_seen c] at this
    exact ⟨this.1, this.2.1, this.2.2⟩
  one i hi := List.forall_mem_map.2 fun t m W W' e he b b' f same r r' j hj => by
    obtain ⟨⟨x, y⟩, z⟩ := (k.2.2 i hi).2.2.2 t m
    have off (n) (p : n ∉ t.cell.table :: t.inner) : W' (K.name n) = W (K.name n) := same _ fun q => by
      obtain ⟨⟨_, _, _⟩, g, u⟩ := List.mem_map.1 (show _ ∈ (t.cell.table :: t.inner).map K.name from q)
      obtain ⟨⟩ := y _ g; obtain ⟨_, _, _⟩ := n; obtain ⟨rfl, rfl, u⟩ := Nm.mk.inj u; obtain ⟨⟩ := Parts.key_inj u; exact p g
    have eq : W'.weights = W.weights := funext₂ fun _ _ => same _ fun q => by
      obtain ⟨_, g, u⟩ := List.mem_map.1 (show _ ∈ (t.cell.table :: t.inner).map K.name from q); exact nomatch (y _ g).symm.trans (congrArg Nm.kind u :)
    have s := shows (U := K.see W) f.1; have s' := shows (W := W') (U := K.see W') (ms := ms) (ax := ax) (by rw [eq]; exact f.1)
    obtain ⟨e', ok, p⟩ := Parts.lift k.1.1 W.weights i he
    have v a m := Parts.val_ex k.1.1 s a (z a m) p; have v' a m := Parts.val_ex k.1.1 s' a (z a m) (e := e) (e' := e') (by rwa [eq])
    simp only [List.forall_mem_append, List.forall_mem_map, List.mem_range, Cell.plane, Parts.ex, Parts.split, y _ (.head _), reduceCtorEq, false_and, decide_false, if_false] at v v'
    exact (v'.2 j hj).trans ((h.one i hi t m (K.see W) (K.see W') e' ok (based_at c s Parts.small b) (based_at c s' Parts.small b') ⟨tidy_seen c f.1, f.2⟩ (fun n p => funext fun l => by simp only [Parts.see, eq, off n p])
      (Rules.at_claims.2 fun a m => by rw [← v.1 a m]; exact (Parts.at_rules x).1 r a m) (Rules.at_claims.2 fun a m => by rw [← v'.1 a m]; exact (Parts.at_rules x).1 r' a m) j hj).trans (v.2 j hj).symm) }
theorem Served.inParts (h : Served F) : Served (G) := have k := of_decide_eq_true c; {
  plain := by simp only [Family.inParts, h.plain, Option.map_none, and_self]
  once w T f := (Parts.fills w (h.once _ (tidy_seen c T) f) (Q' := fun W => Based (K.renamed F.onceData) W → _) fun W U r a small q b => have s := shows (r ▸ T) a
    Parts.back k.1.1 s k.2.1.1 (q (based_own s small (fun q m => k.1.2.2.2.2.1 q (List.mem_append_right _ m)) b) (r ▸ weights_seen s))).imp fun _ p a b => p b a
  off w T f z := Parts.fills w (h.off _ (tidy_seen c T) f ((on_seen c (.head _) 0).trans z)) fun W U r a _ q i hi => have s := shows (r ▸ T) a
    back_seen c s hi (q (r ▸ weights_seen s) i hi)
  range w u d T f D hu t ht := by
    have := h.range _ u d (tidy_seen c T) f (deep_seen c D) hu t ht
    rw [← F.squares.val_congr (W' := K.see (ofWeights w)) _ (fun ⟨_, _, _⟩ m => by obtain ⟨⟩ := k.2.1.2.1.2 _ m; rfl), ← Parts.val_plain k.1.1 (shows (W := ofWeights w) T) (of_decide_eq_true k.2.1.2.1.1)] at this
    simp only [Family.length, width_seen c, alive_seen c, Family.inParts, Option.isSome_map] at this ⊢; exact this
  live w u d T f D hu := (Parts.fills w (h.live _ u d (tidy_seen c T) f (deep_seen c D) hu) (Q' := fun W => Based _ W → _ → (G).Streamed room W → _ → _) fun W U r a small q b x S y i hi => have s := shows (r ▸ T) a
    back_seen c s hi (q (based_at c s small b) (r ▸ weights_seen s) (by rw [Filled, embedded, cell_seen c s 0]; exact x) (streamed_seen c s S) (by simp only [bits_seen c s, width_seen c]; exact y) i hi)).imp fun _ p a b => p b a }
end KL.Reach
