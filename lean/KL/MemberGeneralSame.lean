-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/MemberGeneralSame.lean: networks of int_general that agree on live entries are written alike and run alike. -/
import KL.EvalGeneral
import KL.MemberKit
namespace KL.Eval.General
open Finset
abbrev On {α} (n : ℕ) (f g : ℕ → α) : Prop := ∀ i < n, f i = g i
abbrev On₂ (n m : ℕ) (f g : Mat ℤ) : Prop := ∀ i < n, ∀ j < m, f i j = g i j
abbrev On₃ (n m k : ℕ) (f g : Cube ℤ) : Prop := ∀ i < n, ∀ j < m, ∀ l < k, f i j l = g i j l
structure Ends.Eqv (E E' : Ends) : Prop where
  sizes : E.vocab = E'.vocab ∧ E.d_model = E'.d_model ∧ E.context = E'.context ∧ E.bias_block = E'.bias_block ∧ E.embedding_norm = E'.embedding_norm ∧ E.logit_scale = E'.logit_scale
  arrays : On E.vocab E.unused E'.unused ∧ On₂ E.vocab E.d_model E.embedding E'.embedding ∧ On₂ E.vocab E.d_model E.head E'.head
inductive HeadScale.Eqv (n : ℕ) : HeadScale → HeadScale → Prop
  | scale k : Eqv n (.Scale k) (.Scale k)
  | norm e t {w w' s s'} : On₂ n 128 w w' → On₂ n n s s' → Eqv n (.HeadNorm e t w s) (.HeadNorm e t w' s')
inductive OutScale.Eqv (d n : ℕ) : OutScale → OutScale → Prop
  | scale k : Eqv d n (.Scale k) (.Scale k)
  | norm e t p {s s'} : On₂ d n s s' → Eqv d n (.OutNorm e t s p) (.OutNorm e t s' p)
def RoPE.Eqv (R R' : RoPE) : Prop := On₃ 2 64 2 R.rotation R'.rotation ∧ On₂ 2 64 R.amplitude R'.amplitude
structure Attention.Eqv (d : ℕ) (A A' : Attention) : Prop where
  sane : 2 ∣ A.heads ∧ A.mask ≠ some 0
  sizes : A.heads = A'.heads ∧ A.mask = A'.mask ∧ A.pv_shift = A'.pv_shift ∧ A.min_reciprocal = A'.min_reciprocal ∧ A.norm = A'.norm
  lines : On₃ A.heads 128 (3 * d) A.q A'.q ∧ On₃ A.heads 128 (3 * d) A.k A'.k ∧ On₃ A.heads 128 (3 * d) A.v A'.v ∧ On₂ A.heads 128 A.first_k A'.first_k ∧ On₂ A.heads 128 A.first_v A'.first_v ∧ On₂ d (A.heads * 128) A.out A'.out
  words : On₂ A.heads 64 A.q_scale A'.q_scale ∧ On₂ A.heads 64 A.k_scale A'.k_scale ∧ On₂ A.heads 2 A.pair_mixing A'.pair_mixing ∧ On A.heads A.pv_scale A'.pv_scale
  norms : A.q_norm.Eqv A.heads A'.q_norm ∧ A.k_norm.Eqv A.heads A'.k_norm ∧ A.out_norm.Eqv d (A.heads * 128) A'.out_norm
  pos : Option.Rel RoPE.Eqv A.pos A'.pos
/-- All but the matrix. -/
def Router.Eqv (n : ℕ) (R R' : Router) : Prop := R.logit_offset = R'.logit_offset ∧ R.sigmoid_rank_weight = R'.sigmoid_rank_weight ∧ On n R.logit_bias R'.logit_bias ∧ On n R.selection_bias R'.selection_bias ∧ On₂ 7 8 R.routing_coefs R'.routing_coefs
structure TiledMLP.Eqv (d : ℕ) (M M' : TiledMLP) : Prop where
  sane : M.top_k ≤ 8 ∧ 0 < M.experts
  sizes : M.dense_tiles = M'.dense_tiles ∧ M.experts = M'.experts ∧ M.expert_tiles = M'.expert_tiles ∧ M.top_k = M'.top_k ∧ M.residual_scale = M'.residual_scale ∧ M.norm = M'.norm
  lines : On₂ (M.dense_tiles * 128) (2 * d) M.gate M'.gate ∧ On₂ (M.dense_tiles * 128) (2 * d) M.up M'.up ∧ On₂ d (M.dense_tiles * 128) M.down M'.down
  own : On M.dense_tiles M.gate_scale M'.gate_scale ∧ On₃ M.dense_tiles 3 43 M.act M'.act ∧ On M.dense_tiles M.tile_scale M'.tile_scale
  theirs : On M.expert_tiles M.expert_gate_scale M'.expert_gate_scale ∧ On₃ M.expert_tiles 3 43 M.expert_act M'.expert_act ∧ On M.expert_tiles M.expert_tile_scale M'.expert_tile_scale
  norm : M.out_norm.Eqv d (M.dense_tiles * 128) M'.out_norm
  router : M.router.Eqv M.experts M'.router
  routed : M.top_k ≠ 0 → On₂ M.experts d M.router.proj M'.router.proj ∧ On₃ M.experts (M.expert_tiles * 128) (2 * d) M.expert_gate M'.expert_gate ∧ On₃ M.experts (M.expert_tiles * 128) (2 * d) M.expert_up M'.expert_up ∧
    On₃ M.experts d (M.expert_tiles * 128) M.expert_down M'.expert_down
def LayerEqv (d : ℕ) (x y : List Block) : Prop := ∃ A M A' M', x = [.attention A, .tiledMLP M] ∧ y = [.attention A', .tiledMLP M'] ∧ A.Eqv d A' ∧ M.Eqv d M'
/-- **Equal on live entries.** -/
def Eqv (N N' : Network scheme) : Prop := Ends.Eqv N.ends N'.ends ∧ List.Forall₂ (LayerEqv (Ends.d_model N.ends)) N.layers N'.layers

/-! ## The text -/
variable {n m k d : ℕ}
theorem array_eq {f g} : array n f = array n g ↔ On n f g := by simp [array]
theorem array₂_eq {f g} : array₂ n m f = array₂ n m g ↔ On₂ n m f g := by simp [array₂, array_eq]
theorem array₃_eq {f g} : array₃ n m k f = array₃ n m k g ↔ On₃ n m k f g := by simp [array₃, array₂_eq]
theorem RoPE.written_eq {R R' : RoPE} : R.written = R'.written ↔ R.Eqv R' := by simp [written, Eqv, array₂_eq, array₃_eq]
theorem HeadScale.Eqv.written {x y : HeadScale} (h : x.Eqv n y) : x.written n = y.written n := by cases h <;> simp [HeadScale.written, array₂_eq]; exact ⟨‹_›, ‹_›⟩
theorem OutScale.Eqv.written {x y : OutScale} (h : x.Eqv d n y) (b) : x.written b = y.written b := by cases h <;> rfl
variable {E E' : Ends} {A A' : Attention} {M M' : TiledMLP} {N N' : Network scheme}
theorem Ends.Eqv.written (h : E.Eqv E') : E.written = E'.written := by
  have c : (List.range E.vocab).countP (!E.unused ·) = (List.range E.vocab).countP (!E'.unused ·) := List.countP_congr fun x m => by rw [h.arrays.1 x (List.mem_range.1 m)]
  have : usedTokens E.vocab E.unused = usedTokens E.vocab E'.unused := by
    simp only [usedTokens, ← c]; refine if_congr .rfl rfl (if_congr (forall₂_congr fun v l => ?_) rfl rfl)
    rw [h.arrays.1 v (l.trans_le (List.countP_le_length.trans_eq List.length_range))]
  obtain ⟨a, b, c, e, g, i⟩ := h.sizes
  simp only [Ends.written, this, ← a, ← b, ← c, ← e, ← g, ← i]
theorem Attention.Eqv.written (h : A.Eqv d A') : A.written = A'.written := by
  have p : A.pos.elim (.word "none") (·.written) = A'.pos.elim (.word "none") (·.written) := by
    have := h.pos; generalize A.pos = x, A'.pos = y at this; cases this; exacts [RoPE.written_eq.2 ‹_›, rfl]
  obtain ⟨a, b, c, e, f⟩ := h.sizes
  simp only [Attention.written, p, ← a, ← b, ← c, ← e, ← f, h.norms.1.written, h.norms.2.1.written, h.norms.2.2.written, array₂_eq.2 h.words.1, array₂_eq.2 h.words.2.1, array₂_eq.2 h.words.2.2.1, array_eq.2 h.words.2.2.2]
theorem TiledMLP.Eqv.written (h : M.Eqv d M') : M.written = M'.written := by
  obtain ⟨a, b, c, e, f, g⟩ := h.sizes; obtain ⟨r, s, t, u, v⟩ := h.router
  simp only [TiledMLP.written, Router.written, ← a, ← b, ← c, ← e, ← f, ← g, r, s, h.norm.written, array_eq.2 t, array_eq.2 u, array₂_eq.2 v, array_eq.2 h.own.1, array₃_eq.2 h.own.2.1, array_eq.2 h.own.2.2,
    array_eq.2 h.theirs.1, array₃_eq.2 h.theirs.2.1, array_eq.2 h.theirs.2.2]
theorem Eqv.written (h : Eqv N N') : N.layers.map (·.map scheme.written) = N'.layers.map (·.map scheme.written) ∧ scheme.endFields N.ends = scheme.endFields N'.ends :=
  ⟨List.forall₂_eq_eq_eq ▸ List.forall₂_map_left_iff.2 (List.forall₂_map_right_iff.2 (h.2.imp fun _ _ ⟨_, _, _, _, x, y, a, b⟩ => by subst x y; exact congrArg₂ (fun x y => [x, y]) a.written b.written)), h.1.written⟩

/-! ## The run -/
structure Row.Eqv (d : ℕ) (X Y : Row) : Prop where
  (sum : On d X.residual Y.residual) (parallel : On d X.parallel Y.parallel) (code : On d X.code Y.code) (carry : X.carry = Y.carry) (capped : X.capped = Y.capped)
theorem Row.Eqv.value {X Y : Row} (h : X.Eqv d Y) : On d X.value Y.value := fun c l => by rw [Row.value, h.code c l, Row.value]
theorem dot_on {x y w v} (a : On n x y) (b : On n w v) : dot n x w = dot n y v := sum_congr rfl fun i l => by rw [a i (mem_range.1 l), b i (mem_range.1 l)]
theorem total_on {x y : ℕ → ℤ} (a : On n x y) : total n x = total n y := sum_congr rfl fun i l => a i (mem_range.1 l)
theorem find_on {f g : ℕ → Bool} (l : List ℕ) (a : ∀ i ∈ l, f i = g i) : l.findIdx f = l.findIdx g := by
  induction l with | nil => rfl | cons x l ih => rw [List.findIdx_cons, List.findIdx_cons, a x (.head _), ih fun i m => a i (.tail _ m)]
attribute [local irreducible] dot total exp sigmoid round clampHigh
theorem largest_on {x y} (a : On (n + 1) x y) : largest x n = largest y n := by
  induction n with | zero => exact a 0 one_pos | succ n ih => rw [largest, largest, ih fun i l => a i (by omega), a _ n.succ.lt_succ_self]
theorem first_on {x y} (a : On (n + 1) x y) : firstMaximum x n = firstMaximum y n ∧ firstMaximum y n ≤ n := by
  induction n with
  | zero => exact ⟨rfl, le_rfl⟩
  | succ n ih => have := ih fun i l => a i (by omega); simp only [firstMaximum, this.1, a _ n.succ.lt_succ_self, a (firstMaximum y n) (by omega), true_and]; split <;> omega
theorem norm_on {R : RMSNorm} {l s t} {V W P Q : Vec ℤ} (a : On d V W) (b : On d P Q) : (R.apply l s t d V P).Eqv d (R.apply l s t d W Q) := by
  refine ⟨a, b, fun c h => ?_, ?_, ?_⟩ <;> simp only [RMSNorm.apply, vec_get, dot_on a a]; rw [a c h]
theorem bytes_on (h : E.Eqv E') (code) {x y} (a : On E.d_model x y) : On (code.length * E.d_model) (E.bytes code x) (E'.bytes code y) := fun k l => by
  simp only [Ends.bytes, bytesOf, vec_get, Ends.constant, ← h.sizes.2.1, ← h.sizes.2.2.2.1, a _ (Nat.mod_lt k (Nat.pos_of_mul_pos_left l.pos))]
theorem factors_on {x y : HeadScale} (h : x.Eqv n y) {S T} (a : On₂ n 128 S T) : On n (x.factors n S) (y.factors n T) := fun i l => by
  cases h with
  | scale => rfl
  | norm e t w s => exact congrArg (normFactor e t) (dot_on (s i l) fun g u => by simp only [vec_get]; exact total_on fun j v => by simp only [w g u j v, a g u j v])
theorem out_on {x y : OutScale} {o p : Vec ℤ} (h : x.Eqv d o.size y) (z : p.size = o.size) (a : On o.size o p) : (x.apply d o).1 = (y.apply d p).1 ∧ On d (x.apply d o).2 (y.apply d p).2 := by
  cases h with
  | scale => exact ⟨rfl, fun _ _ => rfl⟩
  | norm e t q s => have b c l := dot_on a (s c l); simp only [OutScale.apply, vec_get, z]; exact ⟨congrArg _ (dot_on b b), fun c l => congrArg _ (b c l)⟩
theorem turned_on {x y : HeadScale} (h : x.Eqv n y) {s t S T f g} (b : On₂ n 64 s t) (c : ∀ y < 2, On 64 (f y) (g y)) (a : On₂ n 128 S T) : On₂ n 128 (rotated n x s f S) (rotated n y t g T) := fun i l e u => by
  simp only [rotated, mat_get, factors_on h a i l, b i l _ (Nat.mod_lt e (by decide)), c _ (Nat.mod_lt i (by decide)) _ (Nat.mod_lt e (by decide)), a i l e u, a i l (e - 64) (by omega)]
  split_ifs; exacts [by rw [a i l (e + 64) (by omega)], rfl]
theorem mix_on {s h f t x y v w} (l : f ≤ t) (a : On (t + 1) x y) (b : ∀ j ≤ t, On 128 (v j) (w j)) : On 128 (mix s h f t x v) (mix s h f t y w) := fun e u => by
  have c : On (t - f + 1) (fun j => x (f + j)) fun j => y (f + j) := fun j _ => a _ (by omega)
  have p (z) : On (t - f + 1) (fun j => exp (z - x (f + j))) fun j => exp (z - y (f + j)) := fun j v => congrArg (exp <| z - ·) (c j v)
  simp only [mix, weightedMean, vec_get, largest_on c, total_on (p _)]
  rw [dot_on (p _) fun j _ => b (f + j) (by omega) e u]
attribute [local irreducible] mix rotated Ends.bytes OutScale.apply RMSNorm.apply
theorem Attention.Eqv.apply (ends : E.Eqv E') (h : A.Eqv E.d_model A') {X Y : Vec Row} (z : X.size = Y.size) {t} (r : ∀ j ≤ t, (X j).Eqv E.d_model (Y j)) : (A.apply E X t).Eqv E.d_model (A'.apply E' Y t) := by
  obtain ⟨a, b, c, -, f⟩ := h.sizes; obtain ⟨lq, lk, lv, fk, fv, lo⟩ := h.lines
  unfold Attention.apply; rw [← a, ← b, ← c, ← f, ← z, ← ends.sizes.2.1]
  extract_lets d f₁ s₁ _ _ _ t₁ a₁ q₁ k₁ v₁ f₂ s₂ _ _ _ t₂ a₂ q₂ k₂ v₂
  have none {W W'} (w : On₃ A.heads 128 (3 * d) W W') j (l : j ≤ t) : On₂ A.heads 128 (s₁ W j) (s₂ W' j) := fun i u e v => dot_on (fun c x => by simp only [f₁, f₂, rows_get]; exact bytes_on ends _ (fun c x => congrArg (· / 8) ((r j l).code c x)) c x) (w i u e v)
  have some {W W' F F'} (w : On₃ A.heads 128 (3 * d) W W') (g : On₂ A.heads 128 F F') j (l : j ≤ t) : On₂ A.heads 128 (if j = 0 then F else s₁ W j) (if j = 0 then F' else s₂ W' j) := by cases j; exacts [g, none w _ l]
  have turn j : ∀ y < 2, On 64 (a₁ j y) (a₂ j y) := fun y u k v => by
    have := h.pos; simp only [a₁, a₂, t₁, t₂]; generalize A.pos = x, A'.pos = y at this; obtain ⟨p, q⟩ | _ := this; swap; · rfl
    simp only [Option.map, Option.elim, RoPE.table, vec_get, p y u k v 0 (by decide), p y u k v 1 (by decide), q y u k v]
  have q j l : On₂ A.heads 128 (q₁ j) (q₂ j) := turned_on h.norms.1 h.words.1 (turn j) (none lq j l)
  have k j l : On₂ A.heads 128 (k₁ j) (k₂ j) := turned_on h.norms.2.1 h.words.2.1 (turn j) (some lk fk j l)
  have v j l : On₂ A.heads 128 (v₁ j) (v₂ j) := fun i u e x => congrArg (fun y => clampHigh (round y 8 + 2 ^ 14) 9 6 - 2 ^ 14) (some lv fv j l i u e x)
  clear_value q₁ q₂ k₁ k₂ v₁ v₂; simp only [rows_get]
  have fin {o o' : ℕ → ℤ} (o : On (A.heads * 128) o o') := have p := out_on (o := vec _ _) (p := vec (A.heads * 128) o') h.norms.2.2 (vec_size ..) o
    norm_on (R := A.norm) (l := 122880) (s := 37) (t := 5) (V := vec d _) (W := vec d _) (fun c x => congrArg₂ (· + ·) (congrArg₂ (· * ·) (r t le_rfl).carry ((r t le_rfl).value c x)) (congrArg₂ (· * ·) p.1 (dot_on o (lo c x)))) p.2
  refine fin fun i u => ?_
  have u : i / 128 < A.heads := by omega
  simp only [vec_get, h.words.2.2.2 _ u]
  refine mix_on ?_ (fun j l => total_on fun y x => ?_) (fun j l => v j l _ u) _ (Nat.mod_lt i (by decide))
  · have := h.sane.2; generalize A.mask = w at this; obtain _ | _ | w := w <;> simp at this ⊢
  · have s : i / 128 - i / 128 % 2 + y < A.heads := by have := h.sane.1; omega
    rw [h.words.2.2.1 _ u y x, dot_on (q t le_rfl _ s) (k j (by omega) _ s)]
theorem shares_on {R R' : Router} (h : R.Eqv n R') (pos : 0 < n) {x y : Vec ℤ} (a : On n x y) : ∀ r < 8, R.shares n x r = R'.shares n y r ∧ (R'.shares n y r).1 < n := fun r l => by
  obtain ⟨b, c, -, e, f⟩ := h; obtain ⟨n, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero pos.ne'
  refine ⟨?_, Nat.mod_lt _ pos⟩
  unfold Router.shares; rw [Nat.add_sub_cancel, (first_on a).1, b, c]
  extract_lets top z₁ s₁ p₁ k₁ r₁ o₁ u₁ c₁ l₁ n₁ P₁ S₁ z₂ s₂ p₂ k₂ r₂ o₂ u₂ c₂ l₂ n₂ P₂ S₂
  have z : On (n + 1) z₁ z₂ := fun i u => by simp only [z₁, z₂, vec_get, a i u]
  have s : On (n + 1) s₁ s₂ := fun i u => congrArg sigmoid (z i u)
  have p : On (n + 1) p₁ p₂ := fun i u => by simp only [p₁, p₂, vec_get, a i u, a top (Nat.lt_succ_of_le (first_on a).2)]
  have k : On (n + 1) k₁ k₂ := fun i u => by simp only [k₁, k₂, vec_get, a i u, s i u, e i u]
  have w : On (n + 1) r₁ r₂ := fun i u => by simp only [r₁, r₂, vec_get]; exact congrArg card (filter_congr fun j v => by rw [k i u, k j (mem_range.1 v)])
  have o i : o₁ i = o₂ i ∧ o₂ i < n + 1 := ⟨congrArg (· % (n + 1)) (find_on _ fun j v => by simp only [w j (List.mem_range.1 v)]), Nat.mod_lt _ pos⟩
  have g i u j (v : j < 7 := by decide) := f j v i u
  have c : On 8 c₁ c₂ := fun i u => by simp only [c₁, c₂, u₁, u₂, vec_get, (o i).1, s _ (o i).2, p _ (o i).2, g i u 0, g i u 1, g i u 2]
  have v i : l₁ i = l₂ i := by simp only [l₁, l₂, vec_get, (o i).1, z _ (o i).2]
  simp only [vec_get, n₁, n₂, P₁, P₂, S₁, S₂, u₁, u₂, v, (o _).1, p _ (o _).2, c r l, total_on p, total_on c, g r l 3, g r l 4, g r l 5, g r l 6]
theorem piece_on {c c' : Mat ℤ} (h : On₂ 3 43 c c') (x) : piecewiseBits fixedSteps c x = piecewiseBits fixedSteps c' x := by
  have l : (1 :: stepBits fixedSteps 27 x).toArray.size = 43 := by unfold stepBits; split_ifs <;> simp [fixedSteps, takeSteps]
  simp only [piecewiseBits, l, fun y => dot_on (x := y) (fun _ _ => rfl) (h 0 (by decide)), fun y => dot_on (x := y) (fun _ _ => rfl) (h 1 (by decide)), fun y => dot_on (x := y) (fun _ _ => rfl) (h 2 (by decide))]
theorem neurons_on {s s' : Vec ℤ} {c c' g g' u u'} {code : Ints.Code} {x y} (ends : E.Eqv E') (two : code.length = 2) (a : On E.d_model x y) (hs : On n s s') (hc : On₃ n 3 43 c c') (hg : On₂ (n * 128) (2 * E.d_model) g g') (hu : On₂ (n * 128) (2 * E.d_model) u u') :
    On (n * 128) (neurons n s c g u (E.bytes code x)) (neurons n s' c' g' u' (E'.bytes code y)) := fun i l => by
  have hf := two ▸ bytes_on ends code a; have z (E : Ends) x : (E.bytes code x).size = 2 * E.d_model := by simp only [Ends.bytes, bytesOf, vec_size, two]
  simp only [neurons, vec_get, z, ← ends.sizes.2.1, piece_on (hc (i / 128) (by omega)), hs (i / 128) (by omega), dot_on hf (hg i l), dot_on hf (hu i l)]
variable (ends : E.Eqv E') (h : M.Eqv E.d_model M') {X Y : Row} (r : X.Eqv E.d_model Y)
include ends h r
theorem TiledMLP.Eqv.route (some : M.top_k ≠ 0) : On E.d_model (M.routed E X) (M'.routed E' Y) := fun c l => by
  obtain ⟨-, a, b, e, -⟩ := h.sizes; obtain ⟨p, g, u, w⟩ := h.routed some; have pos := h.sane.2
  unfold TiledMLP.routed; rw [← a, ← b, ← e, ← ends.sizes.2.1]
  extract_lets d x₁ l₁ σ₁ f₁ s₁ p₁ x₂ l₂ σ₂ f₂ s₂ p₂
  have lg : On M.experts l₁ l₂ := fun i v => congrArg₂ (· + ·) (dot_on r.value (p i v)) (by rw [h.router.2.2.1 i v])
  have σ : σ₁ = σ₂ := congrArg sigmoid (largest_on fun i v => lg i (by omega))
  refine total_on fun k v => ?_
  obtain ⟨s, lt⟩ : s₁ k = s₂ k ∧ (s₂ k).1 < M.experts := shares_on h.router pos lg k (v.trans_le h.sane.1)
  simp only [p₁, p₂, vec_get, s]
  exact congrArg _ (dot_on (n := M.expert_tiles * 128) (fun i y => congrArg₂ (· * ·) (h.theirs.2.2 _ (by omega)) (neurons_on ends rfl (fun c v => by simp only [σ, x₁, x₂, vec_get, r.value c v]) h.theirs.1 h.theirs.2.1 (g _ lt) (u _ lt) i y)) (w _ lt c l))
theorem TiledMLP.Eqv.apply : (M.apply E X).Eqv E.d_model (M'.apply E' Y) := by
  obtain ⟨a, -, -, b, e, f⟩ := h.sizes
  unfold TiledMLP.apply; rw [← a, ← b, ← e, ← f, ← ends.sizes.2.1]
  have o {code} two := neurons_on (code := code) ends two (fun c x => congrArg (· / 8) (r.code c x)) h.own.1 h.own.2.1 h.lines.1 h.lines.2.1
  refine norm_on (fun c l => congrArg₂ (· + ·) (by rw [r.sum c l, r.parallel c l]) (congrArg₂ (· + ·) (congrArg₂ (· * ·) (out_on (o := neurons ..) (p := neurons ..) h.norm (by rfl) (o rfl)).1
    (dot_on (n := M.dense_tiles * 128) (fun i y => congrArg₂ (· * ·) (h.own.2.2 _ (by omega)) (o rfl i y)) (h.lines.2.2 c l))) ?_)) fun _ _ => rfl
  split_ifs with z; exacts [rfl, h.route ends r z c l]
omit h in
theorem Ends.Eqv.logits : On E.vocab (E.logits X) (E'.logits Y) := fun k m => by
  obtain ⟨-, b, -, g, -, v⟩ := ends.sizes
  simp only [Ends.logits, maskedLogits, rows_get, vec_get, Ends.constant, ← b, ← g, ← v, ends.arrays.1 k m]
  congr 3; exact dot_on (fun c i => by simp only [r.value c i]) (ends.arrays.2.2 k m)
omit ends h r
attribute [local irreducible] Attention.apply TiledMLP.apply Ends.logits
def Block.Eqv (d : ℕ) : Block → Block → Prop | .attention A, .attention A' => A.Eqv d A' | .tiledMLP M, .tiledMLP M' => M.Eqv d M' | _, _ => False
/-- **They run alike.** -/
theorem Eqv.alike (h : Eqv N N') (L) : (N.run L).Equivalent (N'.run L) := by
  obtain ⟨e, l⟩ := h; obtain ⟨a, b, c, -, u, -⟩ := e.sizes; let d := Ends.d_model N.ends
  refine Network.alike (S := scheme) (Row.Eqv d) (Row.Eqv d) (Block.Eqv d) (fun _ => False) (fun _ => False) ⟨a, c⟩ e.arrays.1 ⟨_, [], (List.append_nil _).symm, l.imp ?_, by simp⟩
    (fun l m t w => ?_) (fun x y B X Y z _ r t w => ⟨r t w, ?_, (r t w).capped⟩) (fun _ => False.elim) (fun X Y _ r t w => ⟨⟨r t w, ?_, fun k m => ?_⟩, fun _ => False.elim⟩) fun x y r p => ?_
  · rintro _ _ ⟨_, _, _, _, rfl, rfl, p, q⟩; exact ⟨List.cons_ne_nil _ _, _, [], (List.append_nil _).symm, .cons p (.cons q .nil), by simp⟩
  · simp only [scheme, rows_get, ← b, ← u]; exact norm_on (e.arrays.2.1 _ (m t w)) fun _ _ => rfl
  · cases x <;> cases y; exacts [Attention.Eqv.apply e B z fun j i => r j (i.trans_lt w), B.elim, B.elim, TiledMLP.Eqv.apply e B (r t w)]
  · rw [show N.layers.length = N'.layers.length from l.length_eq]; exact congrArg (_ && ·) (r t w).capped
  · exact e.logits (r t w) k m
  · simp only [scheme, vec_get, ← b]; exact sum_congr rfl fun c i => by rw [r.value c (mem_range.1 i)]
end KL.Eval.General
