-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/MemberTransformerSame.lean: a transformer reads its weights within their sizes. -/
import KL.EvalBoundsKeygen
import KL.TransformerGlue
import KL.MemberKit
namespace KL.Eval
open Finset
/-- **Layer by layer**, at equal depth. -/
theorem Network.alike_layers {S : Scheme} {N N' : Network S} {L} (A : S.Stream → S.Stream → Prop) (I : S.Input → S.Input → Prop)
    (sizes : S.vocab N.ends = S.vocab N'.ends ∧ S.context N.ends = S.context N'.ends) (unused : ∀ v < S.vocab N.ends, S.unused N.ends v = S.unused N'.ends v)
    (layers : List.Forall₂ (fun x y => ∃ a ∈ x.head?, ∃ b ∈ y.head?, ∀ s s' : Vec (S.Stream × Bool), s.size = s'.size → s.size ≤ S.context N.ends → (∀ t < s.size, A (s t).1 (s' t).1 ∧ (s t).2 = (s' t).2) → ∀ t < s.size,
      I (S.norm N.ends a (vec s.size fun t => (s t).1) t) (S.norm N'.ends b (vec s'.size fun t => (s' t).1) t) ∧ let u := x.foldl N.step s t; let v := y.foldl N'.step s' t; A u.1 v.1 ∧ u.2 = v.2) N.layers N'.layers)
    (embed : ∀ l : Vec ℕ, (∀ t < l.size, l t < S.vocab N.ends) → ∀ t < l.size, A (S.embed N.ends l t) (S.embed N'.ends l t))
    (last : ∀ d, ∀ s s' : Vec S.Stream, (∀ t < s.size, A (s t) (s' t)) → ∀ t < s.size, let u := S.finalNorm N.ends d s t; let v := S.finalNorm N'.ends d s' t
      I u.1 v.1 ∧ u.2 = v.2 ∧ ∀ k < S.vocab N.ends, S.logits N.ends u.1 k = S.logits N'.ends v.1 k)
    (probe : ∀ x y, I x y → ∀ p : ℕ → ℚ, ∑ c ∈ range (S.d_model N.ends), S.activation x c * p c = ∑ c ∈ range (S.d_model N'.ends), S.activation y c * p c) : (N.run L).Equivalent (N'.run L) := by
  have len := layers.length_eq
  have size (M : Network S) (x : List S.Block) : ∀ s, (x.foldl M.step s).size = s.size := by induction x with | nil => exact fun _ => rfl | cons _ _ ih => exact fun s => ih _
  have key (l : List ℕ) (T : (N.run L).Takes l) (i) : I (N.tap L l i).1 (N'.tap L l i).1 ∧ (N.layers.length ≤ i → (N.tap L l i).2 = (N'.tap L l i).2 ∧ ∀ k < S.vocab N.ends, S.logits N.ends (N.tap L l i).1 k = S.logits N'.ends (N'.tap L l i).1 k) := by
    let R (s s' : Vec (S.Stream × Bool)) := (s.size = l.length ∧ s'.size = l.length) ∧ ∀ t < l.length, A (s t).1 (s' t).1 ∧ (s t).2 = (s' t).2
    have r : R (N.streams l i) (N'.streams l i) := by
      have h := List.forall₂_take i layers
      suffices ∀ s s', R s s' → R ((N.layers.take i).flatten.foldl N.step s) ((N'.layers.take i).flatten.foldl N'.step s') from
        this _ _ ⟨⟨rfl, rfl⟩, fun t k => ⟨embed _ (fun u (m : u < l.length) => T.2.2 _ (by simp [m])) t k, rfl⟩⟩
      generalize N.layers.take i = x, N'.layers.take i = y at h
      induction h with
      | nil => exact fun _ _ => id
      | cons h _ ih =>
        intro s s' r; obtain ⟨_, -, _, -, h⟩ := h; simp only [List.flatten_cons, List.foldl_append]
        exact ih _ _ ⟨by simp only [size, r.1, and_self], fun t k => (h s s' (r.1.1.trans r.1.2.symm) (r.1.1.trans_le T.2.1) (r.1.1 ▸ r.2) t (r.1.1 ▸ k)).2⟩
    have lt : l.length - 1 < (N.streams l i).size := by have := T.1; have := r.1.1; omega
    unfold Network.tap; dsimp only
    by_cases c : i < N.layers.length
    · obtain ⟨a, p, b, q, h⟩ := (List.forall₂_iff_get.1 layers).2 i c (len ▸ c)
      simp only [List.get_eq_getElem] at p q
      rw [List.getElem?_eq_getElem c, List.getElem?_eq_getElem (len ▸ c), Option.bind_some, Option.bind_some, p, q]
      exact ⟨(h _ _ (r.1.1.trans r.1.2.symm) (r.1.1.trans_le T.2.1) (r.1.1 ▸ r.2) _ lt).1, (absurd · c.not_ge)⟩
    rw [List.getElem?_eq_none (not_lt.1 c), List.getElem?_eq_none (len ▸ not_lt.1 c), ← len]
    have fin := last (L ≤ N.layers.length) (vec (N.streams l i).size fun t => (N.streams l i t).1) (vec (N'.streams l i).size fun t => (N'.streams l i t).1) (fun t k => (r.2 t (r.1.1 ▸ k)).1) _ lt
    exact ⟨fin.1, fun _ => ⟨by simp only [Option.bind_none, fin.2.1, (r.2 _ (r.1.1 ▸ lt)).2], fin.2.2⟩⟩
  have taps l T i : (N.run L).functional l i = (N'.run L).functional l i := funext (probe _ _ (key l T i).1)
  exact ⟨⟨sizes.1, sizes.2, rfl⟩, unused, fun l T v m => by have := ((key l T _).2 le_rfl).2 v m; rwa [show N'.tap L l N.layers.length = N'.tap L l N'.layers.length by rw [len]] at this, taps, fun l T => last_of_taps (taps l T),
    fun l T => by have := ((key l T _).2 le_rfl).1; rwa [show N'.tap L l N.layers.length = N'.tap L l N'.layers.length by rw [len]] at this⟩
/-- Equal on the first entries. -/
def Upto (n : ℕ) (f g : ℕ → ℤ) : Prop := ∀ i < n, f i = g i
def Equal (rows columns : ℕ) (M M' : Mat ℤ) : Prop := ∀ r < rows, Upto columns (M r) (M' r)
theorem Upto.dot {n x y v w} (h : Upto n x y) (k : Upto n v w) : dot n x v = dot n y w := sum_congr rfl fun i m => by rw [h i (mem_range.1 m), k i (mem_range.1 m)]
theorem Upto.largest {f g : ℕ → ℤ} {n} (h : ∀ i ≤ n, f i = g i) : largest f n = largest g n := by
  induction n with | zero => exact h 0 le_rfl | succ n ih => rw [Eval.largest, Eval.largest, ih fun i l => h i (by omega), h _ le_rfl]
theorem Upto.first {f g : ℕ → ℤ} {n} (h : ∀ i ≤ n, f i = g i) : firstMaximum f n = firstMaximum g n ∧ firstMaximum g n ≤ n := by
  induction n with
  | zero => exact ⟨rfl, le_rfl⟩
  | succ n ih => have := ih fun i l => h i (by omega); simp only [firstMaximum, this.1, h _ le_rfl, h _ (this.2.trans n.le_succ), true_and]; split <;> omega
namespace Int
variable {D : ℕ} {K : ByteCode}
abbrev ByteCode.span (K : ByteCode) (D : ℕ) := K.outputs * K.places D
theorem ByteCode.bytes_congr {n m} (h : Upto D n m) : Upto (K.span D) (K.bytes D n) (K.bytes D m) := fun k lt => by
  simp only [bytes, vec_get]; refine congrArg _ (List.ext_getElem (by simp) fun i a _ => ?_)
  have p : 0 < D / K.tables.length := Nat.pos_of_ne_zero fun z => by simp [span, places, z] at lt
  have := Nat.mod_lt k p; have := Nat.div_mul_le_self D K.tables.length; have := Nat.mul_le_mul_left (D / K.tables.length) (show i + 1 ≤ K.tables.length by simpa using a)
  simp only [List.getElem_mapIdx]; rw [h _ (by linarith)]
structure Row.Like (D : ℕ) (K : ByteCode) (X Y : Row) : Prop where
  code : X.code = K ∧ Y.code = K
  size : X.bytes.size = K.span D ∧ Y.bytes.size = K.span D
  marks : X.carry = Y.carry ∧ X.capped = Y.capped ∧ X.clamped = Y.clamped
  residual : Upto D X.residual Y.residual
  x : Upto D X.x Y.x
  bytes : Upto (K.span D) X.bytes Y.bytes
theorem RMSNorm.like (N : RMSNorm) {V U : Vec ℤ} (h : Upto D V U) : (N.apply D V).Like D N.code (N.apply D U) := by
  refine ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ?_, h, fun c m => ?_, ?_⟩ <;> simp only [apply, vec_get, h.dot h, true_and]
  · exact decide_eq_decide.2 (exists_congr fun c => and_congr_right fun m => by rw [h c m])
  exacts [by rw [h c m], ByteCode.bytes_congr fun c m => by rw [h c m]]
theorem Row.Like.dot {X Y : Row} (h : X.Like D K Y) {v w} (k : Upto (K.span D) v w) : dot X.bytes.size X.bytes v = dot Y.bytes.size Y.bytes w := by rw [h.size.1, h.size.2, h.bytes.dot k]
theorem rotate_congr {a b : Option (Mat (ℤ × ℤ))} {t H} {y z : Vec ℤ} (h : Option.Rel (fun a b => ∀ p < 64, a p t = b p t) a b) (k : Upto (128 * H) y z) : Upto (128 * H) (rotate a t y) (rotate b t z) := fun n m => by
  cases h with
  | none => exact k n m
  | some h => simp only [rotate, Option.elim, h _ (Nat.mod_lt n (by omega)), k n m]; split <;> rw [k _ (by omega)]
theorem Attention.mix_congr {A : Attention} {t h} {q q' : Vec ℤ} {k k' v v' : ℕ → Vec ℤ} (m : h < A.heads) (d : A.kvHeads ∣ A.heads) (a : Upto (128 * A.heads) q q')
    (b : ∀ r ≤ t, Upto (128 * A.kvHeads) (k r) (k' r) ∧ Upto (128 * A.kvHeads) (v r) (v' r)) : Upto 128 (A.mix t q k v h) (A.mix t q' k' v' h) := fun e le => by
  have j := Nat.mod_lt h (Nat.pos_of_dvd_of_pos d (by omega))
  have s : A.mask.elim 0 (fun N => t - t % N) ≤ t := by cases A.mask <;> simp
  unfold mix; generalize A.mask.elim 0 (fun N => t - t % N) = o at s ⊢; dsimp only
  have w {x y : Vec ℤ} (h : ∀ r ≤ t - o, x r = y r) : (A.softmax.weights t (t - o) x).2 = (A.softmax.weights t (t - o) y).2 ∧ Upto (t - o + 1) (A.softmax.weights t (t - o) x).1 (A.softmax.weights t (t - o) y).1 := by
    unfold Softmax.weights; rw [Upto.largest h]; split <;> refine ⟨rfl, fun r l => ?_⟩ <;> simp only [vec_get, h r (by omega)]
    rename_i B _; rw [Upto.largest fun i k => h _ (by have := Nat.mul_div_le r B.block; omega)]
  obtain ⟨f, P⟩ := w (x := vec (t - o + 1) _) (y := vec (t - o + 1) _) fun r l => congrArg (A.scoreScale * ·) (Upto.dot (n := 128) (fun e u => a (128 * h + e) (by omega)) fun e u => (b (o + r) (by omega)).1 (128 * (h % A.kvHeads) + e) (by omega))
  simp only [weightedMean, vec_get, total]
  rw [f, P.dot fun r l => (b (o + r) (by omega)).2 (128 * (h % A.kvHeads) + e) (by omega), sum_congr rfl fun r l => P r (mem_range.1 l)]
structure Attention.Agree (A : Attention) (D : ℕ) (K : ByteCode) (W V : AttentionWeights) : Prop where
  q : Equal (128 * A.heads) (K.span D) W.q V.q
  k : Equal (128 * A.kvHeads) (K.span D) W.k V.k
  v : Equal (128 * A.kvHeads) (K.span D) W.v V.v
  out : Equal D (128 * A.heads) W.out V.out
  first : Upto (128 * A.kvHeads) W.firstK V.firstK ∧ Upto (128 * A.kvHeads) W.firstV V.firstV
theorem Attention.like {A : Attention} {W V} {E F : WeightedEnds} {X Y : Vec Row} {t} (d : A.kvHeads ∣ A.heads) (e : F.dModel = E.dModel) (h : A.Agree E.dModel K W V) (x : ∀ r ≤ t, (X r).Like E.dModel K (Y r))
    (turn : ∀ R ∈ A.pos, ∀ r ≤ t, ∀ p < 64, R.angles E.nearestAngles X.size p r = R.angles F.nearestAngles Y.size p r) :
    (A.apply W E X t).1.Like E.dModel A.norm.code (A.apply V F Y t).1 ∧ (A.apply W E X t).2 = (A.apply V F Y t).2 := by
  have a (r) (l : r ≤ t) : Option.Rel (fun a b : Mat (ℤ × ℤ) => ∀ p < 64, a p r = b p r) (A.pos.map (·.angles E.nearestAngles X.size)) (A.pos.map (·.angles F.nearestAngles Y.size)) := by
    cases u : A.pos; exacts [.none, .some (turn _ u r l)]
  have v (r) (l : r ≤ t) (n) (m : n < 128 * A.kvHeads) : (if r = 0 then W.firstV n else dot (X r).bytes.size (X r).bytes (W.v n)) = if r = 0 then V.firstV n else dot (Y r).bytes.size (Y r).bytes (V.v n) := by
    rw [h.first.2 n m, (x r l).dot (h.v n m)]
  simp only [apply, rows_get, e, vec_size]
  refine ⟨A.norm.like fun c m => ?_, decide_eq_decide.2 (exists_congr fun n => and_congr_right fun m => by simp only [vec_get, v t le_rfl n m])⟩
  simp only [vec_get]
  rw [(x t le_rfl).marks.1, (x t le_rfl).x c m, Upto.dot (fun n l => mix_congr (by omega) d (fun n l => ?_) (fun r u => ⟨fun n l => ?_, fun n l => ?_⟩) _ (Nat.mod_lt _ (by omega))) (h.out c m)]
  · simp only [query, vec_get]; rw [rotate_congr (a t le_rfl) (z := vec _ _) (fun n l => ?_) n l]; simp only [vec_get, (x t le_rfl).dot (h.q n l)]
  · simp only [key, vec_get]; rw [rotate_congr (a r u) (z := vec _ _) (fun n l => ?_) n l]; simp only [vec_get, h.first.1 n l, (x r u).dot (h.k n l)]
  · simp only [value, vec_get, v r u n l]
structure MLP.Agree (M : MLP) (D : ℕ) (K : ByteCode) (W V : MLPWeights) : Prop where
  gate : Equal M.hidden (K.span D) W.gate V.gate
  up : Equal M.hidden (K.span D) W.up V.up
  down : Equal D M.hidden W.down V.down
theorem MLP.apply_congr {M : MLP} {W V} {F G : Vec ℤ} (h : M.Agree D K W V) (s : F.size = K.span D ∧ G.size = K.span D) (f : Upto (K.span D) F G) : Upto D (M.apply W D F) (M.apply V D G) := fun c m =>
  Upto.dot (fun n l => by simp only [vec_get, s, f.dot (h.gate n l), f.dot (h.up n l)]) (h.down c m)
theorem FeedForward.like {B : FeedForward} {W V r s} {e f : Vec MLPWeights} {X Y : Row} (h : B.mlp.Agree D K W V) (k : ∀ R ∈ B.routed, 0 < R.experts ∧ Equal R.experts D r s ∧ ∀ j < R.experts, R.expert.Agree D K (e j) (f j)) (x : X.Like D K Y) :
    (B.apply W r e D X).Like D B.residual.norm.code (B.apply V s f D Y) := by
  unfold apply; refine B.residual.norm.like fun c m => ?_
  simp only [vec_get, x.residual c m, MLP.apply_congr h x.size x.bytes c m, add_right_inj]
  cases u : B.routed; · rfl
  rename_i R; obtain ⟨p, a, b⟩ := k _ u
  have l (j) (le : j ≤ R.experts - 1) := x.x.dot (a j (by omega)); obtain ⟨y, z⟩ := Upto.first l
  simp only [Option.elim, vec_get, y, l _ z, x.code]
  refine MLP.apply_congr (F := K.bytes D _) (G := K.bytes D _) (b _ (by omega)) ⟨rfl, rfl⟩ (ByteCode.bytes_congr fun c m => ?_) c m; rw [x.x c m]
end Int
namespace Transformer
open KL.Eval.Int
/-- The network has these numbers. -/
def Written (x : Numbers) (N : Network scheme) : Prop := N.ends.toEnds = x.ends ∧ List.Forall₂ (fun l y => ∃ W own r e, l = [.attention y.1 W, .feedForward y.2 own r e]) N.layers x.layers
/-- Two layers with equal numbers, whose weights and angles are equal where they are read. -/
def Agree (E F : WeightedEnds) (l l' : List Block) : Prop := ∃ A W V B own own' r s e f, (l = [.attention A W, .feedForward B own r e] ∧ l' = [.attention A V, .feedForward B own' s f]) ∧
  (A.kvHeads ∣ A.heads ∧ B.residual.norm.code = E.embedding.norm.code) ∧ A.Agree E.dModel E.embedding.norm.code W V ∧ B.mlp.Agree E.dModel A.norm.code own own' ∧
  (∀ R ∈ B.routed, 0 < R.experts ∧ Equal R.experts E.dModel r s ∧ ∀ j < R.experts, R.expert.Agree E.dModel A.norm.code (e j) (f j)) ∧
  ∀ R ∈ A.pos, ∀ n, ∀ t < E.context, ∀ p < 64, R.angles E.nearestAngles n p t = R.angles F.nearestAngles n p t
theorem alike_of_agree {N N' : Network scheme} {L} {used} (ends : N'.ends.toEnds = { N.ends.toEnds with usedTokens := used }) (layers : List.Forall₂ (Agree N.ends N'.ends) N.layers N'.layers) (unused : ∀ v < N.ends.vocab, N.ends.unused v = N'.ends.unused v)
    (lines : Equal N.ends.vocab N.ends.dModel N.ends.embeddingWeights N'.ends.embeddingWeights)
    (head : Equal N.ends.vocab (if N.ends.head.proj.isLeft then N.ends.embedding.norm.code.span N.ends.dModel else N.ends.dModel) N.ends.headWeights N'.ends.headWeights) : (N.run L).Equivalent (N'.run L) := by
  obtain ⟨E, l⟩ := N; obtain ⟨⟨_, a, b, c, d⟩, l'⟩ := N'; cases ends
  refine Network.alike_layers (Row.Like E.dModel E.embedding.norm.code) (Row.Like E.dModel E.embedding.norm.code) ⟨rfl, rfl⟩ unused (layers.imp ?_) (fun l h t m => E.embedding.norm.like (lines _ (h t m))) (fun d s s' h t m => ⟨h t m, ?_, fun v k => ?_⟩)
    fun x y h p => sum_congr rfl fun c m => congrArg (fun z : ℤ => (z : ℚ) * p c) (h.x c (mem_range.1 m))
  · rintro _ _ ⟨A, W, V, B, own, own', r, s, e, f, ⟨rfl, rfl⟩, ⟨dv, code⟩, p, q, u, turn⟩
    refine ⟨_, rfl, _, rfl, fun X Y size le h t m => ⟨(h t m).1, ?_⟩⟩
    have z := Attention.like (E := E) (F := ⟨{ E.toEnds with usedTokens := used }, a, b, c, d⟩) (X := vec X.size fun t => (X t).1) (Y := vec Y.size fun t => (Y t).1) (t := t) dv rfl p (fun r k => (h r (by omega)).1) fun R k r j => size ▸ turn R k _ r (j.trans_lt (m.trans_le le))
    refine ⟨code ▸ FeedForward.like q u z.1, ?_⟩
    simp only [List.foldl, Network.step, Marked.value, Marked.saturated, scheme, vec_get, rows_get, clampsCount, z.2, z.1.marks, (h t m).1.marks, (h t m).2]
  · simp only [scheme, vec_get, clampsCount, (h t m).marks]
  · have := head v k; have un := unused v k
    simp only [scheme, vec_get, WeightedEnds.logits, maskedLogits, rows_get] at un ⊢; rw [un]; split <;> rename_i j <;> simp only [j, if_true, Bool.false_eq_true, if_false] at this
    · rw [(h t m).dot this]
    · simp only [vec_size, vec_get]; rw [Upto.dot (fun c k => by rw [(h t m).x c k]) this]
end Transformer
end KL.Eval
