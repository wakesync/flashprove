-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/MemberBf16PadMixed.lean: the same for state space and several experts, and for whole networks. -/
import KL.MemberBf16Pad
import KL.EvalBf16
import KL.EvalBf16MixedStored
import KL.MemberKit
import KL.MixCells
namespace KL.Eval.Bf16
open Finset
variable {n D t : ℕ} {X Y : Vec Input}
def Conv.Pads (n groups count : ℕ) (C E : Conv) : Prop := ∀ g < groups, ∀ l < count, (∀ d < n, C.proj g l d = E.proj g l d) ∧ (∀ a < 4, C.taps g l a = E.taps g l a) ∧ C.bias g l = E.bias g l
theorem Conv.Pads.apply {G m} {C E : Conv} (h : C.Pads n G m E) (le : n ≤ D) (tw : ∀ j ≤ t, Twin n D (X j) (Y j)) : ∀ j ≤ t, ∀ g < G, ∀ l < m, C.apply G m n X j g l = E.apply G m D Y j g l := fun j u g a l b => by
  simp only [Conv.apply, causalConv, rows_get, mat_get, vec_get, total, linear, (h g a l b).2.2]
  rw [sum_congr rfl fun k o => by have := mem_range.1 o; rw [(h g a l b).2.1 k this, (tw (j + k - 3) (by omega)).normed.dot le (h g a l b).1]]
theorem fourteen_congr {a b : Vec ℚ} (h : ∀ k < 128, a k = b k) : ∀ k < 128, blockQuantize a k = blockQuantize b k := fun k m => by
  have (f : ℚ) : (∀ k < 128, -2 ^ 14 ≤ a k / f ∧ a k / f < 2 ^ 14) ↔ ∀ k < 128, -2 ^ 14 ≤ b k / f ∧ b k / f < 2 ^ 14 := forall₂_congr fun k m => by rw [h k m]
  simp only [blockQuantize, vec_get, this, h k m]
def Mamba2.size (M : Mamba2) : ℕ := M.heads / M.groups * 64
structure Mamba2.Pads (n D : ℕ) (M L : Mamba2) : Prop where
  sizes : M.heads = L.heads ∧ M.groups = L.groups
  norm : M.norm.eps = L.norm.eps ∧ M.norm.divisor M.size = L.norm.divisor M.size
  convs : M.x.Pads n M.groups M.size L.x ∧ M.B.Pads n M.groups 128 L.B ∧ M.C.Pads n M.groups 128 L.C
  channels : ∀ g < M.groups, ∀ i < M.size, M.norm.gain (g * M.size + i) = L.norm.gain (g * M.size + i) ∧ (∀ d < n, M.z g i d = L.z g i d) ∧ Cut n D (M.out · g i) (L.out · g i)
  heads : ∀ g < M.groups, ∀ h < M.heads / M.groups, (∀ d < n, M.step g h d = L.step g h d) ∧ M.step_bias g h = L.step_bias g h ∧ M.rate g h = L.rate g h ∧ M.skip g h = L.skip g h
theorem Mamba2.idle {M : Mamba2} {d} (m : ∀ g < M.groups, ∀ i < M.size, M.out d g i = 0) : M.apply D X t d = 0 := by
  simp only [Mamba2.apply, rows_get, vec_get, total]; exact sum_eq_zero fun g a => dot_zero (m g (mem_range.1 a))
theorem scan_upTo {α} {m m' a} {f f' : ℕ → α → α} (h : ∀ j < t, f j = f' j) : ∀ j ≤ t, scan m a f j = scan m' a f' j
  | 0, _ => (scan_zero ..).trans (scan_zero ..).symm
  | j + 1, o => by rw [scan_succ, scan_succ, scan_upTo h j (by omega), h j o]
theorem Mamba2.Pads.apply {M L : Mamba2} (h : M.Pads n D L) (le : n ≤ D) (tw : ∀ j ≤ t, Twin n D (X j) (Y j)) : Cut n D (M.apply n X t) (L.apply D Y t) := by
  obtain ⟨⟨e, e'⟩, norm, ⟨cx, cb, cc⟩, ch, hd⟩ := h
  refine ⟨fun d m => ?_, fun d a b => Mamba2.idle fun g u i v => (ch g (e' ▸ u) i (by rwa [Mamba2.size, e, e'])).2.2.2 d a b⟩
  simp (etaStruct := .none) only [Mamba2.apply, rows_get, vec_get, total, mat_get, cube_get, ← e, ← e', Mamba2.size] at *
  refine sum_congr rfl fun g u => ?_; replace u := mem_range.1 u
  refine dot_congr (RMSNorm.Pads.twin (by exact ⟨norm.1, norm.2, fun i v => (ch g u i v).1⟩) le_rfl ⟨fun i v => ?_, fun _ _ _ => by omega⟩).normed.1 fun i v => (ch g u i v).2.2.1 d m
  have k := hd g u (i / 64) (by omega)
  have l (j) (o : j ≤ t) : M.logSteps n X j g (i / 64) = L.logSteps D Y j g (i / 64) := by simp only [Mamba2.logSteps, rows_get, mat_get, (tw j o).normed.dot le k.1, k.2.1]
  have w (j) (o : j ≤ t) : M.cumulativeDecay (M.logSteps n X) g (i / 64) j = L.cumulativeDecay (L.logSteps D Y) g (i / 64) j := by
    rw [Mamba2.cumulativeDecay, Mamba2.cumulativeDecay, mat_get, mat_get]; exact scan_upTo (fun j o => by rw [l _ o, k.2.2.1]) j o
  have x (j) (o : j ≤ t) := cx.apply le tw j o g u i v
  have p (j) (o : j ≤ t) := dot_congr (fourteen_congr (cc.apply le tw t le_rfl g u)) (fourteen_congr (cb.apply le tw j o g u))
  simp (etaStruct := .none) only [vec_get, linear, (tw t le_rfl).normed.dot le (ch g u i v).2.1, l t le_rfl, w t le_rfl, x t le_rfl, k.2.2.2]
  rw [dot_congr (n := t + 1) (fun j o => by rw [w j (by omega), l j (by omega), p j (by omega)]) fun j o => by rw [w j (by omega), l j (by omega), x j (by omega)]]

structure LatentMoE.Pads (n D : ℕ) (E F : LatentMoE) : Prop where
  sizes : (E.top_k ≤ E.experts ∧ E.experts ≤ F.experts ∧ E.hidden ≤ F.hidden ∧ E.shared_hidden ≤ F.shared_hidden) ∧ E.top_k = F.top_k ∧ E.latent = F.latent ∧ E.gain = F.gain ∧ E.shared_gain = F.shared_gain
  gains : ∀ d < n, E.latent_input_gain d = F.latent_input_gain d ∧ E.shared_input_gain d = F.shared_input_gain d ∧ Cut E.shared_hidden F.shared_hidden (E.shared_down d) (F.shared_down d)
  experts : ∀ e < E.experts, (E.selection_bias e = F.selection_bias e ∧ ∀ d < n, E.router e d = F.router e d) ∧ ∀ l < E.latent, (∀ k < E.hidden, E.up e k l = F.up e k l) ∧ Cut E.hidden F.hidden (E.down e l) (F.down e l)
  low : ∀ e < E.experts, ∀ a, E.experts ≤ a → a < F.experts → F.selection_bias a + 1 ≤ E.selection_bias e
  latent : ∀ l < E.latent, (∀ d < n, E.latent_in l d = F.latent_in l d) ∧ Cut n D (E.latent_out · l) (F.latent_out · l)
  shared : ∀ k < F.shared_hidden, (k < E.shared_hidden → ∀ d < n, E.shared_up k d = F.shared_up k d) ∧ ∀ d, n ≤ d → d < D → F.shared_down d k = 0
theorem LatentMoE.idle {E : LatentMoE} {d x} (a : ∀ l < E.latent, E.latent_out d l = 0) (b : ∀ k < E.shared_hidden, E.shared_down d k = 0) : E.apply D x d = 0 := by
  simp only [LatentMoE.apply, vec_get, linear, dot_zero a, dot_zero b, mul_zero, add_zero]
theorem lut_within (t) : 0 ≤ sigmoidLut t ∧ sigmoidLut t ≤ 1 := sigmoidLut_eq ▸ (KL.Bf16.logistic_is t).2
/-- Later ones that are no larger than any of the first are never picked. -/
theorem picks_pad {f g : ℕ → ℚ} {k} (few : k ≤ n) (le : n ≤ D) (h : ∀ e < n, f e = g e) (low : ∀ e < n, ∀ a, n ≤ a → a < D → g a ≤ g e) :
    {e ∈ range n | #{a ∈ range n | f e < f a ∨ f a = f e ∧ a < e} < k} = {e ∈ range D | #{a ∈ range D | g e < g a ∨ g a = g e ∧ a < e} < k} := by
  ext e; simp only [mem_filter, mem_range]
  by_cases m : e < n
  · rw [show {a ∈ range D | g e < g a ∨ g a = g e ∧ a < e} = {a ∈ range n | f e < f a ∨ f a = f e ∧ a < e} from ?_]; · simp [m, m.trans_le le]
    ext a; simp only [mem_filter, mem_range]; by_cases u : a < n; · simp [u, u.trans_le le, h a u, h e m]
    exact ⟨fun ⟨v, z⟩ => z.elim (absurd · (low e m a (by omega) v).not_gt) (by omega), (absurd ·.1 u)⟩
  refine ⟨(absurd ·.1 m), fun ⟨v, z⟩ => absurd z (not_lt.2 (few.trans ((card_range n).ge.trans (card_le_card fun a u => ?_))))⟩
  have := mem_range.1 u; exact mem_filter.2 ⟨mem_range.2 (by omega), (low a this e (by omega) v).lt_or_eq.imp_right (⟨·.symm, by omega⟩)⟩
theorem LatentMoE.Pads.apply {E F : LatentMoE} (h : E.Pads n D F) (le : n ≤ D) {x y} (tw : Twin n D x y) : Cut n D (E.apply n x) (F.apply D y) := by
  obtain ⟨⟨⟨a1, a2, a3, a4⟩, b1, b2, b3, b4⟩, gains, ex, low, lat, sh⟩ := h
  refine ⟨fun d m => ?_, fun d a b => LatentMoE.idle (fun l u => (lat l (b2 ▸ u)).2.2 d a b) fun k u => (sh k u).2 d a b⟩
  have s (e) (u : e < E.experts) : dotQ n x.normed (E.router e) = dotQ D y.normed (F.router e) := tw.normed.dot le (ex e u).1.2
  have c {g g' : Vec ℚ} (k : ∀ d < n, g d = g' d) : Cut n D (fun c => x.x c * x.invRms * g c) fun c => y.x c * y.invRms * g' c := ⟨fun d u => by simp only [tw.x.1 d u, tw.factor, k d u], fun d u v => by simp only [tw.x.2 d u v, zero_mul]⟩
  simp only [LatentMoE.apply, vec_get, lazy_get, linear, ← b1, ← b2, ← b3, ← b4]
  rw [← picks_pad (f := fun e => sigmoidLut (dotQ n x.normed (E.router e)) + E.selection_bias e) a1 a2 (fun e u => by rw [s e u, (ex e u).1.1]) fun e u a v z => by
    have := low e u a v z; rw [(ex e u).1.1] at this; linarith [(lut_within (dotQ D y.normed (F.router a))).2, (lut_within (dotQ D y.normed (F.router e))).1]]
  generalize hP : @filter _ _ (_) (range E.experts) = P; have P' (e) (u : e ∈ P) : e < E.experts := mem_range.1 (mem_filter.1 (hP ▸ u)).1
  rw [sum_congr (s₁ := P) rfl fun e u => by rw [s e (P' e u)], (gains d m).2.2.dot' a4 fun k u => by rw [(c fun d v => (gains d v).2.1).dot le ((sh k (by omega)).1 u)]]
  refine congrArg (· + _) (dot_congr (fun l u => congrArg _ (sum_congr rfl fun e v => ?_)) fun l u => (lat l u).2.1 d m)
  rw [s e (P' e v), ((ex e (P' e v)).2 l u).2.dot' a3 fun k z => by rw [dot_congr (fun j o => by rw [(c fun d v => (gains d v).1).dot le (lat j o).1]) fun j o => ((ex e (P' e v)).2 j o).1 k z]]

/-! ## Networks -/
/-- On texts within the context the two add the same. -/
def Sublayer.Adds (E F : Ends) (x y : Sublayer) : Prop := ∀ (X Y : Vec Input), ∀ t < E.context, (∀ j ≤ t, Twin E.d_model F.d_model (X j) (Y j)) →
  Cut E.d_model F.d_model (x.apply (Position.rotaryTables E.context) E X t) (y.apply (Position.rotaryTables F.context) F Y t)
def Sublayer.Idle (F : Ends) (y : Sublayer) : Prop := ∀ (Y : Vec Input) t, ∀ d < F.d_model, y.apply (Position.rotaryTables F.context) F Y t d = 0
structure Ends.Pads (E F : Ends) : Prop where
  sizes : E.vocab = F.vocab ∧ E.context = F.context
  rest : E.used_tokens = F.used_tokens ∧ E.d_model ≤ F.d_model
  lines : ∀ v < E.vocab, Cut E.d_model F.d_model (E.embedding v) (F.embedding v) ∧ ∀ d < E.d_model, KL.Bf16.Finite (E.embedding v d) ∧ E.head v d = F.head v d
  norm : E.norm.Pads E.d_model F.d_model F.norm
theorem longer {α β} {R : α → β → Prop} {P : β → Prop} : ∀ {x : List α} {y : List β}, x.length ≤ y.length → (∀ (k : ℕ), ∀ b ∈ y[k]?, x[k]?.elim (P b) (R · b)) → ∃ a b, y = a ++ b ∧ List.Forall₂ R x a ∧ ∀ z ∈ b, P z
  | [], y, _, h => ⟨[], y, rfl, .nil, fun z m => let ⟨k, e⟩ := List.getElem?_of_mem m; h k z e⟩
  | _ :: _, v :: _, le, h => let ⟨a, b, e, p⟩ := longer (Nat.le_of_succ_le_succ le) fun k => h (k + 1); ⟨v :: a, b, congrArg _ e, .cons (h 0 v rfl) p.1, p.2⟩
def Block.Pads (E F : Ends) (x y : Block) : Prop := x.norm.Pads E.d_model F.d_model y.norm ∧ x.sublayer.Adds E F y.sublayer
/-- The blocks s are those of l, and idle ones where it has none. -/
def Seated (E : Ends) (l : List (List Block)) (s : ℕ → ℕ → Block) : Prop := ∀ i, ∀ k < 2, (l.getD i [])[k]?.elim ((s i k).sublayer.Idle E ∧ (k = 0 → (s i k).norm = E.norm)) fun x =>
  x.norm = (s i k).norm ∧ ∀ T X t d, x.sublayer.apply T E X t d = (s i k).sublayer.apply T E X t d
/-- **Networks.** -/
theorem alike {E F : Ends} {l l' : List (List Block)} {L s} (ends : E.Pads F) (deep : l.length ≤ l'.length) (full : [] ∉ l ∧ ∀ i, ∀ y ∈ l'[i]?, y ≠ [] ∧ (l.getD i []).length ≤ y.length ∧ y.length ≤ 2) (seated : Seated E l s)
    (h : ∀ i, ∀ y ∈ l'[i]?, ∀ k, ∀ z ∈ y[k]?, (s i k).Pads E F z) : (Network.run (S := scheme) ⟨E, l⟩ L).Equivalent (Network.run (S := scheme) ⟨F, l'⟩ L) := by
  have le := ends.rest.2
  have one (i y) (m : y ∈ l'[i]?) (k z) (u : z ∈ y[k]?) : (l.getD i [])[k]?.elim ((∃ x : Block, x.Pads E F z ∧ x.sublayer.Idle E) ∧ (k = 0 → E.norm.Pads E.d_model F.d_model z.norm)) (·.Pads E F z) := by
    have p := h i y m k z u; have q := seated i k ((List.getElem?_eq_some_iff.1 u).1.trans_le (full.2 i y m).2.2); revert q; cases (l.getD i [])[k]?
    exacts [fun q => ⟨⟨_, p, q.1⟩, (q.2 · ▸ p.1)⟩, fun q => ⟨q.1 ▸ p.1, fun X Y t a b => by rw [funext (q.2 _ X t)]; exact p.2 X Y t a b⟩]
  have lay := longer (R := fun x y => x ≠ [] ∧ ∃ a b, y = a ++ b ∧ List.Forall₂ (Block.Pads E F) x a ∧ ∀ z ∈ b, ∃ x : Block, x.Pads E F z ∧ x.sublayer.Idle E)
    (P := fun y => (∃ z ∈ y.head?, E.norm.Pads E.d_model F.d_model z.norm) ∧ ∀ z ∈ y, ∃ x : Block, x.Pads E F z ∧ x.sublayer.Idle E) deep fun i y m => by
      have p := one i y m; have q := full.2 i y m; rw [List.getD_eq_getElem?_getD] at p q; revert p q; cases e : l[i]? <;> intro p q
      · cases y; · exact absurd rfl q.1
        exact ⟨⟨_, rfl, (p 0 _ rfl).2 rfl⟩, fun z u => let ⟨k, e⟩ := List.getElem?_of_mem u; (p k z e).1⟩
      exact ⟨fun z => full.1 (z ▸ List.mem_of_getElem? e), longer q.2.1 fun k z u => by have := p k z u; revert this; rw [Option.getD_some]; cases (‹List Block›)[k]?; exacts [(·.1), id]⟩
  refine Network.alike (S := scheme) (fun x y : Vec ℚ => Cut E.d_model F.d_model x y ∧ ∀ d < E.d_model, KL.Bf16.Finite (x d)) (Twin E.d_model F.d_model) _ _ _
    ends.sizes (fun v _ => congrArg (fun u => decide (u ≤ v)) ends.rest.1) lay (fun s k t m => ?_) (fun x y k s s' _ c a t m => ?_) (fun y ⟨x, k, z⟩ s s' _ c a t m => ?_) (fun s s' _ a t m => ?_)
    fun x y k p => k.normed.dot le fun _ _ => rfl
  · have u : s t < E.vocab := k t m; have v := ends.lines _ u
    simp only [scheme, schemeWith, vec_get, ← ends.sizes.1, u, if_true]; exact ⟨v.1, fun d o => (v.2 d o).1⟩
  · have tw (j) (o : j ≤ t) := k.1.twin le (a j (o.trans_lt m)).1
    have := k.2 (scheme.norm E x s) (scheme.norm F y s') t (m.trans_le c) tw
    exact ⟨tw t le_rfl, ⟨⟨fun d o => congrArg roundBf16 (congr (congrArg _ ((a t m).1.1 d o)) (this.1 d o)), fun d o u => (congrArg roundBf16 ((congr (congrArg _ ((a t m).1.2 d o u)) (this.2 d o u)).trans (add_zero _))).trans nearest_zero⟩, fun _ _ => nearest_finite _⟩, rfl⟩
  · have v := k.2 (scheme.norm E x s) (scheme.norm F y s') t (m.trans_le c) fun j o => k.1.twin le (a j (o.trans_lt m)).1
    have u (d) (o : d < F.d_model) := if b : d < E.d_model then (v.1 d b).symm.trans (z _ t d b) else v.2 d (not_lt.1 b) o
    have z (d) (o : d < F.d_model) : Vec.get (scheme.apply F y (scheme.norm F y s') t).1 d = roundBf16 (Vec.get (s' t) d) := congrArg roundBf16 ((congrArg _ (u d o)).trans (add_zero _))
    exact ⟨⟨⟨fun d o => by rw [z d (o.trans_le le), ← (a t m).1.1 d o, nearest_self ((a t m).2 d o)], fun d o u => by rw [z d u, (a t m).1.2 d o u, nearest_zero]⟩, (a t m).2⟩, rfl⟩
  · have tw := ends.norm.twin le (a t m).1
    refine ⟨⟨tw, rfl, fun v o => ?_⟩, fun y k => k.twin le (a t m).1⟩
    simp only [scheme, schemeWith, rows_get, lazy_get, ends.rest.1]; rw [tw.normed.dot le fun d u => ((ends.lines v o).2 d u).2]
end KL.Eval.Bf16
