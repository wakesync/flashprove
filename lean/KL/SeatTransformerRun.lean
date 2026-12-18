-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/SeatTransformerRun.lean: a network of int_transformer runs as a program under the rules of KL/Says*. -/
import KL.SeatTransformerAttend
namespace KL.Eval.Transformer
open Finset KL.Eval.Int Says
open Says.Ints (Scale Input Stream Branch normed halved columns)
open StatementLanguage hiding Model Attention Experts Block
local notation "Mixer" => StatementLanguage.Attention
/-- The rules of Ints, Joined, Sized and Chunks differ in attention and in what they mark. -/
def variant {T : Type} (num : T → Says.Ints.Numbers) (att : Mixer → ℕ → T → ℕ → (ℕ → Input) → ℕ → Branch) (framed : Bool) (supports : Architecture → Bool) : Rules := let R := Says.Ints.rules
  { Numbers := T, Stream, Input, Branch, supports, probed := R.probed, embed a N := R.embed a (num N), enter a N := R.enter a (num N)
    part a N site k o X t := match o with | .attention A => att A a.width N site.layer X t | o => R.part a (num N) site k o X t
    leave a N := R.leave a (num N), raises a N := if framed then Menu.Sized.rules.raises a (num N) else R.raises a (num N), halves a N := if framed then fun _ _ _ _ _ => false else R.halves a (num N)
    finish a N := R.finish a (num N), logit a N := R.logit a (num N), marked N := R.marked (num N) }
structure Layer where
  (A : Attention) (W : AttentionWeights) (B : FeedForward) (own : MLPWeights) (router : Mat ℤ) (experts : Vec MLPWeights) (S : Mixer) (D : Neurons) (E : Option StatementLanguage.Experts) (Y : Way)
def Layer.blocks (x : Layer) : List Block := [.attention x.A x.W, .feedForward x.B x.own x.router x.experts]
def Layer.program (x : Layer) : List StatementLanguage.Block := [Says.Ints.block [.attention x.S], second x.D x.E]
def opening (N : Says.Ints.Numbers) (d i : ℕ) : Scale := if i < d then (N.layer i).norm 0 else N.last
def Room (D : ℕ) (s : Scale) (V : ℕ → ℤ) : Prop := Ints.round (s.gain * (Int.sqrt (∑ c ∈ range D, V c * V c + s.eps) + 1)) 32 < 2 ^ s.spill
section
variable {T : Type} {num : T → Says.Ints.Numbers} {att framed sup} {a : Architecture} {M : T} {i t : ℕ} {z : ℕ → Stream × Bool}
local notation "R" => variant num att framed sup
theorem first_block {S} : let N := num M; let X r := normed (Says.Ints.norm false) a.width ((N.layer i).norm 0) (z r).1; let u := (R).block a M ⟨i, 0⟩ (Says.Ints.block [.attention S]) z t
    (u.1.V = fun c => (X t).carry * (X t).x c + (X t).behind c + (N.layer i).gain 0 * (att S a.width M i X t).sum c) ∧ u.1.behind = 0 ∧
    u.2 = ((z t).2 || (decide ((X t).capped ≠ 0) || !framed && N.clamps.any (· ≤ t) && ((X t).halved || Says.Ints.valuesHalved S a.width N i (fun _ => X t) t))) := by
  refine ⟨funext fun c => ?_, rfl, ?_⟩ <;> cases framed <;> simp [Rules.block, variant, Menu.Sized.rules, Says.Ints.rules, Says.Ints.block]
theorem second_block {D E} (e : a.finalNorm = Says.Ints.norm false) : let N := num M; let X r := normed (Says.Ints.norm false) a.width ((N.layer i).norm 1) (z r).1; let u := (R).block a M ⟨i, 1⟩ (second D E) z t
    let Z := normed (Says.Ints.norm false) a.width N.last u.1; u.1 = Says.Ints.after a N ⟨i, 1⟩ (second D E) X t ∧
    u.2 = ((z t).2 || !framed && N.clamps.any (· ≤ t) && (X t).halved || decide (i = a.layers.length - 1) && if framed then decide (Z.capped ≠ 0) else N.clamps.any (· ≤ t) && Z.halved) := by
  intro N X u Z
  refine ⟨by cases E <;> rfl, ?_⟩
  have : u.2 = ((z t).2 || ((R).raises a M ⟨i, 1⟩ (X t) u.1 || (R).halves a M ⟨i, 1⟩ (second D E) t (X t) u.1)) := rfl
  rw [this]; simp only [Z]; clear_value u X
  cases framed <;> cases E <;> simp [variant, Menu.Sized.rules, Says.Ints.rules, second, Says.Ints.block, e, N, Bool.and_or_distrib_left, Bool.or_assoc, Bool.and_left_comm]
end
theorem same {T num att framed sup} {n : Network scheme} {a : Architecture} {M : T} {rows L d G π} (x : ℕ → Layer) (Inv Mid : ℕ → (ℕ → ℤ) → Prop) (deep : 0 < d)
    (layers : n.layers = (List.range d).map (x · |>.blocks)) (program : a.layers = (List.range d).map (x · |>.program))
    (ends : a.finalNorm = Says.Ints.norm false ∧ a.headBias = .none ∧ a.vocabulary = n.ends.vocab ∧ a.width = n.ends.dModel) :
    let N : Says.Ints.Numbers := num M; let E : WeightedEnds := n.ends; let D := E.dModel; let o := opening N d; let told := !framed
    (framed = false → N.clamps = some 1 ∧ L ≤ d) → (framed = true → L ≤ d → N.last.spill = 0) →
    (NormIs told E.embedding.norm (o 0) ∧ E.embedding.norm.residualGain = some (o 0).gain ∧ ∀ v, (E.embeddingWeights v).get = N.embedding v ∧ Inv 0 (N.embedding v)) →
    (∀ i < d, let y := x i; (AttnIs told rows y.A y.W E y.S N i y.Y G π ∧ NormIs told y.A.norm ((N.layer i).norm 1) ∧ y.A.norm.residualGain = none) ∧
      (FeedIs D y.B y.own y.router y.experts (N.layer i) y.D y.E ∧ NormIs told y.B.residual.norm (o (i + 1)) ∧ y.B.residual.norm.residualGain = some (o (i + 1)).gain) ∧
      (∀ X t, (att y.S D M i X t).sum = y.Y.attention y.S D N i X t) ∧
      (∀ z : ℕ → Stream, ∀ t < rows, (∀ r ≤ t, Inv i (z r).V ∧ (z r).behind = 0) → let X r := normed (Says.Ints.norm false) D (o i) (z r); Mid i fun c => (X t).carry * (X t).x c + (N.layer i).gain 0 * y.Y.attention y.S D N i X t c) ∧
      ∀ z : ℕ → Stream, ∀ t, (z t).behind = 0 → Mid i (z t).V → Inv (i + 1) (Says.Ints.after a N ⟨i, 1⟩ (second y.D y.E) (fun r => normed (Says.Ints.norm false) D ((N.layer i).norm 1) (z r)) t).V) →
    (∀ i ≤ d, i < L ∨ i < d → ∀ V, Inv i V → Room D (o i) V) →
    (∀ v < E.vocab, E.unused v = !((variant num att framed sup).meaning a M).answerable v ∧ N.loss a v = (if E.unused v then 2 ^ E.head.maskBits else 0) ∧
      ∀ k, k < (if N.fine then D else N.last.coding.features * columns N.last.coding D) → E.headWeights v k = N.head v k) →
    (E.head.proj.isLeft = !N.fine ∧ E.head.scale = (if a.logitGain = .one then 1 else N.gain) ∧ E.head.shift = N.low) →
    Same (n.run L) ((variant num att framed sup).meaning a M) rows := by
  intro N E D o told marks spent start each room tokens head
  obtain ⟨e1, e2, e3, e4⟩ := ends; have len : a.layers.length = d := by simp [program]
  have wide : a.width = D := e4
  let Is (i : ℕ) (r : Row) (X : Input) := RowIs told D r X ∧ (i = d → X.coding = N.last.coding ∧ X.less = 0)
  let At (i j : ℕ) (r : Row) (z : Stream) : Prop := z.behind = 0 ∧ if j = 0 then let X := normed (Says.Ints.norm false) D (o i) z; RowIs told D r X ∧ r.carry = X.carry ∧ (i < L ∨ i < d → r.capped = decide (X.capped ≠ 0)) ∧ Inv i z.V
    else RowIs told D r (normed (Says.Ints.norm false) D ((N.layer i).norm 1) z) ∧ r.capped = false ∧ Mid i z.V
  have opens {i nm} {V : Vec ℤ} {z : Stream} (le : i ≤ d) (h : NormIs told nm (o i)) (g : nm.residualGain = some (o i).gain) (e : V.get = z.V) (b : z.behind = 0) (k : Inv i z.V) : At i 0 (nm.apply D V) z :=
    ⟨b, normed_is h e b, (carried h g e).1, fun p => (carried h g e).2 (room i le p _ k), k⟩
  have counts (t) (f : framed = false) : N.clamps.any (· ≤ t) = clampsCount t := by rw [(marks f).1, clampsCount]; simp [Nat.succ_le_iff]
  refine .ofTimed (fun s r z => At s.layer s.block r z.1) (fun s r X => Is s.layer r X) (fun t z => let X := normed (Says.Ints.norm false) D N.last z; if framed then decide (X.capped ≠ 0) else clampsCount t && X.halved) (· < rows) (fun _ h => h)
    ⟨e3.symm, by rw [layers, program, List.map_map]; exact List.map_map.trans rfl, by simp [program, Layer.program], by simp [program, deep.ne']⟩ (fun v h => (tokens v (e3 ▸ h)).1)
    (fun l t _ => by rw [show (variant num att framed sup).embed a M (l t) = ⟨N.embedding (l t), 0, 0⟩ from rfl]; exact opens (Nat.zero_le _) start.1 start.2.1 (start.2.2 _).1 rfl (start.2.2 _).2) (fun i j b b' hb hb' s z t lt all => ?_) (fun s z t h => ?_) fun i r X h p => ?_
  · have hi : i < d := by by_contra k; simp [program, k] at hb'
    have at' : a.layers.getD i [] = (x i).program := program ▸ layer_at hi
    rw [show n.layers.getD i [] = (x i).blocks from layers ▸ layer_at hi] at hb; rw [at'] at hb' ⊢; rw [len]
    obtain ⟨⟨a1, a2, a3⟩, ⟨b1, b2, b3⟩, att', mid, inv⟩ := each i hi; have oi : o i = (N.layer i).norm 0 := if_pos hi
    obtain rfl | rfl : j = 0 ∨ j = 1 := by have : j < 2 := (List.getElem?_eq_some_iff.1 hb).1; omega
    all_goals cases hb; cases hb'
    · let X r := normed (Says.Ints.norm false) D (o i) (z r).1
      obtain ⟨V, v1, v2, v3⟩ := a1.attends (x := s) (X := X) lt fun r m => ⟨(all r (m.trans_lt lt)).2.1, by rw [← oi]; rfl⟩
      obtain ⟨z0, r1, r2, r3, -⟩ := all t lt
      obtain ⟨u1, u2, u3⟩ := first_block (num := num) (att := att) (framed := framed) (sup := sup) (a := a) (M := M) (i := i) (t := t) (z := z) (S := (x i).S)
      rw [wide, ← oi] at u1 u3; generalize Rules.block .. = u at *
      have V' : V.get = fun c => (X t).carry * (X t).x c + (N.layer i).gain 0 * (x i).Y.attention (x i).S D N i X t c := funext fun c => by rw [v3, r2]
      have left : u.1.V = V.get := by rw [u1, V', att']; funext c; rw [show (normed _ _ _ (z t).1).behind = 0 from z0]; simp [X, N]
      refine ⟨⟨by rw [← wide, oi] at r1; rw [← wide]; exact r1, fun k => absurd k hi.ne⟩, ⟨u2, ?_⟩, ?_⟩
      · change RowIs told D ((x i).A.apply (x i).W E s t).1 (normed _ D ((N.layer i).norm 1) u.1) ∧ ((x i).A.apply (x i).W E s t).1.capped = false ∧ Mid i u.1.V
        rw [v1]; exact ⟨normed_is a2 left.symm u2, by simp [RMSNorm.apply, a3], (left.trans V').symm ▸ mid (z · |>.1) t lt fun r m => ⟨(all r (m.trans_lt lt)).2.2.2.2, (all r (m.trans_lt lt)).1⟩⟩
      change u.2 = (_ || ((s t).capped || clampsCount t && ((s t).clamped || ((x i).A.apply (x i).W E s t).2)) || _)
      rw [u3, v2, a1.halves (X := X) r1 (by rw [← oi]; rfl), r1.clamped, r3 (.inr hi)]
      cases f : framed <;> simp [Layer.program, told, f, ← counts, X, N, D]
    · let X r := normed (Says.Ints.norm false) D ((N.layer i).norm 1) (z r).1
      obtain ⟨z0, r1, r2, r3⟩ := all t lt
      obtain ⟨V, v1, v2⟩ := FeedIs.feeds (a := a) (X := X) (t := t) (wide ▸ b1) (by rw [wide]; exact r1) rfl
      obtain ⟨u1, u2⟩ := second_block (num := num) (att := att) (framed := framed) (sup := sup) (a := a) (M := M) (i := i) (t := t) (z := z) (D := (x i).D) (E := (x i).E) e1
      rw [wide] at u1 u2 v1; generalize Rules.block .. = u at *
      refine ⟨⟨by rw [← wide] at r1 ⊢; exact r1, fun k => absurd k hi.ne⟩, ?_, ?_⟩
      · change At (i + 1) 0 ((x i).B.apply (x i).own (x i).router (x i).experts D (s t)) u.1; rw [u1, v1]; exact opens hi b2 b3 v2 rfl (inv (z · |>.1) t z0 r3)
      change u.2 = (_ || ((s t).capped || clampsCount t && (s t).clamped) || _)
      rw [u2, r1.clamped, r2]
      cases f : framed <;> simp [Layer.program, told, f, ← counts, len, N, show i = d - 1 ↔ i + 1 = d by omega]
  · rw [len] at h ⊢; obtain ⟨-, r1, -, r3, -⟩ := h; have od : o d = N.last := if_neg (lt_irrefl d); rw [od] at r1 r3
    have fin : (variant num att framed sup).finish a M z.1 = normed (Says.Ints.norm false) D N.last z.1 := by rw [← e1, show D = a.width from e4.symm]; rfl
    have plain : N.last.less = 0 := by obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one.2 deep; exact od ▸ (each k (by omega)).2.1.2.1.plain.1
    rw [fin]; generalize hX : normed _ D N.last z.1 = X at r1 r3
    have code : X.coding = N.last.coding ∧ X.less = 0 := hX ▸ ⟨rfl, plain⟩
    refine ⟨?_, ⟨r1, fun _ => code⟩, fun v lt => ?_⟩
    · change (!decide (L ≤ d) && (s t).capped || clampsCount t && (s t).clamped) = _; rw [r1.clamped]
      cases f : framed; · simp [told, f, (marks f).2]
      by_cases k : L ≤ d; · simp [told, f, k, ← hX, normed, spent f k]
      simp [told, f, k, r3 (.inl (not_le.1 k))]
    obtain ⟨-, loss, w⟩ := tokens v (e3 ▸ lt)
    change Says.Ints.rules.logit a N X v = ((E.logits (s t) v : ℤ) : ℚ)
    simp only [Says.Ints.rules, WeightedEnds.logits, maskedLogits, Says.Ends.logit, rows_get, head, loss, e2, e4]
    cases f : N.fine <;> simp only [f, Bool.not_true, Bool.not_false, if_true, Bool.false_eq_true, if_false, dot, vec_get, vec_size] at w ⊢ <;> rw [Says.Ends.logit, loss] <;> refine congrArg Int.cast (congrArg₂ (· / ·) (congrArg₂ (· - ·) (congrArg₂ (· * ·) rfl ?_) rfl) rfl)
    · rw [r1.bytes, code.1, show ((s t).code.bytes D _).size = N.last.coding.features * columns N.last.coding D by rw [← code.1, ← r1.code]; cases (s t).code <;> rfl]
      exact sum_congr rfl fun k m => by rw [w k (mem_range.1 m), bytes_get, r1.code, code.1]; rfl
    exact sum_congr rfl fun k m => by rw [w k (mem_range.1 m), r1.x']; rfl
  · rw [e4]; exact sum_congr rfl fun c _ => by simp only [scheme, vec_get, h.1.x', pow_zero, one_mul]; rfl
end KL.Eval.Transformer
