-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/KindTop.lean: distance and overflow of all kinds, from a check on numbers that nobody trusts. -/
import KL.KindMade
import KL.DistLaw
import KL.OverCk
namespace KL.Run
open Finset KL.Sorting KL.Dist HZ Cube Cube2
open scoped NNRat ENNReal

/-- No word of weight up to d on the hashed sums, but for 2^-e. -/
structure Far where
  (shape : Shape) (d e : ℕ) (mixes : List Mx) (tree : Tr) (boxes : List (Bo × Tr × List De × List Ce)) (hashed : Fin 17)
/-- No check sum beyond ±L, but for 2^-e each; θ and ξ of each dealing. -/
structure Rare where
  (shape : Shape) (L e : ℕ) (points : List ((ℕ × ℕ) × ℕ × ℕ))
/-- **The file of certificates.** -/
structure Proofs where
  (tabs : List Tab) (far : List Far) (rare : List Rare)
def Far.ok (tabs : List Tab) (r : Far) : Bool := if ok : r.shape.ok then let m := r.shape.mat ok; let rho := rhoOf m.A
  m.sane && rowOK m r.d r.e r.tree (r.boxes.map (·.1)) && allTasks (Mx.ok r.hashed (kapOf m.A) rho) r.mixes && allTasks (fun b => boxOK tabs r.mixes m b.1 b.2.1 b.2.2.1 b.2.2.2) r.boxes else false
def Rare.ok (r : Rare) : Bool := let h := r.shape; (∀ q ∈ [h.a, h.b, h.c], q ∈ r.points.map (·.1)) && (if ok : h.ok then (h.mat ok).sane else false) &&
  allTasks (fun q => if f : fair h.S q.1 then (OvNum.fill h.A (dl f) r.L q.2.1 q.2.2).ok h.A (dl f) h.sides r.L r.e else false) r.points
def MatKind.fits (k : MatKind) (count n m bound : ℕ) : Bool := (k.skip + k.shape.sides) * (k.tries * k.shape.strings) ≤ count ∧ 0 < n ∧ n ≤ k.rows ∧ m = k.shape.sums ∧ k.bound ≤ bound
/-- Untrusted: the part of a file that these kinds need. -/
def Proofs.only (P : Proofs) (kinds : Kinds) : Proofs := let shapes := (kinds.map (·.2.shape)).dedup; let far := P.far.flatMap fun r => let fewer := shapes.filter fun h => r.shape.one = h.one ∧ h.sides < r.shape.sides
    (if r.shape ∈ shapes ∨ fewer ≠ [] then [r] else []) ++ (fewer.filter fun h => ∀ q ∈ P.far, q.shape ≠ h).map ({ r with shape := · })
  let used := far.foldl (fun u r => r.boxes.foldl (fun u b => b.2.2.1.foldl (fun u d => d.runs.foldl (fun u q => (u.setIfInBounds q.i true).setIfInBounds q.i' true) u) u) u) (Array.replicate P.tabs.length false)
  ⟨P.tabs.mapIdx fun i t => if used.getD i false then t else ⟨0, 0, 0, 1, 2 ^ 48, true, []⟩, far, shapes.flatMap fun h => P.rare.filterMap fun r => if r.shape.one = h.one ∧ h.sides ≤ r.shape.sides then some { r with shape := h } else none⟩
variable (kinds : Kinds) (P : Proofs)
/-- **The check on distance.** -/
def Kinds.certified (certs : List Cert) : Bool := let P := P.only kinds; (certs.all fun c => 1 ≤ c.err || (kinds.find c.kind).any fun k => !k.offsets && k.fits c.count c.n c.m c.bound &&
  P.far.any fun r => r.shape = k.shape ∧ k.shape.sides ≤ 2 ∧ (c.d ≤ r.d ∧ r.hashed ≤ c.hashed) ∧ 1011 / 1000 * k.shape.sides / 2 ^ r.e + 1 / 2 ^ 166 ≤ c.err) &&
  allTasks Tab.ok P.tabs && allTasks (Far.ok P.tabs) P.far
/-- **The check on overflow.** -/
def Kinds.tailed (certs : List TailCert) : Bool := let P := P.only kinds; (certs.all fun c => 1 ≤ c.err || (kinds.find c.kind).any fun k => (kinds.find c.kind').any fun k' =>
  !k.offsets && k'.offsets && k.fits c.count c.n c.m c.bound && decide ((k'.shape = k.shape ∧ k'.skip = k.skip) ∧ k'.bound ≤ c.bound' ∧ 0 < c.m) &&
  P.rare.any fun r => r.shape = k.shape ∧ r.L ≤ c.hi - 2 ^ (k'.width - 1) + 1 ∧ c.lo - 2 ^ (k'.width - 1) ≤ 1 - r.L ∧ c.m / 2 ^ r.e ≤ c.err) && allTasks Rare.ok P.rare

variable {kinds P} {p : ℕ} [Big p] {kind : ℕ} {k : MatKind}
theorem Pr_one {counts E} {q : ℚ≥0} (h : 1 ≤ q) : Pr counts E ≤ up q := le_trans ((MeasureTheory.measure_mono (Set.subset_univ _)).trans_eq ((PMF.toOuterMeasure_apply_eq_one_iff ..).2 (Set.subset_univ _))) (by simpa [up] using h)
omit [Big p] in
theorem gen_K (e : kinds.find kind = some k) (h : k.offsets = false) (x) : let m := k.shape.mat (find_ok e).1
    kinds.gen p kind x = leafOf p fun i => m.all ((k.lay (find_ok e).1).read x).2 (k.emb (find_ok e) i) := funext fun l => by
  simp only [Kinds.gen, e, leafOf, MatKind.entry, MatKind.rows, h, Bool.false_eq_true, if_false, ← mat_sums (find_ok e).1, ← K_eq]
  split <;> simp
omit [Big p] in
theorem gen_d (e : kinds.find kind = some k) (h : k.offsets = true) {k' : MatKind} (ok : k'.shape.ok) (hs : k.shape = k'.shape ∧ k.skip = k'.skip) (x) : let m := k'.shape.mat ok
    kinds.gen p kind x = leafOf p fun (_ : Fin 1) t => 2 ^ (k.width - 1) + ∑ s, m.d (m.drawn (((k'.lay ok).read x).2 s)) t := funext fun l => by
  have key t := d_eq (k := { k' with width := k.width }) ok x t
  simp only [Kinds.gen, e, leafOf, MatKind.entry, MatKind.rows, h, if_true, hs.1, ← mat_sums ok]
  split <;> rename_i g
  · rw [show k.d (k.draw (bytesOf x)) = MatKind.d { k' with width := k.width } (k'.draw (bytesOf x)) by unfold MatKind.d MatKind.draw; rw [hs.1, hs.2]; rfl]
    exact congrArg _ (key ⟨_, g.2⟩)
  · simp
theorem share_snd (α : Type) {β : Type} [Fintype α] [Fintype β] [Nonempty α] (E : β → Prop) : share (fun z : α × β => E z.2) = share E := by
  unfold share; rw [avg_prod]; exact avg_const (α := α) (share E)
theorem fits_le {count n m B} (ok : k.shape.ok) (h0 : k.offsets = false) (h : k.fits count n m B = true) :
    k.skip * (k.shape.mat ok).bits + k.shape.sides * (k.shape.mat ok).bits ≤ 256 * count ∧ n ≤ k.count ∧ 0 < n ∧ m = (k.shape.mat ok).sums ∧ k.shape.bound ≤ B := by
  simp only [MatKind.fits, decide_eq_true_eq, MatKind.rows, MatKind.bound, h0, Bool.false_eq_true, if_false, add_zero] at h
  rw [← add_mul, mat_bits, mat_sums, mul_left_comm]
  exact ⟨Nat.mul_le_mul_left _ h.1, h.2.2.1, h.2.1, h.2.2.2⟩
open scoped Classical
set_option synthInstance.maxSize 2000
attribute [local irreducible] Mat.drawn MatKind.emb Mat.K Mat.d rhoOf kapOf boxOK rowOK Mx.ok Tab.ok OvNum.ok OvNum.fill
/-- **Certified**, with nothing open. -/
theorem Kinds.certified_ok (G : Ground p) (hg : G.gen = kinds.gen p) {certs} (h : kinds.certified P certs = true) : Certified G certs := fun c hc => by
  simp only [Kinds.certified, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq, Option.any_eq_true, List.any_eq_true, Bool.not_eq_true'] at h
  obtain ⟨⟨h, hT⟩, hF⟩ := h
  obtain h | ⟨k, e, ⟨h0, hf⟩, line⟩ := h c hc
  · exact Pr_one h
  have ok := find_ok e
  obtain ⟨D, v, e2, far⟩ : ∃ D v, (c.d ≤ D ∧ v ≤ c.hashed) ∧ share (fun ω : (k.shape.mat ok.1).X k.shape.sides => ¬ Dist (fun i (t : Low _ v) => ((k.shape.mat ok.1).all ω i t.1 : ZMod p)) (D + 1)) ≤ (c.err : ℝ) := by
    obtain ⟨r, hr, e1, low, e2, he⟩ := line; have he := (NNRat.cast_le (K := ℝ)).2 he; push_cast at he
    have hr := allTasks_iff.1 hF r hr
    simp only [Far.ok, e1, ok.1, dif_pos, Bool.and_eq_true] at hr
    obtain ⟨⟨⟨hm, r1⟩, r2⟩, r3⟩ := hr
    obtain ⟨q, q1, q2, hL⟩ := law_ok (bigP (p := p)) (k.shape.mat ok.1) ok.1.2.2.1 ok.1.2.2.2.1
    have far := Mat.far (fun _ => paras p) hm hL (ladder_of (allTasks_iff.1 hT) (allTasks_iff.1 r2) hL.1 q1 q2 r1 (List.forall_mem_map.2 fun b hb => ⟨_, _, _, allTasks_iff.1 r3 b hb⟩))
    have two := mat_sides ok.1 low
    generalize (k.shape.mat ok.1).sides = T at far two
    subst two
    exact ⟨_, _, e2, far.trans (by rwa [mul_one_div])⟩
  obtain ⟨f1, f2, f3, f4, f5⟩ := fits_le ok.1 h0 hf
  obtain ⟨kind, count, n, _, d, B, err, w⟩ := c
  dsimp only at *
  subst f4
  refine cert_of (k.lay ok.1) ⟨kind, count, n, _, d, B, err, w⟩ (fun ω i => (k.shape.mat ok.1).all ω.2 (k.emb ok i)) (by rw [hg]; exact gen_K e h0) f1 f2 f3
    (fun ω t => (K_col ok ω.2 t).trans f5) (le_trans ?_ ((share_snd ((k.shape.mat ok.1).X k.skip) _).trans_le far))
  refine share_mono fun ω a g => a fun z a b => (Nat.succ_le_succ e2.1).trans ?_
  exact dist_of (K' := fun i (t : Low _ v) => ((k.shape.mat ok.1).all ω.2 (k.emb ok i) t.1 : ZMod p)) (k.emb ok) g (fun _ => rfl) z a (funext fun t => congrFun b ⟨t.1, t.2.trans_le e2.2⟩)
/-- **Tailed**, with nothing open. -/
theorem Kinds.tailed_ok (G : Ground p) (hg : G.gen = kinds.gen p) {certs} (h : kinds.tailed P certs = true) : Tailed G certs := fun c hc => by
  suffices H : ∀ u, Pr [c.count] (fun raw => c.leaves (c.K.val G.gen (raw 0)) (c.D.val G.gen (raw 0)) u) ≤ up c.err by
    dsimp only
    split_ifs
    · exact H
    · refine ENNReal.div_le_of_le_mul ((sum_le_card_nsmul _ _ _ fun u _ => H u).trans_eq ?_)
      simp [mul_comm]
  intro u
  simp only [Kinds.tailed, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq, Option.any_eq_true, List.any_eq_true, Bool.not_eq_true'] at h
  obtain g | ⟨k, e, k', e', ⟨⟨⟨h0, h1⟩, hf⟩, s1, s2, s3⟩, r, hr, e1, l1, l2, he⟩ := h.1 c hc
  · exact Pr_one g
  have ok := find_ok e
  have hr := allTasks_iff.1 h.2 r hr
  simp only [Rare.ok, e1, ok.1, dif_pos, Bool.and_eq_true, decide_eq_true_eq, List.mem_map] at hr
  obtain ⟨⟨r0, hm⟩, r1⟩ := hr
  have each {q} (hq : q ∈ [k.shape.a, k.shape.b, k.shape.c]) (f : fair k.shape.S q) : (k.shape.mat ok.1).Over k.shape.sides (dl f) r.L r.e := by
    obtain ⟨y, hy, rfl⟩ := r0 q hq
    have := allTasks_iff.1 r1 y hy
    rw [dif_pos f] at this
    exact OvNum.sound (k.shape.mat ok.1) (Nat.lt_of_succ_lt ok.1.2.2.1) this
  have ⟨_, _, _, _, _, _, _, a, b, d⟩ := ok.1
  have rare := Mat.rare hm (each (by simp) a) (each (by simp) b) (each (by simp) d) l1 l2 fun s x => Function.extend (k.emb ok) (pad _ u) (fun _ => false) (s, x)
  obtain ⟨f1, f2, f3, f4, f5⟩ := fits_le ok.1 h0 hf
  obtain ⟨kind, kind', count, n, _, B, B', lo, hi, ev, err⟩ := c
  dsimp only at *
  subst f4
  rw [MatKind.bound, s1.1, if_pos h1] at s2
  refine tail_of (k.lay ok.1) ⟨kind, kind', count, n, _, B, B', lo, hi, ev, err⟩ (fun ω i => (k.shape.mat ok.1).all ω.2 (k.emb ok i))
    (fun ω t => 2 ^ (k'.width - 1) + ∑ s, (k.shape.mat ok.1).d (Mat.drawn _ (ω.2 s)) t) (by rw [hg]; exact gen_K e h0) (by rw [hg]; exact gen_d e' h1 ok.1 s1) f1 f2 f3 s3
    (fun ω t => (K_col ok ω.2 t).trans f5) (fun ω t => (d_col ok.1 _ ω.2 t).trans s2) u (le_trans ?_ ((share_snd ((k.shape.mat ok.1).X k.skip) _).trans_le (rare.trans ?_)))
  · refine share_mono fun ω a g => a fun t => ?_
    have := g t
    simp only [Mat.Y, sum_add_distrib] at this
    rw [Fintype.sum_of_injective (k.emb ok) (k.emb ok).2 _ (fun i => (if Function.extend (k.emb ok) (pad _ u) (fun _ => false) i then 1 else 0) * (k.shape.mat ok.1).all ω.2 i t)
      (fun i hi => by rw [Function.extend_apply' _ _ _ hi]; simp) fun i => by rw [(k.emb ok).injective.extend_apply], Fintype.sum_prod_type]
    simp only [Mat.all, Mat.one]
    omega
  · have := (NNRat.cast_le (K := ℝ)).2 he
    rwa [NNRat.cast_div, NNRat.cast_pow, NNRat.cast_natCast, NNRat.cast_ofNat, div_eq_mul_one_div] at this
end KL.Run
