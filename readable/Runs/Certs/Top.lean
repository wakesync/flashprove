-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The distances of the listed check matrices, with no file and no run. The proofs follow KL/KindTop and KL/Listed. -/
import Certs.Lines
import KL.Listed
namespace Certs
open KL KL.Listed KL.Run KL.Klv KL.Dist KL.Sorting KL.Word HZ Cube Cube2 HashCore.F128 FlashProve FlashProve.Compiler VerifiableInference
open scoped NNRat ENNReal Classical
set_option synthInstance.maxSize 2000
attribute [local irreducible] Mat.drawn MatKind.emb Mat.K Mat.d lines
/-- KL.Run.Kinds.certified, with the proved lines for a file. -/
def certified (kinds : Kinds) (certs : List Cert) : Prop := ∀ c ∈ certs, 1 ≤ c.err ∨ ∃ k ∈ kinds.find c.kind, (k.offsets = false ∧ k.fits c.count c.n c.m c.bound) ∧
  ∃ r ∈ lines, k.shape.one = r.shape.one ∧ k.shape.sides ≤ 2 ∧ (c.d ≤ r.d ∧ r.hashed ≤ c.hashed) ∧ 1011 / 1000 * k.shape.sides / 2 ^ r.e + 1 / 2 ^ 166 ≤ c.err
theorem certified_ok {p} [Big p] {kinds : Kinds} (G : Ground p) (hg : G.gen = kinds.gen p) {certs} (h : certified kinds certs) : Certified G certs := fun c hc => by
  obtain h | ⟨k, e, ⟨h0, hf⟩, r, hr, e1, low, e2, he⟩ := h c hc
  · exact Pr_one h
  have ok := find_ok e
  have he := (NNRat.cast_le (K := ℝ)).2 he; push_cast at he
  have far := (lines_hold r hr p _ ok.1 e1 low).trans he
  generalize r.d = D, (r.hashed : ℕ) = v at far e2
  obtain ⟨f1, f2, f3, f4, f5⟩ := fits_le ok.1 h0 hf
  obtain ⟨kind, count, n, _, d, B, err, w⟩ := c
  dsimp only at *
  subst f4
  refine cert_of (k.lay ok.1) ⟨kind, count, n, _, d, B, err, w⟩ (fun ω i => (k.shape.mat ok.1).all ω.2 (k.emb ok i)) (by rw [hg]; exact gen_K e h0) f1 f2 f3
    (fun ω t => (K_col ok ω.2 t).trans f5) (le_trans ?_ ((share_snd ((k.shape.mat ok.1).X k.skip) _).trans_le far))
  refine share_mono fun ω a g => a fun z a b => (Nat.succ_le_succ e2.1).trans ?_
  exact dist_of (K' := fun i (t : Low _ v) => ((k.shape.mat ok.1).all ω.2 (k.emb ok i) t.1 : ZMod p)) (k.emb ok) g (fun _ => rfl) z a (funext fun t => congrFun b ⟨t.1, t.2.trans_le e2.2⟩)
/-- The lines as a file without proofs, for KL.Listed.covers. -/
def known : Proofs := ⟨[], lines.map fun r => ⟨r.shape, r.d, r.e, [], .x, [], r.hashed⟩, []⟩
theorem served {r : Pile} {d} (ok : r.shape.ok) (line : r.serves known d) : Pr [r.count] (fun raw => ¬ r.Far d (raw 0)) ≤ up r.cap := by
  simp only [Pile.serves, decide_eq_true_eq, List.any_eq_true, known, List.mem_map, exists_exists_and_eq_and] at line
  obtain ⟨c, hr, e1, low, e2, he⟩ := line
  have he := (NNRat.cast_le (K := ℝ)).2 he; push_cast at he
  have far := (lines_hold c hr p128 _ ok (e1 ▸ rfl) low).trans he
  generalize c.d = D, (c.hashed : ℕ) = v at far e2
  refine (Pr_mono fun raw no g => no fun z a b => (Nat.succ_le_succ e2.1).trans (g z a (funext fun t => Eq.trans ?_ (congrFun b ⟨⟨t.1, t.1.2.trans_eq (mat_sums ok)⟩, t.2.trans_le e2.2⟩)))).trans
    ((r.kind.lay ok).law (count := r.count) ?_ _ ((share_snd ((r.shape.mat ok).X r.kind.skip) _).trans_le far))
  · rw [← add_mul, mat_bits (h := r.kind.shape) ok, mul_left_comm]; exact le_of_eq (congrArg (256 * ·) (congrArg (· * _) (zero_add _)))
  · refine Finset.sum_congr rfl fun i _ => congrArg (fun n : ℤ => (n : ZMod p128) • z i) ?_
    have H := draw_holds ok (raw 0) i.1
    exact (entryK_eq H.a H.b H.c i.2 i.2.2 t.1).symm.trans (by simp only [entry, MatKind.draw, show r.kind.skip = 0 from rfl, zero_add]; rfl)
unseal MatKind.emb in
theorem covers_ok {T : Papers} {K n m v d} {G : Ground p128} (gen : G.gen = T.kinds.gen p128) (yes : covers T known K n m v d) {h} (good : Good h) (data) :
    partF (make G (rawOf T.index.counts ((drawString T.index.pieces).evaluate h)) T.index.made data K) n m v d := by
  unfold Listed.covers at yes
  split at yes; swap; · cases yes
  rename_i label kind _ B e
  obtain ⟨rfl, lt, k₀⟩ := of_decide_eq_true yes
  obtain ⟨k, f, k'⟩ := (Option.any_eq_true _ _).1 k₀
  clear k₀ yes
  obtain ⟨⟨h0, skip, fit⟩, r, m, ⟨name, low⟩, ⟨ok, one, few⟩, line⟩ := of_decide_eq_true k'
  obtain ⟨q, at', name⟩ := (Option.any_eq_true _ _).1 name
  have far := good r m ok d lt (served ok line)
  have ko := find_ok f
  obtain ⟨-, f2, f3, rfl, f5⟩ := fits_le ko.1 h0 fit
  rw [make_lookup e, gen]
  refine partF_of _ (gen_K f h0 _) f2 f3 (fun t => (K_col ko _ t).trans f5) ?_
  have S : k.shape.S = r.shape.S := (congrArg Shape.S one).symm
  have sums : (k.shape.mat ko.1).sums = r.shape.sums := (mat_sums ko.1).trans (congrArg Shape.sums one).symm
  let emb : Fin k.count ↪ Fin r.shape.sides × Fin r.shape.S := (k.emb ko).trans ((Fin.castLEEmb few).prodMap (Fin.castLEEmb S.le))
  refine fun z a b => dist_of emb far (fun _ => rfl) z a (funext fun t => Eq.trans ?_ (congrFun b ⟨⟨t.1, t.1.2.trans_eq sums.symm⟩, t.2.trans_le low⟩))
  refine Finset.sum_congr rfl fun i _ => congrArg (fun n : ℤ => (n : ZMod p128) • _) ?_
  refine Eq.trans ?_ (K_eq ko _ i ⟨t.1, _⟩)
  have c : T.index.counts.getD label 0 = q.2 := by simp [Index.counts, List.getD_eq_getElem?_getD, at']
  have room := (of_decide_eq_true fit).1
  have := entry_congr (h := k.shape) (j := (k.emb ko i).1) ko.1.2.2.2.2.1 (fun j lt => (raw_shown h T.index.labels label q at' j lt).trans (congrArg (stringOf h · j) (of_decide_eq_true name)))
    ((Nat.mul_le_mul_right _ ((k.emb ko i).1.2.trans_le (Nat.le_add_left _ k.skip))).trans (room.trans_eq c))
  have moved (x j i t) : entry r.shape x j i t = entry k.shape x j i t := by
    have a : r.shape.tries = k.shape.tries := (congrArg Shape.tries one :)
    have b : r.shape.strings = k.shape.strings := (congrArg Shape.strings one :)
    simp only [entry, Shape.matrix, one, a, b, S]
  refine (moved ..).trans ((congrFun₂ this _ _).symm.trans ?_)
  simp only [entry, MatKind.K, MatKind.draw, skip, zero_add]; rfl
/-- KL.Listed.listed, with the proved lines for a file. -/
def listed (T : Papers) : Bool := T.index.far.all fun | .dist K n m d => covers T known K n m 16 d | .part K n m v d => covers T known K n m v d | _ => false
theorem far_ok {T : Papers} (M) (yes : listed T) {h} (good : Good h) : (T.guarded M).Far ((drawString T.index.pieces).evaluate h) := fun f m data => by
  have := List.all_eq_true.1 yes f m
  split at this
  · exact fun z B a b => covers_ok rfl this good data z B a fun t lt _ => b t lt
  · exact covers_ok rfl this good data
  · cases this
/-- Row i of the closed list is line i. -/
theorem rows_lines : rows.length = lines.length ∧ ∀ q ∈ rows.zip lines, q.1.shape = q.2.shape ∧ q.1.hashed = q.2.hashed ∧ 128 + q.1.gain ≤ q.2.e ∧ q.1.gain ≤ 12 ∧
    q.2.shape.ok ∧ q.2.shape.sides = 2 ∧ q.2.d < 2 ^ 32 := by decide +kernel
theorem rows_serve {q : Pile × Line} (m : q ∈ rows.zip lines) {d} (le : d ≤ q.2.d) : q.1.serves known d := by
  obtain ⟨a, b, c, g, -, two, -⟩ := rows_lines.2 q m
  simp only [Pile.serves, decide_eq_true_eq, List.any_eq_true, known, List.mem_map, exists_exists_and_eq_and, a, two, Pile.cap]
  refine ⟨q.2, (List.of_mem_zip m).2, rfl, le_rfl, ⟨le, b.ge⟩, ?_⟩
  have x : (2 : ℚ≥0) ^ (128 + q.1.gain) ≤ 2 ^ q.2.e := pow_le_pow_right₀ one_le_two c
  have y : (1000 : ℚ≥0) * 2 ^ (128 + q.1.gain) ≤ 2 ^ 166 := (mul_le_mul_right (pow_le_pow_right₀ one_le_two (show _ ≤ 140 by omega)) _).trans (by norm_num)
  have pos : (0 : ℚ≥0) < 2 ^ (128 + q.1.gain) := by positivity
  refine (add_le_add (div_le_div_of_nonneg_left zero_le pos x) (div_le_div_of_nonneg_left zero_le (by positivity) y)).trans_eq ?_
  generalize (2 : ℚ≥0) ^ (128 + q.1.gain) = w at pos
  field_simp; norm_num
/-- **At a good string each listed stack has its distances.** Strings are good but for setupError (KL.Listed.rare). -/
theorem rows_far {h} (good : Good h) : ∀ q ∈ rows.zip lines, q.1.Far q.2.d (stringOf h q.1.label) := fun q m =>
  let ⟨a, _, _, _, ok, _, lt⟩ := rows_lines.2 q m
  good _ (List.of_mem_zip m).1 (a ▸ ok) _ lt (served (a ▸ ok) (rows_serve m le_rfl))

/-- info: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
open Lean in
run_cmd do logInfo m!"{(← [``certified_ok, ``far_ok, ``rows_far].flatMapM fun n => Array.toList <$> collectAxioms n).eraseDups}"
end Certs
