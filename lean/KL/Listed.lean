-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/Listed.lean: the union over the closed list of check matrices. At all strings but for 0.6 / 2^125, every listed matrix has each distance that is certified at its line's own error. -/
import KL.Grants
import KL.KlvStrings
import KL.IndexCompile
import KL.StringAt
namespace KL.Listed
open KL.Run KL.Klv KL.Dist KL.Sorting KL.Word HZ Cube Cube2 HashCore.F128 FlashProve FlashProve.Compiler VerifiableInference MeasureTheory
open scoped NNRat ENNReal
/-- For each line: 100 (a - 128) + b - 128, where the certificates have a bits on all sums and b on the hashed ones, at most 140. -/
def bits : List ℕ := [202, 303, 303, 606, 303, 1205, 404, 604, 604, 707, 1108, 1206, 1205, 1210, 1210, 1212, 1212, 1206, 1212, 1212, 1204, 1212, 1203, 1203, 1212, 1212, 1212, 1212, 1212]
/-- A stack of matrices of one name, the sums that count, and the error 2.023 / 2^(128 + gain). -/
structure Pile where
  (line : List ℕ) (hashed gain : ℕ)
def rows : List Pile := ((ladder.map (2 :: ·)).zip bits).flatMap fun q => [⟨q.1, 16, q.2 / 100⟩, ⟨q.1, q.1.getLastD 0, q.2 % 100⟩]
/-- The entry of matrix j at place i and sum t. -/
def entry (h : Shape) (x : ℕ → ℕ) (j i t : ℕ) : ℤ := let z := h.matrix (bytesOf x) j; entryK h.S z.A z.B z.C i t
/-- The pieces of a label. -/
def stringOf (h : Hash) (label : Bytes) (i : ℕ) : ℕ := number (digestBytes (h (HashCore.bitsOfBytes (tagged 11 (label ++ littleEndian 8 i)))))
namespace Pile
variable (r : Pile)
def kind : MatKind := let n (i : ℕ) := r.line.getD i 0; ⟨false, n 1, [(n 3, n 4), (n 5, n 6), (n 7, n 8)], n 2, 0, 8, n 0, [], 0, []⟩
def shape : Shape := r.kind.shape
def label : Bytes := (List.range 8).flatMap fun i => littleEndian 4 (r.line.getD (i + 1) 0)
def cap : ℚ≥0 := 2023 / 1000 / 2 ^ (128 + r.gain)
def count : ℕ := r.shape.sides * (r.shape.tries * r.shape.strings)
/-- The whole stack has distance over d. -/
def Far (d : ℕ) (x : ℕ → ℕ) : Prop := HZ.Dist (fun (i : Fin r.shape.sides × Fin r.shape.S) (t : Dist.Low r.shape.sums r.hashed) => (entry r.shape x i.1 i.2 t.1 : ZMod p128)) (d + 1)
/-- It has each distance that it lacks with no more than the line's error. -/
def Holds (x : ℕ → ℕ) : Prop := r.shape.ok → ∀ d < 2 ^ 32, Pr [r.count] (fun raw => ¬ r.Far d (raw 0)) ≤ up r.cap → r.Far d x
def serves (P : Proofs) (d : ℕ) : Bool := let n := r.shape.sides
  P.far.any fun c => c.shape = r.shape ∧ n ≤ 2 ∧ (d ≤ c.d ∧ c.hashed ≤ r.hashed) ∧ 1011 / 1000 * n / 2 ^ c.e + 1 / 2 ^ 166 ≤ r.cap
end Pile
/-- **A good string.** It speaks of no text. -/
def Good (h : Hash) : Prop := ∀ r ∈ rows, r.Holds (stringOf h r.label)
def covers (T : Papers) (P : Proofs) (K n m v d : ℕ) : Bool := match T.index.made.lookup K with
  | some (label, .matrix kind shape B) => shape = [n - 1, m - 1] ∧ d < 2 ^ 32 ∧ (T.kinds.find kind).any fun k => (k.offsets = false ∧ k.skip = 0 ∧ k.fits (T.index.counts.getD label 0) n m B) ∧
      ∃ r ∈ rows, (T.index.labels[label]?.any (·.1 = r.label) ∧ r.hashed ≤ v) ∧ (r.shape.ok ∧ r.shape.one = k.shape.one ∧ k.shape.sides ≤ r.shape.sides) ∧ r.serves P d
  | _ => false
/-- **The check**: each fact on distance is certified for a whole listed stack, at the line's error. -/
def listed (T : Papers) (P : Proofs) : Bool := let P := P.only T.kinds
  T.part.door.or (∀ M h, Good h → (T.guarded M).Far ((drawString T.index.pieces).evaluate h)) (T.index.far.all fun | .dist K n m d => covers T P K n m 16 d | .part K n m v d => covers T P K n m v d | _ => false)

/-! ## Proofs -/
theorem tried_congr {x y : Run.Strings} {h : Shape} {N} (e : ∀ a n, a + n ≤ N → x a n = y a n) : ∀ left lo, lo + (left + 1) * h.strings ≤ N → tried x h left lo = tried y h left lo := by
  have one (q first lo) (le : lo + strings h.S q ≤ N) : deal x h.S h.A q first lo = deal y h.S h.A q first lo := by
    unfold strings at le; simp only [Run.deal, e lo (h.S / 4) (by omega), e (lo + h.S / 4) (5 * (spots h.S q / 4)) (by omega)]
  have at' (lo) (le : lo + h.strings ≤ N) : attempt x h lo = attempt y h lo := by
    unfold Shape.strings at le; simp only [attempt, one h.a _ lo (by omega), one h.b _ (lo + strings h.S h.a) (by omega), one h.c _ (lo + strings h.S h.a + strings h.S h.b) (by omega)]
  intro left
  induction left with
  | zero => exact fun lo le => at' lo (by omega)
  | succ n ih => exact fun lo le => by rw [Nat.succ_mul] at le; simp only [tried, at' lo (by omega), ih (lo + h.strings) (by omega)]
theorem entry_congr {h : Shape} {x y : ℕ → ℕ} {j N} (pos : 0 < h.tries) (e : ∀ i < N, x i = y i) (le : (j + 1) * (h.tries * h.strings) ≤ N) : entry h x j = entry h y j := by
  have := tried_congr (x := bytesOf x) (y := bytesOf y) (h := h.one) (N := N) (fun a n k => congrArg _ (List.flatMap_congr fun i m => by rw [e i (by have := List.mem_range'_1.1 m; omega)]))
    (h.tries - 1) (j * (h.tries * h.strings)) (by rw [Nat.sub_add_cancel pos]; exact le_of_eq_of_le (Nat.succ_mul ..).symm le)
  unfold entry Shape.matrix; simp only [this]
theorem Pile.far_congr {r : Pile} {d x y} (e : ∀ i < r.count, x i = y i) : r.Far d x = r.Far d y :=
  congrArg (Dist · _) (funext₂ fun i _ => by rw [entry_congr (h := r.shape) (show 0 < 8 by omega) e (Nat.mul_le_mul_right _ i.1.2)])
theorem Pile.far_mono {r : Pile} {d d' x} (le : d ≤ d') (h : r.Far d' x) : r.Far d x := fun z a b => (Nat.succ_le_succ le).trans (h z a b)
open Classical in
theorem Pile.rare (r : Pile) : uniformRandomOracle {h | ¬ r.Holds (stringOf h r.label)} ≤ up r.cap := by
  let Q (d : ℕ) := Pr [r.count] (fun raw => ¬ r.Far d (raw 0)) ≤ up r.cap
  by_cases some : r.shape.ok ∧ ∃ d < 2 ^ 32, Q d; swap
  · exact (measure_mono (t := ∅) fun h (no : ¬ _) => no fun ok d a b => absurd ⟨ok, d, a, b⟩ some).trans (by simp)
  obtain ⟨ok, d, lt, q⟩ := some
  have top : Q (Nat.findGreatest Q (2 ^ 32)) := Nat.findGreatest_spec lt.le q
  generalize hD : Nat.findGreatest Q (2 ^ 32) = D at top
  let I : Index := { labels := [(r.label, r.count)] }
  have few : r.count ≤ 2 ^ 60 := by
    obtain ⟨-, a, -, -, -, -, b, c, d, e⟩ := ok
    have s (q) (f : fair r.shape.S q) : strings r.shape.S q ≤ 2 ^ 28 := by have := f.2.2.2.2.2; unfold strings; omega
    have := s _ c; have := s _ d; have := s _ e
    exact (Nat.mul_le_mul b (Nat.mul_le_mul (show _ ≤ 8 from le_rfl) (show _ ≤ 2 ^ 30 by unfold Shape.strings; omega))).trans (by norm_num)
  obtain ⟨a, b, c⟩ := Index.pieces_ok (I := I) (by simpa [I, Index.named, Index.counts, Pile.label, List.length_flatMap] using few)
  let E (s : List Bytes) := ¬ r.Far D (rawOf [r.count] s 0)
  have same (h : Hash) : E ((drawString I.pieces).evaluate h) = ¬ r.Far D (stringOf h r.label) := congrArg Not (Pile.far_congr fun i m => by
    simp [drawString_eq, rawOf, m, I, Index.pieces, stringOf])
  let F (h : Hash) : ℝ≥0∞ := if E ((drawString I.pieces).evaluate h) then 1 else 0
  have m : Measurable F := HashCore.Game.measurable_of_local (S := {x | x ∈ stringInputs I.pieces}) (List.finite_toSet _) fun x y e => by
    simp only [F, drawString_eq]
    rw [List.map_congr_left fun n m => congrArg digestBytes (e (HashCore.bitsOfBytes (tagged 11 n)) (List.mem_map.2 ⟨n, m, rfl⟩))]
  have ms : MeasurableSet {h | E ((drawString I.pieces).evaluate h)} := by
    convert m (measurableSet_singleton 1) using 1; ext h; simp [F]
  refine (measure_mono (t := {h | E ((drawString I.pieces).evaluate h)}) fun h no => ?_).trans (le_of_eq_of_le ?_ top)
  · exact (same h).mpr fun far => no fun _ d lt q => Pile.far_mono (hD ▸ Nat.le_findGreatest lt.le q) far
  · rw [← lintegral_indicator_one ms, Pr, ← Iop.Proof.chance_distinct (n := [r.count].sum) b a, ← lintegral_string c]
    refine lintegral_congr fun h => ?_
    have : (drawString I.pieces).evaluate h = stringAt (HashCore.Game.short (HashCore.Game.fn h)) I.pieces := by
      rw [drawString, evaluate_mapM]
      refine List.map_congr_left fun piece m => ?_
      have := c piece m
      have := HashCore.Game.length_hInput 11 piece
      rw [evaluate_hash, HashCore.Game.short_eq (by rw [tagged_eq]; omega)]
      rfl
    simp only [Set.indicator_apply, Set.mem_ofPred_eq, this, E, Pi.one_apply]
    congr
/-- **The union**, in numbers. -/
theorem rare : uniformRandomOracle {h | ¬ Good h} ≤ setupError := by
  have each (l : List Pile) : uniformRandomOracle {h | ¬ ∀ r ∈ l, r.Holds (stringOf h r.label)} ≤ up (l.map Pile.cap).sum := by
    induction l with
    | nil => simp
    | cons r l ih =>
      rw [List.map_cons, List.sum_cons, up_add]
      exact (measure_mono fun h (no : ¬ _) => not_and_or.1 (mt List.forall_mem_cons.2 no)).trans ((measure_union_le _ _).trans (add_le_add r.rare ih))
  have sum (a : List (List ℕ)) : ∀ b : List ℕ, (∀ q ∈ b, q / 100 ≤ 12 ∧ q % 100 ≤ 12) → (((a.zip b).flatMap fun q => [(⟨q.1, 16, q.2 / 100⟩ : Pile), ⟨q.1, q.1.getLastD 0, q.2 % 100⟩]).map Pile.cap).sum ≤
      2023 / 1000 / 2 ^ 140 * ((b.map fun q => 2 ^ (12 - q / 100) + 2 ^ (12 - q % 100)).sum : ℕ) := by
    have one (n : ℕ) (le : n ≤ 12) : (2023 / 1000 / 2 ^ (128 + n) : ℚ≥0) = 2023 / 1000 / 2 ^ 140 * 2 ^ (12 - n) := by
      rw [show 140 = 128 + n + (12 - n) by omega, pow_add _ (128 + n)]; field_simp
    induction a with
    | nil => simp
    | cons x a ih =>
      rintro (_ | ⟨q, b⟩) k; · simp
      have := ih b fun q m => k q (.tail _ m); have k := k q (.head _)
      simp only [List.zip_cons_cons, List.flatMap_cons, List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Pile.cap, one _ k.1, one _ k.2, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, mul_add] at this ⊢
      exact add_le_add le_rfl this
  have all : (bits.map fun q => 2 ^ (12 - q / 100) + 2 ^ (12 - q % 100)).sum = 8183 := by decide +kernel
  refine (each rows).trans ((up_mono ((sum _ bits (by decide +kernel)).trans (b := _) (c := 3 / 5 / 2 ^ 125) (by rw [all, ← NNRat.cast_le (K := ℚ)]; push_cast; norm_num))).trans_eq (by simp [up, setupError]))
open scoped Classical in
set_option synthInstance.maxSize 2000 in
attribute [local irreducible] Mat.drawn MatKind.emb Mat.K Mat.d rhoOf kapOf boxOK rowOK Mx.ok Tab.ok in
theorem Pile.served {r : Pile} {P : Proofs} {d} (ok : r.shape.ok) (hT : allTasks Tab.ok P.tabs) (hF : allTasks (Run.Far.ok P.tabs) P.far) (line : r.serves P d) :
    Pr [r.count] (fun raw => ¬ r.Far d (raw 0)) ≤ up r.cap := by
  simp only [Pile.serves, decide_eq_true_eq, List.any_eq_true] at line
  obtain ⟨D, v, e2, far⟩ : ∃ D v, (d ≤ D ∧ v ≤ r.hashed) ∧ share (fun ω : (r.shape.mat ok).X r.shape.sides => ¬ Dist (fun i (t : Dist.Low _ v) => ((r.shape.mat ok).all ω i t.1 : ZMod p128)) (D + 1)) ≤ (r.cap : ℝ) := by
    obtain ⟨c, hr, e1, low, e2, he⟩ := line; have he := (NNRat.cast_le (K := ℝ)).2 he; push_cast at he
    have hr := allTasks_iff.1 hF c hr
    simp only [Run.Far.ok, e1, ok, dif_pos, Bool.and_eq_true] at hr
    obtain ⟨⟨⟨hm, r1⟩, r2⟩, r3⟩ := hr
    obtain ⟨q, q1, q2, hL⟩ := law_ok (bigP (p := p128)) (r.shape.mat ok) ok.2.2.1 ok.2.2.2.1
    have far := Mat.far (fun _ => paras p128) hm hL (ladder_of (allTasks_iff.1 hT) (allTasks_iff.1 r2) hL.1 q1 q2 r1 (List.forall_mem_map.2 fun b hb => ⟨_, _, _, allTasks_iff.1 r3 b hb⟩))
    have two := mat_sides ok low
    generalize (r.shape.mat ok).sides = T at far two
    subst two
    exact ⟨_, _, e2, far.trans (by rwa [mul_one_div])⟩
  refine (Pr_mono fun raw no g => no fun z a b => (Nat.succ_le_succ e2.1).trans (g z a (funext fun t => Eq.trans ?_ (congrFun b ⟨⟨t.1, t.1.2.trans_eq (mat_sums ok)⟩, t.2.trans_le e2.2⟩)))).trans
    ((r.kind.lay ok).law (count := r.count) ?_ _ ((share_snd ((r.shape.mat ok).X r.kind.skip) _).trans_le far))
  · rw [← add_mul, mat_bits, mul_left_comm]; exact le_of_eq (congrArg (256 * ·) (congrArg (· * _) (zero_add _)))
  · refine Finset.sum_congr rfl fun i _ => congrArg (fun n : ℤ => (n : ZMod p128) • z i) ?_
    have H := draw_holds ok (raw 0) i.1
    exact (entryK_eq H.a H.b H.c i.2 i.2.2 t.1).symm.trans (by simp only [entry, MatKind.draw, show r.kind.skip = 0 from rfl, zero_add]; rfl)
theorem raw_shown (h : Hash) : ∀ (labels : List (Bytes × ℕ)) l q, labels[l]? = some q → ∀ i < q.2,
    rawOf (Index.counts { labels }) ((drawString (Index.pieces { labels })).evaluate h) l i = stringOf h q.1 i := by
  intro labels l q e i lt
  have c : (Index.counts { labels }).getD l 0 = q.2 := by simp [Index.counts, List.getD_eq_getElem?_getD, e]
  rw [rawOf, c, if_pos lt, drawString_eq]
  clear c
  induction labels generalizing l with
  | nil => cases e
  | cons a labels ih =>
    cases l with
    | zero => cases e; simp [Index.pieces, Index.counts, stringOf, List.getD_eq_getElem?_getD, List.getElem?_append_left, lt]
    | succ l =>
      rw [← ih l e]
      simp only [Index.pieces, Index.counts, List.flatMap_cons, List.map_append, List.map_cons, List.take_succ_cons, List.sum_cons, add_assoc]
      rw [List.getD_append_right _ _ _ _ (by simp)]; simp
theorem covers_ok {T : Papers} {P : Proofs} {K n m v d} {G : Ground p128} (gen : G.gen = T.kinds.gen p128) (hT : allTasks Tab.ok P.tabs) (hF : allTasks (Run.Far.ok P.tabs) P.far)
    (yes : covers T P K n m v d) {h} (good : Good h) (data) : partF (make G (rawOf T.index.counts ((drawString T.index.pieces).evaluate h)) T.index.made data K) n m v d := by
  unfold covers at yes
  split at yes; swap; · cases yes
  rename_i label kind _ B e
  obtain ⟨rfl, lt, k₀⟩ := of_decide_eq_true yes
  obtain ⟨k, f, k'⟩ := (Option.any_eq_true _ _).1 k₀
  clear k₀ yes
  obtain ⟨⟨h0, skip, fit⟩, r, m, ⟨name, low⟩, ⟨ok, one, few⟩, line⟩ := of_decide_eq_true k'
  obtain ⟨q, at', name⟩ := (Option.any_eq_true _ _).1 name
  have far := good r m ok d lt (Pile.served ok hT hF line)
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
/-- **At a good string the facts of every text that passes hold.** -/
theorem far_ok {T : Papers} {P : Proofs} (M) (sure : certifiedBy P T.part.door T.kinds T.certs) (yes : listed T P) {h} (good : Good h) : (T.guarded M).Far ((drawString T.index.pieces).evaluate h) := fun f m data => by
  obtain ⟨-, k⟩ | ⟨shut, yes⟩ := Door.or_iff.1 yes; · exact k M h good f m data
  replace sure := ((Door.or_iff.1 sure).resolve_left (shut ·.1)).2
  simp only [Kinds.certified, Bool.and_eq_true] at sure
  have := List.all_eq_true.1 yes f m
  split at this
  · exact fun z B a b => covers_ok rfl sure.1.2 sure.2 this good data z B a fun t lt _ => b t lt
  · exact covers_ok rfl sure.1.2 sure.2 this good data
  · cases this
end KL.Listed
