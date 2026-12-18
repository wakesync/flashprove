-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/ReadBf16Frame.lean: the network that the tensors of a bf16 frame hold. -/
import KL.ReadBf16
import KL.AllowExactFormat
import KL.CardsSays
import KL.DslWalkFloats
namespace KL.Eval.Bf16
open Finset
open StatementLanguage hiding Model Layer Decimal Position
open KL.Bf16 (Layer line Frame)
open Says Says.Floats
open Spec (Tensors)
/-- The longest request. In a bound frame the last row is shut. -/
def contextOf (Z : Frame) (far : Bool) : ℕ := if far then 16 * Z.turns else if Z.bound then Z.turns - 1 else Z.turns
/-- **The readers.** -/
def read (X : KL.Bf16.Whole) (far : Bool) (w : Tensors) : Network scheme := network (contextOf X.Z far) X.Z.bound far (Strict.program X w far) (Strict.numbers X w)
def readMixed (X : KL.Bf16.Whole) (K : KL.Bf16.Mix.Sizes) (w : Tensors) : Network scheme := network X.Z.turns false false (Blend.program X K w) (Blend.numbers X w)
/-- They read sizes and words of the frame, and neither batch nor manner. -/
theorem read_alike {X Y : KL.Bf16.Whole} (z : X.Z = Y.Z) (v : X.ends.vocabulary = Y.ends.vocabulary) : read X = read Y ∧ readMixed X = readMixed Y := by
  obtain ⟨Z, _⟩ := X; obtain ⟨_, _⟩ := Y; cases z
  constructor <;> funext <;> simp only [read, readMixed, Strict.program, Blend.program, v] <;> rfl
/-- The menu has words of the language alone. -/
def plainRows (Z : Frame) : Prop := (∀ r ∈ Z.rows, Dsl.Floats.worded r) ∧ (Z.bound → Z.lone)
theorem row_worded {Z : Frame} (h : plainRows Z) {r} (m : r ∈ Z.rows) (s) : worded ⟨r.position, r.scale, r.factor, s⟩ := by
  have a := h.1 r m; obtain ⟨j, -, rfl⟩ := List.mem_map.1 m; have b := Fix.Row.read_known (Z.fixes.drop (23 * j)); generalize Fix.Row.read _ = r at a b; dsimp only at b
  obtain ⟨P, n, x, f⟩ := r; simp only [Dsl.Floats.worded, Bool.decide_and, Bool.and_eq_true, decide_eq_true_eq, Bool.decide_eq_true] at a; obtain ⟨⟨rfl, rfl⟩, a⟩ := a
  simp only [Fix.plainWords, Bool.and_eq_true] at b; obtain ⟨⟨b, c⟩, d⟩ := b
  split at a <;> first | cases a | skip
  · simp only [worded, Fix.Row.scale, if_true, decide_true, Bool.true_and, Bool.or_eq_true]; split at c <;> first | exact .inr rfl | cases c
  all_goals obtain rfl := (d (by simp)).2; split at b <;> rename_i z <;> first | (cases b; done) | (cases z; done) | (cases z; simp [worded, Fix.Row.scale])
theorem at_row (Z : Frame) (w : Layer) (i) : let x := Words.at Z w i 1; (Z.bound ∧ Z.isFar i) ∧ x = .far (Z.late 1) ∨ ¬(Z.bound ∧ Z.isFar i) ∧ (x = .loose Z ∨ ∃ r ∈ Z.rows, x = ⟨r.position, r.scale, r.factor, (Words.loose Z).span⟩) := by
  refine (em _).imp (fun h => ⟨h, if_pos h⟩) fun h => ⟨h, ?_⟩
  rw [Words.at, if_neg h]; rcases e : Words.rowIn Z _ w with _ | r; exacts [.inl rfl, .inr ⟨r, Words.rowIn_mem e, rfl⟩]
theorem lone {Z : Frame} (h : Z.lone) : Z.fixes ≠ [] ∧ ∀ r ∈ Z.rows, r.factor = none := by
  obtain ⟨a, b⟩ := of_decide_eq_true h
  exact ⟨fun e => by simp [Frame.rows, Fix.rowsOf, e] at a, fun r m => by have := b r m; obtain ⟨_, -, rfl⟩ := List.mem_map.1 m; exact ((Fix.Row.read_known _).2 this).2⟩
variable {X : KL.Bf16.Whole} {w : Tensors} (F : X.Format w) (ok : X.Z.ok X.B ∧ X.ends.lines ≤ 2 ^ 20 ∧ 0 < X.Z.layers ∧ 0 < X.Z.turns)
include F ok
theorem tidy {a : Architecture} {N : ℕ → Layer} (v : a.vocabulary = X.ends.vocabulary) (l : a.layers.length = X.Z.layers) (k : ∀ i, ∀ key ∈ ["numbers1", "numbers2", "last/numbers", "head/unused"], N i key = KL.Bf16.numbers w i key) : Tidy a N := by
  have whole {i key} (h : Spec.Among.Holds ⟨i, key, Nemotron.each [KL.Bf16.number, KL.Bf16.piece], 0, X.Z.width, 64⟩ w) (k) (m : k < 2) : Whole (Floats.held (KL.Bf16.numbers w i key) k) := by
    have one (j) (o : j < 4) : Whole (KL.Bf16.numbers w i key [k, j]) := by
      obtain ⟨p, -, n, e⟩ := ((KL.Bf16.Allowed.num_iff ok.1.2.1).1 h [k, j] (.cons m (.cons o .nil))).2
      rw [e] at p ⊢; obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ n by by_contra c; exact p.not_gt (div_neg_of_neg_of_pos (by exact_mod_cast not_le.1 c) (by positivity))); exact ⟨n, rfl⟩
    choose! n e using one
    exact ⟨∑ j ∈ range 4, n j, by rw [Floats.held, sum_congr rfl fun j o => e j (mem_range.1 o), ← sum_div]; push_cast; rfl⟩
  have last := whole (F.last (s := ("last/numbers", _)) (.head _))
  refine ⟨by rw [k 0 _ (by simp)]; exact ⟨last 0 two_pos, last 1 one_lt_two⟩, fun i hi j => ?_, fun u hu => ?_, List.ne_nil_of_length_pos (l ▸ ok.2.2.1)⟩
  · unfold side; split <;> rw [k i _ (by simp)]
    exacts [whole (F.layer (l ▸ hi) (s := ("numbers1", _)) (by simp [KL.Bf16.shapes, Nemotron.each])), whole (F.layer (l ▸ hi) (s := ("numbers2", _)) (by simp [KL.Bf16.shapes, Nemotron.each]))]
  have up (x) (hx : x < a.vocabulary) (y) (lt : y < x) (o : KL.Bf16.numbers w 0 "head/unused" [y] = 1) : KL.Bf16.numbers w 0 "head/unused" [x] = 1 := by
    obtain ⟨S, V, b, rfl, R⟩ := F
    exact (KL.Bf16.Allowed.order_iff ⟨by have := ok.1; unfold KL.Bf16.Frame.ok at this; have : x < X.ends.lines := hx.trans_eq v; omega, ok.1.2.1, ok.2.1⟩ b (KL.Bf16.Allowed.unused_holds S) ok_zero).1 ((R.of_all (.head _) _ ok_zero).zero _ (.head _)) x (hx.trans_eq v) y lt o
  unfold used; rw [k 0 _ (by simp)]; split <;> rename_i z
  · have lt : _ < (List.range a.vocabulary).length := (z.trans_lt hu).trans_eq List.length_range.symm
    have := List.findIdx_getElem (w := lt); simp only [List.getElem_range, decide_eq_true_eq] at this
    exact z.eq_or_lt.elim (· ▸ this) (up u hu _ · this)
  · exact (F.unused.2 u (hu.trans_eq v)).resolve_right fun o => by simpa [o.1] using List.not_of_lt_findIdx (not_le.1 z)
omit ok in
theorem words_fine (formed : Words.formed X.Z) (plain : plainRows X.Z) {i} (hi : i < X.Z.layers) : let x := Words.at X.Z (KL.Bf16.numbers w i) i 1; worded x ∧ (X.Z.bound → ∀ f ∈ x.factor, contextOf X.Z false + f.offset ≤ f.step) := by
  have some := (of_decide_eq_true formed).2.1
  obtain ⟨b, e⟩ | ⟨b, e | ⟨r, m, e⟩⟩ := at_row X.Z (KL.Bf16.numbers w i) i
  · rw [e]; unfold Frame.late; split; exacts [⟨rfl, fun _ => nofun⟩, ⟨rfl, by rintro - _ ⟨⟩; simp [contextOf, b.1]; omega⟩]
  · obtain ⟨c, -⟩ | ⟨-, ⟨c, -⟩ | ⟨-, ⟨-, c, -⟩, -⟩⟩ := Words.at_cases F hi formed 1; · exact absurd c b
    swap; · rw [e, Words.loose_free] at c; cases c
    have : X.Z.bound = false := Bool.eq_false_iff.2 fun y => (lone (plain.2 y)).1 c
    rw [e]; simp [Words.loose, this, worded, Words.free]
  · rw [e]; exact ⟨row_worded plain m _, fun y => by rw [show _ = none from (lone (plain.2 y)).2 r m]; nofun⟩
omit F ok in
theorem fine_of {c} {apart : Bool} {v n k L o count last} (h : ∀ i < L, ∀ j < 2, ∀ A, .attention A ∈ o i j → worded (.of A) ∧ (apart → ∀ f ∈ A.queryFactor, c + f.offset ≤ f.step)) : Fine c apart (twoBlocks v n k L o count last) := by
  simp only [Fine, twoBlocks, Floats.shape, List.forall_mem_map, List.mem_range, List.forall_mem_cons, block]
  exact fun i hi => ⟨fun _ m A e => h i hi 0 two_pos A (e ▸ m), fun _ m A e => h i hi 1 one_lt_two A (e ▸ m), List.forall_mem_nil _⟩
omit ok in
theorem parts_fine (formed : Words.formed X.Z) (plain : plainRows X.Z) {i far} (hi : i < X.Z.layers) (j A) (m : .attention A ∈ Strict.parts X w far i j) : worded (.of A) ∧ (X.Z.bound → ∀ f ∈ A.queryFactor, contextOf X.Z false + f.offset ≤ f.step) := by
  unfold Strict.parts at m; split at m; · cases List.mem_singleton.1 m; exact words_fine F formed plain hi
  unfold Strict.halves Floats.halves at m; split_ifs at m <;> simp at m
variable (formed : Words.formed X.Z) (plain : plainRows X.Z) {R rows L : ℕ}
include formed plain
/-- **The frame with exact scores runs its network.** -/
theorem exact_same (s : Floats.supports (Strict.program X w false)) (law : (Numbers.floats (Strict.numbers X w)).Lawful (Strict.program X w false) R) (le : rows ≤ R ∧ rows ≤ contextOf X.Z false) :
    Same ((read X false w).run L) ((Numbers.floats (Strict.numbers X w)).meaning (Strict.program X w false)) rows 32 :=
  floats_same (tidy F ok rfl (by simp [Strict.program, twoBlocks, Floats.shape]) fun i k m => Strict.kept i (by revert k; decide)) s (fine_of fun _ hi j _ => parts_fine F formed plain hi j) law.2
    ⟨le.2, le.1.trans (le_max_left ..), le.2.trans (by unfold contextOf; show _ ≤ X.Z.turns; simp only [Bool.false_eq_true, if_false]; split <;> omega)⟩
/-- **So does the frame for long requests.** -/
theorem far_same (bound : X.Z.bound) (s : Remote.supports (Strict.program X w true)) (law : (Numbers.remote (Strict.numbers X w)).Lawful (Strict.program X w true) R) (le : rows ≤ 16 * X.Z.turns) :
    Same ((read X true w).run L) ((Numbers.remote (Strict.numbers X w)).meaning (Strict.program X w true)) rows 32 := by
  unfold read; rw [bound]
  exact remote_same (tidy F ok rfl (by simp [Strict.program, twoBlocks, Floats.shape]) fun i k m => Strict.kept i (by revert k; decide)) s (bound ▸ fine_of fun _ hi j _ => parts_fine F formed plain hi j) law.2 ⟨le, Nat.dvd_mul_right ..⟩
/-- **So does the frame with all kinds.** -/
theorem blend_same {K} (near : X.Z.bound = false) (inner : ∀ i < X.Z.layers, Inner (KL.Bf16.numbers w i)) (s : Blend.supports (Blend.program X K w)) (law : (Numbers.mixed (Blend.numbers X w)).Lawful (Blend.program X K w) R) (le : rows ≤ R ∧ rows ≤ X.Z.turns) :
    Same ((readMixed X K w).run L) ((Numbers.mixed (Blend.numbers X w)).meaning (Blend.program X K w)) rows 32 := by
  have len : (Blend.program X K w).layers.length = X.Z.layers := by simp [Blend.program, Floats.shape]
  refine mixed_same (tidy F ok rfl len fun i k m => Blend.own i (by revert k; decide)) (fun i hi => ?_) s ?_ law.2 ⟨le.2, le.1.trans (le_max_left ..), le.2⟩
  · rw [Inner, Blend.own i (by decide), Blend.own i (by decide), Blend.own i (by decide)]; exact inner i (len ▸ hi)
  suffices k : ∀ i < X.Z.layers, ∀ j A, .attention A ∈ Blend.parts X K w i j → worded (.of A) by
    refine List.forall_mem_map.2 fun i hi b m q u A e => ⟨?_, nofun⟩
    obtain ⟨j, rfl⟩ : ∃ j, b = block (Blend.parts X K w i j) := (List.mem_cons.1 m).elim (⟨0, ·⟩) fun m => ⟨1, List.mem_singleton.1 (List.mem_ite_nil_right.1 m).2⟩
    obtain ⟨_, y, rfl⟩ := List.mem_map.1 u; exact k i (List.mem_range.1 hi) j A (e ▸ y)
  intro i hi j A m; unfold Blend.parts at m; split at m; · exact (parts_fine F formed plain hi j A m).1
  split at m <;> simp at m
end KL.Eval.Bf16
