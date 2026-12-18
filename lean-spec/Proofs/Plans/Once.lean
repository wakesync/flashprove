-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Plans.Follow

/-! The page's committer is the implementation's prover of a one-time proof, for any one system. -/

noncomputable section
open Statements HashCore.F128
namespace Proofs.Plans
open Top (tapeOf)
open Check (strategyOf within_clip)

/-- The format has the system's sizes. -/
structure Shape (C : CommitmentFormat) (S : KL.System p128) : Prop where
  rows : C.rows + C.spareRows = S.rows
  len : C.tails + C.columns = S.code.len
  tails : C.tails = S.tail := by rfl
  symbols : C.symbols = (S.codeAt false).n := by rfl
  copySymbols : C.copySymbols = (S.codeAt true).n := by rfl
  pt : S.pt = KL.Word.point := by rfl
  skipped : C.skipped = S.code.skip := by rfl

/-- The format and the plan, at this random string, are those of the system `S` with the accepted plans `H`. -/
structure Ready (C : CommitmentFormat) (linking : Bool) (plan : ProverProgram) (string : List Bytes) (S : KL.System p128)
    (H : KL.Plans) : Prop where
  shape : Shape C S
  yes : S.accepts
  plans : H.accepts S.toPrograms
  arrays : C.arrays string = fun i => if i ∈ S.once.book.base then S.onceData i else (0 : List ℕ → Scalar)
  index : C.index.isSome = (S.near false).isSome
  schedule : ∀ second, ∃ gen rule, (C.proof linking second).schedule =
    Before.scheduleOf (S.cfg false) gen rule (S.offline second).moves (S.start false)
  instructs : ∀ second, Instructs (plan.instructions second string) (S.cfg false) S.toGround H.slots H.size
    (H.plan false second 0).acts (S.offline second).moves (S.start false)

/-- If there is an index, the system's points are these. -/
def Pointed (C : CommitmentFormat) (bound point : Bytes) : Prop :=
  C.index.isSome → KL.readLeaf (p := p128) [1] (bound.drop (bound.length - 32)) = entriesOf 16 [1] point

variable {C : CommitmentFormat} {S : KL.System p128} {H : KL.Plans} {linking : Bool} {plan : ProverProgram} {string : List Bytes}

theorem Shape.dom (k : Shape C S) (σ) : withDomain σ 0 = KL.domLeaf S.toGround :=
  Top.dom_eq S (congrFun (codePoint_eq.trans k.pt.symm)) σ

theorem Shape.values_eq (k : Shape C S) (rows : 0 < S.rows) (W x : List ℕ → Scalar) {n i} (lt : i < n) :
    C.values (fun r c => W [c, r]) (x [i]) = KL.column (p := p128) S.rows (KL.encoded n S.code.len S.rows x W) i := by
  have b : KL.box [S.rows - 1] = (List.range S.rows).map ([·]) := by
    simp [KL.box, Nat.sub_add_cancel rows, ← List.map_eq_flatMap]
  simp only [CommitmentFormat.values, k.rows, k.len, KL.column, KL.writeLeaf, b, List.flatMap_map]
  refine List.flatMap_congr fun r m => ?_
  have := List.mem_range.1 m
  rw [show KL.encoded (p := p128) n S.code.len S.rows x W [i, r] = _ from if_pos (KL.In.pair (by omega) (by omega)), ← Finset.range_eq_Ico]; rfl

theorem Shape.answer_eq (k : Shape C S) (rows : 0 < S.rows) (W : List ℕ → Scalar) {point : Bytes} (short : point.length ≤ 32) :
    C.answer (fun r c => W [c, r]) point =
      KL.writeLeaf (p := p128) [1, S.rows - 1] (KL.answersF S.code S.rows (KL.samplePoints p128 point) W) := by
  have le : S.tail ≤ S.code.len := by rw [← k.len, k.tails]; omega
  rw [← Top.answer_eq S 0 (fun _ => True) 0 (Nat.zero_le _) le rows W point short]
  simp only [CommitmentFormat.answer, CommitmentFormat.values, k.rows, k.len, k.skipped, Before.formatOf, Nat.add_sub_cancel' le,
    Nat.sub_zero, Nat.add_zero]

namespace Ready
variable (k : Ready C linking plan string S H) (t : S.Drawn H)
include k

omit t in
theorem named (bound frame) : Ready C linking plan string { S with bound, frame } H :=
  ⟨⟨k.shape.1, k.shape.2, k.shape.3, k.shape.4, k.shape.5, k.shape.6, k.shape.7⟩, k.yes, k.plans, k.arrays, k.index, k.schedule, k.instructs⟩

omit t in
theorem arraysAt {x} (pointed : Pointed C S.bound x) (i) : C.arraysAt string x i = if i ∈ S.once.book.base then S.onceData i else S.beyond false i := by
  have n : (S.start false).ids.Nodup := ((of_decide_eq_true k.yes).2.2.2.2.2 false).1
  rw [CommitmentFormat.arraysAt, k.arrays, S.beyond_eq, ← k.index]
  split <;> rename_i has
  · by_cases e : i = 2 ^ 24
    · subst e
      have new : 2 ^ 24 ∉ S.once.book.base := fun b => by
        obtain ⟨q, e⟩ := Option.isSome_iff_exists.1 (k.index ▸ has)
        simp only [KL.State.ids, KL.Programs.start, KL.Programs.lent, e, Option.elim_some, List.map_append, List.append_assoc, List.nodup_append] at n
        exact n.2.1.2.2 _ List.mem_cons_self _ (List.mem_append_left _ b) rfl
      rw [Function.update_self, if_neg new, if_pos ⟨rfl, has⟩]; exact (pointed has).symm
    · rw [Function.update_of_ne e, if_neg (c := i = KL.indexZ ∧ _) fun a => e a.1]; rfl
  · rw [if_neg (c := i = KL.indexZ ∧ _) fun a => has a.2]; rfl

theorem rows_pos : 0 < S.rows := (of_decide_eq_true k.yes).2.2.1
theorem symbols_le (b) : (S.codeAt b).n ≤ 2 ^ 35 :=
  (of_decide_eq_true (of_decide_eq_true ((of_decide_eq_true k.yes).1 b)).1).2.2

theorem encode_eq (line) (batch : Bool) (w : List ℕ → Scalar) : C.encode (tapeOf t) line (S.codeAt batch).n w =
    (S.tailOf H t line, S.rowsOf (S.tailOf H t line) w, S.wordOf (S.tailOf H t line) w batch) := by
  obtain ⟨pos, -, le, -⟩ := of_decide_eq_true k.plans
  have room : KL.volume [S.tail - 1, S.rows - 1] ≤ H.size := by
    simpa [KL.volume, Nat.sub_add_cancel pos, Nat.sub_add_cancel k.rows_pos] using le
  have j (τ) : withTails S.tail S.code.len S.rows τ w = S.rowsOf τ w := within_clip (F := Scalar) fun _ _ => rfl
  simp only [CommitmentFormat.encode, k.shape.rows, k.shape.len]
  rw [k.shape.tails, Top.array_eq t line _ room, j, k.shape.dom]
  exact congrArg (fun x => (_, _, x)) (within_clip (F := Scalar) fun _ _ => rfl)

theorem encode_word (w : List ℕ → Scalar) : C.encode (tapeOf t) 0 C.symbols w =
    (S.tailOf H t 0, S.rowsOf (S.tailOf H t 0) w, S.wordOf (S.tailOf H t 0) w false) :=
  k.shape.symbols ▸ k.encode_eq t 0 false w

theorem encode_copy (w : List ℕ → Scalar) : C.encode (tapeOf t) 1 C.copySymbols w =
    (S.tailOf H t 1, S.rowsOf (S.tailOf H t 1) w, S.wordOf (S.tailOf H t 1) w) :=
  k.shape.copySymbols ▸ k.encode_eq t 1 true w

/-- Padding a secret with its own padded matrix gives that matrix. -/
theorem values_padded {secret : C.Secret} {w : List ℕ → Scalar} (own : ∀ r c, w [c.1, r.1] = secret.1 r c) (τ) :
    (C.matrix secret fun r c => S.rowsOf τ w [c, r]) = fun r c => S.rowsOf τ w [c, r] := by
  refine funext₂ fun r c => ?_
  unfold CommitmentFormat.matrix; split; swap; · rfl
  rename_i h
  have := k.shape.rows; have := k.shape.len; have e := k.shape.tails
  refine ((if_pos (KL.In.pair (by omega) (by omega))).trans ((if_neg (by simp; omega)).trans ?_)).symm
  rw [← own, ← e]; rfl

variable {M : List Bytes → List ℕ → Scalar} (tables : List Bytes → Arrays Scalar)

theorem word_eq {secret : C.Secret} (own : ∀ r c, M string [c.1, r.1] = secret.1 r c) {place} (lt : place < C.symbols) :
    C.encoding.encode string secret (C.committer linking plan M tables (tapeOf t)).randomness place =
      KL.column S.rows (S.wordOf (S.tailOf H t 0) (M string) false) place := by
  show C.values (C.matrix secret fun r c => (C.encode (tapeOf t) 0 C.symbols (M string)).2.1 [c, r]) _ = _
  rw [k.encode_word]; dsimp only; rw [k.values_padded own]
  rw [k.shape.symbols] at lt
  have := k.symbols_le false
  refine Eq.trans (congrArg (C.values _ · 0) ?_) (k.shape.values_eq k.rows_pos _ (KL.domLeaf S.toGround) lt)
  exact ((if_pos (KL.In.single (by omega))).trans (congrFun (k.shape.pt.trans codePoint_eq.symm) _)).symm

theorem answer_eq {secret : C.Secret} (own : ∀ r c, M string [c.1, r.1] = secret.1 r c) {point : Bytes} (short : point.length ≤ 32) :
    C.encoding.honestOutOfDomainAnswer string secret (C.committer linking plan M tables (tapeOf t)).randomness point =
      KL.writeLeaf [1, S.rows - 1]
        (KL.answersF S.code S.rows (KL.samplePoints p128 point) (S.rowsOf (S.tailOf H t 0) (M string))) := by
  show C.answer (C.matrix secret fun r c => (C.encode (tapeOf t) 0 C.symbols (M string)).2.1 [c, r]) _ = _
  rw [k.encode_word, ← k.shape.answer_eq k.rows_pos _ short]
  simp only [CommitmentFormat.answer]; rw [k.values_padded own]

theorem copy_eq : (C.committer linking plan M tables (tapeOf t)).copy string =
    KL.column S.rows (S.wordOf (S.tailOf H t 1) (M string)) := by
  funext i
  show bytesOf 16 [C.rows + C.spareRows - 1] (fun l => (C.encode (tapeOf t) 1 C.copySymbols (M string)).2.2 (i :: l)) = _
  rw [k.encode_copy, k.shape.rows, Top.bytes_eq]; rfl

theorem start_eq (w : S.Weights) {point : Bytes} (short : point.length ≤ 32) {x} (pointed : Pointed C S.bound x) :
    let a := C.encode (tapeOf t) 0 C.symbols w.1; let b := C.encode (tapeOf t) 1 C.copySymbols w.1
    withArrays [(5, w.1), (8, a.1), (4, a.2.1), (1, a.2.2), (9, b.1), (10, b.2.1), (6, b.2.2)]
      (C.start string point (C.answer (fun r c => a.2.1 [c, r]) point) x) = (S.startOnce H w t point, 0) := by
  intro a b
  rw [show a = _ from k.encode_word t w.1, show b = _ from k.encode_copy t w.1]; dsimp only
  rw [k.shape.answer_eq k.rows_pos _ short]
  refine Prod.ext (funext fun i => ?_) rfl
  match i with
  | 0 => exact k.shape.dom 0
  | 2 =>
    show entriesOf 16 [1, C.rows + C.spareRows - 1] _ = _
    rw [k.shape.rows, Top.entries_eq, KL.readLeaf_writeLeaf]; exact KL.clip_answersF ..
  | 3 => exact within_clip (F := Scalar) fun l h => by obtain _ | ⟨_, _ | _⟩ := h; simp [flatIndex]; rw [number_eq_old]; rfl
  | 1 | 4 | 5 | 6 | 8 | 9 | 10 => rfl
  | 7 => exact k.arraysAt pointed 7
  | n + 11 => exact k.arraysAt pointed (n + 11)

variable {tables} in
theorem prover_eq (W : KL.Witness S) {w : S.Weights} (matrix : M string = w.1) (branch : W.branch w = 0)
    (once : W.once w = tables string) (second) {point : Bytes} (short : point.length ≤ 32) {x} (pointed : Pointed C S.bound x) :
    (C.committer linking plan M tables (tapeOf t)).prover second string point x =
      strategyOf (S.attemptOnce H W false w t second point) := by
  have start := k.start_eq t w short pointed
  dsimp only [CommitmentFormat.committer, KL.System.attemptOnce] at start ⊢
  rw [matrix, start, branch, once]
  refine (k.instructs second).follow_eq t _ _ (fun last run σ κ => ?_) _ _
  obtain ⟨gen, rule, e⟩ := k.schedule second
  have ends : S.ends false _ _ _ := (of_decide_eq_true ((of_decide_eq_true k.yes).2.2.2.2.2 second).2.2.1).1
  rw [KL.Programs.ends, run] at ends
  rw [e]; exact Top.keeps_eq _ _ _ _ _ last σ κ run (of_decide_eq_true ends).1

end Ready

/-- The instructions of a listed one-time plan. -/
theorem instructs_once {P : ListedProgram} {z context} {M tapes R} (plans : H.accepts S.toPrograms)
    (ruled : 0 < S.once.rules.length) (gen : M = S.gen) (pt : S.pt = KL.Word.point) (second)
    (moves : KL.Klv.Tries.at P.moves second = (S.offline second).moves) (start : z = ScriptsEq.of (S.start false))
    (ground : context string = S.Format := by rfl)
    (cells : (proverProgramOf M P z context tapes R).cells = H.size := by rfl)
    (same : planAt P (S.cfg false) (KL.Plans.start S.toPrograms false second) second = H.plan false second 0 := by rfl) :
    Instructs ((proverProgramOf M P z context tapes R).instructions second string) (S.cfg false) S.toGround H.slots H.size
      (H.plan false second 0).acts (S.offline second).moves (S.start false) := by
  obtain ⟨-, -, -, -, length, -, -, -, -, each⟩ := of_decide_eq_true plans
  obtain ⟨last, run, done⟩ := (Option.any_eq_true ..).1 ((each false).2 0 (length ▸ ruled) second).2.2
  have := @instructs_plan P (S.cfg false) z S.toGround context M tapes R second string (KL.Plans.start S.toPrograms false second) last
    (H.owed S.toPrograms false 0) H.slots
  rw [cells, same] at this
  exact this ground gen pt moves start run (of_decide_eq_true done).1

end Proofs.Plans
