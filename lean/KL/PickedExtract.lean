-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/PickedExtract.lean: what the extractor does. It reads the committed word out of the log with a counted number of look-ups, and then takes, row by row, the code word near the row that fits the sample. No time is stated for a look-up, for list decoding or for the test of the format. -/
import KL.Codes
import KL.Iop
set_option autoImplicit false
namespace KL.Picked
open FlashProve FlashProve.Compiler VerifiableInference
/-- A program that looks up inputs by their digests. -/
inductive Looks (α : Type) | done (a : α) | look (digest : ℕ) (next : Option Bytes → Looks α)
namespace Looks
variable {α β : Type}
def run (find : ℕ → Option Bytes) : Looks α → α | done a => a | look d next => (next (find d)).run find
def bind : Looks α → (α → Looks β) → Looks β | done a, f => f a | look d next, f => look d fun x => (next x).bind f
def AtMost : Looks α → ℕ → Prop | done _, _ => True | look _ next, n => 0 < n ∧ ∀ x, (next x).AtMost (n - 1)
def each (f : α → Looks β) : List α → Looks (List β) | [] => done [] | a :: l => (f a).bind fun b => (each f l).bind fun r => done (b :: r)
def input (digest : Option ℕ) : Looks (Option Bytes) := digest.elim (done none) (look · done)
def node (root : ℕ) : ℕ → ℕ → ℕ → Looks (Option ℕ)
  | 0, _, _ => done (some root)
  | depth + 1, width, place => (node root depth ((width + 1) / 2) (place / 2)).bind fun above =>
    if 2 * (place / 2) + 1 < width then (input above).bind fun x => done (x.map (digestAt · (32 * (place % 2)))) else done above
def leaf (shape : TreeShape) (root place : ℕ) : Looks (Option ℕ) :=
  if shape.InFours then (node root (Nat.clog 2 (shape.leaves / 4)) (shape.leaves / 4) (place / 4)).bind fun a => (input a).bind fun x => done (x.map (digestAt · (32 * (place % 4)))) else node root (Nat.clog 2 shape.leaves) shape.leaves place
def parts (shape : TreeShape) : ℕ := match shape.rule with | .parts count => count | _ => 0
def content (shape : TreeShape) (y : Option Bytes) : Looks (Option Bytes) := match shape.rule with
  | .parts count => y.elim (done none) fun digests => (each (fun i => look (digestAt digests (32 * i)) fun x => done ((x.getD []).take (shape.leafLength / count))) (List.range count)).bind fun l => done (some l.flatten)
  | _ => done y
def word (shape : TreeShape) (root : ℕ) : Looks Oracle :=
  each (fun place => (leaf shape root place).bind fun d => (input d).bind fun y => (content shape y).bind fun x => done ((x.getD []).takeD shape.leafLength 0)) (List.range shape.leaves)
/-- **The reading**: sample and word under a commitment. -/
def reading {Name Secret : Type} (part : Committed Name Secret) (commitment : Commitment) : Looks (Option Oracle) := look (Nat.ofBits commitment) fun y => y.elim (done none) fun y =>
  look (digestAt y (part.frame.length + 32 * part.publicFiles.length)) fun x => let sealed := x.getD []
    (word part.anchor.2 (digestAt sealed 0)).bind fun w => done (some (sampled ((sealed.drop 32).take (32 + part.answerLength)) w))
variable {find : ℕ → Option Bytes}
@[simp] theorem run_bind (f : α → Looks β) : ∀ a : Looks α, (a.bind f).run find = (f (a.run find)).run find | done _ => rfl | look _ next => run_bind f (next _)
@[simp] theorem run_each (f : α → Looks β) : ∀ l, (each f l).run find = l.map (f · |>.run find) | [] => rfl | a :: l => by simp [each, run, run_each f l]
@[simp] theorem run_input : ∀ d, (input d).run find = d.bind find | none => rfl | some _ => rfl
theorem run_node (root) : ∀ depth width place, (node root depth width place).run find = nodeBelow find root depth width place
  | 0, _, _ => rfl
  | depth + 1, width, place => by
    rw [node, nodeBelow, run_bind, run_node]; cases nodeBelow find root depth ((width + 1) / 2) (place / 2) <;> split <;> simp [run]
theorem run_word (shape root) : (word shape root).run find = shape.oracle find root := by
  have l place : (leaf shape root place).run find = shape.leafBelow find root place := by unfold leaf TreeShape.leafBelow; split <;> simp [run, run_node]
  simp only [word, TreeShape.oracle, run_each, run_bind, run_input, l, run]
  refine List.map_congr_left fun place _ => congrArg (fun x : Option Bytes => (x.getD []).takeD _ 0) ?_
  unfold content; cases shape.rule <;> try rfl
  cases (shape.leafBelow find root place).bind find <;> simp [run, List.flatMap_def]
theorem AtMost.mono : ∀ {a : Looks α} {m n}, a.AtMost m → m ≤ n → a.AtMost n | done _, _, _, _, _ => trivial | look .., _, _, k, le => ⟨by have := k.1; omega, fun x => (k.2 x).mono (by omega)⟩
theorem AtMost.bind {f : α → Looks β} {n} (next : ∀ x, (f x).AtMost n) : ∀ {a : Looks α} {m}, a.AtMost m → (a.bind f).AtMost (m + n)
  | done _, _, _ => (next _).mono (by omega)
  | look .., _, k => ⟨by have := k.1; omega, fun x => (bind next (k.2 x)).mono (by have := k.1; omega)⟩
theorem AtMost.map {g : α → β} {a : Looks α} {m} (k : a.AtMost m) : (a.bind fun x => done (g x)).AtMost m := AtMost.bind (n := 0) (fun _ => by trivial) k
theorem few_each {f : α → Looks β} {n} (k : ∀ a, (f a).AtMost n) : ∀ l, (each f l).AtMost (l.length * n)
  | [] => trivial
  | a :: l => AtMost.mono (AtMost.bind (fun _ => (few_each k l).map) (k a)) (by rw [List.length_cons, Nat.succ_mul]; omega)
theorem few_input : ∀ d, (input d).AtMost 1 | none => trivial | some _ => ⟨Nat.one_pos, fun _ => trivial⟩
theorem few_node (root) : ∀ depth width place, (node root depth width place).AtMost depth
  | 0, _, _ => trivial
  | depth + 1, _, _ => AtMost.bind (fun a => by split; exacts [(few_input a).map, trivial]) (few_node root depth ..)
theorem few_word (shape root) : (word shape root).AtMost (shape.leaves * (Nat.clog 2 shape.leaves + 2 + parts shape)) := by
  have l place : (leaf shape root place).AtMost (Nat.clog 2 shape.leaves + 1) := by
    unfold leaf; split; swap; · exact (few_node ..).mono (by omega)
    exact AtMost.mono (AtMost.bind (fun a => (few_input a).map) (few_node ..)) (by have := Nat.clog_mono_right 2 (Nat.div_le_self shape.leaves 4); omega)
  have c x : (content shape x).AtMost (parts shape) := by
    unfold content parts; cases shape.rule <;> try trivial
    cases x; · trivial
    exact AtMost.mono (AtMost.map (few_each (n := 1) (fun _ => by exact ⟨Nat.one_pos, fun _ => trivial⟩) _)) (by simp)
  exact AtMost.mono (few_each (fun place => AtMost.bind (fun d => AtMost.bind (fun x => (c x).map) (few_input d)) (l place)) _) (by rw [List.length_range]; exact Nat.mul_le_mul_left _ (by omega))
end Looks
/-- **The extractor reads, then decodes.** The reading is a program with about leaves · log leaves look-ups in the log, and it asks the oracle nothing. -/
theorem extractor_reads {Name Secret Found : Type} (part : Committed Name Secret) (extract : Oracle → Option Found) (commitment : Commitment) : let shape := part.anchor.2
    (∀ log, part.extractor extract commitment log = ((Looks.reading part commitment).run (preimage log)).bind extract) ∧ (Looks.reading part commitment).AtMost (2 + shape.leaves * (Nat.clog 2 shape.leaves + 2 + Looks.parts shape)) := by
  refine ⟨fun log => ?_, by omega, fun | none => trivial | some _ => ⟨by omega, fun _ => Looks.AtMost.mono (Looks.few_word ..).map (by omega)⟩⟩
  rw [Committed.extractor, Looks.reading, Looks.run]
  cases preimage log (Nat.ofBits commitment) <;> simp [Looks.run, Looks.run_word]
variable {p : ℕ} [Big p] (S : System p)
open Classical in
/-- **Any list decoder serves.** Let a decoder give, for each row, a code word near the row that fits the answers if there is one, and else zero. Where the sample's points tell the members of the lists apart, the extractor's secret is made of these words. -/
theorem anyDecoder (exact : S.code.exact) (room : S.code.skip ≤ S.tail ∧ 0 < S.rows) (point answer : Bytes) (word : Oracle) (rows : ℕ → ℕ → ZMod p) : let f := oracleLeaf S.code.n S.rows word; let ans := readLeaf [1, S.rows - 1] answer; let z := samplePoints p point
    (∀ r < S.rows, if ∃ w, rowF S.pt w f ans z r S.code then rowF S.pt (rows r) f ans z r S.code else rows r = 0) → S.scheme.Separates word point →
    ∀ w ∈ S.scheme.decode point answer word, w.1 = S.payload (clip [S.code.len - 1, S.rows - 1] fun l => rows (l.getD 1 0) (l.headD 0)) := by
  intro f ans z found apart w m
  have is : w.1 = S.payload (valueF S.pt f ans z S.rows S.code) := by
    simp only [System.scheme, Option.mem_def] at m; split at m; exacts [congrArg Subtype.val (Option.some.inj m).symm, nomatch m]
  rw [is]; refine congrArg (clip _) (funext fun l => ?_)
  generalize e : S.tail + l.headD 0 = c; have le : S.code.skip ≤ c := by omega
  by_cases k : List.Forall₂ (· ≤ ·) (c :: l.tail) [S.code.len - 1, S.rows - 1]; swap; · rw [valueF, clip, clip, if_neg k, if_neg k]
  rw [clip, if_pos k]
  generalize l.tail = t at k
  rcases k with _ | ⟨u, _ | ⟨v, _ | _⟩⟩
  rename_i r
  have len := (of_decide_eq_true exact).1; have k' := found r (by omega)
  split at k'
  · exact apart r (by omega) ans _ _ (value_row exact (by omega) k') k' c (by omega) le
  · rw [valueF, clip, if_pos (.cons u (.cons v .nil)), dif_neg (by assumption)]; exact (congrFun k' c).symm
end KL.Picked
