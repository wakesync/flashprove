-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/SealsApartIndex.lean: making an index, or adding its openings to one-time files, asks for no hash value of a slot's seals. After KL/SealsApart and KL/PathsTight. -/
import KL.SealsApart
import KL.PathsOuterSystem
set_option autoImplicit false
namespace FlashProve.Compiler.SealsApart
open VerifiableInference HashCore KL KL.Paths OffSeals
local notation "Alg" => DeterministicOracleAlgorithm
theorem off_above : ∀ {l : List Bytes}, (∀ b ∈ l, b.length = 32) → Off (levelAbove l) fun r => ∀ b ∈ r, b.length = 32
  | [], h | [_], h => h
  | a :: b :: l, h => by
    simp only [List.forall_mem_cons] at h
    exact seq (off_hash (clear_even (by simp [h.1, h.2.1]))) fun _ v => seq (off_above h.2.2) fun _ w => List.forall_mem_cons.2 ⟨v, w⟩
theorem off_tall : ∀ n {l : List Bytes}, (∀ b ∈ l, b.length = 32) → Off (levelsAbove n l) Any
  | 0, _, _ => trivial
  | n + 1, _, h => seq (off_above h) fun _ v => seq (off_tall n v) fun _ _ => trivial
theorem off_index {p : ℕ} [Big p] {n rows} (some : 0 < rows) (f : List ℕ → ZMod p) : Off (treeOf (indexShape n rows) (column rows f)) Any := by
  refine seq (off_mapM (P := fun b : Bytes => b.length = 32) fun i _ => off_hash (x := column rows f i) (clear_even (by rw [column_length some]; omega))) fun _ v => ?_
  rw [if_neg fun c => nomatch c.1]; exact seq (off_tall _ v) fun _ _ => trivial
theorem off_sample (frame root) : Off (sampleOf frame root) Any := seq (off_chain ..) fun _ _ => off_cell ..
theorem off_id (frame sealed) : Off (idOf frame sealed) Any := seq (off_hash (clear_tagged (by omega) (by omega) _)) fun _ _ => off_any (off_hash (clear_tagged (by omega) (by omega) _))
variable {p : ℕ} [Big p] {S : Guarded p}
theorem off_indexer (F : S.Formed) (frame mode) : Off (S.indexer frame mode) Any :=
  seq (off_draw _) fun _ _ => seq (off_index F.positive.2.2.2 _) fun _ _ => seq (off_sample ..) fun _ _ => seq (off_id ..) fun _ _ => trivial
variable (F : S.FormedOnce)
include F
theorem off_makeOnce (frames) : Off (S.makeOnce frames) Any :=
  have k guard : Off (S.makeOne frames guard) Any := by
    unfold Guarded.makeOne; split; exacts [seq (off_index (F.1 guard ‹_›).positive.2.2.2 _) fun _ _ => seq (off_sample ..) fun _ _ => seq (off_id ..) fun _ _ => trivial, trivial]
  seq (k false) fun _ _ => seq (k true) fun _ _ => trivial
theorem off_one (guard) (has : S.hasIndex guard) {A} (part : Committed ℕ A) (a : part.anchor.2.Regular) (t z s c f w r) : Off (((S.stack guard).onceKey (S.stackAt guard) t z).paste part s c f w r) Any := by
  refine seq (m := Alg) (show Off (Reading.whole f _) Any from off_whole (seq (P := fun x => ∀ e ∈ x.2.2, e.2.1.Regular) ?_ fun x v => seq (off_recode (fun _ => ret trivial) _ ?_ _ _ v) fun _ _ => ret trivial)) fun _ _ => trivial
  · exact seq (off_read _) fun _ _ => seq (off_read _) fun _ _ => seq (off_read _) fun _ _ => seq (off_read _) fun _ _ => seq (offLiftR (off_commitment ..)) fun _ _ => seq (offGuardR _) fun _ _ =>
      seq (offLiftR (off_fileHashes _)) fun _ _ => seq (off_unseal _ _) fun _ _ => seq (offLiftR (off_chain ..)) fun _ _ => ret (List.forall_mem_cons.2 ⟨a, List.forall_mem_singleton.2 (seal_regular _)⟩)
  show (System.onceRounds _ z _).RegularTrees
  unfold System.onceRounds; split; swap; · trivial
  intro _
  obtain ⟨v, e, -, wide⟩ := (((F.at guard s has).1.tagged t).calm z (Iop.isSecond _) _).2
  exact (congrArg Rounds.RegularTrees e).mpr (wide_trees (cards := fun _ => 0) wide)
theorem off_pasteOnce (frames front frame U proof made cs files) : Off ((S.outer frames front frame U proof).paste made cs files) Any := by
  refine seq (off_draw _) fun _ _ => seq (P := Any) ?_ fun _ _ => seq (P := Any) ?_ fun _ _ => trivial
  · show Off (Option.elim (S.onceKey false _) _ _) _
    unfold Guarded.onceKey; split; exacts [off_one F false ‹_› _ (by exact trivial) .., trivial]
  · show Off (Option.elim (Option.bind (S.onceKey true _) _) _ _) _
    unfold Guarded.onceKey; split; exacts [off_one F true ‹_› _ (by exact trivial) .., trivial]
end FlashProve.Compiler.SealsApart
