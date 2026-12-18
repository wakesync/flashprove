-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/PathsTight.lean: the one game under keys after the honest indexer, for one setup and for rooms. The indexer pays one sample for each index. -/
import KL.PathsSchemeSound
import KL.FinalKeyed
import KL.FinalKeyedTagged
import KL.WorkPaid
noncomputable section
namespace KL.Credit
open FlashProve FlashProve.Compiler VerifiableInference HashCore.Game
local notation "Alg" => DeterministicOracleAlgorithm
variable {α β : Type} {ok : Bytes → Prop}
/-- All inputs are of this kind, and Q holds of every result. -/
def Only (ok : Bytes → Prop) : Alg α → (α → Prop) → Prop
  | .done a, Q => Q a
  | .query x k, Q => (∃ y, x = bitsOf y ∧ ok y) ∧ ∀ d, Only ok (k d) Q
namespace Only
theorem mono {ok' : Bytes → Prop} {P Q : α → Prop} (le : ∀ y, ok y → ok' y) (imp : ∀ a, P a → Q a) : ∀ {x : Alg α}, Only ok x P → Only ok' x Q
  | .done _, h => imp _ h
  | .query .., ⟨⟨y, e, a⟩, h⟩ => ⟨⟨y, e, le y a⟩, fun d => mono le imp (h d)⟩
theorem seq {P : α → Prop} {Q : β → Prop} {f : α → Alg β} : ∀ {x : Alg α}, Only ok x P → (∀ v, P v → Only ok (f v) Q) → Only ok (x >>= f) Q
  | .done _, h, k => k _ h
  | .query .., ⟨a, h⟩, k => ⟨a, fun d => seq (h d) k⟩
theorem each {γ : Type} {f : γ → Alg β} {P : β → Prop} : ∀ {l : List γ}, (∀ a ∈ l, Only ok (f a) P) → Only ok (l.mapM f) fun r => ∀ b ∈ r, P b
  | [], _ => by rw [List.mapM_nil]; exact fun _ m => nomatch m
  | a :: l, h => by
    rw [List.mapM_cons]
    exact seq (h a List.mem_cons_self) fun _ v => seq (each fun b m => h b (List.mem_cons_of_mem _ m)) fun r w => List.forall_mem_cons.2 ⟨v, w⟩
theorem asked {Q} (h : Hash) : ∀ {x : Alg α}, Only ok x Q → ∀ y ∈ Compiler.asks h x, ok y
  | .done _, _ => nofun
  | .query _ k, ⟨⟨y, rfl, a⟩, n⟩ => by
    rw [Compiler.asks]; refine List.forall_mem_append.2 ⟨?_, asked h (n _)⟩
    split; exacts [List.forall_mem_singleton.2 ((HashCore.bytesOfBits_bitsOfBytes y).symm ▸ a), nofun]
theorem ruled {Q} : ∀ {x : Alg α}, Only (use · ≠ 44) x Q → x.underRule endRule = x
  | .done _, _ => rfl
  | .query _ k, ⟨⟨y, rfl, a⟩, n⟩ => by
    have : endRule (bitsOf y) = .query (bitsOf y) .done := by
      unfold endRule; split; · rfl
      rename_i e; exact absurd ((congrArg use (HashCore.bitsOfBytes_injective (of_decide_eq_true (List.find?_some e :)))).trans (use_tagged (by omega) _)) a
    rw [DeterministicOracleAlgorithm.underRule, this]; exact congrArg _ (funext fun d => ruled (n d))
theorem hashed {x} (h : ok x) : Only ok (hash x) Whole := ⟨⟨x, rfl, h⟩, fun _ => littleEndian_length ..⟩
abbrev Hushed (y : Bytes) : Prop := use y ≠ 2 ∧ use y ≠ 44
theorem paired {x : Bytes} (h : x.length % 2 = 0) : Only Hushed (hash x) Whole := hashed (by rw [Hushed, use_even (by omega)]; omega)
theorem marked {u : ℕ} (x) (h : u ≠ 2 ∧ u < 44 := by decide) : Only Hushed (hash (tagged u x)) Whole := hashed (by rw [Hushed, use_tagged (by omega)]; omega)
theorem above : ∀ {l : List Bytes}, (∀ b ∈ l, Whole b) → Only Hushed (levelAbove l) fun r => ∀ b ∈ r, Whole b
  | [], h | [_], h => h
  | a :: b :: l, h => by
    simp only [List.forall_mem_cons] at h
    exact seq (paired (by simp [h.1, h.2.1])) fun _ v => seq (above h.2.2) fun _ w => List.forall_mem_cons.2 ⟨v, w⟩
theorem fours : ∀ {l : List Bytes}, (∀ b ∈ l, Whole b) → Only Hushed (levelOfFours l) fun r => ∀ b ∈ r, Whole b
  | [], _ | [_], _ | [_, _], _ | [_, _, _], _ => fun _ m => nomatch m
  | a :: b :: c :: d :: l, h => by
    simp only [List.forall_mem_cons] at h
    exact seq (paired (by simp [h.1, h.2.1, h.2.2.1, h.2.2.2.1])) fun _ v => seq (fours h.2.2.2.2) fun _ w => List.forall_mem_cons.2 ⟨v, w⟩
theorem tall : ∀ n {l : List Bytes}, (∀ b ∈ l, Whole b) → Only Hushed (levelsAbove n l) Any
  | 0, _, _ => trivial
  | n + 1, _, h => seq (above h) fun _ v => seq (tall n v) fun _ _ => trivial
theorem tree {n rows} {word : ℕ → Bytes} (h : ∀ i, (word i).length % 2 = 0) : Only Hushed (Paths.treeOf (indexShape n rows) word) Any := by
  refine seq (each (P := Whole) fun i _ => paired (h i)) fun _ v => ?_
  split; exacts [seq (fours v) fun _ w => seq (tall _ w) fun _ _ => trivial, seq (tall _ v) fun _ _ => trivial]
theorem strung (pieces) : Only Hushed (drawString pieces) Any := (each fun _ _ => marked _).mono (fun _ => id) fun _ _ => trivial
theorem named (frame sealed) : Only Hushed (idOf frame sealed) Whole := seq (marked _) fun _ _ => marked _
theorem sampled (frame root) : Only (use · ≠ 44) (sampleOf frame root) Whole :=
  seq (P := Any) (seq (hashed (by rw [use_tagged (by omega)]; omega)) fun _ _ => trivial) fun _ _ => hashed (by rw [use_tagged (by omega)]; omega)
end Only
end KL.Credit
namespace KL.Final
open KL.Klv FlashProve FlashProve.Compiler VerifiableInference HashCore.F128 AnyFiles Counted Credit
open scoped ENNReal NNRat Classical
/-- **After an honest indexer**: keyedError, where the indexer's hashing counts for collisions alone. -/
def indexedError (queries : ℕ) : ℝ≥0∞ := queries / 2 ^ 128 + 47 / 2 ^ 125 + 2 * collisionError (queries + 2 ^ 55) + 1 / 2 ^ 250 + setupError
namespace Keyed.Proof
section
variable {files : PublicFiles} (formed : files.Formed) (places : files.Places)
include formed
theorem evenRows (s : List ℕ → ZMod p128) (i) : (column files.kernel.indexSizes.2.2 s i).length % 2 = 0 := (congrArg (· % 2) (column_length (Guarded.Formed.positive formed).2.2.2 ..)).trans (by omega)
theorem plainIndex : Only (HashCore.Game.use · ≠ 44) (files.sealing.make places) Any :=
  have k {α} {x : DeterministicOracleAlgorithm α} {Q} (a : Only Only.Hushed x Q) : Only (HashCore.Game.use · ≠ 44) x Any := a.mono (fun _ => And.right) fun _ _ => trivial
  (k (Only.strung _)).seq fun _ _ => (k (Only.tree (evenRows formed _))).seq fun _ _ => (Only.sampled ..).seq fun _ _ => (k (Only.named ..)).seq fun _ _ => trivial
theorem paysIndex {h H} {W : Bytes → ℝ≥0∞} {e} (quiet : ∀ qs, Silent qs → (qs.map W).sum = 0) (one : ∀ r : Bytes, r.length = 32 → Logged h H (Compiler.asks h (sampleOf files.indexFrame r)) → ((Compiler.asks h (sampleOf files.indexFrame r)).map W).sum ≤ e)
    (logged : Logged h H (Compiler.asks h (files.sealing.make places))) : ((Compiler.asks h (files.sealing.make places)).map W).sum ≤ e := by
  simp only [PublicFiles.sealing, Guarded.sealing, Guarded.indexer, asks_bind, asks_pure, List.append_nil, logged_append, List.map_append, List.sum_append] at logged ⊢
  rw [quiet _ ((Only.strung _).asked h), quiet _ ((Only.tree (evenRows formed _)).asked h), quiet _ ((Only.named ..).asked h), zero_add, zero_add, add_zero]
  exact one _ (TreeShape.length_root ..) logged.2.2.1
end
theorem tiedGives {p} [Big p] {I : Type} {S : I → Guarded p} {m wide round total} (c : ∀ i, (S i).Vouched round total) (i σ a data copy) : let M := Guarded.member S m wide i
    (M.tied σ false a data copy → (M.extract a).isSome) ∧ (M.tied σ true a data copy → (M.extract' a).isSome) := by
  refine ⟨fun t => ?_, fun t => ?_⟩ <;> replace t := t ⟨i, Guarded.itself ..⟩
  · exact Option.isSome_iff_exists.2 ⟨⟨_, clip_clip _ _, t.1⟩, dif_pos _⟩
  · have blind := (c i).blind _ (clip_clip _ _ : clip _ (Guarded.loaded (Guarded.half S i σ true) ((a.headD []).take 32) ((a.headD []).drop 32) a.tail) = _)
    exact Option.isSome_iff_exists.2 ⟨⟨_, clip_clip _ _, blind.1.2 t.1.1⟩, dif_pos _⟩
/-- An opening to another secret needs a collision. -/
theorem opensOnce (setup : Setup) : let error q := collisionError (q + 2 ^ 48) + 1 / 2 ^ 250; Binds setup.commit setup.extractor error ∧ Binds setup.commitSafeguard setup.safeguardExtractor error := by
  obtain ⟨k, calls, -⟩ := Final.Proof.checked setup.accepted
  have yes := k.passes; let S := setup.kernel
  have a : 41 * S.code.n + 46 ≤ S.queries := le_max_right _ _; have b : 41 * S.guard.code.n + 46 ≤ S.guard.queries := le_max_right _ _; have n := S.index.length_pieces
  replace calls : S.queries + S.guard.queries + 2 * S.index.counts.sum ≤ 2 ^ 48 := calls
  exact ⟨(Iop.Proof.iopCompilerBinds (one := S.spun.model) (S.model.decodes (Guarded.sides yes).1) trivial fun _ _ =>
      FewAlg.queryBound (few_le (few_commit _ (small_salted (S.model.sizes (Guarded.sides yes).1).1) rfl (Nat.zero_le _) ..) (show 41 * S.code.n + 46 + S.index.pieces.length ≤ 2 ^ 48 by omega))).underRule endRule_rare,
    (Iop.Proof.iopCompilerBinds (one := S.spun.safeguard) (Guarded.index_decodes yes) trivial fun _ _ =>
      FewAlg.queryBound (few_le (few_commit _ (small_salted (S.safe.sizes (Guarded.sides yes).2).1) rfl (Nat.zero_le _) ..) (show 41 * S.guard.code.n + 46 + S.index.pieces.length ≤ 2 ^ 48 by omega))).underRule endRule_rare⟩
theorem opensWithin {first : ℕ} (few : first ≤ 2 ^ 54) (q : ℕ) : collisionError (q + first + 2 ^ 48) + 1 / 2 ^ 250 ≤ indexedError q := by
  refine le_add_right (add_le_add_left (le_add_left (le_trans ?_ (le_mul_of_one_le_left' one_le_two))) _)
  have : q + first + 2 ^ 48 ≤ q + 2 ^ 55 := by omega
  revert this; generalize q + first + 2 ^ 48 = a, q + 2 ^ 55 = b; intro _
  unfold collisionError; gcongr
end Keyed.Proof
end KL.Final
