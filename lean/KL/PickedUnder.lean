-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/PickedUnder.lean: files under other bytes, beside the files that a cheater brings: what the indexers ask, and what a win or an opening is there. -/
import KL.PickedAhead
import KL.PickedBrought
import KL.OnceSchemeSpun
import KL.FinalOnceSealedSix
noncomputable section
namespace KL.Final.PublicFiles
open KL.Klv FlashProve FlashProve.Compiler VerifiableInference
variable (files : PublicFiles) (bytes : Seal)
def partUnder : Committed (files.modesUnder bytes).Name files.Safeguard := Keyed.Once.partAt files.kernel (files.names bytes) bytes.batch.length
def extractorUnder : Commitment → QueryLog → Option files.Weights := (files.sealed bytes).extractor
def safeguardExtractorUnder : Commitment → QueryLog → Option files.Safeguard := (files.sealed bytes).safeguardExtractor
def takesUnder : Stamps → Check Unit := Paths.takeBoth ((files.sealedKernel bytes).takeOnce (files.sealed bytes).onceFrame)
end KL.Final.PublicFiles
namespace KL.Picked
open KL.Klv KL.Final KL.Keyed FlashProve FlashProve.Compiler VerifiableInference Counted Credit HashCore.F128
open CommitAndProve CommitAndProve.Preprocessing
open scoped ENNReal Classical
local notation "Det" => DeterministicOracleAlgorithm
/-- After q queries of the adversary, where step 2 and the indexer ask up to `paid` queries that may be steps of a transcript. The setup's error stands once, since check matrices take their names from the fixed list. -/
def pickedError (paid q : ℕ) : ℝ≥0∞ := (q + paid : ℕ) / 2 ^ 128 + 1 / 2 ^ 119 + 4 * collisionError (q + 2 ^ 55) + 1 / 2 ^ 250 + setupError
variable {α β : Type}
theorem few_back : ∀ {d : Det α} {n}, d.asExperimentStep.QueryBound n → FewAlg d n Any
  | .done _, _, _ => trivial
  | .query .., 0, k => k.elim
  | .query .., _ + 1, k => ⟨Nat.succ_pos _, fun r => few_back (k r)⟩
/-- An honest step: few queries, none in a search for work, and few that aren't silent. -/
structure Quiet (d : Det α) (loud all : ℕ) : Prop where
  few : FewAlg d all Any
  plain : d.underRule endRule = d
  paid : ∀ h H (W : Bytes → ℝ≥0∞) top, (∀ y, W y ≤ top) → (∀ qs, Silent qs → (qs.map W).sum = 0) → Logged h H (Compiler.asks h d) → ((Compiler.asks h d).map W).sum ≤ loud * top
namespace Quiet
theorem pays {d : Det α} {l n} (k : Quiet d l n) : Pays (Indexed.reading endRule d) l n := by rw [Indexed.reading, k.plain]; exact .step (.step k.few k.paid)
theorem mono {d : Det α} {l n l' n'} (k : Quiet d l n) (u : l ≤ l') (v : n ≤ n') : Quiet d l' n' := ⟨k.few.mono (fun _ => id) v, k.plain, fun h H W top a b c => (k.paid h H W top a b c).trans (by gcongr)⟩
theorem done (a : α) : Quiet (.done a) 0 0 := ⟨trivial, rfl, fun _ _ _ _ _ _ _ => zero_le⟩
theorem bind {d : Det α} {f : α → Det β} {l n l' n'} (k : Quiet d l n) (next : ∀ x, Quiet (f x) l' n') : Quiet (d.bind f) (l + l') (n + n') :=
  ⟨FewAlg.bind k.few (fun x _ => (next x).few.mono (fun _ => id) (by omega)) le_self_add, by rw [Once.Proof.ruled_bind, k.plain, funext fun x => (next x).plain], fun h H W top a b c => by
    replace c := logged_append.1 (asks_bind (h := h) d f ▸ c)
    rw [show Compiler.asks h (d.bind f) = _ from asks_bind .., List.map_append, List.sum_append, Nat.cast_add, add_mul]
    exact add_le_add (k.paid h H W top a b c.1) ((next _).paid h H W top a b c.2)⟩
theorem map {d : Det α} {l n} (k : Quiet d l n) (g : α → β) : Quiet (d.bind fun x => .done (g x)) l n := k.bind fun _ => done _
theorem both {a : Det α} {b : Det β} {l n l' n'} (u : Quiet a l n) (v : Quiet b l' n') : Quiet (Once.both a b) (l + l') (n + n') := u.bind fun _ => v.map _
theorem each {f : α → Det β} {l n} (k : ∀ a, Quiet (f a) l n) : ∀ list : List α, Quiet (list.mapM f) (list.length * l) (list.length * n)
  | [] => by rw [List.mapM_nil]; exact (done []).mono (Nat.zero_le _) (Nat.zero_le _)
  | a :: list => by rw [List.mapM_cons, List.length_cons, Nat.succ_mul, Nat.succ_mul, Nat.add_comm, Nat.add_comm _ n]; exact (k a).bind fun _ => (each k list).map _
theorem sample (frame root) : FewAlg (sampleOf frame root) 2 Any := Counted.step (m := Det) (few_chain ..) (fun _ _ => few_cell _ _) (by omega)
theorem index {S : Guarded p128} (F : S.Formed) (calls : S.calls ≤ 2 ^ 48) (frame mode) : Quiet (S.indexer frame mode) 2 (2 ^ 48) := by
  have even (s : List ℕ → ZMod p128) i : (column S.indexSizes.2.2 s i).length % 2 = 0 := (congrArg (· % 2) (column_length F.positive.2.2.2 ..)).trans (by omega)
  have k {α} {x : Det α} {Q} (a : Only Only.Hushed x Q) : Only (HashCore.Game.use · ≠ 44) x Any := a.mono (fun _ => And.right) fun _ _ => trivial
  have n := S.index.length_pieces; replace calls : S.queries + S.guard.queries + 2 * S.index.counts.sum ≤ 2 ^ 48 := calls
  refine ⟨FewAlg.mono (fun _ => id) (F.few_indexer _ _) (by omega), Only.ruled (Q := Any) ((k (Only.strung _)).seq fun _ _ => (k (Only.tree (even _))).seq fun _ _ => (Only.sampled ..).seq fun _ _ => (k (Only.named ..)).seq fun _ _ => trivial), fun h H W top le quiet _ => ?_⟩
  simp only [Guarded.indexer, asks_bind, asks_pure, List.append_nil, List.map_append, List.sum_append]
  rw [quiet _ ((Only.strung _).asked h), quiet _ ((Only.tree (even _)).asked h), quiet _ ((Only.named ..).asked h), zero_add, zero_add, add_zero]
  exact atMost (sample ..) le h
theorem once {S : Guarded p128} (F : S.FormedOnce) (frames) : Quiet (S.makeOnce frames) 4 (2 ^ 42) := ⟨F.few_make _, (Final.Once.Proof.plainOnce F _).ruled, fun h H W top le quiet logged =>
  (Final.Once.Proof.paysOnce F frames quiet (fun _ _ _ _ _ => atMost (sample ..) le h) logged).trans_eq (by push_cast; ring)⟩
variable {files : PublicFiles} (yes : files.Accepted) (bytes : Seal)
include yes in
theorem indexUnder (F : files.Formed) (places) : Quiet ((files.sealingUnder bytes).make places) 2 (2 ^ 48) := index (Spun.formedNamed _ F) (Final.Proof.checked yes).2.1 ..
theorem onceUnder (F : files.kernel.FormedOnce) : Quiet (files.outerUnder bytes).make 4 (2 ^ 42) := once (Spun.formedOnceNamed _ F) _
end Quiet
namespace Proof
/-- A message to the verifier under these bytes, as one to that of the sealed files. -/
def moved {files : PublicFiles} (bytes : Seal) (m : (Stamps × Option Bytes × Option Bytes) ⊕ List Token × List Token × files.KeyedProof × List Bytes) :
    (Stamps × Option Bytes × Option Bytes) ⊕ List Token × List Token × (files.sealed bytes).KeyedProof × List Bytes := m.map id fun y => (y.1, y.2.1, ((y.2.2.1.1.1.sealed bytes, y.2.2.1.1.2), y.2.2.1.2), y.2.2.2)
theorem wrongAt (S : Spun p128) (x n frame frames) {T : Spun p128} (e : S.named x = T) {a b V W a' b' V' W' h c log m m'} (same : a ≍ a' ∧ b ≍ b' ∧ V ≍ V' ∧ W ≍ W' ∧ m ≍ m') :
    (S.outerAt x n frame frames).Wrong (Paths.takeBoth ((S.named x).takeOnce frames)) (Once.partAt S x n) a b V W h c log m →
    (T.outer frames n frame T.bareKinds id).Wrong (Paths.takeBoth (T.takeOnce frames)) ((T.taggedModes n T.bareKinds id).safeguard.get rfl) a' b' V' W' h c log m' := by
  subst e; obtain ⟨⟨⟩, ⟨⟩, ⟨⟩, ⟨⟩, ⟨⟩⟩ := same; exact id
theorem wrong_moved {files : PublicFiles} {bytes h c log m} : let s := files.sealed bytes
    (files.outerUnder bytes).Wrong (files.takesUnder bytes) (files.partUnder bytes) (files.extractorUnder bytes) (files.safeguardExtractorUnder bytes) (fun _ => files.ValidOutput) (fun _ => files.IsVerdict) h c log m →
    s.outer.Wrong (Paths.takeBoth (s.kernel.takeOnce s.onceFrame)) s.safeguardPart s.extractor s.safeguardExtractor (fun _ => s.ValidOutput) (fun _ => s.IsVerdict) h c log (moved bytes m) :=
  wrongAt _ _ _ _ _ (files.sealedKernel_eq bytes) ⟨.rfl, .rfl, by obtain ⟨_, _, _ | _⟩ := files <;> exact .rfl, by obtain ⟨_, _, _ | _⟩ := files <;> exact .rfl, by obtain ⟨_, _, _ | _⟩ := files <;> cases m <;> exact .rfl⟩
theorem sizes (p : Final.Picked) : let S := p.files.kernel; 41 * S.code.n + 46 + S.index.pieces.length ≤ 2 ^ 48 ∧ 41 * S.guard.code.n + 46 + S.index.pieces.length ≤ 2 ^ 48 := by
  intro S; have : S.queries + S.guard.queries + 2 * S.index.counts.sum ≤ _ := (Final.Proof.renamed p).1.2
  have a : 41 * S.code.n + 46 ≤ S.queries := le_max_right _ _; have b : 41 * S.guard.code.n + 46 ≤ S.guard.queries := le_max_right _ _; have n := S.index.length_pieces; omega
def model (p : Final.Picked) : Opening := have yes := (Final.Proof.renamed p).1.1.passes
  ⟨p.files.Weights, p.files.protocols.model, p.files.protocols.randomString, _, ⟨Final.Proof.opened (p.files.kernel.model.decodes (Guarded.sides yes).1) trivial, rfl⟩,
    fun _ _ => few_le (few_commit _ (small_salted (p.files.kernel.model.sizes (Guarded.sides yes).1).1) rfl (Nat.zero_le _) ..) (sizes p).1⟩
def guard (p : Final.Picked) : Opening := have yes := (Final.Proof.renamed p).1.1.passes
  ⟨p.files.Safeguard, p.files.safeguardPart, p.files.protocols.randomString, _, ⟨Final.Proof.opened (Guarded.index_decodes yes) trivial, rfl⟩,
    fun _ _ => few_le (few_commit _ (small_salted (p.files.kernel.safe.sizes (Guarded.sides yes).2).1) rfl (Nat.zero_le _) ..) (sizes p).2⟩
/-- A named digest opens to another secret than the extracted one. -/
def OpensOther (part : Final.Picked → Opening) (h : Hash) (told : List Commitment) (log : QueryLog) (x : Σ i, (part i).Secret × (part i).part.Randomness) : Prop :=
  let P := part x.1; let c := (P.part.commit P.pieces x.2.1 x.2.2).evaluate (endRule.on h); c ∈ told ∧ P.part.extractor P.extract c log ≠ some x.2.1
abbrev Coins : Type := ((List ℕ → ZMod p128) × (List Bytes → List ℕ → ZMod p128)) × Salts
theorem commitsAt (S : Spun p128) (x n) {T : Spun p128} (e : S.named x = T) : let M := S.modesAt x n; let N := T.taggedModes n T.bareKinds id
    (∀ w r w' r', w ≍ w' → r ≍ r' → M.model.commit M.randomString w r = N.model.commit N.randomString w' r') ∧ ∀ w (r : Coins) w', w ≍ w' → (Once.partAt S x n).commit M.randomString w r = (N.safeguard.get rfl).commit N.randomString w' r := by
  subst e; exact ⟨by rintro _ _ _ _ ⟨⟩ ⟨⟩; rfl, by rintro _ _ _ ⟨⟩; rfl⟩
theorem otherModel (x : Final.Picked) {h c' log w r} : let M := x.setup.modesUnder x.seal; let c := (M.model.commit M.randomString w r).evaluate (endRule.on h)
    x.setup.extractorUnder x.seal c log ≠ some w → OpensOther model h [c, c'] log ⟨x, w, r⟩ := by
  intro M c no
  have e : ((model x).part.commit (model x).pieces w r).evaluate (endRule.on h) = c := congrArg _ ((commitsAt _ _ _ (x.setup.sealedKernel_eq x.seal)).1 w r w r .rfl .rfl).symm
  unfold OpensOther; dsimp only; rw [e]; exact ⟨.head _, no⟩
theorem otherGuard (x : Final.Picked) {h c log w} {r : Coins} : let c' := ((x.setup.partUnder x.seal).commit (x.setup.modesUnder x.seal).randomString w r).evaluate (endRule.on h)
    x.setup.safeguardExtractorUnder x.seal c' log ≠ some w → OpensOther guard h [c, c'] log ⟨x, w, r⟩ := by
  intro c' no
  have u (s : PublicFiles) (w) (r : Coins) : (s.tagged.safeguard.get rfl).commit s.tagged.randomString w r = s.safeguardPart.commit s.protocols.randomString w r := rfl
  have v := ((commitsAt _ _ _ (x.setup.sealedKernel_eq x.seal)).2 w r w .rfl).trans (u (x.setup.sealed x.seal) w r)
  have e : ((guard x).part.commit (guard x).pieces w r).evaluate (endRule.on h) = c' := congrArg _ v.symm
  have f : (guard x).part.extractor (guard x).extract = x.files.safeguardExtractor := rfl
  unfold OpensOther; dsimp only; rw [e, f]; exact ⟨.tail _ (.head _), no⟩
theorem within {paid q a n} (u : a ≤ paid) (v : n ≤ 2 ^ 54) : broughtError 0 (q + a) (q + n) ≤ pickedError paid q ∧ collisionErrorAt (10 + 0) (q + n + 2 ^ 48) + 1 / 2 ^ 250 ≤ pickedError paid q := by
  have k {f m} (x : f ≤ 53) (y : m ≤ q + 2 ^ 55) : collisionErrorAt f m ≤ 4 * collisionError (q + 2 ^ 55) := by
    generalize q + 2 ^ 55 = b at y ⊢
    rw [← FlashProve.Final.collisionAsForOneProof (le_refl 5), collisionErrorAt, collisionErrorAt, ← mul_div_assoc, ← mul_assoc]; gcongr
    exact_mod_cast (show max 5 f + 11 ≤ 4 * 16 by omega)
  refine ⟨by rw [broughtError, pickedError]; gcongr; exact k le_rfl (by omega), le_trans (add_le_add ((k (by omega) (by omega)).trans le_add_self) le_rfl) le_self_add⟩
end Proof
end KL.Picked
