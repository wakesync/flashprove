-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/OnceSchemeSpun.lean: the provider under commit keys, for one system with its plans. -/
import KL.OnceSchemeSecure
import KL.OnceTight
import KL.OnceStamp
import KL.OnceSpun
import KL.PathsSchemeSetup
noncomputable section
namespace KL.Keyed.Once
open KL.Klv hiding turns
open KL.Final FlashProve FlashProve.Compiler VerifiableInference Counted HashCore.F128
open Lifetime (turns)
open scoped ENNReal Classical
variable (S : Spun p128) (H : PairPlans)
/-- The model's committer of KL.Spun.workers, laid out and salted. It reads no safeguard. -/
def modelProver (tables : Witness S.model) (weights : S.model.Weights) (drawn : S.Both H × Salts) : (S.model.scheme.dress S.model.schemeLayout).salted.Prover := let M := S.model
  (Iop.Scheme.Prover.dress (scheme := M.scheme) ⟨weights, M.tailOf _ drawn.1.1 0, fun _ _ => column M.rows (M.wordOf (M.tailOf _ drawn.1.1 1) weights.1), fun _ => M.attemptOnce _ tables false weights drawn.1.1⟩ M.schemeLayout).salted drawn.2
variable (x : Names S.Mode)
/-- These bytes, with the tags of these indexes behind the first bytes of the one-time programs. -/
abbrev stamped (made : Stamps) : Names S.Mode := x.stamped (S.tagsOf made)
def partAt (n : ℕ) : Committed (S.modesAt x n).Name S.Bare := (S.modesAt x n).safeguard.get rfl
variable (L : PairLinks) (trees n : ℕ) (first : S.Mode × Tag) (tables : S.model.Weights → S.Bare → S.Witnesses) (model : S.model.Weights → Witness S.model) (made : Stamps)
/-- **The provider** at these one-time indexes, before pasting: commit proofs and links hash their tags, and batches the tag of their key. -/
def providerAt : Keyed.Provider (S.Mode × Tag) S.model.Weights S.Bare ((List ℕ → ZMod p128) × Salts) (((List ℕ → ZMod p128) × (List Bytes → List ℕ → ZMod p128)) × Salts) := let N := stamped S x made
  .ofHonest (T := Spun.dressedTypes (S.tagged 0) H) (protocol := S.firstTagged H N n) (fun w s => S.dressedTagged H (tables w s) first trees N n) (fun w s => S.laterTagged H (tables w s) L first trees N n) Prod.mk
    (withSalts (CodeToy.uniform _) trees (2 ^ 35) 32) first (fun w => modelProver (S.under N n) H { model w with } w) ((S.firstTagged H N n first).safeguard.get rfl) rfl
/-- The service's simulator. It makes the one-time indexes on answers of its own, and opens the first slot alone. -/
def innerAt (frames : Bool → Bytes) (W : S.Witnesses) : LinkingSimulator (face (S.Mode × Tag)) (List ProofFiles) (List Bool × List ℕ) (List ℕ) :=
  .behind ((S.named x).makeOnce frames).asExperimentStep fun made table => (S.dressedTagged H W first trees (stamped S x made) n).firstSlotsSimulator (S.laterTagged H W L first trees (stamped S x made) n) table 1
namespace Proof
variable {S H x L trees n first tables model}
theorem startsAt (alone : ∀ w s, (tables w s).model = model w) : Starts (providerAt S H x L trees n first tables model made) :=
  starts_ofHonest (fun _ _ => rfl) (fun _ _ => rfl) Nat.one_pos fun w s r => (congrArg (fun t : Witness S.model => modelProver (S.under (stamped S x made) n) H { t with } w r) (alone w s) :)
theorem commit_eq {N A D} [DecidableEq N] {p p' : Committed N A} (e : Paths.Direct.part D p = p') {s w} {r : p.Randomness} {r' : p'.Randomness} (same : r ≍ r') : p'.commit s w r' = p.commit s w r := by subst e; cases same; rfl
theorem heldParts : let M := S.modesAt (stamped S x made) n; let D := (S.named x).directOf made; Paths.Direct.part (D false) (S.modesAt x n).model = M.model ∧ Paths.Direct.part (D true) (partAt S x n) = partAt S (stamped S x made) n :=
  have e := Spun.heldAt x n [] (fun _ => []) made
  ⟨congrArg (·.1) e, Option.some.inj (congrArg (·.2.1) e)⟩
theorem opensAt : Opens (modes := S.modesAt x n) (part := partAt S x n) (providerAt S H x L trees n first tables model made) := fun w s r h =>
  have k : Opens (modes := S.modesAt (stamped S x made) n) (part := partAt S (stamped S x made) n) (providerAt S H x L trees n first tables model made) :=
    opens_ofHonest (T := Spun.dressedTypes (S.tagged 0) H) (protocol := S.firstTagged H (stamped S x made) n) (first := first) (fun _ _ => rfl) fun _ _ _ => rfl
  let P := providerAt S H x L trees n first tables model made
  ⟨(k w s r h).1.trans (congrArg _ (commit_eq (heldParts made).1 (HEq.refl (P.modelCoins w r)))), (k w s r h).2.trans (congrArg _ (commit_eq (heldParts made).2 (HEq.refl (P.safeguardCoins w s r))))⟩
theorem slotAt : FirstSlot (providerAt S H x L trees n first tables model made) := firstSlot_ofHonest fun _ _ _ _ => rfl
theorem checksBy {T : ServiceTypes} {G X Tape} {protocol : T.Mode → Protocol T.Weights G ℕ} {later : LinkStrategies protocol X Tape} {modes : Modes T.Mode T.Weights G ℕ} (e : ∀ m, (⟨protocol m, later.links m⟩ : LinkedProtocol _ _ _) = modes.linked m) (h) : ChecksAs later modes h := by
  refine ⟨fun m => (congrArg (·.slots) (e m) :), fun m cc f l ev v => ?_, fun m c p o f l => ?_⟩
  · exact (congrArg (fun P : LinkedProtocol _ _ ℕ => Check.at h (P.bitCheckLinked P.links cc f l ev (none, none) (none, none)) = some v) (e m)).mp
  · exact (congrArg (fun P : LinkedProtocol _ _ ℕ => Check.at h (P.checkLinked P.links false c p o f l (none, none) (none, none)) = some ()) (e m)).mp
theorem linked_held {M W G} (modes : Modes M W G ℕ) (D) {a b c d} (e : let H := Paths.held modes D; (H.model, H.safeguard, H.modelLink, H.safeguardLink) = (a, b, c, d)) (m) :
    ({ modes with model := a, safeguard := b, modelLink := c, safeguardLink := d } : Modes M W G ℕ).linked m = (Paths.held modes D).linked m := by cases e; rfl
theorem onCopiesBy {I} (B : Troupe p128 I) (J first blank V trees x) : OnCopies (B.dressed first blank V trees) (B.later J first blank V trees) x :=
  ⟨fun _ _ _ _ _ _ => ⟨Spun.on_files rfl rfl rfl, fun _ _ => Spun.on_files rfl rfl rfl⟩, rfl, fun _ _ _ => ⟨fun _ _ _ _ => rfl, fun _ _ _ _ => rfl⟩⟩
theorem honestAt {S : Guarded p128} (F : S.FormedOnce) (frames frame U proof h) : let Y := S.outer frames n frame U proof; Y.Honest h (Y.make.evaluate h) ∧ Check.at h (Paths.takeBoth (S.takeOnce frames) (Y.make.evaluate h)) = some () := by
  have took guard : let made := (S.makeOnce frames).evaluate h guard; Check.at h (S.takeOnce frames guard (made.tag, made.sealed)) = some () := by
    unfold Guarded.takeOnce; dsimp only; split; swap; · rfl
    rw [Guarded.made_eq ‹_› h]; exact ((F.1 guard ‹_›).honest _ h).2.1
  exact ⟨F.honest _ _ _ _ _ h, (Check.at_bind ..).trans (Option.bind_eq_some_iff.2 ⟨_, took false, took true⟩)⟩
theorem fewOnce {S : Guarded p128} (F : S.FormedOnce) (frames) : FewAlg (S.makeOnce frames) (2 ^ 42) Any ∧ (S.makeOnce frames).underRule endRule = S.makeOnce frames := ⟨F.few_make _, (Final.Once.Proof.plainOnce F _).ruled⟩
section
variable (yes : S.passes) (calls : S.calls ≤ 2 ^ 48)
include yes calls
theorem fewPastesBy (F : S.FormedOnce) (own : Stamps) : let T := S.named x
    (∀ c π, FewAlg (pasted (S.modesAt x n).model S.index.pieces ((T.keysOf made).1, own false) c π) (2 ^ 48) Any) ∧ ∀ c π, FewAlg (pasted (partAt S x n) S.index.pieces ((T.keysOf made).2, own true) c π) (2 ^ 48) Any := by
  intro T
  have : S.index.pieces.length ≤ 2 ^ 47 := by have : S.asks + 2 * S.index.counts.sum ≤ _ := calls; rw [Index.length_pieces]; omega
  have k guard {A} (part : Committed ℕ A) (free : part.publicFiles = []) (a : Small 35 part.anchor.2) c π : FewAlg (pasted part S.index.pieces (T.onceKey guard ((made guard).tag, (made guard).sealed), own guard) c π) (2 ^ 48) Any := by
    unfold pasted Guarded.onceKey; split; swap; · exact trivial
    exact Counted.step (m := DeterministicOracleAlgorithm) (few_mapM (c := 1) fun _ _ => few_hash _) (fun _ _ => Counted.step ((Spun.formedOnceNamed x F).few_one guard ‹_› part free a ..) (fun _ _ => done trivial) (by omega)) (by omega)
  have y := Guarded.sides (S := T) (Pair.passes_named _ _ yes)
  exact ⟨k false (S.modesAt x n).model rfl (small_salted (T.model.sizes y.1).1), k true (partAt S x n) rfl (small_salted (T.safe.sizes y.2).1)⟩
omit made in
theorem fewPasteAt (F : S.Formed) (frame mode sealed cs one kept word tree) : FewAlg (((S.sealingAt x n frame).key mode sealed).paste cs one kept word tree) (2 ^ 49 + 4 + 2 ^ 47) Any := by
  obtain ⟨a, k, le, light, -, small, y⟩ := Guarded.Formed.few_parts (Spun.formedNamed x F) n frame S.bareKinds id (Pair.passes_named _ _ yes) mode sealed
  replace le : a + k ≤ 2 * S.calls + 4 := le
  refine FewAlg.bind (a := k + 2 ^ 47) (P := Any) ((Paths.few_by light (c := 2 ^ 47) (fun s o d d' t roots k => ?_) ..).mono (fun _ _ => trivial) (Nat.add_le_add_right (Nat.sub_le ..) _)) (fun _ _ => trivial) (by omega)
  obtain ⟨v, _, _, e, z⟩ := y s o d d'
  exact e ▸ Paths.few_recode (fun _ => done trivial) z k
theorem fewHeld (F : S.Formed) (frame mode sealed cs one kept word tree) : FewAlg ((((S.sealingAt x n frame).held ((S.named x).directOf made)).key mode sealed).paste cs one kept word tree) (2 ^ 49 + 4 + 2 ^ 47) Any := by
  obtain ⟨a, k, le, light, -⟩ := Guarded.Formed.few_parts (S := (S.named x).onceTagged (S.tagsOf made)) (Spun.formedNamed (stamped S x made) F) n frame S.bareKinds id (Pair.passes_named _ _ yes) mode sealed
  obtain ⟨_, _, -, -, -, small, y⟩ := Guarded.Formed.few_parts (Spun.formedNamed x F) n frame S.bareKinds id (Pair.passes_named _ _ yes) mode sealed
  replace le : a + k ≤ 2 * S.calls + 4 := le
  replace light := (congrArg (fun M : Modes _ _ _ _ => Paths.Light (M.at mode) k) ((S.named x).held_eq n S.bareKinds id made)).mpr light
  refine FewAlg.bind (a := k + 2 ^ 47) (P := Any) ((Paths.few_by light (c := 2 ^ 47) (fun s o d d' t roots k => ?_) ..).mono (fun _ _ => trivial) (Nat.add_le_add_right (Nat.sub_le ..) _)) (fun _ _ => trivial) (by omega)
  obtain ⟨v, _, _, e, z⟩ := y s o d d'
  exact e ▸ Paths.few_recode (fun _ => done trivial) z k
end
theorem asks_both {P Q} (a : DeterministicOracleAlgorithm P) (b : DeterministicOracleAlgorithm Q) (h) : Compiler.asks h (both a b) = Compiler.asks h a ++ Compiler.asks h b :=
  (asks_bind ..).trans (congrArg _ ((asks_bind ..).trans (List.append_nil _)))
theorem few_both {P Q} {a : DeterministicOracleAlgorithm P} {b : DeterministicOracleAlgorithm Q} {n m} (u : FewAlg a n Any) (v : FewAlg b m Any) : FewAlg (both a b) (n + m) Any :=
  FewAlg.bind u (fun _ _ => FewAlg.bind v (fun _ _ => trivial) (by omega)) le_self_add
variable {W₀ : S.Witnesses} {w s round all certs tails} (c : S.Vouched round all) (h : S.Planned H W₀ certs tails) (own : S.MeetsAt H W₀.admits (tables w s) (w, s)) (F : S.Formed) (free : H.unkeyed) (links : L.passes S.toPair H)
include c h own F free links
theorem servesAt [Lifetime] (light : ∀ s, S.atLink.toPair.toils s 32) (budget count) {Valid IsVerdict} (valid : ∀ m p o, Valid m w p o → S.relation w m.1 p o) (verdict : ∀ m p o v, S.IsRight m.1 w.1 s.1 p o v → IsVerdict m w s p o v) :
    HoldsInEveryRun (running (providerAt S H x L trees n first tables model made) budget w s) (limits (W₀.admits ·.1) count) fun hash =>
      Serves (Paths.held (S.modesAt x n) ((S.named x).directOf made)) (Paths.Direct.part ((S.named x).directOf made true) (partAt S x n)) Valid IsVerdict budget w s (endRule.on hash) := by
  let N := stamped S x made; let A := S.under N n
  obtain ⟨c', p, o⟩ := Spun.readyTagged N n c h own F free
  have k := Compiler.Proof.underRule_of_found (Spun.Own.servesInRuns (S := A) first trees c'.passes p.plans (PairLinks.passes_named _ _ links) (Spun.settled c') o p.meets.totals ⟨fun s => (c'.forces s).2.2, c'.blind⟩ p.sizes.2
    (fun b => Pair.toils_named (S := S.atLink.toPair) N.bound N.guardBound (light b)) budget count (2 ^ 64) (2 ^ 64)) fun _ _ _ => id
  let M := Paths.held (S.modesAt x n) ((S.named x).directOf made); let G := Paths.Direct.part ((S.named x).directOf made true) (partAt S x n)
  have e : M = S.modesAt N n := (S.named x).held_eq n S.bareKinds id made
  have checks hash : ChecksAs (T := Spun.dressedTypes (S.tagged 0) H) (S.laterTagged H (tables w s) L first trees N n) M hash := by
    rw [e]; exact checksBy (T := Spun.dressedTypes (S.tagged 0) H) (Spun.linkedTagged S H (tables w s) L first trees N n) hash
  have opens g a b (y : A.Opens H (((tables w s).named N).tagged n) (w, s) g a b) : (∃ r, a = (M.model.commit M.randomString w r).evaluate g) ∧ ∃ r, b = (G.commit M.randomString s r).evaluate g := by
    have := Keyed.OneSetup.Proof.opened (S := A) (x := (w, s)) first y
    exact ⟨(congrArg (fun p : Committed ℕ _ => ∃ r, a = (p.commit S.index.pieces w r).evaluate g) (heldParts made).1).mpr this.1, (congrArg (fun p : Committed ℕ _ => ∃ r, b = (p.commit S.index.pieces s r).evaluate g) (heldParts made).2).mpr this.2⟩
  have := serves_inRuns (T := Spun.dressedTypes (S.tagged 0) H) (honest := S.dressedTagged H (tables w s) first trees N n) (later := S.laterTagged H (tables w s) L first trees N n) (x := (w, s)) (modes := M) (part := G) (Valid := Valid) (IsVerdict := IsVerdict)
    (right := fun m => S.IsRight m.1 w.1 s.1) (Opens := A.Opens H (((tables w s).named N).tagged n) (w, s)) Spun.onCopies (fun _ => checks _) (fun _ => opens _) valid (fun m p o v _ => verdict m p o v) k
  exact this
omit made in
attribute [local irreducible] ZeroKnowledgeBy in
theorem hidesAt {tails' ε} (hopes : (S.after H L).hopeful S.atLink.toPair certs tails') (rare : up tails.count ≤ ε ∧ up tails'.count ≤ ε) {budget : LinkBudget} (room : budget.links * L.opens ≤ H.spare) (F' : S.FormedOnce) (small : S.slots ≤ 2 ^ 24) (frames first₀ count q) :
    let trees := max S.forest S.atLink.forest
    ZeroKnowledgeBy ((innerAt S H x L trees n first₀ frames W₀).within budget) ((running (.behind ((S.named x).makeOnce frames) (providerAt S H x L trees n first tables model)) budget w s).trimming (firstSlots 1))
      (trimmedLeak (Option.map (·.take 1)) (leakWithLinks fun batch => S.tells (tables w s) (w, s) ⟨batch.mode.1, batch.members⟩)) (Limits.withLinks ⟨(W₀.admits ·.1), count, q, q⟩)
      (S.linkError H ε budget count (q + 2 ^ 42) + 1 / 2 ^ 250 + q * ((count * 2 ^ 24 : ℕ) * (1 / 256 ^ 32))) := by
  intro trees
  have k := Sealed.hides ((Spun.formedOnceNamed x F').few_make frames).queryBound fun made => Spun.linkedFrom first (stamped S x made) n first₀ c h own F free links hopes rare room (2 ^ 42) count q q
  exact Mix.firstSlots (U := Spun.dressedTypes (S.tagged 0) H) (fun made => S.dressedTagged H W₀ first₀ trees (stamped S x made) n) (fun made => S.laterTagged H W₀ L first₀ trees (stamped S x made) n) budget 1 (fun _ _ => small)
    ((Mix.hides (Mix.real_within _ budget) (Mix.ideal_within _ budget) k).underRule endRule_rare)
omit c h own F free links
theorem sums [Lifetime] {links hashes : ℕ} (few : links ≤ 2 ^ 15) (m : hashes = 2 ^ 48 ∨ hashes = 2 ^ 51) : let most := Indexed.Proof.most
    linkBound links turns (most + 2 ^ 42) hashes + 1 / 2 ^ 250 + most * ((turns * 2 ^ 24 : ℕ) * (1 / 256 ^ 32)) + 1 / 2 ^ 250 + 1 / 2 ^ 250 ≤ Lifetime.error (25 * 2 ^ 47) := by
  obtain rfl | rfl := m <;> (simp only [linkBound, Indexed.Proof.most]; grw [few]; over_turns)
end Proof
end KL.Keyed.Once
