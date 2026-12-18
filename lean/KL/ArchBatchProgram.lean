-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/ArchBatchProgram.lean: a client's check in a batch is the verifier of KL/ArchTop, in the notion of KL/ArchNotion; with BLAKE2b for the oracle it answers as klv pair.
Limits. The ties are of steps 3, 5 and 7, on the indexer's seals and a well-formed request, as in KL/ArchTop and KL/ArchRequestTies. Under a root it goes through step 7 under seals. No program is tied to step 6 for batches, nor compares the shared parts of two clients. -/
import KL.ArchBatchTies
import KL.ArchTop
noncomputable section
open scoped ENNReal Classical
namespace CommitAndProve.Architecture
variable {lam blocks : ℕ} {Key Request : Type} {Data : Part blocks → Type}
/-- **The same steps 3, 5 and 7**, and the same openings. -/
def Argument.SameChecks (A B : Argument lam Key Data Request) : Prop :=
  ((A.CommitKey = B.CommitKey ∧ A.KeyName = B.KeyName ∧ A.Coins = B.Coins) ∧ A.ProverKey = B.ProverKey ∧ A.VerifierKey = B.VerifierKey ∧ A.Commitment = B.Commitment ∧ A.CommitProof = B.CommitProof ∧ A.Proof = B.Proof) ∧
    A.index ≍ B.index ∧ A.name ≍ B.name ∧ A.named ≍ B.named ∧ A.opens ≍ B.opens ∧ A.verifyCommit ≍ B.verifyCommit ∧ A.verify ≍ B.verify
theorem Argument.SameChecks.accepts {A B : Argument lam Key Data Request} (k : A.SameChecks B) {f keys'} (gives : B.index.run f = .pure (some keys')) : ∃ keys, A.index.run f = .pure (some keys) ∧
    ∀ key cm π x proof cm' π' proof', cm ≍ cm' → π ≍ π' → proof ≍ proof' → A.accepts (keys.2 key).2 cm π x proof = B.accepts (keys'.2 key).2 cm' π' x proof' := by
  cases A; cases B; dsimp only [SameChecks] at k
  obtain ⟨⟨⟨rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl⟩, ⟨⟩, ⟨⟩, ⟨⟩, ⟨⟩, ⟨⟩, ⟨⟩⟩ := k
  exact ⟨keys', gives, by rintro _ _ _ _ _ _ _ _ ⟨⟩ ⟨⟩ ⟨⟩; rfl⟩
theorem FromKeyed.sameChecks {M S Group : Type} {A B : Preprocessing.Argument lam Key M S Request} {L : Preprocessing.LinkingByKey A Group} {L' : Preprocessing.LinkingByKey B Group} {group : Key → Group} {budget budget'} :
    (A.ModelKey = B.ModelKey ∧ A.SafeguardsKey = B.SafeguardsKey ∧ A.ProverKey = B.ProverKey ∧ A.VerifierKey = B.VerifierKey ∧ A.ModelCoins = B.ModelCoins ∧ A.SafeguardsCoins = B.SafeguardsCoins) →
    (A.Commitment = B.Commitment ∧ A.CommitProof = B.CommitProof ∧ A.Proof = B.Proof ∧ L.Link = L'.Link ∧ L.LinkProof = L'.LinkProof) → (A.index ≍ B.index ∧ A.opensModel ≍ B.opensModel ∧ A.opensSafeguards ≍ B.opensSafeguards) →
    (A.verifyModel ≍ B.verifyModel ∧ A.verifySafeguards ≍ B.verifySafeguards ∧ A.verify ≍ B.verify) → L.verifyLink ≍ L'.verifyLink → L.verifyOn ≍ L'.verifyOn →
    ((links group budget L).argument group).SameChecks ((links group budget' L').argument group) := by
  cases A; cases B; cases L; cases L'; dsimp only
  rintro ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl, rfl⟩ ⟨⟨⟩, ⟨⟩, ⟨⟩⟩ ⟨⟨⟩, ⟨⟩, ⟨⟩⟩ ⟨⟩ ⟨⟩
  exact ⟨⟨⟨rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl⟩, .rfl, .rfl, .rfl, .rfl, .rfl, heq_of_eq (by funext vk cm x π; rcases x with _ | x <;> rcases π with _ | ⟨_ | _, _⟩ <;> rfl)⟩
end CommitAndProve.Architecture
namespace KL.Arch.InBatches
open KL.Klv hiding turns Asked
open KL.Main KL.Hash KL.Final FlashProve FlashProve.Compiler VerifiableInference CommitAndProve.Architecture CommitAndProve.Architecture.FromKeyed
open CommitAndProve.Preprocessing (BatchedByKey)
open KL.Keyed.Top (cutAtHeads)
open Keyed.InOrder.OwnCounts (Order)
open Quick.Run (L)
/-- The shared part of a client's files, and its own part. -/
def sharedPart (proof : Keyed.Proof) : Keyed.InBatches.Shared := ⟨proof.names, proof.safeguardNames, proof.batch⟩
def ownPart (proof : Keyed.Proof) : Keyed.InBatches.Own := (proof.client, proof.evidence)
/-- The steps of one client with links, in the notion. -/
abbrev checked {Key W S Told Group : Type} (own : BatchedByKey 256 Key W S Request Told Group) (group : Key → Group) (N most : Group → ℕ) (turns : ℕ) := (links group (counts N most turns) own.linking).argument group
namespace Proof
theorem ofSame {Key W S Told} {own : BatchedByKey 256 Key W S Request Told Unit} {other : CommitAndProve.Preprocessing.Named 256 Key W S Request Unit} (k : Same own other) {N most turns} : let A := own.argument; let B := other.argument
    (A.ModelKey = B.ModelKey ∧ A.SafeguardsKey = B.SafeguardsKey ∧ A.ProverKey = B.ProverKey ∧ A.VerifierKey = B.VerifierKey ∧ A.ModelCoins = B.ModelCoins ∧ A.SafeguardsCoins = B.SafeguardsCoins) →
    own.linking.verifyLink ≍ other.linking.byKey.verifyLink → (checked own (fun _ => ()) (fun _ => N) (fun _ => most) turns).SameChecks (linkedOfOne other N most turns) := fun types link =>
  let ⟨⟨_, a⟩, ⟨b, c, d, _⟩, e, f, g, _, h⟩ := k; sameChecks types a ⟨b, c, d⟩ ⟨e, f, g⟩ link h
theorem ofSameByKey {Key W S Told Shown Group} {own : BatchedByKey 256 Key W S Request Told Group} {other : CommitAndProve.Preprocessing.NamedByKey 256 Key W S Request Shown Group} (k : SameByKey own other) {group N most turns} : let A := own.argument; let B := other.argument
    (A.ModelKey = B.ModelKey ∧ A.SafeguardsKey = B.SafeguardsKey ∧ A.ProverKey = B.ProverKey) → (A.ModelCoins = B.ModelCoins ∧ A.SafeguardsCoins = B.SafeguardsCoins) →
    (checked own group N most turns).SameChecks (linkedOf group N most turns other) := fun ⟨x, y, z⟩ coins =>
  let ⟨⟨_, v, a⟩, ⟨b, c, d, _⟩, e, f, g, h, i⟩ := k; sameChecks ⟨x, y, z, v, coins⟩ a ⟨b, c, d⟩ ⟨e, f, g⟩ h i
end Proof
variable [Lifetime] {copies : ℕ} {order : Order}
section
variable {seatings kept kept'}
theorem Proof.sharedChecks (other : Keyed.Joined.WithKeys.Provider copies seatings order kept') {pp : Keyed.OwnCounts.PublicParameters} (passes : pp.Passes copies) (placings : Shared.Placings copies) (placing) {N most turns} :
    (∀ provider : Keyed.InBatches.Joined.Provider copies order kept, (checked (Shared.keyed (Shared.fresh provider) placings passes) (·.1) N most turns).SameChecks (linkedOf (·.1) N most turns (Arch.Shared.keyed other passes placing))) ∧
    ∀ provider : Keyed.InBatches.Joined.WithKeys.Provider copies order kept, (checked (Shared.keyed (Shared.fromKeys provider) placings passes) (·.1) N most turns).SameChecks (linkedOf (·.1) N most turns (Arch.Shared.keyed other passes placing)) :=
  have k := sameVerifier_forSharedCommitments (kept := kept) other passes placings placing
  have e := congrArg (Proof.Parts · fun _ => Paths.Indexed Tag) (Proof.sameRuns (Arch.Shared.room (pp := pp)) (Keyed.InBatches.Joined.tried order))
  ⟨fun p => Proof.ofSameByKey (k.1 p) ⟨rfl, rfl, e⟩ ⟨rfl, rfl⟩, fun p => Proof.ofSameByKey (k.2 p) ⟨rfl, rfl, e⟩ ⟨rfl, rfl⟩⟩
end

/-! ## The program. The scheme's steps at parameters that pass are named, and a client's proof is that of shared part and own part. -/

attribute [local irreducible] blake2b
/-- **One key.** On the indexer's seals and a well-formed request, a client's answer on shared part and own part is that of klv pair. -/
theorem accepts_eq_program {pp} (passes : Keyed.Once.OneSetup.Passes pp) (providers placings planner) : let X := OneSetup.scheme providers placings planner
    let own := OneSetup.keyed passes.toPasses (providers pp passes.toPasses) (placings pp passes.toPasses); let B := checked own (fun _ => ()) (fun _ => pp.par.requests) (fun _ => pp.par.links) Lifetime.turns
    let made := (pp.files.sealing.make passes.toPasses.first).evaluate (endRule.on blake2b); let once := pp.files.outer.make.evaluate (endRule.on blake2b)
    ((X.links pp).argument (X.group pp) = B ∧ (X.batching pp).proof ≍ own.batching.proof) ∧ ∃ keys, B.index.run blake2b = .pure (some keys) ∧ ∀ sealed tag, pp.files.OnceTags (L sealed) tag →
      ∀ commitment blockCommitment bytes shared (links : Option (ByteArray × ByteArray)) asked veiled answer,
      OnRequests.Answer pp.files tag sealed (commitment, blockCommitment) bytes shared (links.map (·.1), links.map (·.2)) asked veiled answer → ∀ places ∈ pp.files.readPlaces bytes, L sealed = pp.files.outer.pack places made.sealed once →
      ∀ (i : ℕ) (x : Request) file opening, asked[i]? = some (x.given file opening) → pp.files.WellFormed x.text x.reply →
      let (model, block, link) := cutAtHeads pp.files commitment blockCommitment shared links; let files := proofWith shared file (L opening)
      (B.accepts (keys.2 ()).2 (two model.1 block.1) (two model.2 block.2) (some x) (.inr (link, own.batching.proof (places, sharedPart files) (ownPart files)))).run blake2b = PMF.pure (answer.1.getD i false) := by
  intro X own B
  obtain ⟨rules⟩ := Keyed.Once.OneSetup.notEmpty.1; obtain ⟨other, -⟩ := (Top.placingsExist (copies := 0)).1 Arch.OneSetup.alone
  obtain ⟨-, keys', a, b⟩ := Steps.accepts_eq_program passes planner rules other
  have same : B.SameChecks (linkedOfOne (Arch.OneSetup.keyed (rules pp passes.toPasses) (other pp passes.toPasses)) pp.par.requests pp.par.links Lifetime.turns) := Proof.ofSame (sameVerifier.1 ..) ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ .rfl
  obtain ⟨keys, c, d⟩ := same.accepts a
  have e : OneSetup.named providers placings pp = own := dif_pos passes
  refine ⟨⟨congrArg (checked · _ _ _ _) e, ?_⟩, keys, c, fun sealed tag t cm cm' bytes shared links asked veiled answer k places read packed i x file opening asks fit => ?_⟩
  · show (OneSetup.named providers placings pp).batching.proof ≍ _; rw [e]
  let Link := (Bytes × Bytes) × Bytes × Bytes
  have d' (c c' : Keyed.Sealed) (m m' : Bytes) (link : Option Link) (x) (π : Keyed.Proof) := d () (two c c') (two m m') x (.inr (link, own.batching.proof (places, sharedPart π) (ownPart π))) (two c c') (two m m') (.inr (link, places, π))
    (.refl (two c c' : _ → Keyed.Sealed)) (.refl (two m m' : _ → Bytes)) (.refl (.inr (link, places, π) : Link ⊕ Option Link × pp.files.Places × Keyed.Proof))
  exact (congrArg (·.run blake2b) (d' ..)).trans (b sealed tag t cm cm' bytes shared links asked veiled answer k places read packed i x file opening asks fit)
/-- **Rooms**, under the key of the batch's room. -/
theorem accepts_eq_program_forRooms {pp} (passes : Keyed.Once.Rooms.Passes pp) (providers placings planner) : let X := Rooms.scheme providers placings planner
    let own := Rooms.keyed passes.toPasses (providers pp passes.toPasses) (placings pp passes.toPasses); let B := checked own (fun _ => ()) (fun _ => pp.par.requests) (fun _ => pp.par.links) Lifetime.turns
    let once := passes.rooms.outer.make.evaluate (endRule.on blake2b)
    ((X.links pp).argument (X.group pp) = B ∧ (X.batching pp).proof ≍ own.batching.proof) ∧ ∃ keys, B.index.run blake2b = .pure (some keys) ∧ ∀ room : pp.Room, let files := pp.room room; ∃ first, let made := (files.sealing.make first).evaluate (endRule.on blake2b)
      ∀ sealed tag, files.OnceTags (L sealed) tag → ∀ commitment blockCommitment bytes shared (links : Option (ByteArray × ByteArray)) asked veiled answer,
      OnRequests.Answer files tag sealed (commitment, blockCommitment) bytes shared (links.map (·.1), links.map (·.2)) asked veiled answer → ∀ places ∈ files.readPlaces bytes, L sealed = passes.rooms.outer.pack ⟨room, places⟩ made.sealed once →
      ∀ (i : ℕ) (x : Request) file opening, asked[i]? = some (x.given file opening) → files.WellFormed x.text x.reply →
      let (model, block, link) := cutAtHeads files commitment blockCommitment shared links; let proof := proofWith shared file (L opening)
      (B.accepts (keys.2 room).2 (two model.1 block.1) (two model.2 block.2) (some x) (.inr (link, own.batching.proof (⟨room, places⟩, sharedPart proof) (ownPart proof)))).run blake2b = PMF.pure (answer.1.getD i false) := by
  intro X own B
  obtain ⟨rule⟩ := Keyed.Once.Rooms.notEmpty.1; obtain ⟨other, -⟩ := (Top.placingsExist (copies := 0)).2.1 Arch.Rooms.alone
  obtain ⟨-, keys', a, b⟩ := Steps.accepts_eq_program_forRooms passes planner rule other
  have same : B.SameChecks (linkedOfOne (Arch.Rooms.keyed (rule pp passes.toPasses) (other pp passes.toPasses)) pp.par.requests pp.par.links Lifetime.turns) := Proof.ofSame (sameVerifier.2 ..) ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ .rfl
  obtain ⟨keys, c, d⟩ := same.accepts a
  have e : Rooms.named providers placings pp = own := dif_pos passes
  refine ⟨⟨congrArg (checked · _ _ _ _) e, ?_⟩, keys, c, fun room => (b room).imp fun _ b sealed tag t cm cm' bytes shared links asked veiled answer k places read packed i x file opening asks fit =>
    (congrArg (·.run blake2b) (d _ _ _ _ _ _ _ _ .rfl .rfl .rfl)).trans (b sealed tag t cm cm' bytes shared links asked veiled answer k places read packed i x file opening asks fit)⟩
  show (Rooms.named providers placings pp).batching.proof ≍ _; rw [e]
/-- **Any keys.** The shared part brings tag and seal. -/
theorem accepts_eq_program_forAnyKeys {pp} (passes : Keyed.Once.Any.Passes pp) (providers placings planner) : let X := Any.scheme providers placings planner
    let own := Any.keyed passes.toPasses (providers pp passes.toPasses) (placings pp passes.toPasses); let B := checked own (fun _ => ()) (fun _ => pp.par.requests) (fun _ => pp.par.links) Lifetime.turns
    let once := passes.keys.outer.make.evaluate (endRule.on blake2b)
    ((X.links pp).argument (X.group pp) = B ∧ (X.batching pp).proof ≍ own.batching.proof) ∧ ∃ keys, B.index.run blake2b = .pure (some keys) ∧ ∀ (key name : pp.Name) (seal' : Bytes), seal'.length = (pp.publicFiles name).kernel.ownLength →
      ∀ tag sealed commitment blockCommitment bytes shared (links : Option (ByteArray × ByteArray)) asked veiled answer,
      OnRequests.Answer (pp.publicFiles name) tag sealed (commitment, blockCommitment) bytes shared (links.map (·.1), links.map (·.2)) asked veiled answer → ∀ places ∈ (pp.publicFiles name).readPlaces bytes,
      L sealed = passes.keys.outer.pack ⟨name, places⟩ seal' once → ∀ (i : ℕ) (x : Request) file opening, asked[i]? = some (x.given file opening) → (pp.publicFiles name).WellFormed x.text x.reply →
      let (model, block, link) := cutAtHeads (pp.publicFiles name) commitment blockCommitment shared links; let proof := proofWith shared file (L opening)
      (B.accepts (keys.2 key).2 (two model.1 block.1) (two model.2 block.2) (some x) (.inr (link, own.batching.proof (⟨name, places⟩, (tag, seal'), sharedPart proof) (ownPart proof)))).run blake2b =
        PMF.pure (decide (name = key ∧ answer.1.getD i false = true)) := by
  intro X own B
  obtain ⟨rule⟩ := Keyed.Any.rulesExist; obtain ⟨other, -⟩ := (Top.placingsExist (copies := 0)).2.2.1 Arch.Any.alone
  obtain ⟨below, z, b⟩ := Top.acceptsAll_eq_program_forAnyKeys passes (rule pp passes.toPasses) (other pp passes.toPasses)
  obtain ⟨keys', a, a'⟩ := linkedOfOne_accepts pp.par.requests pp.par.links Lifetime.turns z
  have same : B.SameChecks (linkedOfOne (Arch.Any.keyed (rule pp passes.toPasses) (other pp passes.toPasses)) pp.par.requests pp.par.links Lifetime.turns) := Proof.ofSame (sameVerifier_forAnyKeys ..) ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ .rfl
  obtain ⟨keys, c, d⟩ := same.accepts a
  have e : Any.named providers placings pp = own := dif_pos passes
  refine ⟨⟨congrArg (checked · _ _ _ _) e, ?_⟩, keys, c, fun key name s long tag sealed cm cm' bytes shared links asked veiled answer k places read packed i x file opening asks fit =>
    (congrArg (·.run blake2b) ((d _ _ _ _ _ _ _ _ .rfl .rfl .rfl).trans (a' ..))).trans (b key name s long tag sealed cm cm' bytes shared links asked veiled answer k places read packed i x file opening asks fit)⟩
  show (Any.named providers placings pp).batching.proof ≍ _; rw [e]
open Keyed.Kits.Outers.Own (only) in
/-- **Shared commitments.** Given the files of the key's kit alone, on the indexer's seals for the room that the bit names. -/
theorem accepts_eq_program_forSharedCommitments {kept} (provider : Keyed.InBatches.Joined.Provider copies order kept) {pp} (passes : Keyed.InOrder.OwnCounts.Passes copies order pp) (placings planner) :
    let X := Shared.scheme order (Shared.fresh provider) placings kept planner; let P := passes.once; let once kit := ((pp.kit kit).room 0).outer.make.evaluate (endRule.on blake2b)
    let own := Shared.keyed (Shared.fresh provider) placings P; let B := checked own (·.1) (fun kit => (pp.kit kit).par.requests) (fun kit => (pp.kit kit).par.links) pp.par.turns
    ((X.links pp).argument (X.group pp) = B ∧ (X.batching pp).proof ≍ own.batching.proof) ∧ ∃ keys, B.index.run blake2b = .pure (some keys) ∧ ∃ first : ∀ kit room, ((pp.kit kit).room room).Places, ∀ kit (mode : (pp.kit kit).Mode) (bit : Bool),
      let ran := if bit then order pp kit mode else mode; let files := (pp.kit kit).room ran.1; let made := (files.sealing.make (first kit ran.1)).evaluate (endRule.on blake2b)
      ∀ sealed tag, files.OnceTags (L sealed) tag → ∀ (c c' : List Commitment) bytes shared (links : Option (ByteArray × ByteArray)) asked veiled answer,
      OnRequests.Answer files tag sealed (c.headD default, c'.getD (pp.guardOf kit) default) bytes shared (links.map (·.1), links.map (·.2)) asked veiled answer → files.readPlaces bytes = some ran.2 →
      L sealed = (P.each kit).rooms.outer.pack ran made.sealed (once kit) →
      ∀ (i : ℕ) (x : Request) file opening, asked[i]? = some (x.given file opening) → files.WellFormed x.text x.reply →
      let link := (cutAtHeads ((pp.kit kit).room 0) default default shared links).2.2; let only := only (K := Keyed.Beside.tagged P.beside) (α := Bytes) kit; let proof := proofWith shared file (L opening)
      (B.accepts (keys.2 ⟨kit, mode.1⟩).2 (two c c') (two (only (L shared.weights)) (only (L shared.guardWeights))) (some x)
          (.inr (link, own.batching.proof (⟨kit, mode⟩, bit, (L shared.weights, L shared.guardWeights), sharedPart proof) (ownPart proof)))).run blake2b = PMF.pure (answer.1.getD i false) := by
  intro X P once own B
  obtain ⟨_, ⟨runs⟩, -⟩ := Keyed.AsRun.Kits.notEmpty (copies := copies); obtain ⟨plans⟩ := Keyed.AsRun.Kits.WithKeys.notEmpty (copies := copies); obtain ⟨other, -⟩ := (Top.placingsExist (copies := copies)).2.2.2.2.1
  let single := Keyed.Joined.WithKeys.keepingAll order runs plans
  obtain ⟨-, keys', a, first, b⟩ := Steps.accepts_eq_program_forSharedCommitments single passes planner other fun _ _ _ _ _ => false
  have same : B.SameChecks (linkedOf (·.1) (fun kit => (pp.kit kit).par.requests) (fun kit => (pp.kit kit).par.links) pp.par.turns (Arch.Shared.keyed single P (other pp P))) := (Proof.sharedChecks single P placings (other pp P)).1 provider
  obtain ⟨keys, c, d⟩ := same.accepts a
  have e : Shared.named order (Shared.fresh provider) placings pp = own := dif_pos passes
  refine ⟨⟨congrArg (checked · _ _ _ _) e, ?_⟩, keys, c, first, fun kit mode bit sealed tag t c c' bytes shared links asked veiled answer k read packed i x file opening asks fit => ?_⟩
  · show (Shared.named order (Shared.fresh provider) placings pp).batching.proof ≍ _; rw [e]
  let Link := (Bytes × Bytes) × Bytes × Bytes
  have d' (m m' : pp.Kit → Option Bytes) (link : Option Link) (x u) (π : Keyed.Proof) := d ⟨kit, mode.1⟩ (two c c') (two m m') x (.inr (link, own.batching.proof (⟨kit, mode⟩, bit, u, sharedPart π) (ownPart π))) (two c c') (two m m') (.inr (link, ⟨kit, mode⟩, bit, u, π))
    (.refl (two c c' : _ → List Commitment)) (.refl (two m m' : _ → pp.Kit → Option Bytes)) (.refl (.inr (link, ⟨kit, mode⟩, bit, u, π) : Link ⊕ Option Link × pp.Place × Bool × (Bytes × Bytes) × Keyed.Proof))
  exact (congrArg (·.run blake2b) (d' ..)).trans (b kit mode bit sealed tag t c c' bytes shared links asked veiled answer k read packed i x file opening asks fit)
open Keyed.Kits.Outers.Own (only) in
open Keyed.Kits.Root (KitFiles) in
/-- **Under a pinned root.** On one kit's files alone, a client's answer is the test of place and request, and step 7 under the indexer's seals at the places that the bit names. That step is the twin's check and klv pair: Top.underSeals_eq_program_underAPinnedRoot. -/
theorem accepts_eq_underSeals_underAPinnedRoot {kept} (provider : Keyed.InBatches.UnderRoot.Provider copies order kept) {pp} (passes : Keyed.Joined.UnderRoot.Passes copies order pp) (placings planner) :
    let X := Rooted.scheme provider placings planner; let P := passes.once; let rooms kit := (P.each kit).rooms; let once kit := (rooms kit).outer.make.evaluate (endRule.on blake2b)
    let own := Rooted.keyed provider placings P; let B := checked own (·.1) (fun kit => (pp.kits.kit kit).par.requests) (fun kit => (pp.kits.kit kit).par.links) pp.par.turns
    ((X.links pp).argument (X.group pp) = B ∧ (X.batching pp).proof ≍ own.batching.proof) ∧ ∃ keys, B.index.run blake2b = .pure (some keys) ∧ ∀ (asked : pp.kits.Place) (x : Request) (bit : Bool),
      let ran := CommitAndProve.Preprocessing.ranAt order.key (asked, x.score) bit; let kit := ran.1.1
      ∃ first, let made := (((pp.kits.kit kit).room ran.1.2.1).sealing.make first).evaluate (endRule.on blake2b)
      ∀ (key : Arch.Shared.Room pp.kits) (root masters : List Commitment) (part : KitFiles) (file : Bytes) (link : Option Keyed.Proof.Sound.Link) (proof : Keyed.Proof), let only := only (K := Keyed.Beside.tagged P.tree.beside) (α := KitFiles) kit
      (B.accepts (keys.2 key).2 (two root masters) (two (only part) (only { part with file })) (some x) (.inr (link.map (·, ()), own.batching.proof (asked, bit, (part, file), sharedPart proof) (ownPart proof)))).run blake2b =
        if Arch.Shared.room asked = key ∧ ((pp.kits.kit key.1).room key.2).allows x.text then
          (Keyed.OwnRoot.underSeals P root masters (((made.tag, (rooms kit).outer.pack ran.1.2 made.sealed (once kit)), Final.stampsOf (once kit) false), ran, (part, file), link, x.below, proof)).run blake2b else .pure false := by
  intro X P rooms once own B
  obtain ⟨_, runs, -⟩ := Keyed.Joined.UnderRoot.notEmpty (copies := copies); obtain ⟨plans⟩ := Keyed.Joined.UnderRoot.WithKeys.notEmpty (copies := copies); obtain ⟨other, -⟩ := (Top.placingsExist (copies := copies)).2.2.2.2.2
  let single := Keyed.Joined.UnderRoot.WithKeys.keepingAll order runs plans
  obtain ⟨-, below, z, b⟩ := Top.acceptsAll_eq_underSeals_underAPinnedRoot single passes other
  obtain ⟨keys', a, a'⟩ := linkedOf_accepts (X := Arch.Rooted.keyed single passes.once (other pp passes.once)) (f := blake2b) (keys := below) (fun ρ : Arch.Shared.Room pp.kits => ρ.1) (fun kit => (pp.kits.kit kit).par.requests) (fun kit => (pp.kits.kit kit).par.links) pp.par.turns (by exact z)
  have same : B.SameChecks (linkedOf (·.1) (fun kit => (pp.kits.kit kit).par.requests) (fun kit => (pp.kits.kit kit).par.links) pp.par.turns (Arch.Rooted.keyed single P (other pp P))) :=
    Proof.ofSameByKey (sameVerifier_underAPinnedRoot single P placings _ provider) ⟨rfl, rfl, congrArg (Proof.Parts · fun _ => Paths.Indexed Tag) (Proof.sameRuns (Arch.Shared.room (pp := pp.kits)) (Keyed.InBatches.Joined.tried order))⟩ ⟨rfl, rfl⟩
  obtain ⟨keys, c, d⟩ := same.accepts a
  have e : Rooted.named provider placings pp = own := dif_pos passes
  refine ⟨⟨congrArg (checked · _ _ _ _) e, ?_⟩, keys, c, fun asked x bit => (b asked x bit).imp fun _ b key root masters part file link π => ?_⟩
  · show (Rooted.named provider placings pp).batching.proof ≍ _; rw [e]
  let Link := Keyed.Proof.Sound.Link × Unit
  have d' (m m' : pp.kits.Kit → Option KitFiles) (link : Option Link) := d key (two root masters) (two m m') (some x) (.inr (link, own.batching.proof (asked, bit, (part, file), sharedPart π) (ownPart π))) (two root masters) (two m m') (.inr (link, asked, bit, (part, file), π))
    (.refl (two root masters : _ → List Commitment)) (.refl (two m m' : _ → pp.kits.Kit → Option KitFiles)) (.refl (.inr (link, asked, bit, (part, file), π) : Link ⊕ Option Link × pp.kits.Place × Bool × (KitFiles × Bytes) × Keyed.Proof))
  exact (congrArg (·.run blake2b) ((d' ..).trans (a' ..))).trans (b key root masters part file link π)
end KL.Arch.InBatches
