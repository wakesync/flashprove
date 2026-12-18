-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/RequestRootDigests.lean: the game on digests under a pinned root, on requests with bits. After KL/RequestDigests and KL/KeyedRootJoinedTop. -/
import KL.RequestDigests
import KL.KeyedRootJoinedTop
noncomputable section
namespace KL.Keyed
open KL.Klv hiding turns
open KL.Final FlashProve FlashProve.Compiler VerifiableInference Paths
open scoped ENNReal Classical
namespace Tree
variable (T : Tree)
/-- The request holds in this room at all weights of the kit with the tensors of the root's rows. -/
def RightRequest (c : Commitment × (Fin T.guards → Commitment)) (log : QueryLog) (kit) (room : (T.beside.sets kit).Room) (request : OnRequest.Request) : Prop := let rooms := T.beside.sets kit
  ∃ rows ∈ T.extractor c.1 log, ∃ safeguard ∈ rooms.safeguardExtractor (c.2 (T.guardOf kit)) log, ∀ weights, T.under.Of kit rows.1.1 weights → (rooms.setup room).Holds (weights.at room) (safeguard.at room) request
/-- **What a cheater wins**, at the digests of the root and of the masters, with one kit's digest and twin: a commit proof passes and nothing is extracted, or the twin passes and the verifier accepts a request that isn't right. -/
def WrongRequest (h : Hash) (c : Commitment × (Fin T.guards → Commitment)) (log : QueryLog) :
    (Σ kit, Kits.Root.Tie (Beside.outers T.beside) × (((Bool → Paths.Indexed Tag) × Bool × Bytes) ⊕ OnRequest.Request × (T.beside.sets kit).KeyedProof × Bytes)) → Prop
  | ⟨kit, tie, .inl once⟩ => T.WrongOnDigests h c log ⟨kit, tie, .inl once⟩
  | ⟨kit, tie, .inr (request, proof, opening)⟩ => let rooms := T.beside.sets kit
    ((T.under.twinOnce kit c.1 tie.1 tie.2).evaluate h = true ∧ Check.at h (rooms.outer.verifyRequest (fun m => (rooms.setup m.1).allows) (tie.1, c.2 (T.guardOf kit)) request proof opening) = some ()) ∧
      ¬T.RightRequest c log kit proof.1.1.1 request
variable {T}
theorem wrongRequest {P} {pre : DeterministicOracleAlgorithm P} {ε} (k : OnDigests pre T.WrongOnDigests ε) : OnDigests pre T.WrongRequest ε := by
  let J := T.beside; let Y := Beside.outers J
  refine k.via (fun x => ⟨x.1, x.2.1, x.2.2.map id fun y => (y.1.prompt, y.1.reply, y.2.1, [y.2.2])⟩) (fun h c log x => ?_) (β := Bool × Option Unit × Option Unit)
    (fun c => fun | ⟨kit, t, .inl (z, false, f)⟩ => do pure (← T.under.twinOnce kit c.1 t.1 t.2, ← (Beside.onceTakes J kit z).run, ← (Paths.Once.perhaps ((Y.outer kit).keys z).1 ((Beside.tagged J).modes kit).model ((Beside.tagged J).modes kit).randomString t.1 (some f)).run)
                  | ⟨kit, _, .inl (z, true, f)⟩ => do pure (true, ← (Beside.onceTakes J kit z).run, ← (Paths.Once.perhaps ((Y.outer kit).keys z).2 ((Beside.tagged J).part kit) ((Beside.tagged J).modes kit).randomString (c.2 (T.guardOf kit)) (some f)).run)
                  | ⟨kit, t, .inr (r, π, y)⟩ => do pure (← T.under.twinOnce kit c.1 t.1 t.2, ← ((J.sets kit).outer.verifyRequest (fun m => ((J.sets kit).setup m.1).allows) (t.1, c.2 (T.guardOf kit)) r π y).run, none))
    (fun c log => fun | ⟨_, _, .inl (_, false, _)⟩, u => u.1 = true ∧ (u.2.1 = some () ∧ u.2.2 = some ()) ∧ T.extractor c.1 log = none
                      | ⟨kit, _, .inl (_, true, _)⟩, u => (u.2.1 = some () ∧ u.2.2 = some ()) ∧ (J.sets kit).safeguardExtractor (c.2 (T.guardOf kit)) log = none
                      | ⟨kit, _, .inr (r, π, _)⟩, u => (u.1 = true ∧ u.2.1 = some ()) ∧ ¬T.RightRequest c log kit π.1.1.1 r) fun h c log x => ?_
  · obtain ⟨kit, t, x | ⟨r, π, y⟩⟩ := x; · exact id
    rintro ⟨⟨tied, yes⟩, no⟩
    obtain ⟨⟨a, b⟩, u, v⟩ := (Outer.verify_iff ..).1 yes
    exact ⟨tied, ⟨b, u⟩, fun ⟨x, i, g, j, s, t⟩ => no ⟨x, i, g, j, fun w of =>
      ⟨a, s w of, t _ ((congrArg (fun x : Check (List (ℕ × ℕ)) => (Check.at h x).bind _) (Outer.readSome_shared ..)).trans ((Outer.committed_iff ..).1 v)) w of⟩⟩⟩
  obtain ⟨kit, _, ⟨_, _ | _, _⟩ | ⟨_, _, _⟩⟩ := x <;> simp only [evaluate_bind, evaluate_pure] <;> rfl
end Tree
namespace Joined.UnderRoot
open OwnRoot (PublicParameters TwinPasses)
open Keyed.UnderRoot.Pinned (rootError)
variable [Lifetime] {copies : ℕ} {order} {pp : PublicParameters} (passes : Passes copies order pp)
/-- **The game on digests.** After the indexers the cheater names the root's digest and those of the safeguards. It then names a kit and brings its digest of the weights, twin, files, links, tags and seals. -/
theorem soundOnDigests_onRequests : let T := passes.once.tree
    OnDigests (Keyed.Once.both (Beside.index T.beside (Beside.roomOf pp.kits.key)) (Beside.outers T.beside).make) T.WrongRequest rootError := Tree.wrongRequest (soundOnDigests passes)
attribute [local irreducible] blake2b PublicFiles.outer Rooms.outer in
/-- **A yes of the Lean verifier, beside a twin that passes, lies in this game**: the request is right, or the files win at BLAKE2b. -/
theorem yes_isInTheGame_onRequests (c : Commitment × (Fin pp.guards → Commitment)) (kit : pp.kits.Kit) (room) {own bond stamp places tag sealed files request opening} (tied : TwinPasses passes.once kit c.1 own bond stamp)
    (yes : verifies ((pp.kits.kit kit).room room) (own, c.2 (pp.guardOf kit)) request ((places, tag), sealed, files) opening) (log) : let T := passes.once.tree
    T.RightRequest c log kit room request ∨ T.WrongRequest (endRule.on blake2b) c log ⟨kit, (own, bond, stamp), .inr (request, ((⟨room, places⟩, tag), sealed, files), opening)⟩ := by
  refine (em _).imp_right fun no => ⟨⟨(OwnRoot.Proof.twin_iff passes.once).2 tied, ?_⟩, no⟩
  have e := Rooms.OnRequests.verify_eq_room (passes.once.tree.beside.sets kit) (passes.once.formed.2.1 kit) (own, c.2 (pp.guardOf kit)) request ((⟨room, places⟩, tag), sealed, files) opening
  exact (Outer.verifier_iff _ _ _ _ request (_, opening)).1 ((evaluate_underRule ..).symm.trans ((congrArg (DeterministicOracleAlgorithm.evaluate blake2b) e).trans yes))
open Keyed.Top (cutAtHeads proofOfFiles) in
open Keyed.Kits.Outers.Own (modelDigest masterDigest) in
open Quick.Run (L) in
open Keyed.Proof.Sound in
attribute [local irreducible] blake2b in
/-- **Step 7 under any seals**, on a well-formed request with an allowed score, its bits and their opening, says yes just if the twin passes and the Lean verifier accepts at the brought digest. Nothing is asked of other kits. -/
theorem underSeals_onRequests (kit : pp.kits.Kit) (room) (root masters : List Commitment) (tag sealed own shared) (links : Option (ByteArray × ByteArray)) (places) (scoreClass : Fin 42) (words reply file bits opening bond stamp) :
    let files := (pp.kits.kit kit).room room; let told := masterDigest (K := Beside.tagged passes.once.tree.beside) masters (pp.guardOf kit)
    files.WellFormed (scoreClass :: words) reply → files.allows (scoreClass :: words) →
    (OwnRoot.underSeals passes.once root masters (((tag, sealed), stamp), (⟨kit, room, places⟩, scoreClass), (⟨own, L shared.weights, bond⟩, L shared.guardWeights), (cutAtHeads ((pp.kits.kit kit).room 0) own own shared links).2.2,
        ⟨words, reply, some bits⟩, { proofOfFiles shared file with evidence := [opening] })).run blake2b = PMF.pure (decide (TwinPasses passes.once kit (modelDigest root) own bond stamp ∧
      verifies files (own, told) ⟨scoreClass :: words, reply, bits⟩ ((places, tag), sealed, shared.files told file, Links.files (links.map (·.1), links.map (·.2))) opening)) := by
  intro files told fit allowed
  let T := passes.once.tree; have formed := passes.once.formed.2.1 kit
  refine (run_decides ..).trans (congrArg PMF.pure (Bool.eq_iff_iff.2 (isSome_unit.trans (.trans ?_ decide_eq_true_iff.symm))))
  refine (Kits.Root.Steps.underSeals_iff (K := Beside.tagged T.beside) (Y := Beside.outers T.beside) (fun _ => rfl)).trans (and_congr (OwnRoot.Proof.twin_iff passes.once) ?_)
  let cuts := cutAtHeads ((T.beside.sets kit).setup 0) own told shared links
  refine (Keyed.Once.Kits.Proof.joined_iff formed).trans (.trans (and_iff_right_of_imp (Keyed.Once.Kits.Proof.cut_ofAccepts formed (rfl : (cuts.1, cuts.2.1, cuts.2.2) = cuts))) ?_)
  have e : whole cuts.1 cuts.2.1 { proofOfFiles shared file with evidence := [opening] } = shared.files told file := by simp only [whole, cuts, cutAtHeads, cut, List.take_append_drop]; rfl
  have e' : linkFiles cuts.2.2 = Links.files (links.map (·.1), links.map (·.2)) := by cases links <;> simp [linkFiles, cuts, cutAtHeads, Links.files]
  refine (and_iff_right allowed).symm.trans ((Once.onceAccepts_iff files places tag sealed scoreClass cuts.1 cuts.2.1 cuts.2.2 words reply bits _ opening rfl).trans ?_)
  rw [e, e']; exact and_iff_right fit
/-- **What is right in the room that ran is right in the room asked**, but for the test of score and temperature, which is that of the room that ran. -/
theorem rightWhereAsked_onRequests {c log kit} (asked : (pp.kits.kit kit).Mode) (bit : Bool) {request} : let ran := if bit then order pp.kits kit asked else asked; let T := passes.once.tree
    ((T.beside.sets kit).setup asked.1).allows request.prompt → T.RightRequest c log kit ran.1 request → T.RightRequest c log kit asked.1 request := by
  cases bit; · exact fun _ => id
  intro ran T allowed ⟨w, u, g, v, right⟩
  have k := Final.Rooms.sameTerms_sameClaims (rooms := passes.once.tree.beside.sets kit) (i := ran.1) (j := asked.1) ((passes.ordered kit).terms asked)
  exact ⟨w, u, g, v, fun y of => ⟨allowed, (k ..).1 (right y of).2.1, (k ..).2 _ _ (right y of).2.2⟩⟩
end Joined.UnderRoot
end KL.Keyed
