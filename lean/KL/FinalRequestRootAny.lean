-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalRequestRootAny.lean: requests with bits at sites under one root, where the provider picks all files, tags and seals, also the twin's. -/
import KL.FinalRequestAny
import KL.FinalRequestRoot
import KL.FinalRootAny
import KL.FinalOnceAnyRoots
noncomputable section
namespace KL.Final.OnRequests
open KL.Klv KL.Bridge KL.Bond FlashProve FlashProve.Compiler VerifiableInference OnRequest
open Final.Once (tie)
open scoped ENNReal Classical
variable {sites : ℕ} (watched : Finset (Fin sites))
/-- One vector for each site, in one layout, is of the told rows and makes all requests hold that these sites accepted.
If the root names its function, a pass of the rule on scores under files with one function is true of the rows, under whichever such files the gaps are read. -/
def HoldAtAnySites (found : Option Stacks) (told : Fin sites → Commitment) (queryLog : QueryLog) (accepted : (Σ _ : Fin sites, verifierOfAnyFiles.Key) → OnRequest.Request → Prop) : Prop :=
  (∃ chosen : Fin sites → Bytes × Rows, ∀ key request, accepted key request → key.1 ∈ watched → let picked : Picked := key.2.1
    ∃ rows ∈ found, ∃ weights, (picked.laidOut false weights.1 = chosen key.1 ∧ OfTheTold false rows picked weights.1) ∧ ∃ safeguard ∈ picked.safeguard (told key.1) queryLog, picked.files.Holds weights safeguard request) ∧
  ∀ (like : Picked) (record : Record), record.Passes → record.Backed (fun prompt reply => ∃ key bits, accepted key ⟨prompt, reply, bits⟩ ∧ key.1 ∈ watched ∧ OneFunction key.2.1.1.files like.files) →
    ∃ rows ∈ found, (rows.Named → record.Near fun line gap => ∃ picked : Picked, OneFunction picked.files like.files ∧ ∃ weights, OfTheTold false rows picked weights.1 ∧ picked.files.Gaps weights line gap)
namespace Proof
open Once.Brought
variable {watched}
theorem holdAtAnySites {found told log} {accepted : (Σ _ : Fin sites, verifierOfAnyFiles.Key) → _ → Prop} (m : ∀ x ∈ found, Final.Proof.Single x) (all : ∃ chosen : Fin sites → Bytes × Rows, ∀ key request, accepted key request → key.1 ∈ watched → let picked : Picked := key.2.1
    ∃ rows ∈ found, ∃ weights, (picked.laidOut false weights.1 = chosen key.1 ∧ OfTheTold false rows picked weights.1) ∧ ∃ safeguard ∈ picked.safeguard (told key.1) log, picked.files.Holds weights safeguard request) :
    HoldAtAnySites watched found told log accepted := ⟨all, fun like R yes backed => by
  obtain ⟨_, all⟩ := all; obtain ⟨_, _, _, _, heard, ok, -⟩ := Ruled.someLine yes backed; obtain ⟨x, found, -⟩ := all _ _ heard ok
  refine ⟨x, found, fun named => ?_⟩
  have := Ruled.near yes (at' := fun i : Σ p : {p : Picked // OneFunction p.files like.files}, {w : p.1.files.Weights // OfTheTold false x p.1 w.1} => ⟨i.1.1.setup, i.2.1⟩) backed fun p o ⟨v, _, heard, ok, same⟩ => by
    obtain ⟨_, u, w, ⟨-, of⟩, _, -, -, valid, -⟩ := all _ _ heard ok; cases Option.mem_unique u found
    exact ⟨⟨⟨⟨_, same⟩, w, of⟩, valid.1⟩, fun i fit => (Final.Proof.oneClaim _ _ (m _ found) named of i.2.2 (same.trans i.1.2.symm) ⟨valid.1, fit⟩).1 valid⟩
  simp only [Sigma.exists, Subtype.exists, exists_prop] at this; exact this⟩
theorem parts {K : Type} {k : K} {t a : Bool} {s : Prop} [Decidable s] {x : Option Unit} {y : Option (List (ℕ × ℕ))} {slot b} : t = true ∧ (a = true ∧ s) ∧ x = some () ∧ y.bind (·.lookup slot) = some b ↔
    a = true ∧ (t && x.isSome) = true ∧ some (k, (if s then some (if t then y.getD [] else []) else none).map (·.lookup slot)) = some (k, some (some b)) := by
  cases t <;> cases x <;> cases y <;> by_cases s <;> simp [*]
attribute [local irreducible] PublicFiles.outer
theorem atMember {h} (z : endRule.on h = h) (c r) (π : Once.bitCheckOfAnyFiles.ClientFiles) (y) : let M := member chair program (who π)
    (verifierOfAnyFiles.verify c r ⟨π.1, π.2, y⟩).evaluate h = true ↔ (tie π.1).evaluate h = true ∧ (π.1.1.files.allows r.prompt ∧ π.2.2.2.1.safeguardCommitment = c.2) ∧ Check.at h (M.client c.1 r.prompt r.reply π.2.2.2) = some () ∧
      (Check.at h (M.opened c π.2.2.2 [y])).bind (·.lookup (number ((π.2.2.2.1.client.drop 1).take 4))) = some r.bits := by
  simp only [evaluate_bind, evaluate_pure, Bool.and_eq_true]
  refine and_congr_right fun t => ?_
  rw [(checkedAt π t).1, (checkedAt π t).2.2]; unfold PublicFiles.requestVerifier; exact ruled_iff _ _ z ..
theorem atAnySite {variants : List Token → List (List Token)} (few : ∀ prompt, (variants prompt).length ≤ 42) (site : Fin sites) : (Verifier.atSites fun _ : Fin sites => verifierOfAnyFiles).Always variants
    (fun c l accepted => ∀ key q, accepted ⟨site, key⟩ q → HoldsUnder key.1.1 (·.weights (c.2 site).1 l) (·.safeguard (c.2 site).2 l) q) Keyed.errorForAnyFiles := by
  let U := Verifier.atSites fun _ : Fin sites => verifierOfAnyFiles
  let own (π : U.Proof) : Once.bitCheckOfAnyFiles.ClientFiles := ⟨π.2.1, π.2.2.1⟩
  let M (π : U.Proof) := member chair program (who (own π))
  let B : BitCheck (Fin sites → Ids) := ⟨U.Proof, U.Proof, List Bytes, U.Key × Option (Option ℕ), id, fun π => number (((own π).2.2.2.1.client.drop 1).take 4),
    fun c p o π => do pure ((← tie π.2.1) && (← ((M π).client (c.2 π.1).1 p o (own π).2.2.2).run).isSome),
    fun c π y => do let ok ← tie π.2.1; let r ← ((M π).opened (c.2 π.1) (own π).2.2.2 y).run
                    pure fun slot => some (U.key π, (if (own π).2.2.2.1.safeguardCommitment = (c.2 π.1).2 then some (if ok then r.getD [] else []) else none).map (·.lookup slot))⟩
  have k := (roster (P := program) placed rfl).gatedSlots Final.Proof.rare few (brief (P := program) placed rfl) (fields := 43) narrowed (tie ·.1.1.1.1) (fun q => tie_few _) opensAt
    (F := U.Proof) (A := Fin sites → Ids) (fun c π => c.2 π.1) (·.2 site) (fun π => who (own π)) (fun π => (own π).2.2.2) (fun π r slot => (U.key π, r.map (·.lookup slot))) (shared := B.shared) (check := B.check) (read := B.read)
    (e := fun _ _ => some ()) (e' := fun c l => some (fun x : Picked => x.weights (c site).1 l, fun x : Picked => x.safeguard (c site).2 l))
    (IsRight := fun _ x p o v => v.1.1 = site → ∀ b, v.2 = some (some b) → v.1.2.1.1.files.allows p → HoldsUnder v.1.2.1.1 x.1 x.2 ⟨p, o, b⟩)
    (fun h c p o π => by simp only [B, evaluate_bind, evaluate_pure]; rfl) (fun h c π y slot => by simp only [B, evaluate_bind, evaluate_pure]; rfl) fun c log π p o r slot k => ⟨_, rfl, _, rfl, fun z b v u => by
      obtain ⟨w, a, d, k⟩ := k (congrArg _ z); obtain ⟨l, i, j⟩ := Option.map_eq_some_iff.1 v; obtain ⟨t, s, g, k⟩ := k l i
      exact ⟨w, (Once.Brought.found (x := π.2.1.1)).1 d.1 ((extracted (who (own π))).1 a), s, (Once.Brought.found (x := π.2.1.1)).2 t ((extracted (who (own π))).2.1 g), u,
        (extracted (who (own π)) (c := default) (log := [])).2.2 d.2, (Final.Proof.right_iff ..).1 (k b (mem_of_lookup j))⟩⟩
  let verify (c) (r : OnRequest.Request) (π : U.Proof) : DeterministicOracleAlgorithm Bool := do
    let a ← B.check c r.prompt r.reply π; let x ← B.read c π [π.2.2.2]; pure (decide (π.2.1.1.files.allows r.prompt ∧ a ∧ x (B.slot π) = some (U.key π, some (some r.bits))))
  let F : OnRequest.Follows { U with verify } B := ⟨fun π => (π, [π.2.2.2]), (·.2.1.1.files.allows), fun k b => (k, some (some b)), fun h c r π => by simp only [verify, evaluate_bind, evaluate_pure, decide_eq_true_iff]; rfl⟩
  have all := Verifier.Always.offRule (U := U) (verify := verify) (G := fun c l accepted => ∀ key q, accepted ⟨site, key⟩ q → HoldsUnder key.1.1 (·.weights (c.2 site).1 l) (·.safeguard (c.2 site).2 l) q)
    (Verifier.Always.imp (F.many k) fun _ _ _ all a r m => let ⟨_, _, _, e, u, v⟩ := all _ r m; by cases e; exact v rfl _ rfl u) fun h z c r π => Bool.eq_iff_iff.2 ?_
  · exact fun a b n St x y p q => (all a b n St x y p q).trans (summed (by norm_num))
  refine (atMember z (c.2 π.1) r (own π) π.2.2.2).trans (.trans ?_ (F.same h c r π).symm)
  simp only [F, B, evaluate_bind, evaluate_pure]
  exact parts
end Proof
variable (variants : List Token → List (List Token)) (few : ∀ prompt, (variants prompt).length ≤ 42)
include few
/-- **No file and no index is fixed ahead, at several sites under one root.** A site's commitment is the told one, or comes with a twin and its files. Each site whose yeses are watched costs the error for any files, at all checks, its twin and a term for collisions. -/
theorem anyFilesUnderRoot : Verifier.AlwaysUnderRoot (fun _ : Fin sites => verifierOfAnyFiles) (fun _ => comparesAnyOnce false) variants
    (fun told queryLog => HoldAtAnySites watched (rowsUnder told.1 queryLog) told.2 queryLog) (watched.card * withAnyTwin Keyed.errorForAnyFiles · ·) := by
  have rows (p : Picked) := reads p.files.schedules p.files.meaning p.files.kernel.bareKinds id
  refine (Verifier.underOpenRoot (V := fun _ : Fin sites => verifierOfAnyFiles) watched (g := fun _ c l (x : Picked) => x.safeguard c l) (H := fun _ key w s q => HoldsUnder key.1.1 w s q)
    (fun _ => Once.Bonds.holdsOnce (e := Picked.weights) (value := fun _ w => w.1) fun p c l w m => let ⟨u, m⟩ := Option.ite_none_right_eq_some.1 m; ⟨u.plain, (rows p).1 c l w m⟩)
    (fun _ => Final.Proof.stable_of Final.Proof.still fun _ _ _ e => funext (Final.Proof.steadyAny e)) ⟨fun _ _ _ => by unfold errorOfABond collisionError; gcongr, fun _ _ _ => by unfold collisionErrorAt; gcongr⟩
    fun i => Verifier.Always.imp (Proof.atAnySite few i) fun _ _ _ all key q m => ⟨_, rfl, all key q m⟩).imp
    (fun _ _ _ _ ⟨one, k⟩ => Proof.holdAtAnySites Final.Proof.single ⟨fun i => ((one i).map fun w => Classical.epsilon fun y => ∀ p, ∀ v ∈ w p, p.laidOut false v.1 = y).getD default, fun key q x y => ?_⟩) fun q n => ?_
  · obtain ⟨r, a, w, b, c, u, found, valid⟩ := k _ y _ q x
    exact ⟨r, a, u, ⟨by dsimp only; rw [show one key.1 = some w from b]; exact Classical.epsilon_spec c.2 _ u found, c.1 _ u found⟩, valid⟩
  · rw [withAnyTwin, ← FlashProve.Final.collisionAsForOneProof (le_refl 5), collisionErrorAt, collisionErrorAt, ← mul_div_assoc, ← mul_assoc 4]; gcongr; norm_num
/-- **A published root.** If committing again gives the root, the same holds of the published rows. -/
theorem anyFilesUnderPublishedRoot : Verifier.AlwaysUnderOpenRoot (fun _ : Fin sites => verifierOfAnyFiles) (fun _ => comparesAnyOnce false) variants opensAny
    (fun published told queryLog => HoldAtAnySites watched (some (published.1.published published.2.1)) told.2 queryLog)
    fun queries checks => watched.card * withAnyTwin Keyed.errorForAnyFiles queries checks + (4 * collisionError (queries + 2 ^ 49) + 1 / 2 ^ 250) := by
  refine ((anyFilesUnderRoot watched variants few).published (Is := fun x c l => x.1.extractor c l = some x.2.1) (fun q a ha => ?_) fun _ _ _ => by unfold collisionError; gcongr).imp
    (fun x t l _ ⟨is, ⟨chosen, all⟩, _⟩ => Proof.holdAtAnySites (by rintro _ ⟨⟩; exact Final.Proof.single_published) ⟨chosen, fun key q heard ok => ?_⟩) fun _ _ => le_rfl
  · refine le_trans (MeasureTheory.lintegral_mono fun h => ?_) (anyRoot_binds.1 q 0 _ a ha .done fun _ => trivial)
    simp only [opensAny, bind, pure, ManyProofsKit.run_bind, ManyProofsKit.run_step, PMF.pure_bind, ManyProofsKit.run_done, through_evaluate_bind]
    exact Bond.ep_bind_le fun x => ManyProofsKit.ep_pure_le fun ⟨ok, no⟩ => have ok := Bool.and_eq_true_iff.1 ok; ⟨ok.1, of_decide_eq_true ok.2, no⟩
  obtain ⟨r, m, w, ⟨laid, of⟩, k⟩ := all key q heard ok; obtain ⟨_, m', at'⟩ := Final.Proof.toldAt_iff.1 is; cases Option.mem_unique m m'
  exact ⟨_, rfl, w, ⟨laid, Final.Proof.ofThePublished (Final.Proof.single _ m) at' of⟩, k⟩
end KL.Final.OnRequests
