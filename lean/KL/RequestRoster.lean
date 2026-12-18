-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/RequestRoster.lean: a verifier of requests over a family of members, under many told commitments, at the error of one. After KL/PolicySome. -/
import KL.PolicySome
import KL.RequestMove
noncomputable section
namespace KL.OnRequest
open FlashProve FlashProve.Compiler VerifiableInference
open scoped Classical ENNReal
theorem Verifier.Always.offRule {A : Type} {U : Verifier A} {verify variants G ε} (s : Verifier.Always { U with verify } variants G ε) (same : ∀ h, endRule.on h = h → ∀ c r π, (U.verify c r π).evaluate h = (verify c r π).evaluate h) :
    U.Always variants G fun q n => ε q n + 1 / 2 ^ 250 := fun cq pq n St com hc prover hp => by
  refine le_trans (endRule_rare.prob (fun h k => ?_) _) (add_le_add (s cq pq n St com hc prover hp) le_rfl)
  have one c x : (U.answer variants c x).evaluate h = (Verifier.answer { U with verify } variants c x).evaluate h := by simp only [Verifier.answer, FlashProve.Proof.TryingEach.evaluate_checkEach, same h k]
  have all c (P : AdaptiveParty _ _) : (P.interact (U.answer variants c)).run h = (P.interact (Verifier.answer { U with verify } variants c)).run h := by
    induction P with
    | «stop» => rfl
    | query x n ih => exact ih _
    | sample b n ih => exact congrArg (PMF.bind _) (funext ih)
    | send x n ih => simp only [AdaptiveParty.interact, through_run_bind, through_run_step, one, ih]
  simp only [bind, through_run_bind, all]; rfl
end KL.OnRequest
namespace KL.AnyFiles
open KL.OneLog KL.Visit FlashProve FlashProve.Compiler FlashProve.Compiler.Proof VerifiableInference HashCore HashCore.Game OffString Counted OnRequest
open scoped Classical ENNReal
local notation "Bytes" => Compiler.Bytes
variable {N O I : Type} [DecidableEq N] {M : I → Member N O ℕ} {round total : ℝ≥0∞} {fine more} {Known : I → Step → Game.Log → Prop} (R : Roster M round total fine more Known) {queries tests : ℕ}
include R
theorem Roster.onRequests [Inhabited O] (leafy : ∀ i, Leafy (M i).protocol) {string} (rare : ∫⁻ h, (if ¬ fine (pieceOf (short (fn h))) then 1 else 0) ∂μ ≤ string) {variants : List Token → List (List Token)} {n fields t : ℕ} (wide : ∀ prompt, (variants prompt).length ≤ n)
    (few : ∀ i c files links, Few ((M i).batch c files links) queries Any) (narrow : ∀ x, (more x).length ≤ fields)
    (gate : I → DeterministicOracleAlgorithm Bool) (brief : ∀ i, Few (gate i) tests Any) (opens : ∀ i h H, Logged h H (Compiler.asks h (gate i)) → (gate i).evaluate h = true → ∀ k, Known i k H)
    {W G A : Type} (told : A → List Commitment) (count : ∀ a, (told a).length ≤ 7 + t) (U : Verifier A) (under : Commitment × A → U.Proof → Commitment × Commitment)
    (among : ∀ c π, (under c π).1 ∈ c.1 :: told c.2 ∧ (under c π).2 ∈ c.1 :: told c.2) (who : U.Proof → I) (files : U.Proof → ProofFiles × LinkFiles) (opening : U.Proof → Bytes) (allows : U.Key → List Token → Bool)
    {e : Commitment → QueryLog → Option W} {e' : A → QueryLog → Option G} {Holds}
    (same : ∀ h, endRule.on h = h → ∀ c r π, (U.verify c r π).evaluate h = true ↔ (gate (who π)).evaluate h = true ∧ (allows (U.key π) r.prompt ∧ (files π).1.safeguardCommitment = (under c π).2) ∧
      Check.at h ((M (who π)).client (under c π).1 r.prompt r.reply (files π)) = some () ∧ (Check.at h ((M (who π)).opened (under c π) (files π) [opening π])).bind (·.lookup (number (((files π).1.client.drop 1).take 4))) = some r.bits)
    (gives : ∀ c log π (r : Request), allows (U.key π) r.prompt → ∀ w ∈ (M (who π)).model.extractor (M (who π)).extract (under c π).1 log, Told more (gate (who π)) (M (who π)).model.frame (under c π).1 log → (M (who π)).claim w r.prompt r.reply →
      Told more (gate (who π)) (M (who π)).guard.frame (under c π).2 log → ∀ g ∈ (M (who π)).guard.extractor (M (who π)).extract' (under c π).2 log, (M (who π)).IsRight w g r.prompt r.reply r.bits → ∃ w ∈ e c.1 log, ∃ g ∈ e' c.2 log, Holds (U.key π) w g r) :
    U.SoundForMany e e' Holds variants fun q k => q * round + k * (tests * round + (4 * round + total + 3 * (1 / 2 ^ 256))) + string + collisionErrorAt (10 + fields + t) (q + k * (tests + queries + n * 35 + 2 ^ 32 * 34)) + 1 / 2 ^ 250 := by
  let own : U.Proof ⊕ Empty → U.Proof := Sum.elim id Empty.elim
  let B : BitCheck A := ⟨U.Proof ⊕ Empty, U.Proof, List Bytes, U.Key × Option (Option ℕ), own, fun π => number (((files (own π)).1.client.drop 1).take 4),
    fun c p o π => do pure ((← gate (who (own π))) && (← ((M (who (own π))).client (under c (own π)).1 p o (files (own π))).run).isSome),
    fun c π y => do let ok ← gate (who π); let r ← ((M (who π)).opened (under c π) (files π) y).run
                    pure fun slot => some (U.key π, if (files π).1.safeguardCommitment = (under c π).2 then some (if ok then r.bind (·.lookup slot) else none) else none)⟩
  have k := R.besideSome (J := Empty) (fun j => j.elim) leafy rare wide few narrow gate brief opens told count under among (X := Empty) (fun _ x => x.elim) who files (fun π r => (U.key π, r)) (fun x => x.elim)
    (shared := B.shared) (slot := B.slot) (check := B.check) (read := B.read) (e := fun c log => some (e c log)) (e' := fun a log => some (e' a log))
    (IsRight := fun x y p o r => ∀ b, r.2 = some (some b) → allows r.1 p → ∃ w ∈ x, ∃ g ∈ y, Holds r.1 w g ⟨p, o, b⟩) (fun _ => rfl)
    (fun h c p o π => by simp only [B, evaluate_bind, evaluate_pure]; rfl) (fun h c π y slot => by simp only [B, evaluate_bind, evaluate_pure]; rfl) (fun _ _ x => x.elim)
    (fun c log π p o r w a b d => ⟨_, rfl, _, rfl, fun v z u => by obtain ⟨s, g, i, j⟩ := d _ z; exact gives c log π ⟨p, o, v⟩ u w a b.1 b.2 s g i (j _ rfl)⟩) fun _ x => x.elim
  let verify (c) (r : Request) (π : U.Proof) : DeterministicOracleAlgorithm Bool := do
    let a ← B.check c r.prompt r.reply (.inl π); let x ← B.read c π [opening π]; pure (decide (allows (U.key π) r.prompt ∧ a ∧ x (B.slot (.inl π)) = some (U.key π, some (some r.bits))))
  let F : OnRequest.Follows { U with verify } B := ⟨fun π => (.inl π, [opening π]), allows, fun k b => (k, some (some b)), fun h c r π => by simp only [verify, evaluate_bind, evaluate_pure, decide_eq_true_iff]; rfl⟩
  refine Verifier.Always.offRule (verify := verify) (Verifier.Always.imp (show Verifier.SoundForMany _ _ _ _ _ _ by simpa only [Fintype.card_empty, zero_add, Nat.cast_one, one_mul] using F.many k) fun _ _ _ all a r m => ?_) fun h z c r π => Bool.eq_iff_iff.2 ((same h z c r π).trans ?_)
  · obtain ⟨_, ⟨⟩, _, ⟨⟩, u, v⟩ := all a r m; exact v _ rfl u
  simp only [verify, B, own, evaluate_bind, evaluate_pure, decide_eq_true_iff, Sum.elim_inl, id, Bool.and_eq_true, Option.some.injEq, Prod.mk.injEq, true_and, Option.ite_none_right_eq_some, Option.isSome_iff_exists]
  exact ⟨fun ⟨a, ⟨b, c⟩, d, e⟩ => ⟨b, ⟨a, _, d⟩, c, a, e⟩, fun ⟨b, ⟨a, _, d⟩, c, _, e⟩ => ⟨a, ⟨b, c⟩, d, e⟩⟩
end KL.AnyFiles
