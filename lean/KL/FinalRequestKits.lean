-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalRequestKits.lean: soundness on requests with bits for kits of rooms on one commitment to the weights, and for any number of keys. -/
import KL.FinalRequest
import KL.RequestRoster
import KL.RootTurnsKeys
import KL.FinalAnyKeysOnce
noncomputable section
namespace KL.Final
open KL.Klv KL.Bridge KL.Ends FlashProve FlashProve.Compiler VerifiableInference OnRequest HashCore.F128
open Final.Keyed.Proof (Seat Brought toldAt errorAt wider all_kept)
open scoped ENNReal NNRat Classical
/-- The error for many proofs where so many further commitments are told: that of one setup, and a term for collisions for each 16 of them. -/
def errorForKits (further queries checks : ℕ) : ℝ≥0∞ := keyedErrorForMany queries checks + (further / 16 : ℕ) * collisionError (queries + checks * 2 ^ 49)
namespace OnRequests.Proof
open Once.Proof
theorem collisions {a b q n : ℕ} (few : q ≤ n) (le : max 5 a + 11 ≤ 16 * b) : collisionErrorAt a q ≤ b * collisionError n := by
  rw [← FlashProve.Final.collisionAsForOneProof (le_refl 5), collisionErrorAt, collisionErrorAt, ← mul_div_assoc, ← mul_assoc]; gcongr; norm_cast; rw [show max 5 5 + 11 = 16 from rfl]; omega
theorem summedKits {q n a k : ℕ} (few : a ≤ 2 ^ 49) : q * up (1 / 2 ^ 128) + n * ((0 : ℕ) * up (1 / 2 ^ 128) + (4 * up (1 / 2 ^ 128) + up (perCheck + 3 / 2 ^ 140) + 3 * (1 / 2 ^ 256))) + setupError + collisionErrorAt (10 + 1 + (k - 6)) (q + n * a) + 1 / 2 ^ 250 ≤ errorForKits k q n := by
  have le : (4 / 2 ^ 128 + (perCheck + 3 / 2 ^ 140) + 3 / 2 ^ 256 : ℚ≥0) ≤ perCheck + 65 / 2 ^ 132 := by rw [← NNRat.cast_le (K := ℚ)]; norm_num
  refine le_trans ?_ (add_le_add wider le_rfl)
  have b := collisions (a := 10 + 1 + (k - 6)) (b := 2 + k / 16) (Nat.add_le_add_left (Nat.mul_le_mul_left n few) q) (by omega)
  have u : ((0 : ℕ) * up (1 / 2 ^ 128) + (4 * up (1 / 2 ^ 128) + up (perCheck + 3 / 2 ^ 140) + 3 * (1 / 2 ^ 256))) ≤ up (perCheck + 65 / 2 ^ 132) := le_of_eq_of_le (by simp [up, div_eq_mul_inv]) (up_mono le)
  refine (add_le_add (add_le_add (add_le_add (add_le_add (le_of_eq (by simp [up, div_eq_mul_inv]) : _ ≤ (q / 2 ^ 128 : ℝ≥0∞)) (mul_le_mul_right u _)) le_rfl) b) le_rfl).trans_eq ?_
  rw [errorAt]; push_cast; ring
theorem verify_iff (s : PublicFiles) {h} (z : endRule.on h = h) (c r) (π : s.KeyedProof) (y) : (s.requestVerifier.verify c r (π, y)).evaluate h = true ↔ (s.allows r.prompt ∧ π.2.2.1.safeguardCommitment = c.2) ∧
    Check.at h (s.outer.check false c.1 r.prompt r.reply π) = some () ∧ (Check.at h (s.outer.readSome c π [y])).bind (·.lookup (s.outer.slot π)) = some r.bits := by
  rw [← Paths.Outer.committed_iff, ← Paths.Outer.verify_iff _ (fun _ => s.allows)]; exact (iff_of_eq (congrArg (· = true) (evaluate_underRule ..))).trans (by rw [z]; exact Paths.Outer.verifier_iff _ _ h c r (π, y))
attribute [local irreducible] PublicFiles.outer in
theorem told {J A W G : Type} {f : J → Setup} (kin : Kin f) {variants : List Token → List (List Token)} (few : ∀ prompt, (variants prompt).length ≤ 42) {further} (told : A → List Commitment) (count : ∀ a, (told a).length ≤ further + 1)
    (U : Verifier A) (guard : A → J → Commitment) (among : ∀ a j, guard a j ∈ told a) (pick : U.Proof → Brought f × Bytes) (allows : U.Key → List Token → Bool) (allowed : ∀ π, allows (U.key π) = (f (pick π).1.1).allows)
    (same : ∀ c r π, U.verify c r π = (f _).requestVerifier.verify (c.1, guard c.2 (pick π).1.1) r ((pick π).1.2, (pick π).2)) {e : Commitment → QueryLog → Option W} {e' : A → QueryLog → Option G} {Holds}
    (gives : ∀ (c : Commitment × A) log π r, let s := f (pick π).1.1; ∀ w ∈ s.extractor c.1 log, ∀ g ∈ s.safeguardExtractor (guard c.2 (pick π).1.1) log, s.Holds w g r → ∃ w ∈ e c.1 log, ∃ g ∈ e' c.2 log, Holds (U.key π) w g r) :
    U.SoundForMany e e' Holds variants (errorForKits further) := by
  have count' j := (Final.Proof.checked (f j).accepted).1.count.1
  obtain ⟨wide, k⟩ := kin.alike; obtain ⟨fronts, K⟩ := kin.seats
  let front := ⨆ j, (f j).schedules.describe.length
  have eq j : front = (f j).schedules.describe.length := by have : Nonempty J := ⟨j⟩; exact (iSup_congr (kin.front · j)).trans ciSup_const
  have c (m : Seat f) := (Final.Proof.checked (f m.1).accepted).1.within (count' _)
  have long (m : Seat f) : front ≤ ((f m.1).kernel.describe m.2).length := by rw [eq m.1, (Final.Proof.at_seats _ m.2).1]; simp
  have R := Guarded.underAll_roster (S := fun m : Seat f => (f m.1).kernel) (m := (·.2)) (bitCheckTypes Unit Unit Unit Unit) (fun _ => CodeToy.Argument.noFiles) c (fun m => kin.formed m.1) K long k kin.one (fun m => toldAt _ m.2) (by rw [← NNRat.cast_le (K := ℚ)]; norm_num)
  obtain ⟨a, -, d, o, -⟩ := Guarded.all_parts (S := fun m : Seat f => (f m.1).kernel) (m := (·.2)) c (fun m => kin.formed m.1) K long k kin.one
  have all := R.onRequests (Guarded.sealedOnce_leafy a o fun q t x => (d.formed q t x).1) Final.Proof.rare few (fun q _ _ _ => (brief kin q).few ..) (fields := 1) (fun _ => le_rfl) (fun _ => pure true) (tests := 0) (fun _ => Counted.done trivial) (fun _ _ _ _ _ _ => trivial)
    (t := further - 6) told (fun x => (count x).trans (by omega)) U (fun c π => (c.1, guard c.2 (pick π).1.1)) (fun c π => ⟨.head _, .tail _ (among ..)⟩) (fun π => seat f (pick π).1) (fun π => (pick π).1.2.2.2) (fun π => (pick π).2) allows
    (e := e) (e' := e') (Holds := Holds) (fun h z c r π => ?_) fun c log π r u w a _ b _ g i j => gives c log π r w a g i ⟨allowed π ▸ u, (Final.Proof.relation_iff _ w (pick π).1.2.1.1 _ _).1 b, (Final.Proof.right_iff ..).1 j⟩
  · exact fun a b n St x y p q => (all a b n St x y p q).trans (summedKits (by norm_num))
  rw [same, verify_iff _ z, allowed]
  have e := eq (pick π).1.1
  simp only [AnyFiles.Member.client, AnyFiles.Member.opened, Paths.Outer.check, Paths.Outer.readSome, Check.at_bind, e, batch_at kin h, evaluate_pure, true_and]
  rfl
end OnRequests.Proof
namespace Sets.OnRequests
variable {last : ℕ} {kinds : Fin (last + 1) → ℕ → Bool} {sets : ∀ kit, Rooms (kinds kit)} (kept : Kept sets) (formed : AllFormedOnce sets) (one : OneFrame sets)
include kept formed one
/-- **Many proofs, for kits of one function or several**: after a yes the request holds in the proof's kit. Up to 16 kits the error is that of one. -/
theorem soundnessForManyProofs (variants) (few : ∀ prompt, (variants prompt).length ≤ 42) : (requestVerifier sets).SoundForMany (extractor sets) (safeguardExtractor sets) (Holds sets) variants (errorForKits last) := by
  refine Final.OnRequests.Proof.told (Once.Proof.kin kept formed) few List.ofFn (fun _ => List.length_ofFn.le) (requestVerifier sets) (fun a j => a j.1) (fun _ _ => List.mem_ofFn.2 ⟨_, rfl⟩)
    (fun π => (⟨⟨π.1, π.2.1.1.1.1⟩, (π.2.1.1.1.2, π.2.1.1.2), π.2.1.2⟩, π.2.2)) (fun k => ((sets k.1).setup k.2.1).allows) (fun _ => rfl) (fun c r π => Rooms.OnRequests.verify_eq_room _ (formed.2.1 _) _ r π.2.1 π.2.2) fun c log π r w a g b k => ?_
  obtain ⟨w, a', g, b', rfl, rfl⟩ : ∃ v ∈ (sets π.1).extractor c.1 log, ∃ t ∈ (sets π.1).safeguardExtractor (c.2 π.1) log, w = v.at _ ∧ g = t.at _ := by
    obtain ⟨w, a', rfl⟩ := Option.map_eq_some_iff.1 ((Rooms.Proof.finds (sets π.1) _ c.1 log).1.symm.trans a)
    obtain ⟨g, b', rfl⟩ := Option.map_eq_some_iff.1 ((Rooms.Proof.finds (sets π.1) _ (c.2 π.1) log).2.symm.trans b); exact ⟨w, a', g, b', rfl, rfl⟩
  obtain ⟨v, m, rfl⟩ := Sets.Proof.lifts one a'
  exact ⟨v, m, _, rfl, Sets.Proof.validAs one rfl (Rooms.Proof.valid k.2.1), g, b', k.1, Rooms.Proof.valid k.2.1, k.2.2⟩
omit kept formed one in
variable (sets) in
theorem commitmentsBind : Binds (commit sets) (extractor sets) keyedError ∧ ∀ kit, Binds (sets kit).commitSafeguard (sets kit).safeguardExtractor keyedError :=
  ⟨fun sample => Once.Proof.binds ⟨sample, fun _ _ _ _ => .done ⟨0, (Keyed.Proof.someProof 0).some⟩⟩, fun kit => (Final.Keyed.Proof.binds ((sets kit).setup 0)).2⟩
/-- **One proof**; and all commitments bind. -/
theorem soundness : (requestVerifier sets).Sound (extractor sets) (safeguardExtractor sets) (Holds sets) (errorForKits last · 1) ∧
    Binds (commit sets) (extractor sets) keyedError ∧ ∀ kit, Binds (sets kit).commitSafeguard (sets kit).safeguardExtractor keyedError :=
  ⟨(soundnessForManyProofs kept formed one _ (by simp)).one, commitmentsBind sets⟩
omit one in
/-- With one function, over whichever kit and room that takes a request is read. -/
theorem soundnessOfTheRule (one : OneModel sets) (variants) (few : ∀ prompt, (variants prompt).length ≤ 42) :
    (requestVerifier sets).RuleSound (extractor sets) variants (fun (weights : Weights sets) line gap => ∃ kit room, ((sets kit).setup room).Gaps ((weights.1 kit).at room) line gap) (errorForKits last) :=
  (soundnessForManyProofs kept formed one.toOneFrame variants few).rule (Valid := ValidOutput sets) (fun _ _ _ _ h => (validAs_iff one.function _).2.1 ▸ h.1) fun (w : Weights sets) _ y b => by
    simpa only [Sigma.exists] using Ruled.near y (at' := fun i : Σ kit, (sets kit).Room => ⟨(sets i.1).setup i.2, (w.1 i.1).at i.2⟩) b fun _ _ v => ⟨Sigma.exists.2 v.1, fun i => v.2 i.1 i.2⟩
end Sets.OnRequests
namespace Keys
variable {Name : Type} (keys : Keys Name)
/-- A proof names its key and places. -/
def requestVerifier : Verifier := (keys.outer.verifier fun places => (keys.setup places.1).allows).underRule endRule
def Holds (places : keys.Places) (weights : keys.Weights) (safeguard : keys.Safeguard) (request : OnRequest.Request) : Prop := let own := keys.setup places.1
  own.allows request.prompt ∧ keys.ValidOutput weights request.prompt request.reply ∧ own.IsVerdict (weights.at places.1) (safeguard.at places.1) request.prompt request.reply request.bits
namespace OnRequests
variable (formed : keys.FormedOnce) (apart : keys.Apart)
include formed
theorem verify_eq_key (told request) (proof : keys.KeyedProof) (opening) :
    keys.requestVerifier.verify told request (proof, opening) = (keys.setup proof.1.1.1).requestVerifier.verify told request (((proof.1.1.2, proof.1.2), proof.2), opening) := by
  simp only [requestVerifier, PublicFiles.requestVerifier, Verifier.underRule, Paths.Outer.verifier, Paths.Outer.verifyRequest]
  rw [Once.Proof.batch_eq keys formed]; rfl
include apart
/-- **Many proofs**, each with its key, places and seals. The keys' errors don't add up. -/
theorem soundnessForManyProofs (variants) (few : ∀ prompt, (variants prompt).length ≤ 42) : keys.requestVerifier.SoundForMany keys.extractor keys.safeguardExtractor keys.Holds variants keyedErrorForMany := by
  have k := Final.OnRequests.Proof.told (further := 0) (Once.Proof.kin keys formed apart) few ([·]) (fun _ => le_rfl) keys.requestVerifier (fun a _ => a) (fun _ _ => .head _)
    (fun π => (⟨π.1.1.1.1, (π.1.1.1.2, π.1.1.2), π.1.2⟩, π.2)) (fun k => (keys.setup k.1).allows) (fun _ => rfl) (fun c r π => verify_eq_key keys formed c r π.1 π.2) (e := keys.extractor) (e' := keys.safeguardExtractor) (Holds := keys.Holds) fun c log π r w a g b k => ?_
  · exact fun a b n St x y p q => (k a b n St x y p q).trans_eq (by simp [errorForKits])
  obtain ⟨w, a', rfl⟩ := Option.map_eq_some_iff.1 ((Keys.Proof.finds keys _ c.1 log).1.symm.trans a)
  obtain ⟨g, b', rfl⟩ := Option.map_eq_some_iff.1 ((Keys.Proof.finds keys _ c.2 log).2.symm.trans b); exact ⟨w, a', g, b', k.1, Keys.Proof.valid k.2.1, k.2.2⟩
theorem soundness : keys.requestVerifier.Sound keys.extractor keys.safeguardExtractor keys.Holds keyedError ∧ Binds keys.commit keys.extractor keyedError ∧ Binds keys.commitSafeguard keys.safeguardExtractor keyedError :=
  ⟨(soundnessForManyProofs keys formed apart _ (by simp)).one, Final.Keyed.Proof.binds (keys.setup keys.base)⟩
end OnRequests
end Keys
end KL.Final
