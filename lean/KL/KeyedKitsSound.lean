-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/KeyedKitsSound.lean: binding and soundness with links for kits, from one game over all kits. After KL/KeyedTight.
The errors of the kits don't add up: the committer's queries tell at which kit nothing is extracted. Masters of safeguards count in collisions alone. -/
import KL.KeyedKitsBeside
import KL.KeyedKitsGame
noncomputable section
namespace KL.Keyed
open FlashProve FlashProve.Compiler VerifiableInference
open CommitAndProve.Preprocessing (Binding Soundness CheatsAtMost)
open scoped ENNReal Classical
open Proof Proof.OneGame Proof.Sound
namespace Proof.OneGame
variable {Mode W G : Type} (M : Modes Mode W G ℕ) (part : Committed M.Name G)
/-- The file of the weights (false) or of the safeguard (true), or the checks of a request. -/
def kitAnswer {Named : Type} (reply : Commitment × Commitment → Asked Named → DeterministicOracleAlgorithm Said) (c : Commitment × Commitment) : (Bool × Bytes) ⊕ Asked Named → DeterministicOracleAlgorithm Said
  | .inl (false, file) => alone M.model M.randomString c.1 file
  | .inl (true, file) => alone part M.randomString c.2 file
  | .inr x => reply c x
variable {M part}
theorem alone_yes {N S : Type} [DecidableEq N] {p : Committed N S} {pieces h} {sealed : Sealed} {proof c} (yes : sealed.1 = c ∧ Check.at h (checkOnce p pieces 0 sealed proof) = some ()) :
    ([], true) ∈ ((alone p pieces c (sealed.2 ++ proof)).evaluate h).1 := by
  obtain ⟨rfl, yes⟩ := yes
  obtain ⟨-, _, a⟩ := once_iff.1 yes
  have k : (Check.at h (lone p pieces sealed.1 (sealed.2 ++ proof))).isSome := by simp only [lone, Check.at_bind, Check.at_liftM, Option.bind_some, a, Option.isSome_some]
  simp only [alone, evaluate_bind, evaluate_pure]
  exact List.mem_singleton.2 (congrArg (Prod.mk []) k.symm)
def askedOf (named : Mode × ℕ) (model safeguard : Sealed × Bytes) (r : Request) (π : Option Link × Keyed.Proof) : Asked Mode :=
  ⟨named.1, named.2 :: r.words, r.reply, whole model safeguard π.2, linkFiles π.1, π.2.evidence⟩
end Proof.OneGame
theorem Proof.at_forM {α : Type} {h : Hash} {f : α → Check Unit} : ∀ {l : List α}, Check.at h (l.forM f) = some () ↔ ∀ x ∈ l, Check.at h (f x) = some ()
  | [] => iff_of_true rfl nofun
  | x :: l => by
    rw [List.forM, Check.at_bind, List.forall_mem_cons, ← at_forM, Option.bind_eq_some_iff]
    exact ⟨fun ⟨_, a, b⟩ => ⟨a, b⟩, fun ⟨a, b⟩ => ⟨_, a, b⟩⟩
namespace Kits
variable (K : Kits) (e : ∀ kit, Commitment → QueryLog → Option (K.Weights kit)) (e' : ∀ kit, Commitment → QueryLog → Option (K.Safeguard kit))
  (model : Commitment → QueryLog → Option K.Model) (safeguards : (Fin K.guards → Commitment) → QueryLog → Option K.Safeguards)
/-- The extractors of the argument against those of the kits. -/
structure Joins : Prop where
  allWeights : ∀ c log, (∀ kit, e kit c log ≠ none) → ∃ w ∈ model c log, ∀ kit, e kit c log = some (K.weights w kit)
  allSafeguards : ∀ d log, (∀ kit, e' kit (d (K.guardOf kit)) log ≠ none) → ∃ s ∈ safeguards d log, ∀ kit, e' kit (d (K.guardOf kit)) log = some (K.safeguard s kit)
  oneModel : ∀ c log w, e 0 c log = some (K.weights w 0) → model c log = some w
  oneSafeguards : ∀ d log s, (∀ master, e' _ (d master) log = some (K.safeguard s (K.keeper master))) → safeguards d log = some s
/-- The digests of the masters, and those that a kit reads. -/
abbrev Told : Type := Commitment × (Fin K.guards → Commitment)
def under (c : K.Told) (kit : K.Kit) : Commitment × Commitment := (c.1, c.2 (K.guardOf kit))
variable {Named : K.Kit → Type} (reply : ∀ kit, Commitment × Commitment → Asked (Named kit) → DeterministicOracleAlgorithm Said)
  (Valid : ∀ kit, Named kit → K.Weights kit → List Token → List Token → Prop) (IsVerdict : ∀ kit, Named kit → K.Weights kit → K.Safeguard kit → List Token → List Token → ℕ → Prop)
  {P : Type} (pre : DeterministicOracleAlgorithm P)
/-- **One game over all kits.** The prover names the kit with its message. -/
def OneGame (ε : ℕ → ℝ≥0∞) : Prop := GameOn pre (fun c (x : Σ kit, (Bool × Bytes) ⊕ Asked (Named kit)) => (kitAnswer (K.modes x.1) (K.part x.1) (reply x.1) (K.under c x.1) x.2).underRule endRule)
  (fun c log x => lost (e x.1) (e' x.1) (Valid x.1) (IsVerdict x.1) (K.under c x.1) log x.2) ε
/-- The digest of each master opens to the extracted secret alone. -/
def Opened (ε : ℕ → ℝ≥0∞) : Prop :=
  GameOn pre (fun (_ : K.Told) (x : K.Weights 0 × K.ModelCoins) => ((K.modes 0).model.commit (K.modes 0).randomString x.1 x.2).underRule endRule) (fun c log x digest => digest = c.1 ∧ e 0 c.1 log ≠ some x.1) ε ∧
  GameOn pre (fun (_ : K.Told) (x : Σ master, K.Safeguard (K.keeper master) × (K.part (K.keeper master)).Randomness) => ((K.part _).commit (K.modes (K.keeper x.1)).randomString x.2.1 x.2.2).underRule endRule)
    (fun c log x digest => digest = c.2 x.1 ∧ e' _ (c.2 x.1) log ≠ some x.2.1) ε
variable {K e e' model safeguards reply Valid IsVerdict pre} {ε : ℕ → ℝ≥0∞} {Key : Type} {provider : K.Provider} {key : Key → K.Place × ℕ}
namespace Proof
variable {h : Hash} {sealed : K.Kit → Sealed} {proof : K.Kit → Bytes}
theorem model_at (yes : (Check.at h (K.checkModel sealed proof)).isSome) (kit) : (sealed kit).1 = (sealed 0).1 ∧ Check.at h (checkOnce (K.modes kit).model (K.modes kit).randomString 0 (sealed kit) (proof kit)) = some () := by
  simp only [isSome_unit, checkModel, forAll, Check.at_bind, Check.at_guard, Option.bind_eq_some_iff, Option.ite_none_right_eq_some, at_forM] at yes
  obtain ⟨_, ⟨same, -⟩, all⟩ := yes
  exact ⟨same kit, all kit (List.mem_finRange _)⟩
theorem safeguard_at (yes : (Check.at h (K.checkSafeguards sealed proof)).isSome) (kit) :
    (sealed kit).1 = (sealed (K.keeper (K.guardOf kit))).1 ∧ Check.at h (checkOnce (K.part kit) (K.modes kit).randomString 0 (sealed kit) (proof kit)) = some () := by
  simp only [isSome_unit, checkSafeguards, forAll, Check.at_bind, Check.at_guard, Option.bind_eq_some_iff, Option.ite_none_right_eq_some, at_forM] at yes
  obtain ⟨_, ⟨same, -⟩, all⟩ := yes
  exact ⟨same kit, all kit (List.mem_finRange _)⟩
variable (provider key) in
def keys : (argument provider key).Keys := (((), ()), fun name => (key name, key name))
abbrev Links (K : Kits) : Type := (K.Kit → Bytes × Bytes) × (K.Kit → Bytes × Bytes)
/-- What step 7 with links says. -/
def lastStep (h : Hash) (named : K.Place × ℕ) (model safeguard : K.Kit → Sealed) : Option Request → Links K ⊕ (Option (Links K) × Keyed.Proof) → Bool
  | none, .inl link => (Check.at h (K.checkLinks model safeguard link.1 link.2)).isSome
  | some request, .inr (none, proof) => (Check.at h (K.checkAt named model safeguard request proof)).isSome
  | some request, .inr (some link, proof) => (Check.at h (K.checkLinks model safeguard link.1 link.2)).isSome &&
      (Check.at h (K.checkAt named (fun kit => ((model kit).1, (link.1 kit).1)) (fun kit => ((safeguard kit).1, (link.1 kit).2)) request proof)).isSome
  | _, _ => false
theorem run_verify (hash : Hash) (named : K.Place × ℕ) (model safeguard : K.Kit → Sealed) : ∀ request proof,
    ((linking provider key).argument.verify (((), ()), named) model safeguard request proof).run hash = PMF.pure (lastStep (HashRule.on endRule hash) named model safeguard request proof)
  | none, .inl _ => run_decides ..
  | some _, .inr (none, _) => run_decides ..
  | some _, .inr (some _, _) => by
    refine (CommitAndProve.run_bind ..).trans ((congrArg (PMF.bind · _) (run_decides ..)).trans ((PMF.pure_bind ..).trans ?_))
    exact (CommitAndProve.run_bind ..).trans ((congrArg (PMF.bind · _) (run_decides ..)).trans (PMF.pure_bind ..))
  | none, .inr _ => rfl
  | some _, .inl _ => rfl
/-- An answer as one kit reads it. -/
def narrow (kit : K.Kit) : Links K ⊕ (Option (Links K) × Keyed.Proof) → Link ⊕ (Option Link × Keyed.Proof) := Sum.map (fun l => (l.1 kit, l.2 kit)) (Prod.map (Option.map fun l => (l.1 kit, l.2 kit)) id)
def told (model safeguard : K.Kit → Sealed) : K.Told := ((model 0).1, fun master => (safeguard (K.keeper master)).1)
end Proof
variable (joins : K.Joins e e' model safeguards)
include joins
section
variable {D St Answer : Type} {committer : P → CommitAndProve.OracleAlgorithm 256 (D × St)} {prover : D × St → CommitAndProve.OracleAlgorithm 256 Answer} {a b : ℕ} (few : ∀ p, (committer p).QueryBound a) (few' : ∀ c, (prover c).QueryBound b)
  (cm cm' : D × St → K.Kit → Sealed) {event : Hash → Set (((D × St) × QueryLog) × Answer)}
local notation "chanceOf" => ∫⁻ hash, CommitAndProve.prob (stages hash (pre.asExperimentStep.toCommitAndProve.bind committer) prover) (event hash) ∂uniformRandomOracle
include few few' cm'
section
variable (opened : K.Opened e e' pre ε)
include opened
theorem otherModel (x : Answer → K.Model × K.ModelCoins) (sub : ∀ hash, ∀ z ∈ event hash, (Check.at (endRule.on hash)
    (do guard ((← (K.modes 0).model.commit (K.modes 0).randomString (K.weights (x z.2).1 0) (x z.2).2) = (cm z.1.1 0).1))).isSome ∧ model (cm z.1.1 0).1 z.1.2 ≠ some (x z.2).1) : chanceOf ≤ ε (a + b) := by
  refine (opened.1.rare few few' (fun c => Proof.told (cm c) (cm' c)) fun _ y => (K.weights (x y).1 0, (x y).2)).sub fun hash z m => ?_
  obtain ⟨yes, no⟩ := sub hash z m
  simp only [isSome_unit, Check.at_bind, Check.at_liftM, Option.bind_some, Check.at_guard, Option.ite_none_right_eq_some] at yes
  exact ⟨(evaluate_underRule ..).trans yes.1, fun m => no (joins.oneModel _ _ _ m)⟩
theorem otherSafeguards (x : Answer → K.Safeguards × K.SafeguardCoins) (sub : ∀ hash, ∀ z ∈ event hash, (Check.at (endRule.on hash) ((List.finRange K.guards).forM fun master => do
      guard ((← (K.part _).commit (K.modes (K.keeper master)).randomString (K.safeguard (x z.2).1 _) ((x z.2).2 master)) = (cm' z.1.1 (K.keeper master)).1))).isSome ∧
    safeguards (Proof.told (cm z.1.1) (cm' z.1.1)).2 z.1.2 ≠ some (x z.2).1) : chanceOf ≤ ε (a + b) := by
  let pick (c : (D × St) × QueryLog) (s : K.Safeguards) := @Classical.epsilon _ ⟨K.guardOf 0⟩ fun j => e' _ (cm' c.1 (K.keeper j)).1 c.2 ≠ some (K.safeguard s (K.keeper j))
  refine (opened.2.rare few few' (fun c => Proof.told (cm c) (cm' c)) fun c y => ⟨pick c (x y).1, K.safeguard (x y).1 _, (x y).2 _⟩).sub fun hash z m => ?_
  obtain ⟨yes, no⟩ := sub hash z m
  have := at_forM.1 (isSome_unit.1 yes) (pick z.1 (x z.2).1) (List.mem_finRange _)
  simp only [Check.at_bind, Check.at_liftM, Option.bind_some, Check.at_guard, Option.ite_none_right_eq_some] at this
  exact ⟨(evaluate_underRule ..).trans this.1, Classical.epsilon_spec (not_forall.1 (mt (joins.oneSafeguards _ _ _) no))⟩
end
variable (game : K.OneGame e e' reply Valid IsVerdict pre ε)
include game
theorem noModel (π : Answer → K.Kit → Bytes) (sub : ∀ hash, ∀ z ∈ event hash, (Check.at (endRule.on hash) (K.checkModel (cm z.1.1) (π z.2))).isSome ∧ model (cm z.1.1 0).1 z.1.2 = none) : chanceOf ≤ ε (a + b) := by
  let pick (c : (D × St) × QueryLog) : K.Kit := Classical.epsilon fun kit => e kit (cm c.1 0).1 c.2 = none
  refine (GameOn.rare game few few' (fun c => Proof.told (cm c) (cm' c)) fun c x => ⟨pick c, .inl (false, (cm c.1 (pick c)).2 ++ π x (pick c))⟩).sub fun hash z m => ⟨?_, ?_⟩
  · rw [evaluate_underRule]; exact alone_yes (p := (K.modes (pick z.1)).model) (Proof.model_at (sub hash z m).1 (pick z.1))
  refine Classical.epsilon_spec (p := fun kit => e kit (cm z.1.1 0).1 z.1.2 = none) (not_forall_not.1 fun all => ?_)
  obtain ⟨w, u, -⟩ := joins.allWeights _ _ all
  cases u.symm.trans (sub hash z m).2
theorem noSafeguards (π : Answer → K.Kit → Bytes) (sub : ∀ hash, ∀ z ∈ event hash, (Check.at (endRule.on hash) (K.checkSafeguards (cm' z.1.1) (π z.2))).isSome ∧ safeguards (Proof.told (cm z.1.1) (cm' z.1.1)).2 z.1.2 = none) :
    chanceOf ≤ ε (a + b) := by
  let pick (c : (D × St) × QueryLog) : K.Kit := Classical.epsilon fun kit => e' kit (cm' c.1 (K.leader kit)).1 c.2 = none
  refine (GameOn.rare game few few' (fun c => Proof.told (cm c) (cm' c)) fun c x => ⟨pick c, .inl (true, (cm' c.1 (pick c)).2 ++ π x (pick c))⟩).sub fun hash z m => ⟨?_, ?_⟩
  · rw [evaluate_underRule]; exact alone_yes (p := K.part (pick z.1)) (Proof.safeguard_at (sub hash z m).1 (pick z.1))
  refine Classical.epsilon_spec (p := fun kit => e' kit (cm' z.1.1 (K.leader kit)).1 z.1.2 = none) (not_forall_not.1 fun all => ?_)
  obtain ⟨w, u, -⟩ := joins.allSafeguards (fun j => (cm' z.1.1 (K.keeper j)).1) _ all
  cases u.symm.trans (sub hash z m).2
/-- All commit proofs pass, and if secrets are extracted then a request is a loss in the game. -/
theorem seldom (π π' : Answer → K.Kit → Bytes) (ask : D × St → Answer → Σ kit, Asked (Named kit))
    (sub : ∀ hash, ∀ z ∈ event hash, let h := endRule.on hash; let c := Proof.told (cm z.1.1) (cm' z.1.1); let y := ask z.1.1 z.2; let own := ((cm z.1.1 y.1).1, (cm' z.1.1 y.1).1)
      ((Check.at h (K.checkModel (cm z.1.1) (π z.2))).isSome ∧ (Check.at h (K.checkSafeguards (cm' z.1.1) (π' z.2))).isSome) ∧ ∀ w ∈ model c.1 z.1.2, ∀ s ∈ safeguards c.2 z.1.2,
        e y.1 own.1 z.1.2 = some (K.weights w y.1) → e' y.1 own.2 z.1.2 = some (K.safeguard s y.1) → bad (e y.1) (e' y.1) (Valid y.1) (IsVerdict y.1) own z.1.2 (.inr y.2) ((reply y.1 own y.2).evaluate h)) :
    chanceOf ≤ ε (a + b) := by
  let Fails (c : (D × St) × QueryLog) (y : K.Kit × Bool) : Prop := bif y.2 then e' y.1 (cm' c.1 (K.leader y.1)).1 c.2 = none else e y.1 (cm c.1 0).1 c.2 = none
  let sent (c : (D × St) × QueryLog) (x : Answer) : Σ kit, (Bool × Bytes) ⊕ Asked (Named kit) :=
    if ∃ y, Fails c y then let y := Classical.epsilon (Fails c); ⟨y.1, .inl (y.2, bif y.2 then (cm' c.1 y.1).2 ++ π' x y.1 else (cm c.1 y.1).2 ++ π x y.1)⟩ else ⟨(ask c.1 x).1, .inr (ask c.1 x).2⟩
  refine (GameOn.rare game few few' (fun c => Proof.told (cm c) (cm' c)) sent).sub fun hash ⟨c, x⟩ m => ?_
  obtain ⟨⟨once, once'⟩, loss⟩ := sub hash _ m
  simp only [evaluate_underRule]
  generalize HashRule.on endRule hash = h at once once' loss
  let Lost (x : Σ kit, (Bool × Bytes) ⊕ Asked (Named kit)) := let d := K.under (Proof.told (cm c.1) (cm' c.1)) x.1
    lost (e x.1) (e' x.1) (Valid x.1) (IsVerdict x.1) d c.2 x.2 ((kitAnswer (K.modes x.1) (K.part x.1) (reply x.1) d x.2).evaluate h)
  change Lost (sent c x)
  by_cases some : ∃ y, Fails c y
  · refine (congrArg Lost (if_pos some)).mpr ?_
    have no := Classical.epsilon_spec some
    dsimp only
    generalize Classical.epsilon (Fails c) = y at no
    obtain ⟨kit, _ | _⟩ := y
    exacts [⟨alone_yes (Proof.model_at once kit), no⟩, ⟨alone_yes (Proof.safeguard_at once' kit), no⟩]
  obtain ⟨w, u, all⟩ := joins.allWeights (cm c.1 0).1 c.2 fun kit no => some ⟨(kit, false), no⟩
  obtain ⟨s, v, all'⟩ := joins.allSafeguards (fun j => (cm' c.1 (K.keeper j)).1) c.2 fun kit no => some ⟨(kit, true), no⟩
  refine (congrArg Lost (if_neg some)).mpr ?_
  have one := (Proof.model_at once (ask c.1 x).1).1; have two := (Proof.safeguard_at once' (ask c.1 x).1).1
  have k := loss w u s v (by rw [one]; exact all _) (by rw [two]; exact all' _)
  rw [one, two] at k; exact k
end
end Kits
namespace Beside
open KL.Final KL.Klv
namespace Proof
/-- Sixteen masters cost no more collisions than are given. -/
theorem summed {extra total : ℚ≥0} (le : extra + total ≤ perCheck + 33 / 2 ^ 140) {q n m fields k : ℕ} (few : n ≤ m) (narrow : fields + 11 ≤ 32 * k) :
    q * up (1 / 2 ^ 128) + (up extra + (4 * up (1 / 2 ^ 128) + up total + 3 * (1 / 2 ^ 256))) + setupError + collisionErrorAt fields n + 1 / 2 ^ 250 ≤
      k * (q / 2 ^ 128 + 47 / 2 ^ 125 + 2 * collisionError m + 1 / 2 ^ 250 + setupError) := by
  have small : (extra + (4 / 2 ^ 128 + total + 3 / 2 ^ 256) : ℚ≥0) ≤ 47 / 2 ^ 125 := by
    rw [← NNRat.cast_le (K := ℚ)] at le ⊢; push_cast at le ⊢; linarith [show (4 / 2 ^ 128 + ((perCheck : ℚ≥0) + 33 / 2 ^ 140) + 3 / 2 ^ 256 : ℚ) ≤ 47 / 2 ^ 125 by norm_num]
  have one {x : ℝ≥0∞} : x ≤ k * x := le_mul_of_one_le_left' (by exact_mod_cast (by omega : 1 ≤ k))
  rw [add_right_comm _ (1 / 2 ^ 250), add_right_comm _ (2 * _), mul_add, mul_add]
  refine add_le_add (add_le_add (le_trans ?_ one) ?_) one
  · gcongr ?_ + ?_ + _
    · simp [up, div_eq_mul_inv]
    · exact le_of_eq_of_le (by simp [up, div_eq_mul_inv]) ((up_mono small).trans_eq (by simp [up, div_eq_mul_inv]))
  · rw [← FlashProve.Final.collisionAsForOneProof (le_refl 5), collisionErrorAt, collisionErrorAt, ← mul_div_assoc, ← mul_div_assoc, ← mul_assoc, ← mul_assoc]; gcongr
    exact_mod_cast (show max 5 fields + 11 ≤ k * 2 * 16 by omega)
open Counted in
theorem lone_few (s : Setup) (d file) : Few (lone s.protocols.model s.protocols.randomString d file) (2 ^ 48) Any ∧ Few (lone s.safeguardPart s.protocols.randomString d file) (2 ^ 48) Any := by
  have c := Final.Proof.checked s.accepted
  obtain ⟨n, l, ⟨a, b, _, _, _, model, -, guard, -, le⟩, -, le'⟩ := Guarded.spun_sized s.kernel.bareKinds id (Final.Proof.facts s).2.1.some c.1.passes
  replace le' := le'.trans c.2.1
  replace le : 32 + s.kernel.index.pieces.length + a + b ≤ n := le_trans (by show _ ≤ 32 + s.kernel.index.pieces.length + a + b + _ + _ + _ + _; omega) le
  have one {Secret} {p : Committed ℕ Secret} {a} (cheap : Cheap p a) (le : s.kernel.index.pieces.length + (10 + a) ≤ 2 ^ 48) : Few (lone p s.kernel.index.pieces d file) (2 ^ 48) Any :=
    Counted.step (liftC (few_mapM (c := 1) fun _ _ => few_hash _)) (fun _ _ => few_le (Compiler.few_first cheap ..) (by omega)) (by omega)
  exact ⟨one model (by omega), one (guard _ rfl).1 (by omega)⟩
theorem found {I : Type} {S : I → Guarded HashCore.F128.p128} {m wide round total} (c : ∀ i, (S i).Vouched round total) (i σ a d x) : let M := Guarded.member S m wide i
    (M.tied σ false a d x → (M.extract a).isSome) ∧ (M.tied σ true a d x → (M.extract' a).isSome) := by
  refine ⟨fun t => Option.isSome_iff_exists.2 ⟨⟨_, clip_clip _ _, (t ⟨_, Guarded.itself ..⟩).1⟩, dif_pos _⟩, fun t => ?_⟩
  have blind := (c i).blind _ (clip_clip _ _ : clip _ (Guarded.loaded (Guarded.half S i σ true) ((a.headD []).take 32) ((a.headD []).drop 32) a.tail) = _)
  exact Option.isSome_iff_exists.2 ⟨⟨_, clip_clip _ _, blind.1.2 (t ⟨_, Guarded.itself ..⟩).1.1⟩, dif_pos _⟩
/-- What is right in a room is right in its kit. -/
theorem inRoom {kinds} (rooms : Rooms kinds) (room) (m : (rooms.setup room).Places) {c c' log p o} {read : Option ℕ} : let S := (rooms.setup room).kernel
    (∃ w ∈ (rooms.setup room).extractor c log, ∃ s ∈ (rooms.setup room).safeguardExtractor c' log, S.toSystem.relation w m p o ∧ ∀ v ∈ read, S.IsRight m w.1 s.1 p o v) →
    ∃ w ∈ rooms.extractor c log, ∃ s ∈ rooms.safeguardExtractor c' log, (rooms.setup room).ValidOutput (w.at room) p o ∧ ∀ v ∈ read, (rooms.setup room).IsVerdict (w.at room) (s.at room) p o v := by
  rintro S ⟨w, a, s, b, valid, right⟩
  have f := Rooms.Proof.finds rooms room
  obtain ⟨w, a', rfl⟩ := Option.map_eq_some_iff.1 ((f c log).1.symm.trans a); obtain ⟨s, b', rfl⟩ := Option.map_eq_some_iff.1 ((f c' log).2.symm.trans b)
  exact ⟨w, a', s, b', (Final.Proof.relation_iff _ _ m _ _).1 valid, fun v m => (Final.Proof.right_iff ..).1 (right v m)⟩
end Proof
variable {J : Final.Beside}
/-- Kits on one master read one vector off its digest. -/
theorem Proof.oneVector (kit) {c log a b} (u : (J.sets kit).safeguardExtractor c log = some a) (v : (J.sets (J.keeper (J.guardOf kit))).safeguardExtractor c log = some b) : a.1 = b.1 := by
  let U := bitCheckTypes Unit Unit Unit Unit; let f : U.Package → ProofFiles := fun _ => CodeToy.Argument.noFiles
  obtain ⟨-, s, i⟩ := J.alike kit; simp only [Site.stamp, Prod.mk.injEq] at s
  let S kit := ((J.sets kit).setup 0).schedules.guarded ⟨⊤, ⊤, ⊤, ⊤⟩
  have k := Guarded.bare_extracted (S := S kit) (S' := S (J.keeper (J.guardOf kit))) s.2.2.2 s.1 s.2.1 s.2.2.1 (congrArg Index.spare i :) rfl rfl U f c log
  exact Option.some.inj ((Final.Proof.extractedAny _ U c log a u).symm.trans (k.trans (Final.Proof.extractedAny _ U c log b v)))
theorem joins (one : Sets.OneFrame J.sets) : (kits J).Joins (J.sets · |>.extractor) (J.sets · |>.safeguardExtractor) (Sets.extractor J.sets) (safeguardsExtractor J) := by
  have opened d log (s : Safeguards J) (all : ∀ master, (J.sets (J.keeper master)).safeguardExtractor (d master) log = some (s.1 _)) : safeguardsExtractor J d log = some s := by
    have e : ∃ s : Safeguards J, ∀ master, (J.sets (J.keeper master)).safeguardExtractor (d master) log = some (s.1 _) := ⟨s, all⟩
    refine (dif_pos e).trans (congrArg some (Subtype.ext (funext fun kit => Subtype.ext ?_)))
    exact (e.choose.2 kit).trans ((congrArg Subtype.val (Option.some.inj ((e.choose_spec (J.guardOf kit)).symm.trans (all _)))).trans (s.2 kit).symm)
  refine ⟨fun c log all => ?_, fun d log all => ?_, fun _ _ _ => Sets.Proof.found.2, opened⟩
  · obtain ⟨_, m⟩ := Option.ne_none_iff_exists'.1 (all 0); obtain ⟨w, m, -⟩ := Sets.Proof.lifts one m
    exact ⟨w, m, fun _ => Sets.Proof.moves one w (Sets.Proof.found.1 m)⟩
  choose g e using fun kit => Option.ne_none_iff_exists'.1 (all kit)
  have k master : (J.sets (J.keeper master)).safeguardExtractor (d master) log = some (g _) := (congrArg (fun j => (J.sets (J.keeper master)).safeguardExtractor (d j) log) (J.keeps master)).symm.trans (e _)
  exact ⟨⟨g, fun kit => Proof.oneVector kit (e kit) (k _)⟩, opened _ _ _ k, e⟩
def digests (c : (kits J).Told) : List Commitment := c.1 :: List.ofFn c.2
theorem Proof.digests (c : (kits J).Told) : (digests c).length ≤ 8 + (J.guards - 7) ∧ c.1 ∈ digests c ∧ ∀ j, c.2 j ∈ digests c :=
  ⟨by rw [Beside.digests, List.length_cons, List.length_ofFn]; show J.guards + 1 ≤ _; omega, .head _, fun _ => .tail _ (List.mem_ofFn.2 ⟨_, rfl⟩)⟩
/-- An opening to another secret needs a collision. -/
theorem opened {P} {pre : DeterministicOracleAlgorithm P} {w} (first : FewAlg pre w Any) :
    (kits J).Opened (J.sets · |>.extractor) (J.sets · |>.safeguardExtractor) pre fun q => collisionErrorAt (10 + (J.guards - 7)) (w + q + 2 ^ 48) + 1 / 2 ^ 250 := by
  let S kit := ((J.sets kit).setup 0).kernel; have c kit := Final.Proof.checked ((J.sets kit).setup 0).accepted
  have calls kit : (S kit).queries + (S kit).guard.queries + 2 * (S kit).index.counts.sum ≤ 2 ^ 48 := (c kit).2.1
  refine ⟨GameOn.ruled (GameOn.via (openGame digests (Keyed.Beside.Proof.digests · |>.1) first (fun _ : Unit => ((J.sets 0).setup 0).protocols.model) (fun _ => (S 0).index.pieces) (fun _ => (S 0).model.scheme.extract)
      (fun _ => Final.Proof.opened (one := (S 0).spun.model) ((S 0).model.decodes (Guarded.sides (c 0).1.passes).1) trivial) (fun _ => rfl) (fun c _ => c.1) (fun c _ => (Keyed.Beside.Proof.digests c).2.1) fun _ _ _ => ?_)
      (⟨(), ·⟩) (fun _ _ _ => rfl) fun _ _ _ _ => id),
    GameOn.ruled (openGame digests (Keyed.Beside.Proof.digests · |>.1) first (fun j => ((J.sets (J.keeper j)).setup 0).safeguardPart) (fun j => (S (J.keeper j)).index.pieces) (fun j => (S (J.keeper j)).indexScheme.extract)
      (fun j => Final.Proof.opened (one := (S (J.keeper j)).spun.safeguard) (Guarded.index_decodes (c _).1.passes) trivial) (fun _ => rfl) (·.2) (Keyed.Beside.Proof.digests · |>.2.2) fun j _ _ => ?_)⟩
  · have a : 41 * (S 0).code.n + 46 ≤ (S 0).queries := le_max_right _ _; have n := (S 0).index.length_pieces; have := calls 0
    exact few_le (few_commit _ (small_salted ((S 0).model.sizes (Guarded.sides (c 0).1.passes).1).1) rfl (Nat.zero_le _) ..) (show 41 * (S 0).code.n + 46 + (S 0).index.pieces.length ≤ _ by omega)
  · let A := S (J.keeper j); have b : 41 * A.guard.code.n + 46 ≤ A.guard.queries := le_max_right _ _; have n := A.index.length_pieces
    have : A.queries + A.guard.queries + 2 * A.index.counts.sum ≤ 2 ^ 48 := calls _
    exact few_le (few_commit _ (small_salted (A.safe.sizes (Guarded.sides (c _).1.passes).2).1) rfl (Nat.zero_le _) ..) (show 41 * A.guard.code.n + 46 + A.index.pieces.length ≤ _ by omega)
variable {k : ℕ} (few : J.guards ≤ 16 * k)
include few
theorem Proof.collide {q n m : ℕ} (le : n ≤ m) : collisionErrorAt (10 + (J.guards - 7)) n + 1 / 2 ^ 250 ≤ k * (q / 2 ^ 128 + 47 / 2 ^ 125 + 2 * collisionError m + 1 / 2 ^ 250 + setupError) :=
  (add_le_add le_add_self le_rfl).trans (summed (extra := 0) (total := 0) (by simp) le (by have := (J.guardOf 0).pos; omega))
end Beside
end KL.Keyed
