-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
Hide/Twin2/StartTied.lean: what the unsalted start keeps, tied to the honest side: first attempts kept at every mode, the data of each copy, and statements that ask at use 9 only.
-/
import Hide.Twin2.StartShown

set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace FlashProve.Compiler.Twin2
open VerifiableInference HashCore.Hide.Twin2 HashCore.Hide.Twin2.Addr FlashProve.Compiler.Twin

local notation "Alg" => DeterministicOracleAlgorithm

variable {Name Secret Weights Safeguard Verdict : Type}

def heads (a x y : Bytes) : Alg Bytes := do
  pure (a ++ (← hash (tagged 9 x)) ++ (← hash (tagged 9 y)))

theorem heads_free (a x y : Bytes) : (heads a x y).withValues unasked = heads a x y := by
  have free : ∀ z, unasked ((tagged 9 z).flatMap fun byte => (List.range 8).map byte.toNat.testBit) = none := fun z => if_neg (quiet_tagged (by norm_num) (by simp) z)
  show DeterministicOracleAlgorithm.withValues unasked (.query _ fun d => .query _ fun d' => .done _) = _
  simp only [DeterministicOracleAlgorithm.withValues, free]
  rfl

section
variable [DecidableEq Name] (ω : At → Digest) (secret : ℕ) {part : Committed Name Secret} (hashes : Bytes) (string : List Bytes) (prover : part.Prover) {shape : ℕ → TreeShape}

theorem release_tied (e : shape secret = part.anchor.2) (played : Played ω secret (prover.held string (coinsOf shape ω secret)).trim) :
    let held := prover.held string (coinsOf shape ω secret)
    let made := bare (labRun ω (releaseA secret part string hashes prover)).1
    (held.play (coinsOf shape ω secret).tosses).result.2 = true ∧ (∀ c, 1 ≤ c → c ≤ part.copies → made.data c = (held.offline (coinsOf shape ω secret).tosses).data c) ∧
      ∀ c, (made.statement c).withValues unasked = made.statement c := by
  intro held made
  have gives := (release_trim ω secret hashes string prover e played.regular played.finds played.kept).1
  have same : heldPlay ω secret held.trim = held.play _ := heldPlay_trim ω secret played.regular
  refine ⟨same ▸ played.kept, fun c a b => (gives.data c).trans ?_, fun c => ?_⟩
  · rw [same]
    have lt : c - 1 < part.copies := by omega
    refine Prod.ext rfl ?_
    have n : held.copies = part.copies := rfl
    simp [Offline.data, Held.offline, n, List.getD_eq_getElem?_getD, lt, show 1 + (c - 1) = c by omega]
    rfl
  · show ((labRun ω (releaseA secret part string hashes prover)).1.statement c).withValues unasked = _
    exact (congrArg _ (gives.statement c)).trans ((heads_free ..).trans (gives.statement c).symm)
end

theorem both_tied (protocol : Protocol Weights Safeguard Verdict) (committers : protocol.Committers) (string : List Bytes) (hashes : Bytes × Bytes) (ω : At → Digest)
    (copies : ∀ part ∈ protocol.safeguard, part.copies = protocol.model.copies) :
    let coins := coinsOf (anchorShapes protocol) ω
    let helds := committers.held string coins
    let kept := keptOf (labRun ω (bothA protocol committers string hashes)).1 string hashes
    (∀ entry ∈ (helds.map Held.trim).zipIdx, Played ω entry.2 entry.1) →
      (∀ entry ∈ helds.zipIdx, (entry.1.play (coins entry.2).tosses).result.2 = true) ∧
      (∀ c, 1 ≤ c → c ≤ protocol.model.copies → let data := (helds.zipIdx.map fun h : Held protocol.Name × ℕ => h.1.offline (coins h.2).tosses).map fun x : Offline protocol.Name => x.data c
        kept.model.data c = data.getD 0 ([], []) ∧ kept.safeguard.data c = data.getD 1 ([], [])) ∧
      ∀ c, (statementsOf kept c).withValues unasked = statementsOf kept c := by
  obtain ⟨model, safeguard⟩ := committers
  have shapes : ∀ part, protocol.safeguard = some part → anchorShapes protocol 1 = part.anchor.2 := fun part e => by simp [anchorShapes, e]
  have zero : anchorShapes protocol 0 = protocol.model.anchor.2 := rfl
  simp only [Protocol.Committers.held, bothA, keptOf, statementsOf, skip_bind, skip_pure]
  generalize anchorShapes protocol = shape at shapes zero ⊢
  revert safeguard shapes copies
  generalize protocol.safeguard = guard
  intro copies safeguard shapes played
  cases guard with
  | none =>
    simp only [Option.pelim_none, List.map_cons, List.map_nil, labRun_bind, labRun_pure, List.zipIdx_cons, List.zipIdx_nil, List.forall_mem_cons, zero_add, List.getD_cons_zero,
      List.getD_cons_succ, List.getD_nil] at played ⊢
    obtain ⟨kept, data, free⟩ := release_tied ω 0 hashes.1 string model zero played.1
    exact ⟨⟨kept, nofun⟩, fun c a b => ⟨data c a b, rfl⟩, fun c => by rw [free]; rfl⟩
  | some part =>
    simp only [Option.pelim_some, List.map_cons, List.map_nil, labRun_bind, labRun_pure, List.zipIdx_cons, List.zipIdx_nil, List.forall_mem_cons, zero_add, List.getD_cons_zero,
      List.getD_cons_succ] at played ⊢
    obtain ⟨kept, data, free⟩ := release_tied ω 0 hashes.1 string model zero played.1
    obtain ⟨kept', data', free'⟩ := release_tied ω 1 hashes.2 string (safeguard part rfl) (shapes part rfl) played.2.1
    exact ⟨⟨kept, kept', nofun⟩, fun c a b => ⟨data c a b, data' c a (copies part rfl ▸ b)⟩, fun c => by rw [free, free']⟩

variable {T : ServiceTypes} {Secrets Report : Type} {Tape : T.Mode → Type}
  {protocol : T.Mode → Protocol T.Weights Safeguard Verdict} (honest : Honest protocol Secrets Tape Report)

theorem startRun_tied {admits sizes} (small : honest.Small admits sizes) {secrets : Secrets} {string : List Bytes} (starts : honest.Starts secrets string) {r} (drawn : r ∈ (lawOf honest.sample).support)
    (ω : At → Digest) (hashes : Bytes × Bytes) (ok : startOk honest ω (heldOf honest secrets string ω r).1) :
    let kept := keptOf (startRun honest secrets string r hashes ω).1 string hashes
    (∀ mode, honest.KeptOffline mode secrets string (coinsAt honest ω) r) ∧
    (∀ mode copy, 1 ≤ copy → copy ≤ (protocol mode).model.copies → let data := (honest.offline mode secrets string (coinsAt honest ω) r).map (·.data copy)
      kept.model.data copy = data.getD 0 ([], []) ∧ kept.safeguard.data copy = data.getD 1 ([], [])) ∧
    ∀ copy, (statementsOf kept copy).withValues unasked = statementsOf kept copy := by
  have copies : ∀ part ∈ (protocol honest.first).safeguard, part.copies = (protocol honest.first).model.copies := fun part m => by
    have h := (small.offline secrets string (coinsAt honest ω) starts r drawn).2 (((honest.committers honest.first secrets r).safeguard part m).held string (coinsAt honest ω 1))
      (by simp only [Honest.held, Protocol.Committers.held]
          refine List.mem_cons_of_mem _ ?_
          generalize (honest.committers honest.first secrets r).safeguard = f
          revert f m
          generalize (protocol honest.first).safeguard = g
          rintro ⟨⟩ f
          exact List.mem_singleton.2 rfl)
    exact h.2.2.2.2.1
  obtain ⟨kept, data, free⟩ := both_tied (protocol honest.first) (honest.committers honest.first secrets r) string hashes ω copies ok
  refine ⟨fun mode => (congrArg (fun x : Σ p : Protocol T.Weights Safeguard Verdict, p.Committers => ∀ entry ∈ (x.2.held string (coinsAt honest ω)).zipIdx,
      (entry.1.play (coinsAt honest ω entry.2).tosses).result.2 = true) (small.oneRelease mode secrets r)).mpr kept, fun mode c a b => ?_, free⟩
  exact (congrArg (fun x : Σ p : Protocol T.Weights Safeguard Verdict, p.Committers => ∀ k : Kept,
      let data := ((x.2.held string (coinsAt honest ω)).zipIdx.map fun h : Held x.1.Name × ℕ => h.1.offline (coinsAt honest ω h.2).tosses).map fun y : Offline x.1.Name => y.data c
      (k.model.data c = data.getD 0 ([], []) ∧ k.safeguard.data c = data.getD 1 ([], [])) ↔ (k.model.data c = data.getD 0 ([], []) ∧ k.safeguard.data c = data.getD 1 ([], []))) rfl).mpr (fun _ => Iff.rfl) _ |>.mp
    ((congrArg (fun x : Σ p : Protocol T.Weights Safeguard Verdict, p.Committers =>
      let data := ((x.2.held string (coinsAt honest ω)).zipIdx.map fun h : Held x.1.Name × ℕ => h.1.offline (coinsAt honest ω h.2).tosses).map fun y : Offline x.1.Name => y.data c
      (keptOf (startRun honest secrets string r hashes ω).1 string hashes).model.data c = data.getD 0 ([], []) ∧
        (keptOf (startRun honest secrets string r hashes ω).1 string hashes).safeguard.data c = data.getD 1 ([], [])) (small.oneRelease mode secrets r)).mpr
      (data c a ((congrArg (·.1.model.copies) (small.oneRelease mode secrets r) :) ▸ b)))

end FlashProve.Compiler.Twin2
