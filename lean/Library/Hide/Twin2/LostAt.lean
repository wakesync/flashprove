-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
Hide/Twin2/LostAt.lean: how often world I aborts at the maker with explicit salts, from bounds on the kinds. About definitions, not programs.
-/
import Hide.Twin2.LostI
import Hide.Twin2.Ideal
set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace FlashProve.Compiler.Twin2
open VerifiableInference HashCore.Hide.Twin2 FlashProve.Compiler.Twin

variable {T : ServiceTypes} {Safeguard Verdict Secrets Report : Type} {Tape : T.Mode → Type} {protocol : T.Mode → Protocol T.Weights Safeguard Verdict}
  (honest : Honest protocol Secrets Tape Report) (S : Finset At) (S' : T.Mode → Finset Bd) (v : BitString → Option Digest) (cut) (secrets : Secrets) (string : List Bytes)
  (side : Side protocol Report) (keys : List HeldKey)

/-- The start's file is startFiledV's, with labels, randomness and salts beside the value. -/
theorem makerS_file : YieldsFile (makerS honest S S' v cut secrets string side keys).start fun file => ∃ ω x hashes, let made := startFiledV honest string ω x hashes
    file.result.2.2.2 = made.result.2.2 ∧ file.now = made.now ∧ file.shut = made.shut ∧ file.again = [] := by
  intro program hp hidden t r hr
  obtain ⟨ω, -, hp⟩ := (PMF.mem_support_bind_iff _ _ _).mp ((PMF.mem_support_iff _ _).mpr hp)
  obtain ⟨randomness, -, hp⟩ := (PMF.mem_support_bind_iff _ _ _).mp hp
  obtain ⟨σ, -, hp⟩ := (PMF.mem_support_bind_iff _ _ _).mp hp
  obtain ⟨o, ho, e⟩ := (PMF.mem_support_map_iff _ _ _).mp hp
  obtain rfl := (PMF.mem_support_pure_iff _ _).mp ho
  unfold fileV at e
  split at e
  · obtain rfl := Option.some.inj e
    obtain ⟨z, hz, rfl⟩ := map_support ((congrFun (congrArg DFunLike.coe (runI_map hidden _ _ t)) _).symm.trans_ne hr)
    have hz : runI hidden (DeterministicOracleAlgorithm.bind _ fun hashes => .done (startFiledV honest string ω _ hashes)) t (some z) ≠ 0 := hz
    rw [runI_map] at hz
    obtain ⟨y, -, rfl⟩ := map_support hz
    exact ⟨ω, _, y.1, rfl, rfl, rfl, rfl⟩
  · cases e

theorem rows_makerS : RowsOf honest.drafter (HasUse [6, 23, 24, 26]) (makerS honest S S' v cut secrets string side keys) fun k => logEntries k.2.log where
  start program hp hidden t r hr e mem := by
    obtain ⟨ω, x, hashes, a, b, c, -⟩ := makerS_file honest S S' v cut secrets string side keys program hp hidden t r hr
    rw [a] at mem
    rw [b, c]
    exact (split_perm (classOf honest ω x.1) _).symm.subset mem
  first program hp hidden t r hr e mem := by
    obtain ⟨-, -, -, -, -, -, d⟩ := makerS_file honest S S' v cut secrets string side keys program hp hidden t r hr
    exact d ▸ mem
  draft k b := draftFrom_again S' v side k.2 b _
  programs := programs_drafter honest

variable {honest secrets string keys} {admits sizes} (form : honest.Form admits sizes) (starts : honest.Starts secrets string) (members : Batch T.Mode → List (ClientRequest × Bool))
  (texts : ∀ b, side.texts b = (members b).map fun member => (member.1.prompt, member.1.output)) (ok : Batch T.Mode → Prop)
  (may : ∀ b, ok b → honest.Valid secrets ∧ admits b.mode ((members b).map (·.1)) ∨ secrets = honest.blank ∧ members b = [])

include form starts texts may in
/-- **World I's abort at the honest maker**, from the start's abort, the batches' aborts at states that know t inputs, the counts, and the two kinds of questions at the start's hidden inputs. -/
theorem lost_at {leak bounds} (hides : honest.Hides leak admits bounds) (nodup : keys.Nodup) (told' : Batch T.Mode → Told Report → PMF (Told Report))
    (tells : ∀ b coins randomness tape, side.told b (honest.slot tape) = told' b (honest.told ⟨secrets, string, ⟨b.mode, members b⟩, coins, randomness⟩ tape))
    {good : (makerS honest S S' v (startOk honest) secrets string side keys).Kept → Prop} (shelved : ∀ k, good k → GoodS honest keys v string S S' secrets side k)
    (table : Table) (slots : ℕ) {start pre entries most n₀ all : ℕ} {δ₀ δ ε e₁ e₂ : ℝ≥0∞}
    (counts : FileSizes honest.drafter (makerS honest S S' v (startOk honest) secrets string side keys) table (fun mode => (protocol mode).slots) slots
      good ok start pre entries most) (few : Sparse n₀ table)
    (first : (markedI honest.drafter (HasUse [6, 23, 24, 26]) (makerS honest S S' v (startOk honest) secrets string side keys) table (fun mode => (protocol mode).slots) slots).start none ≤ δ₀)
    (abort : ∀ t s b, Knows (makerS honest S S' v (startOk honest) secrets string side keys) (fun k => logEntries k.2.log) good most t s → Functional (logEntries s.2.1.2.log) → ok b →
      (markedI honest.drafter (HasUse [6, 23, 24, 26]) (makerS honest S S' v (startOk honest) secrets string side keys) table (fun mode => (protocol mode).slots) slots).batch s b none ≤
        δ + t * ε)
    (hit : sizes.oracles / 2 ^ 256 + (2 * sizes.slots + sizes.batch : ℕ) / 2 ^ 512 + 3 * sizes.oracles * (2 * sizes.slots + sizes.batch : ℕ) * bounds.guess ≤ ε)
    {scheduler} (fits : ∀ view, ∀ b ∈ scheduler view, ok b) {adversary : Commitment → List ProofFiles → Adversary (proofsOnly T.Mode (List ProofFiles) Report)} {q parts n : ℕ}
    (bounded : ∀ c p, (adversary c p).Bounded q parts 0) (room : n₀ + start + q + n * (pre + entries + 4 * most) ≤ all)
    (cls : (makerS honest S S' v (startOk honest) secrets string side keys).Kept → BitString → Prop)
    (rows : ((World.tested _ (firstTest honest.drafter (HasUse [6, 23, 24, 26]) (makerS honest S S' v (startOk honest) secrets string side keys) table (fun mode => (protocol mode).slots) slots
        cls)).experiment scheduler adversary n).run none ≤
      ((looseI honest.drafter (HasUse [6, 23, 24, 26]) (makerS honest S S' v (startOk honest) secrets string side keys) table (fun mode => (protocol mode).slots) slots).experiment
        scheduler adversary n).run none + e₁)
    (others : ((World.tested _ (firstTest honest.drafter (HasUse [6, 23, 24, 26]) (makerS honest S S' v (startOk honest) secrets string side keys) table (fun mode => (protocol mode).slots) slots
        fun k x => ¬ cls k x)).experiment scheduler adversary n).run none ≤
      ((looseI honest.drafter (HasUse [6, 23, 24, 26]) (makerS honest S S' v (startOk honest) secrets string side keys) table (fun mode => (protocol mode).slots) slots).experiment
        scheduler adversary n).run none + e₂) :
    ((draftedI honest.drafter (HasUse [6, 23, 24, 26]) (honest.makerI (startLetters honest S S' v (startOk honest) secrets string) secrets string side) table
      (fun mode => (protocol mode).slots) slots).experiment scheduler adversary n).run none ≤ δ₀ + (n * δ + n * (all * ε)) + e₁ + e₂ := by
  rw [experiment_salted honest S S' v (startOk honest) secrets string side keys form nodup fun _ _ h => h]
  have r := rows_makerS honest S S' v (startOk honest) secrets string side keys
  refine lost_kinds r cls (later_counted _ _ _ _ _ _ drafter_salts (counted_of r counts few first abort fun s b g okb guess => le_trans ?_ hit) fits bounded room) rows others
  have good := shelved _ g
  have runs := runs_of form starts members ok may good.2.1 good.2.2 okb
  exact batch_guess form good.1 S' v side b (texts b) hides runs (told' b) (tells b _ _) (seated_few form good.1 S' v side b (texts b) runs) _ _ _ table slots s rfl guess

end FlashProve.Compiler.Twin2
