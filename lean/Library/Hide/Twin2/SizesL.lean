-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
Hide/Twin2/SizesL.lean: LinkSizes at the salted makers, late. About definitions, not programs.
-/
import Hide.Twin2.CountsAtL
import Hide.Twin2.RowsAtL
set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace FlashProve.Compiler.Twin2
open VerifiableInference HashCore.Hide.Twin2 FlashProve.Compiler.Twin

/-- After its run the table holds a program's questions. -/
theorem runI_asked {α β : Type} (hidden : Entries) (f : α → DeterministicOracleAlgorithm β) : ∀ (p : DeterministicOracleAlgorithm α) (t : Table) (r : β × Table),
    runI hidden (p.bind f) t (some r) ≠ 0 → Asked r.2 p
  | .done _, _, _, _ => trivial
  | .query x next, t, r, h => by
    obtain ⟨z, hz, hr⟩ := obind_support h
    have at_ : z.2 x = some z.1 := by
      unfold askI at hz
      split at hz
      · simp at hz
      · obtain ⟨y, hy, e⟩ := (PMF.mem_support_map_iff ..).1 hz
        obtain rfl := Option.some.inj e
        obtain ⟨d, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hy
        show (t x).or _ = _
        cases t x <;> simp
    have grows : Within z.2 r.2 := by
      rw [runI_eq] at hr
      obtain ⟨w, hw, e⟩ := (PMF.mem_support_map_iff ..).1 hr
      split_ifs at e
      obtain rfl := Option.some.inj e
      exact (runL_asked _ _ w hw).1
    exact ⟨z.1, grows _ _ at_, runI_asked hidden f (next z.1) z.2 r hr⟩

variable {T : ServiceTypes} {Safeguard Verdict Secrets Report : Type} {Tape : T.Mode → Type} {protocol : T.Mode → Protocol T.Weights Safeguard Verdict}
  {honest : Honest protocol Secrets Tape Report} {later : LinkStrategies protocol Secrets Tape} {links : ℕ} {admits sizes}
  (formLinks : honest.FormLinks later links admits sizes) {secrets : Secrets} {string : List Bytes} (starts : honest.Starts secrets string)
  (drawn : ∃ h, string = (drawString (protocol honest.first).randomString).evaluate h) (v : BitString → Option Digest) (keys : List HeldKey)
  (covers : Covers keys (protocol honest.first).model.copies sizes.oracles) (S : Finset At) (S' : T.Mode → Finset Bd) (side : Side (T := livesTypes later) protocol Report) (table : Table)

theorem start_asked (program r) (a : (makerSL honest later links v secrets string S S' side keys).start (some program) ≠ 0) (b : runI [] program table (some r) ≠ 0) :
    Asked r.2 ((preOf (protocol honest.first)).withValues v) := by
  obtain ⟨ω, -, a⟩ := (PMF.mem_support_bind_iff ..).1 a
  obtain ⟨ρ, -, a⟩ := (PMF.mem_support_bind_iff ..).1 a
  obtain ⟨σ, -, a⟩ := (PMF.mem_support_bind_iff ..).1 a
  obtain ⟨o, ho, e⟩ := (PMF.mem_support_map_iff ..).1 a
  obtain rfl := (PMF.mem_support_pure_iff ..).1 ho
  obtain ⟨p, e', rfl⟩ := Option.map_eq_some_iff.1 e
  unfold fileV at e'
  split_ifs at e'
  obtain rfl := Option.some.inj e'
  exact runI_asked [] _ _ table r ((DOA.bind_assoc _ _ _) ▸ b)

include formLinks starts drawn covers in
/-- **Late.** -/
theorem linkSizes_late : LinkSizes (makerSL honest later links v secrets string S S' side keys) table
    (fun k m => (linkDrawsS later S keys).map (linkAtS' honest later v secrets string keys k m)) (fun k : KeptS later => logRows k.2.2.log) (GoodL honest later links secrets string keys S)
    (fun k t => OnBase honest later secrets string keys k ∧ Asked t ((preOf (protocol honest.first)).withValues v)) links
    (sizes.start - (protocol honest.first).randomString.length) sizes.start :=
  .of_rows ((atRows_late honest later links v secrets string S S' side keys).lateWith table links (fun _ => linkDrawsS later S keys) _ (fun _ _ h le => (Asked.mono le h).1)
    (start_asked v keys S S' side table)) fun k n t r g _ => size_late formLinks starts drawn v keys covers S k n t r g

end FlashProve.Compiler.Twin2
