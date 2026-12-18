-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/WholeTroupe.lean: the premises of KL/WholeCore for several programs on one pair of commitments. After KL/IndexTwoRuns. -/
import KL.WholeCore
import KL.IndexTwoRuns
noncomputable section
namespace KL.Troupe
open FlashProve FlashProve.Compiler VerifiableInference
variable {p : ℕ} [Big p] {I : Type} {C : Troupe p I} {L K first blank trees budget} {w b n g ε}
theorem plainly (x) : Compiler.Whole.Plainly (C.node L first blank trees budget) x := ⟨fun _ _ _ _ _ _ => rfl, fun _ _ _ _ _ _ _ _ => rfl, fun _ h r empty => by
  have start : ((C.dressed first blank (fun _ => True) trees).release first x r).evaluate h = _ := evaluate_bind ..
  intro made own
  rw [show own = _ from congrArg (·.2.headD empty) start]
  exact ⟨rfl, rfl⟩⟩
set_option maxHeartbeats 1000000 in
theorem Steady.passesOnCopy (k : C.Steady w b n g ε) (k' : (C.atLink L K).Steady w b n g ε) {h x mode r ahead copy prompt output π} (rel : C.relation x.1 mode prompt output) (met : C.Met x mode [⟨0, prompt, output⟩]) :
    let honest := C.dressed first blank (fun _ => True) trees; let later := C.later L first blank (fun _ => True) trees
    r ∈ (honest.sample.run (endRule.on h)).support → (∀ f ∈ ahead, f ∈ (later.draw.run (endRule.on h)).support) → π ∈ ((honest.proveOnCopy later mode (x, r, ahead) copy [(prompt, output)] 0).run (endRule.on h)).support →
    Check.at (endRule.on h) ((C.firstAt mode).checkLinked (later.links mode) false ((honest.release first x r).evaluate (endRule.on h)).1 prompt output π.1 π.2) = some () := by
  intro honest later a c made
  obtain ⟨tape, d, made⟩ := OnCopies.mem_prove _ _ made
  have full : r.2.Full 32 := salts_full (x := CodeToy.uniform _) (fun _ => trivial) a
  have full' : tape.2.Full 40 := salts_full (x := CodeToy.uniform _) (fun _ => trivial) d
  have commits : ((honest.release first x r).evaluate (endRule.on h)).1 = (C.firstAt mode).commitment (endRule.on h) (honest.committers mode x r) := by
    have start : (honest.release first x r).evaluate (endRule.on h) = _ := evaluate_bind ..
    rw [← release_commitments.1, started, start]; rfl
  rw [commits]; clear commits
  obtain e | ⟨j, fresh, among, e⟩ := made <;> rw [e]
  · obtain ⟨-, _, -, each⟩ := k.written_first (L := L) (V := fun _ => True) first blank trees _ (searchesFind_on h) x mode r tape ⟨full, full'⟩ _ met (fun _ => littleEndian 32 0) _ rfl
    have := (each 0 _ rfl rel).2.2.2
    rw [id, Spun.beside_zero (by exact files_mark.1 fun _ _ _ _ => rfl)] at this; exact this
  have := (k.servesWithLinks (V := fun _ => True) first blank trees j k' _ (searchesFind_on h) x mode r fresh tape ⟨full, salts_full (x := CodeToy.uniform _) (fun _ => trivial) (c _ among), full'⟩ _ met fun _ => littleEndian 32 0).1 0 _ rfl rel
  exact this
end KL.Troupe
