-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Sets for any function beside one another. -/
import Direct.KinOnce
import Direct.OpenFamily
noncomputable section
namespace Readable
open KL KL.Klv KL.Bridge Direct
namespace OpenFamily.Done
variable {F : OpenFamily} [F.Expands] {files files'} (d : F.Done files) (certs : Certificates)
theorem quiet : (d.built certs).suite.Quiet ∧ ((d.built certs).key 0).slots = (F.room 0).inputs.own.head!.shape.prod := by
  obtain ⟨e, t⟩ := (F.expands 0 (Program.compiles files)).choose_spec; have n := (of_decide_eq_true t).1
  obtain ⟨-, a, b, -⟩ := key_formed (H := {}) (F.ready 0).1 (F.ready 0).2.1 e n.1 n.2.2.2 fun _ => rfl
  exact ⟨Roster.Built.quiet _ fun g => (Option.isSome_map.symm.trans (Option.isSome_map.symm.trans (congrArg (·.isSome) (a g).2.2)) :), b.2.1⟩
theorem uniform (d' : F.Done files') : let c := (d.built certs).closed; let c' := (d'.built certs).closed
    c.tensors = c'.tensors ∧ Set.range c.protocol.weights = Set.range c'.protocol.weights := Roster.Built.uniform _ _ ((d.quiet certs).2.trans (d'.quiet certs).2.symm)
theorem rule {g} (bare : (F.room 0).inputs.bare g) : (d.built certs).rule g = some (if g then F.shape else F.format) := by rw [← (d 0).1.1, ← (d 0).1.2]; exact if_pos bare
end OpenFamily.Done
/-- **The weights' side and the readings**, from the texts. -/
theorem Room.same_weights {r r' : Room} {T T' L} (t : r.inputs.texts = .ok T) (t' : r'.inputs.texts = .ok T') (laid : T.layout = some L ∧ T'.layout = some L) :
    let x := r.inputs; let y := r'.inputs; let c (x : Inputs) := (x.choices "ranges", x.choices "link"); let f (x : Inputs) := drawing x.terms.toManner x.lineup
    ((T.modelFrame, T.modelProof) = (T'.modelFrame, T'.modelProof) → c x = c y → x.Same y false) ∧ ∀ g, (bif g then x.terms.toManner = y.terms.toManner else f x = f y) →
      ∀ C a t z, r.setup.reading g C a t 1 x.terms.toManner z = r'.setup.reading g C a t 1 y.terms.toManner z := by
  refine ⟨fun a b => .of_eq ?_, fun g e _ _ _ _ => ?_⟩
  · simp only [Prod.mk.injEq] at a b; simp only [Inputs.once, t, t', Except.map, cond, a, b]
  · cases g <;> simp only [cond] at e <;> simp only [setup, Setup.reading, t, t', Except.toOption, Option.bind, laid, Option.getD, e, Bool.false_eq_true, if_true, if_false]
end Readable
