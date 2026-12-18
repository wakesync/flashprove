-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Sets in integers beside one another. -/
import Direct.KinOnce
import Direct.Family
import Emit.TwinRoom
noncomputable section
namespace Readable.Family
open KL KL.Klv KL.Bridge Direct
variable (F F' : Family) {files files'} (certs : Certificates)
theorem quiet [F.Expands] : (F.built files certs).suite.Quiet ∧ ((F.built files certs).key 0).slots = (F.room 0).inputs.own.head!.shape.prod := by
  obtain ⟨e, t⟩ := (F.expands 0 (Program.compiles files)).choose_spec; have f := (F.inputs 0).1; have n := (of_decide_eq_true t).1
  obtain ⟨-, a, b, -⟩ := key_formed (H := {}) (Inputs.plain_of f) ((Inputs.plain_of f).twinned f) e n.1 n.2.2.2 fun _ => rfl
  exact ⟨Roster.Built.quiet _ fun g => (Option.isSome_map.symm.trans (Option.isSome_map.symm.trans (congrArg (·.isSome) (a g).2.2)) :), b.2.1⟩
theorem uniform [F.Expands] : let c := (F.built files certs).closed; let c' := (F.built files' certs).closed
    c.tensors = c'.tensors ∧ Set.range c.protocol.weights = Set.range c'.protocol.weights := Roster.Built.uniform _ _ ((F.quiet certs).2.trans (F.quiet certs).2.symm)
theorem bare (g) : (F.room 0).inputs.bare g := by
  have := Inputs.plain_of (F.inputs 0).1; revert this; unfold Inputs.Plain Inputs.bare; cases (F.room 0).inputs.lineup <;> simp
/-- What the programs of a secret read of the inputs. -/
def reads (g : Bool) := let x := (F.room 0).inputs
  bif g then (x.model.map (·.once), x.guardFile, x.choices "guard", x.choices "guard-link") else (x.model.map (·.alone), x.modelFile, x.choices "ranges", x.choices "link")
/-- **Equal inputs give equal programs, rules and readings.** -/
theorem same {g} (e : F.reads g = F'.reads g) : let r := F.room 0; let r' := F'.room 0; let f (x : Inputs) := drawing x.terms.toManner x.lineup
    r.inputs.Same r'.inputs g ∧ (∀ [F.Expands] [F'.Expands] {files certs}, (F.built files certs).rule g = (F'.built files certs).rule g) ∧
    ((g = false → f r.inputs = f r'.inputs) → ∀ C a t x, r.setup.reading g C a t 1 r.inputs.terms.toManner x = r'.setup.reading g C a t 1 r'.inputs.terms.toManner x) := by
  intro r r' f; simp only [Roster.Built.rule, if_pos (F.bare g), if_pos (F'.bare g)]
  obtain ⟨M, m, -⟩ := (Option.any_eq_true ..).1 (F.inputs 0).1; obtain ⟨_, t⟩ := Inputs.texts_model m; have x : (F.room 0).setup.toLayout = @laidOut M := by rw [Room.setup, t]; rfl
  obtain ⟨M', m', -⟩ := (Option.any_eq_true ..).1 (F'.inputs 0).1; obtain ⟨_, t'⟩ := Inputs.texts_model m'; have x' : (F'.room 0).setup.toLayout = @laidOut M' := by rw [Room.setup, t']; rfl
  have y [F.Expands] files := ((F.keyed files 0).1.meant m (F.keyed files 0).2).2; have y' [F'.Expands] files := ((F'.keyed files 0).1.meant m' (F'.keyed files 0).2).2
  cases g <;> simp only [reads, m, m', cond, Option.map, Prod.mk.injEq, Option.some.injEq] at e <;> obtain ⟨e, a, b, d⟩ := e
  · have s := M.once_eq.1.trans (e ▸ M'.once_eq.1.symm); have o := (Room.only_eq M).trans (e ▸ (Room.only_eq M').symm); simp only [Prod.mk.injEq] at s
    refine ⟨.of_eq (by simp only [r, r', Inputs.once, t, t', Except.map, cond, s, a, b, d]), congrArg some ((y ..).1.trans (.trans (funext fun v => ?_) (y' ..).1.symm)), fun u _ _ _ _ => ?_⟩
    · exact (congr (congrArg (fun M : Model => (Ends.Model.ofTen M.settings).Format) e) (tensors_only o 0 v) :)
    · simp only [r, r', Setup.reading, Layout.bytes, x, x', o, Bool.false_eq_true, if_false, if_true, show ∀ M, (@laidOut M).word = [] from fun _ => rfl]; exact congrArg _ (u rfl)
  · have s := M.once_eq.2.trans (e ▸ M'.once_eq.2.symm); simp only [Prod.mk.injEq] at s
    have q : r.inputs.terms.toManner = r'.inputs.terms.toManner := Inputs.terms_model m ▸ Inputs.terms_model m' ▸ congrArg (·.terms.toManner) e
    exact ⟨.of_eq (by simp only [r, r', Inputs.once, t, t', Except.map, cond, s.1, s.2.1, a, b, d]), congrArg some ((y ..).2.trans (s.2.2.2.2.trans (y' ..).2.symm)), fun _ _ _ _ _ => by
      simp only [Setup.reading, q, if_true]; rw [x, x', s.2.2.1]⟩
end Readable.Family
