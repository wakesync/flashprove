-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import KL.RoomsProvider
import Proofs.Earlier.VerifierDescription

/-! How the conditions on secrets of a verifier description lie to the implementation's. -/

namespace Statements.ParsedVerifierDescription
variable {scope : KL.Final.PublicFiles → Option ConstrainedModel}

open KL.Ends.Lineup in
/-- The page's comparison of components is the implementation's. -/
theorem alike_iff {a b : KL.Final.Files} : a.Alike b ↔
    (let data (F : KL.Final.Files) := let T := F.schedules
      (T.model, T.guard, F.layout.toLayout, T.common, T.onceKinds, T.onceCerts, T.terms.toManner); data a = data b) ∧
    match a.layout.lineup, b.layout.lineup with
    | .every S .., .every S' .. => S = S'
    | .every S .., .ten S' | .ten S', .every S .. => S.1 = S' ∧ 1024 < S'.cos.size / 64
    | .exact Z b e _, .exact Z' b' e' _ => (Z, b, e) = (Z', b', e')
    | .far Z b e _ _, .far Z' b' e' _ _ => (Z, b, e) = (Z', b', e')
    | .hybrid Z S b e _, .hybrid Z' S' b' e' _ => (Z, S, b, e) = (Z', S', b', e')
    | U, U' => U = U' := by
  refine ⟨fun ⟨p, m, l, f, s⟩ => ⟨by simp only [p, m, l, f], ?_⟩, fun ⟨data, model⟩ => ?_⟩
  · have c := bytes_inj f.1
    generalize a.layout.lineup = U, b.layout.lineup = V at c s
    cases U <;> cases V <;> simp_all [core, lengthy, KL.Ten.Settings.rows, Subtype.ext_iff]
  · constructor <;> split at model <;> simp_all [bytes, lengthy, KL.Ten.Settings.rows]

theorem alike (files : ParsedVerifierDescription scope) (i) : (files.contents i).Alike (files.contents 0) :=
  files.valid.alike i

theorem accepted (files : ParsedVerifierDescription scope) (i : Fin (files.last + 1)) :
    KL.Final.PublicFiles.Accepted ⟨files.contents i, files.settings i, files.sharedSlots i⟩ := files.valid.accepted i

theorem listed (files : ParsedVerifierDescription scope) (i : Fin (files.last + 1)) :
    KL.Final.PublicFiles.Listed ⟨files.contents i, files.settings i, files.sharedSlots i⟩ := files.valid.listed i

theorem formed (files : ParsedVerifierDescription scope) :
    let F (i : Fin (files.last + 1)) : KL.Final.PublicFiles := ⟨files.contents i, files.settings i, files.sharedSlots i⟩
    ∀ i, (F i).Formed ∧ (F i).Unlisted ∧ ∀ j, (F i).schedules.indexFrame = (F j).schedules.indexFrame → (F i).SameIndex (F j) :=
  fun i => ⟨(files.valid.formed i).1.1, (files.valid.formed i).2⟩

theorem formedOnce (files : ParsedVerifierDescription scope) (i : Fin (files.last + 1)) :
    KL.Final.PublicFiles.FormedOnce ⟨files.contents i, files.settings i, files.sharedSlots i⟩ := (files.valid.formed i).1

theorem sameData (files : ParsedVerifierDescription scope) :
    let data (i : Fin (files.last + 1)) := let T := (files.contents i).schedules
      (T.model, T.guard, (files.contents i).layout.toLayout, T.common, T.onceKinds, T.onceCerts, T.terms.toManner)
    ∀ i, data i = data 0 := fun i => (alike_iff.1 (files.alike i)).1

theorem sameModel (files : ParsedVerifierDescription scope) (i : Fin (files.last + 1)) :
    match (files.contents i).layout.lineup, (files.contents 0).layout.lineup with
    | .every S .., .every S' .. => S = S'
    | .every S .., .ten S' | .ten S', .every S .. => S.1 = S' ∧ 1024 < S'.cos.size / 64
    | .exact Z b e _, .exact Z' b' e' _ => (Z, b, e) = (Z', b', e')
    | .far Z b e _ _, .far Z' b' e' _ _ => (Z, b, e) = (Z', b', e')
    | .hybrid Z S b e _, .hybrid Z' S' b' e' _ => (Z, S, b, e) = (Z', S', b', e')
    | U, U' => U = U' := (alike_iff.1 (files.alike i)).2

/-- The implementation's weights are among the page's, and the safeguards are the same. -/
class Wide (files : ParsedVerifierDescription scope) : Prop where
  weights : ∀ M, (files.rooms.setup 0).meaning.Format M → files.IsWeights M
  safeguard : ∀ g, files.IsSafeguard g ↔ (files.rooms.setup 0).meaning.Shaped g

/-- The weights are the same too, and some plans pass their check. -/
class Faithful (files : ParsedVerifierDescription scope) : Prop extends files.Wide where
  back : ∀ M, files.IsWeights M → (files.rooms.setup 0).meaning.Format M
  planned : ∃ plans first, files.last = 0 ∧ (files.rooms.setup 0).Planned (plans 0) ∨ files.rooms.Planned plans first

theorem conditions_eq (files : ParsedVerifierDescription scope) [k : files.Faithful] (i) :
    (files.IsWeights, files.IsSafeguard) = ((files.rooms.setup i).meaning.Format, (files.rooms.setup i).meaning.Shaped) :=
  have e := ((files.alike i).secrets (files.sameSettings i) (files.sharedSlots i) (files.sharedSlots 0)).2
  Prod.ext ((funext fun M => propext ⟨k.back M, k.weights M⟩).trans e.1.symm) ((funext fun g => propext (k.safeguard g)).trans e.2.symm)

theorem gives_iff {F N} : constrainedModelOf F = some N ↔ ∃ P, F.functions = [P] ∧ N = ⟨⟨P.ends.vocabulary, P.ends.start, P.logits⟩, F.meaning.Format, F.meaning.Shaped⟩ := by
  unfold constrainedModelOf
  split
  · rename_i Q k; exact ⟨fun h => ⟨_, k, (Option.some.inj h).symm⟩, fun ⟨P, e, n⟩ => by cases k.symm.trans e; rw [n]⟩
  · rename_i k; exact ⟨nofun, fun ⟨P, e, _⟩ => (k P e).elim⟩

theorem conditions_at (files : ParsedVerifierDescription) (i) :
    (files.IsWeights, files.IsSafeguard) = ((files.rooms.setup i).meaning.Format, (files.rooms.setup i).meaning.Shaped) :=
  have ⟨_, _, k⟩ := gives_iff.1 files.gives
  have e := ((files.alike i).secrets (files.sameSettings i) (files.sharedSlots i) (files.sharedSlots 0)).2
  Prod.ext ((congrArg (·.IsWeights) k).trans e.1.symm) ((congrArg (·.IsSafeguard) k).trans e.2.symm)

theorem wide (files : ParsedVerifierDescription) : files.Wide :=
  ⟨fun M h => (congrFun (congrArg (·.1) (files.conditions_at 0)) M).mpr h, fun g => iff_of_eq (congrFun (congrArg (·.2) (files.conditions_at 0)) g)⟩

theorem faithful (files : ParsedVerifierDescription) {plans first} (ok : files.last = 0 ∧ (files.rooms.setup 0).Planned (plans 0) ∨ files.rooms.Planned plans first) : files.Faithful :=
  { files.wide with back M h := (congrFun (congrArg (·.1) (files.conditions_at 0)) M).mp h, planned := ⟨plans, first, ok⟩ }

end Statements.ParsedVerifierDescription
