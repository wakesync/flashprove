-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import KL.RoomsProof
import Proofs.Base.Faithful

/-! Length variants have one model. -/

namespace Proofs.Formats
open Statements KL.Ends

theorem start_core {U V : Lineup} (k : U.core = V.core) {x s r q s' r'} : (U.members x ⟨U.cards, s, r, false⟩ q).map (·.ends.start) = (V.members x ⟨V.cards, s', r', false⟩ q).map (·.ends.start) := by
  rcases U with _ | _ | _ | _ | ⟨⟨_, _⟩⟩ | _ <;> rcases V with _ | _ | _ | _ | ⟨⟨_, _⟩⟩ | _ <;> cases k <;> first | rfl | exact Lineup.map_members (·.ends.start)

theorem players (files : ParsedVerifierDescription) (i) : let f (P : Player) : LanguageModel := ⟨P.ends.vocabulary, P.ends.start, P.logits⟩
    (files.variant i).functions.map f = (files.variant 0).functions.map f := by
  have h := files.alike i
  have core := Lineup.bytes_inj h.function.1
  have laid : (files.contents i).layout.laid = (files.contents 0).layout.laid := congrArg (·.laid) h.layout
  have a : (files.variant i).functions.map (fun P => (P.ends.vocabulary, P.logits)) = (files.variant 0).functions.map fun P => (P.ends.vocabulary, P.logits) := by
    refine (Lineup.core_cards core fun x => (x.2.1, x.2.2.1.1)).trans ?_
    show (Lineup.members _ ((files.contents i).layout.laid.length == 3) _ _).map _ = _
    rw [laid]; exact Lineup.same_weights (·.2)
  have b : (files.variant i).functions.map (·.ends.start) = (files.variant 0).functions.map (·.ends.start) := by
    show (Lineup.members _ ((files.contents i).layout.laid.length == 3) _ (files.contents i).schedules.terms.toManner).map _ = _
    rw [laid, h.function.2]; exact start_core core
  intro f
  generalize (files.variant i).functions = l, (files.variant 0).functions = m at a b
  induction l generalizing m with
  | nil => cases m; exacts [rfl, nomatch b]
  | cons P l ih =>
    cases m; · cases b
    obtain ⟨a, a'⟩ := List.cons.inj a; obtain ⟨b, b'⟩ := List.cons.inj b; obtain ⟨v, w⟩ := Prod.mk.inj a
    exact congrArg₂ List.cons (by simp only [f, v, w, b]) (ih _ a' b')

theorem gives_at (files : ParsedVerifierDescription) (i) : constrainedModelOf (files.variant i) = some files.toConstrainedModel := by
  obtain ⟨P, one, e⟩ := ParsedVerifierDescription.gives_iff.1 files.gives
  have k := players files i
  rw [show (files.variant 0).functions = [P] from one] at k
  obtain ⟨Q, l, own, same, none⟩ := List.map_eq_cons_iff.1 k
  cases List.map_eq_nil_iff.1 none
  have c := files.conditions_at i
  refine ParsedVerifierDescription.gives_iff.2 ⟨Q, own, ?_⟩
  rw [same.trans (congrArg (·.model) e).symm, ← show files.IsWeights = (files.variant i).meaning.Format from congrArg (·.1) c, ← show files.IsSafeguard = (files.variant i).meaning.Shaped from congrArg (·.2) c]

theorem isWeights_at (files : ParsedVerifierDescription) (i) : files.IsWeights = (files.variant i).meaning.Format :=
  congrArg (·.1) (files.conditions_at i)

end Proofs.Formats
