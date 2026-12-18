-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import KL.FinalRooms
import Proofs.Base.Faithful
import Proofs.Checks.ParametersEq
import Proofs.Checks.PlacementEq
import Proofs.Hash.SameBlake
import Proofs.Outputs.Defs

/-! Given `OutputsAgree`, the page's `WellFormed`, `ValidOutput` and `nextToken` are the implementation's.
The implementation's weights `v` are tied to the page's `w` by `v.1 = arrayOf w.1`, which holds for `weightsEquiv`. -/

namespace Proofs.Outputs
open Statements KL.Final

variable {S : Setup} {P : KL.Ends.Player}

theorem format_of_one (one : S.functions = [P]) (w : S.Weights) :
    S.layout.branch w.1 = 0 ∧ w.function = some P ∧ P.branch.Format w.tensors := by
  have format : ∀ (F : PublicFiles) (w : F.Weights), (KL.Bridge.pairMeaning F.schedules F.layout).Format w.1 := by
    rintro ⟨_, _ | _, _⟩ w; exacts [w.2.2, w.2.2.1]
  obtain ⟨b, m, f⟩ := (format _ w).1.1
  rw [show KL.Bridge.pair _ _ = [P] from one] at m
  have zero : S.layout.branch w.1 = 0 := Nat.lt_one_iff.1 (List.getElem?_eq_some_iff.1 m).1
  rw [zero] at m; cases m
  exact ⟨zero, by rw [PublicFiles.Weights.function, zero, one]; rfl, f⟩

theorem tensors_of_one (one : S.functions = [P]) (w : S.Weights) : w.tensors = tensorsOf (S.layout.laid.headD []) w.1 := by
  refine Eq.trans ?_ (Check.tensors_eq ..).symm
  rw [PublicFiles.Weights.tensors, KL.Bridge.Layout.at, (format_of_one one w).1]
  cases S.layout.laid <;> rfl

end Proofs.Outputs

namespace Statements
open KL.Final Proofs.Outputs

namespace LanguageModel.Plays
variable {M : LanguageModel} {S : Setup} {P : KL.Ends.Player} (h : M.Plays S P)
include h

theorem function (w : S.Weights) : w.function = some P := (format_of_one h.one w).2.1

theorem terms : M.tokens = S.schedules.terms.vocabulary ∧ M.firstToken = S.schedules.terms.start :=
  have t := (Proof.facts S).2.2.2.2.2 P (by rw [show KL.Bridge.pair _ _ = [P] from h.one]; exact .head _)
  ⟨h.tokens.trans (congrArg (·.vocabulary) t), h.first.trans (congrArg (·.start) t)⟩

theorem wellFormed (x y) : (Before.parametersOf S.toPublicFiles M).WellFormed x y ↔ S.WellFormed x y :=
  PlacementEq.wellFormed_eq S M h.terms.1 h.terms.2 x y

theorem validOutput (w : S.Weights) (x y) : S.ValidOutput w x y ↔ (Before.parametersOf S.toPublicFiles M).WellFormed x y ∧
    (request x y).MeetsScore (gap M.tokens (M.logits (tensorsOf (S.layout.laid.headD []) w.1)) (request x y)) := by
  rw [PublicFiles.ValidOutput, ← h.wellFormed, ← tensors_of_one h.one]
  refine and_congr_right fun well => ?_
  simp only [h.function, Option.mem_def, Option.some.injEq, exists_eq_left', Check.meets_eq, Check.gap_eq Proofs.Hash.sameBlake, h.plain]
  refine iff_of_eq (congrArg _ (funext fun t => ?_))
  simp only [KL.Ends.Request.gaps, KL.Ends.Sampler.plain]
  rw [h.logits w ((KL.Ends.request x y).text.take (t + 1)) fun u m => well.2.2.2.2.2.2.1 u (List.mem_of_mem_take m), h.tokens]

theorem nextToken (w : S.Weights) {words : List ℕ} (small : ∀ u ∈ words.drop 9, u < M.tokens) :
    S.nextToken w words = some (drawnToken M.tokens (M.logits (tensorsOf (S.layout.laid.headD []) w.1)) words) := by
  rw [PublicFiles.nextToken, h.function, ← tensors_of_one h.one, Option.map_some, KL.Ends.Player.sampled, h.plain, drawnToken,
    h.logits w _ (by simpa [request] using small), h.tokens, Check.noise_eq Proofs.Hash.sameBlake, firstMaximum_eq_old, request_eq_old]
  rfl

end LanguageModel.Plays

namespace ParsedVerifierDescription.OutputsAgree
variable {scope : KL.Final.PublicFiles → Option Statements.ConstrainedModel} {files : ParsedVerifierDescription scope}

/-- It is enough to treat one setup at a time. -/
theorem of_scope {scope : KL.Ends.Lineup → Option LanguageModel} (named : scope (files.contents 0).layout.lineup = some files.model)
    (core : ∀ U : KL.Ends.Lineup, scope U.core = scope U)
    (each : ∀ (S : Setup) M, scope S.layout.lineup = some M → ∃ P, M.Plays S P) : files.OutputsAgree :=
  ⟨fun i => each _ _ (((core _).symm.trans ((congrArg scope (Rooms.Proof.near files.rooms i 0)).trans (core _))).trans named)⟩

variable (h : files.OutputsAgree)
include h

theorem tokens (i) : files.model.tokens = (files.contents i).schedules.terms.vocabulary := let ⟨_, p⟩ := h.plays i; p.terms.1
theorem firstToken (i) : files.model.firstToken = (files.contents i).schedules.terms.start := let ⟨_, p⟩ := h.plays i; p.terms.2

theorem branch (i) (v : (files.rooms.setup i).Weights) : (files.contents i).layout.branch v.1 = 0 :=
  let ⟨_, p⟩ := h.plays i; (format_of_one p.one v).1

omit h in
theorem _root_.Proofs.Outputs.laid (i) : (files.rooms.setup i).layout.laid = (files.contents 0).layout.laid :=
  congrArg (·.laid) (files.alike i).layout

theorem tensors (i) (v : (files.rooms.setup i).Weights) : v.tensors = tensorsOf ((files.contents 0).layout.laid.headD []) v.1 := by
  obtain ⟨_, p⟩ := h.plays i
  rw [tensors_of_one p.one, laid]

theorem wellFormed_room (i x y) : (files.parameters i).WellFormed x y ↔ (files.rooms.setup i).WellFormed x y :=
  let ⟨_, p⟩ := h.plays i; p.wellFormed x y

omit h in
theorem _root_.Proofs.Outputs.wellFormed_some (x y) : files.iop.WellFormed x y ↔ ∃ i, (files.parameters i).WellFormed x y := by
  constructor
  · rintro ⟨a, b, c, d, e, f, g⟩
    obtain ⟨i, -, top⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty fun i => (files.parameters i).longest
    exact ⟨i, a, b, c, d, e, f.trans_eq top, g⟩
  · rintro ⟨i, a, b, c, d, e, f, g⟩
    exact ⟨a, b, c, d, e, f.trans (Finset.le_sup (f := fun i => (files.parameters i).longest) (Finset.mem_univ i)), g⟩

theorem wellFormed (x y) : files.iop.WellFormed x y ↔ ∃ i, (files.rooms.setup i).WellFormed x y :=
  (wellFormed_some x y).trans (exists_congr fun i => h.wellFormed_room i x y)

variable {w : files.iop.Weights} {v : files.rooms.Weights} (same : v.1 = arrayOf w.1)
include same

theorem validOutput_room (i x y) : (files.rooms.setup i).ValidOutput (v.at i) x y ↔
    (files.rooms.setup i).WellFormed x y ∧ files.iop.ValidOutput w x y := by
  obtain ⟨_, p⟩ := h.plays i
  rw [p.validOutput, p.wellFormed, laid, show (v.at i).1 = _ from same]
  exact and_congr_right fun well => (and_iff_right ((h.wellFormed x y).2 ⟨i, well⟩)).symm

theorem validOutput (x y) : files.iop.ValidOutput w x y ↔ files.rooms.ValidOutput v x y := by
  simp only [Rooms.ValidOutput, h.validOutput_room same]
  exact ⟨fun k => ⟨(h.wellFormed x y).1 k.1, fun _ well => ⟨well, k⟩⟩, fun ⟨⟨i, well⟩, k⟩ => (k i well).2⟩

/-- With one room, the page's relation is that of the room's setup. -/
theorem validOutput_single (single : files.last = 0) (x y) : files.iop.ValidOutput w x y ↔ (files.rooms.setup 0).ValidOutput v x y := by
  refine Iff.trans (iff_and_self.2 fun k => ?_) (h.validOutput_room same 0 x y).symm
  obtain ⟨i, well⟩ := (h.wellFormed x y).1 k.1
  obtain rfl : i = 0 := Fin.ext (by have : i.1 < files.last + 1 := i.2; show i.1 = 0; omega)
  exact well

/-- The first nine words are the seed and the temperature. The others must be tokens. -/
theorem nextToken {words : List ℕ} (small : ∀ u ∈ words.drop 9, u < files.model.tokens) :
    files.iop.nextToken w words = files.rooms.nextToken v words := by
  obtain ⟨_, p⟩ := h.plays 0
  refine Eq.trans ?_ (p.nextToken v small).symm
  rw [same]; rfl

end ParsedVerifierDescription.OutputsAgree
end Statements
