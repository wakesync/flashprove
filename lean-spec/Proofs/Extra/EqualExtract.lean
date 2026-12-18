-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Core.Stable
import Proofs.Extra.EqualBridge
import Proofs.MasterPicked.Binding
import Proofs.MasterSound.Claims

/-! The extractor for masters. -/

noncomputable section
open scoped Classical ENNReal Proofs.Conditions
set_option maxRecDepth 20000
namespace Proofs.Extra.Equal
open Statements Proofs.Front Proofs.Core Proofs.MasterSound Proofs.Picked
open KL.Bridge.Tie (Beneath)
open KL.Bond (rowsOf)
open KL.Final (rowsUnder)

def stackOf {V : ParsedVerifierDescription} (E : MasterComparison V) (frame : Bytes) : KL.Klv.Half :=
  { KL.Cards.Rooted.told (V.contents 0).schedules (rootOf E) false with frame }

def Gives (x : Compared) (C : Commitment) (Q : Trace) (W : Tensors) : Prop :=
  ∃ V, ∃ (E : MasterComparison V) (frame rows : _), x = comparedBy V E ∧
    (∃ told ∈ rowsUnder C Q, rows ∈ told (stackOf E frame) E.description none) ∧ W = tensorsOf E.master.layout rows

def extractor : ReferenceExtractor := fun x C Q => chosen (Gives x C Q)

variable {x x' C Q}

theorem told_iff {h y rows} : (∃ told ∈ rowsUnder C Q, rows ∈ told h y none) ↔ Beneath h.frame y C Q ∧ rows ∈ rowsOf h C Q :=
  ⟨by rintro ⟨_, ⟨⟩, m⟩; exact (Option.ite_none_right_eq_some.1 m).imp_left And.left, fun ⟨a, b⟩ => ⟨_, rfl, (if_pos ⟨a, nofun⟩).trans b⟩⟩

theorem Gives.one {W W'} (a : Gives x C Q W) (b : Gives x' C Q W') : W = W' ∧ x = x' := by
  obtain ⟨V, E, f, r, rfl, m, rfl⟩ := a
  obtain ⟨V', E', f', r', rfl, m', rfl⟩ := b
  obtain ⟨u, m⟩ := told_iff.1 m; obtain ⟨u', m'⟩ := told_iff.1 m'
  obtain ⟨frame, same⟩ := u.one u'
  obtain ⟨format, both, -⟩ := (Proved.labelFixesMaster E E').2.2 same
  have l := lists_told E; have l' := lists_told E'
  have layout : E.master.layout = E'.master.layout := congrArg (·.layout) format
  obtain rfl : r = r' := Option.mem_unique (KL.Cards.Rooted.rows_same (h := stackOf E f) (h' := stackOf E' f') frame
    (l.code.symm.trans ((congrArg (·.code) format).trans l'.code)) (l.rows.symm.trans ((congrArg (·.rows) format).trans l'.rows))
    (l.tails.symm.trans ((congrArg (·.tails) format).trans l'.tails)) ▸ m) m'
  exact ⟨by rw [layout], by simp only [comparedBy, both, layout]⟩

theorem mem_extractor {W} : W ∈ extractor x C Q ↔ Gives x C Q W := chosen_iff fun _ _ a b => (a.one b).1

/-- Rows under the label of a length variant's weights. -/
theorem gives_own {V : ParsedVerifierDescription} {y : KL.Final.Picked} {i} (e : y.setup = V.rooms.setup i) {rows}
    (u : Beneath y.frame (KL.Bridge.reading y.setup.schedules y.setup.layout false) C Q) (m : rows ∈ rowsOf y.files.schedules.model C Q) :
    Gives none C Q (tensorsOf ((V.contents 0).layout.laid.headD []) rows) := by
  have model : y.setup.schedules.model = (V.contents 0).schedules.model := e ▸ (V.alike i).programs.1
  refine ⟨V, none, y.frame, rows, (if_pos rfl).symm, told_iff.2 ⟨?_, ?_⟩, (congrFun (tensorsOf_filter _) _).symm⟩
  · rw [e] at u
    have r : readingOf V i false = readingOf V 0 false := (V.valid.alike i).reading
    exact (congrArg (Beneath y.frame · C Q) r).mp u
  · exact KL.Cards.Rooted.rows_same (h := y.files.schedules.model) (h' := stackOf (V := V) none y.frame) rfl (congrArg (·.code) model) (congrArg (·.rows) model) (congrArg (·.tail) model) ▸ m

theorem own_extracted (C Q) : ∀ W ∈ modelExtractor C Q, W ∈ extractor none C Q := fun W m => by
  obtain ⟨V, y, w, ⟨i, e⟩, m', rfl⟩ := mem_model.1 m
  obtain ⟨v, found, same⟩ := Option.map_eq_some_iff.1 m'
  obtain ⟨u, r, k, z⟩ := MasterPicked.weights_under _ C Q _ found
  have : arrayOf w.1 = r := same.symm.trans (z.trans (KL.Bond.rows_clip (h := y.files.schedules.model) k))
  exact mem_extractor.2 (this ▸ gives_own e u.1 k :)

open FlashProve.Compiler HashCore HashCore.Game KL.Bridge.Tie Proofs.Games in
theorem rows_stable : IsStable rowsUnder bindingErrorForAnyProtocol := by
  intro n a few
  rw [← prob_toSrc, RandomizedAlgorithm.toSrc_withTrace]
  refine (KL.Keyed.Staged.Proof.marked_le (X := KL.AnyFiles.places spelled) (k := 52) (N := n) (fun x => (List.length_append ..).trans_le (add_le_add le_rfl (spelled_few x)))
    (fun h r ys e => by simpa using ((reach_log e).1.bound ((RandomizedAlgorithm.queryBound_toSrc ..).2 few)).2) fun h r ys e won good _ => ?_).trans ?_
  · obtain ⟨C, Q', ⟨rest, cut⟩, told, no⟩ := won
    have all := (reach_log e).2
    rw [List.map_nil, List.append_nil] at all
    have e : mkLog r.2.reverse = logOf h ys := congrArg mkLog all.symm
    rw [← cut, List.reverse_append] at all
    obtain ⟨t, zs, rfl, -, early⟩ := List.map_eq_append_iff.1 all
    have m : List.ofFn C ∈ zs := by
      obtain ⟨x, m, q⟩ := List.mem_map.1 told
      obtain ⟨z, mz, rfl⟩ := List.mem_map.1 (early ▸ List.mem_reverse.2 m)
      exact q ▸ mz
    have e' : mkLog Q'.reverse = logOf h zs := congrArg mkLog early.symm
    have s := suffix_logOf (h := h) (List.suffix_append t zs)
    exact no (MasterPicked.rowsUnder_congr (e' ▸ preimage_eq_all Q') (e ▸ preimage_eq_all r.2) good s (good.pre_stable s (Steps.announced m)))
  · refine le_add_right (ENNReal.div_le_div_right ?_ _)
    generalize 2 ^ 49 = b
    have : (52 + 12) * (n * (n + 1) / 2) ≤ 32 * (n + b + 1) * (n + b + 2) := by have := Nat.div_mul_le_self (n * (n + 1)) 2; nlinarith [Nat.zero_le b, Nat.zero_le (n * b), Nat.zero_le (b * b)]
    exact_mod_cast this

theorem stable : IsStable (fun M Q => (extractor · M Q)) bindingErrorForAnyProtocol := by
  refine fun n a few => le_trans (MeasureTheory.lintegral_mono fun h => MeasureTheory.measure_mono ?_) (rows_stable n a few)
  rintro ⟨_, Q⟩ ⟨C, Q', cut, told, no⟩
  exact ⟨C, Q', cut, told, fun same => no (funext fun _ => congrArg chosen (funext fun _ => by simp only [Gives, same]))⟩

end Proofs.Extra.Equal
