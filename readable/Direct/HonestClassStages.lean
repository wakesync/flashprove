-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The stages of a class's batch, for the honest prover. -/
import Direct.ClassKind
import Direct.HonestBatch
import Direct.TilesServing
noncomputable section
attribute [-instance] Readable.Direct.decoded Readable.Direct.strict
namespace Readable.Menu.Class
open KL KL.Spec Direct Model List
variable [Setting] [Booked] {K : Class} {Y b G T promised x n r m l} (P : K.Plans Y b G T promised x n r m l)
include P
theorem Plans.completes {A own length} {L : Direct.Ledger} {o : Oracles.V} {weights guard : (List ℕ → Direct.F) → Tensors} : let _ := K.ends; let Q := x.seating
    Hears Q G T → KeepsValue (@Hybrid.scanWays.V _ (K.outline allChannels) x.scans) → Coherent b.data → K.cards = 8 ∧ cardCount = 8 →
    (Paging ∧ ∀ T ∈ K.trees Y, ∀ x ∈ T.areas, x.Padded) → L.Reads o.stack[0]! length wts → L.Reads o.stack[1]! (2 ^ 23) guardWts →
    (∀ h, L.path h → let w := weights (h.leaves wts); let g := guard (h.leaves guardWts)
      (∀ θ, inTrees (x.oracles.zip (K.trees Y)) x.guard h.leaves θ → Lodged r (x.guard + 1) w g θ) ∧ (∃ a, Rolled Q (h.leaves 14) a) ∧
      ServesBranch { b with rules := b.rules ++ promised } w g (Rolled Q (h.leaves 14))) → Caters A Q own L →
    Completes A (stages.V K Y K.ends x Q own) (own "verdict") o L n := by
  intro _ Q hears keeps c cards ⟨paging, padded⟩ first second filled aim least spare widest lastMasks i s O le
  let _ := A.walk; let _ := A.judge; have := Fact.mk keeps; have R := P.renders
  unfold stages.V; goes; rename_i order
  refine .lift (hp_lift (hp_lift (hp_lift (hp_lift (hp_lift (hp_ghost ?_))))))
  let Z := inTrees (x.oracles.zip (K.trees Y)) x.guard
  obtain ⟨R₀, since⟩ := O.rest (A := A) (least := least) (spare := spare) (widest := widest) (lastMasks := lastMasks) le_rfl (f := Mind.tabled Q Z x.stages)
    (fun _ e => Function.update_of_ne e ..) fun _ _ u => funext fun _ => by simp [Ledger.tables, Ledger.think, Mind.tabled, u.leaves]
  set a₀ : Spot' := ⟨_, L.think (Mind.tabled Q Z x.stages), 0⟩
  have lt := P.filed.ids.2.2 x.guard (by simp); have room := P.room.trans_le le; have low y p := (P.below y p).trans_le le
  have full h (p : L.path h) : Fulfils Q Z x.stages h.leaves (a₀.θ h) := let ⟨k, ⟨_, a⟩, y⟩ := filled h p; let ⟨_, z⟩ := P.tensors
    R.fulfils hears (k _ z) (fun _ e => ⟨fun q u => (e _ ((P.low _ (of_mem_zip u).1).trans lt)).trans (z.1 q u), (e _ lt).trans z.2⟩) y a
  obtain ⟨_, p⟩ := O.sure.some; have k := (filled _ p).1 _ (full _ p).stocks
  refine .bind (.forIn (fun _ _ => Resty A a₀ ⟨{i | i < s.count}, 0, 0⟩) ⟨0, _, R₀⟩ (fun _ q _ _ _ _ e h => ?_) fun _ d w h =>
    (h.registerRows room (fun _ => id) ?_).then fun _ _ _ h => h.1.setPages.then fun _ _ _ h => ?_)
  · have u : q ∈ x.oracles.zip (K.trees Y) := by simp [e]
    obtain ⟨a, b⟩ := of_mem_zip u
    exact (h.registerRows ((P.low _ a).trans room) (fun _ => id) (supplies_tree (P.fine _ b) ((P.fine _ b).tame (padded _ b)) fun g D μ t =>
      ((full g t.path).stocks.1 q u).trans (tensor_congr fun _ _ => (first.2.2 g D μ (since g D μ t) ..).symm))).then fun _ _ _ p => .pure p.1
  · refine supplies_kept (k := guardLayout) nofun second.1.ge fun g D μ t => ⟨fun part _ j => (congrFun (full g t.path).stocks.2 _).trans ?_, fun e => nomatch second.1.symm.trans e⟩
    refine .trans ?_ (show stackRows _ (guardLayout.entry cardCount (o.stack[1]!.oracle.code.length / cardCount) part (Readable.volume guardOracle[part]!.columns) j) = _ from rfl)
    erw [second.2.1, cards.2]; exact (second.2.2 g D μ (since g D μ t) ..).symm
  refine .bind (.forIn (fun _ _ => Resty A a₀ ⟨{i | i < s.count}, 0, 0⟩) h.1 (fun _ root _ _ _ _ e h => (h.hashRegions fun t v => R.housed c paging k low
    (P.roots t (mem_flatten.2 ⟨root, by simp [e], v⟩))).then fun _ _ _ h => h.then fun _ _ _ p => .pure p.1) fun _ d w h => ?_)
  exact (R.completes hears c (cards.1.trans cards.2.symm) paging k order room low full h le_rfl aim fun _ _ _ _ h k =>
    h.setPages.then (by rintro _ _ ⟨v, _⟩ ⟨h, rfl, rfl⟩; exact k v h)).mono
    fun _ _ _ => .imp_right (.imp_left fun k h D μ u => (k h D μ u).imp_left (since h D μ))
end Readable.Menu.Class
