-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The honest first step of an opening, for a sheet. -/
import Direct.ReduceSheet
import Direct.HonestRuns
import Direct.HonestBits
noncomputable section
namespace Readable.Direct
open KL hiding State
open Sumcheck
attribute [-instance] Readable.Direct.decoded
variable [Setting] {A : Aim} {o : Oracles.V} {s : State} {L : Ledger} {sheet : Sheet} {x : Opening.V}

theorem yields_reduceSheet {y masked lo hi} (m : o.sheets[sheet.number]? = some y) (last : !y.last) (free : y.held ≤ o.bounds sheet.number)
    (oracle : x.oracle = y.oracle) (room : Room o x lo hi) (started : ∀ h (D : Decoding) μ, L.Allows h D μ → Started x s)
    (settled : masked.isSome → ∀ n, L.Settled (L.mind.maskedWeights n)) : YieldsStep A o s L (reduceSheet.V sheet x masked) x.values.key lo hi 0
      (fun left h μ => hiddenNet (L.mind.maskedWeights · h) (μ y.all.key) y.maskedWeights left)
      (fun left => 0 < y.maskedWeights → HandedFor y masked left) (Grown s o) := by
  have is : o.sheets[sheet.number]! = y := by simp only [getElem!_def, m]
  let _ := A.judge
  have mem := Array.mem_of_getElem? m
  refine fun sure => wpg_reduceSheet m (hp_mono (hp_weights sure) ?_)
  rw [is]
  rintro W ⟨o₁, s₁⟩ _ ⟨-, rfl, sure₁, after, frame, pending, -, fixed, entries, known, e, holds⟩
  obtain ⟨D₀, μ₀, fine₀⟩ := sure.shape
  obtain ⟨length, size, -⟩ := sheet_entries (fine₀.sheets.1 y mem) fixed last
  obtain ⟨D₁, μ₁, fine₁⟩ := sure₁.shape
  refine ⟨fine₁.state.1, fun ws s₂ δ gain rowed ok worth => hp_ghost ?_⟩
  obtain ⟨sure₂, after₂, frame₂, -⟩ := sure_gains sure₁ gain
  have after₂ := after_trans after after₂
  let v := L.mind.secret y.all.key
  let H h : ℕ → Values := if y.maskedWeights = 0 then 0 else (L.mind.maskedWeights · h)
  have facts h (D : Decoding) μ (a : L.Allows h D μ) := sheet_entries ((sure.fine h D μ a).1.sheets.1 y mem) fixed last
  have same {h D μ} (a : L.Allows h D μ) : μ y.all.key = v h := funext fun l => a.secret _ l (((sure.sheets _ y m).2.fixed fixed).1 l)
  refine ⟨_, fun n i h => sheetOperand y ws (v h) (H h) n i, fun left h => hiddenNet (H h) (v h) y.maskedWeights left + hiddenPowers y ws (v h) (H h),
    fun h => hiddenPowers y ws (v h) (H h), rfl, sure₂, after₂, gain.pending.trans pending ▸ fun _ => id,
    frame_trans after (sure_gains sure₁ gain).2.1 (frame free) frame₂,
    (show o₁ = _ from e) ▸ grown_weights, fun n i => entries.map₂ (sheetOperand y ws · · n i) ?_, fun o' s' L' on sure' blank k left moved => ?_,
    fun _ _ => rowed.handed size ok, fun h D μ a => ⟨fun _ _ _ => ?_, fun _ r u => (holds_gains (sure₁.fine h D μ a).1 gain).2 ?_⟩⟩
  · unfold H; split; · exact .const _
    obtain ⟨u, a, -⟩ := ok.resolve_left ‹_›
    exact .pi fun n => (settled (Option.isSome_of_mem a) n).mono after.le
  · obtain ⟨D', μ', fine'⟩ := sure'.shape
    refine wpg_afterRows fine'.state.1 fun s₃ u => ?_
    obtain ⟨sure₃, after₃, -⟩ := sure_gains sure' u
    have old {h D μ} (a : L'.Allows h D μ) := (after₂.allows h D μ (on.allows h D μ a).1).1
    refine hp_mono (hp_valued sure₃ (oracle ▸ (on.grown sure').keeps (known last)) ((room.later after₂.sheets).later on.sheets) blank
      (fun h D μ a => ⟨(started h D μ (old a)).later (after₂.count.trans (on.count.trans after₃.count)),
        oracle ▸ (sure.fine h D μ (old a)).2.answered.1 y mem fixed last⟩) (oracle ▸ length ▸ weighs_columns fine'.state.2.1)) ?_
    rintro _ ⟨o₄, _⟩ L₄ ⟨rfl, sure₄, after₄, frame₄, quiet, rows, on₄⟩
    refine ⟨sure₄, after_trans after₃ after₄, u.pending ▸ fun _ => id, frame₄, quiet, fun h D μ a _ r w => on₄ μ _ ?_⟩
    have b := (after₄.allows h D μ a).1
    rw [owed_rows rowed moved rows (oracle ▸ same (old b) ▸ (facts h D μ (old b)).2.2.2)] at w
    exact (holds_gains (sure'.fine h D μ b).1 u).2 (by simpa only [add_assoc] using w)
  · simp only [add_sub_cancel_right, same (after.allows h D μ a).1]
    unfold H; split <;> simp [hiddenNet, *]
  · have b := (after.allows h D μ a).1
    rw [value_rows rowed, add_assoc, ← same b, worth μ size (facts h D μ b).2.2.1]
    exact holds h D μ a r (by simpa using u)
end Readable.Direct
