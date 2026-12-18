-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- One key of the function with all kinds: what its constants meet, and what follows from the pages' theorems. -/
import Mixed.DoorKinds
import Floats.DoorKey
noncomputable section
namespace Readable.Key
open KL KL.Klv KL.Bridge KL.Says Direct Roll
variable (K : Key) (N : Labels) (L : Bridge.Setup) (Y : Bf16.Mix.Whole) (d : Dsl.Inputs) (text : String)
def mixJob : Roll.Job := flatMix (K.slim N).unfed Y
abbrev mixVariant : Variant := K.variant N L (K.mixJob N Y) (pairMeaning (K.slim N).unfed L) none
/-- **What the constants meet.** -/
structure MixConstant : Prop where
  (snug : Snug (K.slim N) L) (blended : Blended (K.slim N).unfed L Y) (served : L.lineup.served) (flat : K.batch.lists = [])
  sizes : flatSizes (K.mixVariant N L Y).files.schedules.unfed L = []
  ends : ∀ S ∈ (pairAt (K.mixVariant N L Y).files.schedules.unfed L Ends.oneSlot).map (·.ends), S.ok ∧ S.question ≠ 0
  stock : K.terms.prompted = none ∧ K.terms.test.told = 0
  cut : Cut Y.ends (K.slim N).part.own ∧ K.terms.question ≠ 0
  (blank : pairBlank (K.mixVariant N L Y).files.schedules L = []) (tied : (K.mixVariant N L Y).Tied d text)
variable {K N L Y d text} (c : K.MixConstant N L Y d text)
include c
namespace MixConstant
theorem ok : (Y.B = unshared (K.slim N).unfed L ∧ Y.ok ∧ Y.ends.toTerms = K.terms) ∧ Y.toWhole.ok ∧
    ∃ S : Bf16.Mix.Sizes, Y.core = S.core Y.Z ∧ S.ok Y.Z Y.B := Blended.ok (T := (K.mixVariant N L Y).files.schedules.unfed) ⟨c.2.1, c.2.2, c.2.3⟩ c.sizes
theorem data : let J := K.mixJob N Y
    (∀ m, Coherent (J.b.data ++ J.E m)) ∧ ownInside K.terms (K.slim N).part.own (J.b.rules ++ J.H.promised) := by
  obtain ⟨⟨-, ok, x⟩, -, S, e, k⟩ := c.ok; have b := ok.2.2.1
  exact ⟨fun _ => (coherent_mix e ok k 0).mono (by simp [mixJob, flatMix]),
    x ▸ ((floats_inside (X := Y.toWhole) ⟨b.1, b.2.2.1, b.2.2.2.1⟩ c.cut.1).append (.mk' .nil .nil .nil)).1⟩
variable (f : K.Formed N L)
include f
theorem laid : let J := K.mixJob N Y
    J.Placed (K.slim N).unfed L ∧ J.Lists K N ∧ Blind (K.slim N) (pairMeaning (K.slim N).unfed L) := by
  have o := f.orderly c.snug; have l := flatLate_lists (W := Y.toWhole) o c.flat
  have l : (K.mixJob N Y).Lists K N := ⟨l.1, l.2, l.3⟩
  exact ⟨l.placed c.snug o.told o.apart, l, c.snug.blind⟩
/-- **The key is valid, and plans that make the job's promises serve it.** -/
theorem key (certs : Certificates) : let J := K.mixJob N Y; let v := K.mixVariant N L Y
    let T := v.files.schedules; let U := (K.slim N).unfed; K.Sound N L J (pairMeaning U L) →
    (v.Valid ∧ (v.kept.sealed []).isSome ∧ v.files.RowsApart) ∧ ∀ X, Served T X → let P := X.core T.pair
      P.promised = [(J.vow U L).add (Job.mine U)] ∧ P.promisedOnce = [] ∧ P.guard.promisedOnce = [] → v.Planned X := by
  intro J v T U sound
  obtain ⟨placed, l, blind⟩ := c.laid f; have o := f.orderly c.snug; have k : Blended T.unfed L Y := ⟨c.2.1, c.2.2, c.2.3⟩
  have e : K.shared = false := by simp [f.shared_eq, c.flat, c.stock.1]
  obtain ⟨_, _, _, _, is, -⟩ := k.sizes
  refine ⟨f.valid certs l placed blind sound (by unfold Cards.shapeFaults Cards.estates; rw [is]; rfl) (agrees_plain rfl (by
    rw [e]; exact ⟨c.sizes, o.debts l (k.flat_means c.sizes) blind⟩) c.stock c.ends), fun X s p => passing_stock rfl ?_⟩
  rw [show v.key.shared = _ from e]
  exact planned_flat (Door.opened_lets.2 trivial) s.1.1 s.2.1.2 s.2.2.1.1 le_rfl
    ⟨c.served, by rw [is]; rfl, fun _ m => absurd k.unplain (List.ne_nil_of_mem m)⟩
    (k.flat_total c.sizes c.served (o.placed l) (Job.backed v.picks blind c.data.1 c.data.2 p)) c.blank
end MixConstant
end Readable.Key
