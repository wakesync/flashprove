-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The batches of the keys, by kind. -/
import Direct.BatchShown
import Direct.BatchShort
import Direct.BatchLong
import Direct.BatchTwin
noncomputable section
namespace Readable
open KL KL.Klv KL.Bridge KL.Says KL.Says.Further Direct Roll
variable {x : Inputs} {passes K N L S Y M H A d text} {X : Further}
theorem Inputs.ten_or_every (fits : x.fits) : (∃ s, x.lineup = .ten s) ∨ ∃ s P n, x.lineup = .every s P n := by
  revert fits; unfold Inputs.fits Inputs.model; cases x.lineup <;> simp
theorem Inputs.batch_twinned {T} (fits : x.fits) (e : x.texts = .ok T) : BatchTwinned T.batch T.modelFrame.copy T.guardFrame.copy ∧
    ∀ y ∈ [T.batch, T.modelProof, T.guardProof], y.parameters.delegates ∧ y.parameters.share = 0 := by
  obtain ⟨s, l⟩ | ⟨s, P, n, l⟩ := x.ten_or_every fits
  · cases (short_texts l).symm.trans e
    exact ⟨let _ := x.short s; run_twinned rfl ⟨_, _, @short_den _ (x.short s) _⟩, by rintro _ (_ | ⟨_, _ | ⟨_, _ | ⟨_, ⟨⟩⟩⟩⟩) <;> exact ⟨rfl, rfl⟩⟩
  · rw [Inputs.texts, l] at e; cases e; refine ⟨@long_twinned (_) _ _ _ _, ?_⟩; rintro _ (_ | ⟨_, _ | ⟨_, _ | ⟨_, ⟨⟩⟩⟩⟩) <;> exact ⟨rfl, rfl⟩
theorem job_met {K : Key} : (K.job N L S Y).met = fun _ => True := by unfold Key.job; cases K.shared <;> rfl
variable (k : x.Keyed passes K N L)
include k
theorem Inputs.Keyed.terms : K.terms = x.terms := by
  have e := k.key; iterate 6 obtain ⟨_, -, e⟩ := except_ok e
  cases e; rfl
theorem Inputs.Keyed.unlisted (e : K.listing.shared = false) (p : K.terms.prompted = none) : K.batch.lists = [] := by
  simpa [e, Key.papers, Key.thin, Key.papersBy, show K.listing.terms.prompted = none from p] using!
    k.formed.kind (H := {}) (A := ⟨fun _ => {}, {}, [], [], []⟩)
theorem stock_kinded (c : K.listing.Constant N L S Y d text) (all : x.unshown = []) : let J := K.listing.job N L S Y
    x.Kinded L J ∧ ∀ m, ∀ q ∈ J.b.tabs, q.One (J.b.data ++ J.E m) J.b.Format := by
  obtain ⟨⟨-, one, -⟩, sizes, ⟨p, -⟩, -, -, ⟨data, -⟩, -⟩ := c; have all := And.intro all (k.terms ▸ p)
  revert sizes data; generalize e : K.listing.job N L S Y = J; unfold Key.job at e; revert e
  cases e : K.listing.shared <;> rintro rfl sizes data
  · refine ⟨?_, (one.flat_means sizes).owes.one⟩
    obtain ⟨s, l⟩ | ⟨s, P, n, l⟩ := x.ten_or_every k.fits
    exacts [flat_kind k l one (k.unlisted e p) all sizes data, long_kind k l one all.1 sizes data]
  · refine ⟨?_, (one.packed_means sizes).owes.one⟩
    obtain ⟨s, l⟩ | ⟨s, P, n, l⟩ := x.ten_or_every k.fits; · exact packed_kind k l one all sizes data
    have := (packed_sizes _ _ sizes).1.2.2.2.2.1.near; rw [k.layout.1, l] at this; cases this
theorem told_kinded (c : K.listing.ToldConstant N L S Y X d text) (hush : x.Hushes X) : let J := K.listing.toldJob N L S Y X
    x.Kinded L J ∧ ∀ m, ∀ q ∈ J.b.tabs, q.One (J.b.data ++ J.E m) J.b.Format := by
  obtain ⟨⟨-, one, -⟩, tells, -, ⟨data, -⟩, -⟩ := c; obtain ⟨⟨flat, ten⟩, shows⟩ := hush
  obtain ⟨s, l⟩ : ∃ s, x.lineup = .ten s := by revert ten; cases x.lineup <;> simp
  replace shows := shows (x.short s) (by rw [Inputs.model, l])
  obtain ⟨H, A, -, -, sizes, -⟩ : ∃ H A, K.listing.Tells N L S Y X text (K.listing.papers N H A) := ⟨_, _, tells⟩
  clear tells; revert sizes; revert data; unfold Key.toldJob Key.fullJob Key.ends Key.batchOf Key.job
  cases p : K.listing.terms.prompted
  · cases e : K.listing.shared <;> intro data sizes; swap; · cases flat.symm.trans (k.packed l p sizes).1
    exact ⟨told_flat_kind k l one shows (k.unlisted e p) (k.terms ▸ p) sizes data, (one.flat_means sizes).owes.one⟩
  · exact fun data c => ⟨behind_kind k l one shows (k.formed.spans.2.2.2.2 (by rw [p]; rfl)) c.1 data, (one.behind_means c.1).1.owes.one⟩
/-- **Under the stock safeguard.** -/
theorem batch_shown (c : K.listing.Constant N L S Y d text) (all : x.unshown = []) :
    K.listing.Shows N L (K.listing.job N L S Y) M := let h := stock_kinded k c all; h.1.shown k h.2 c.2.2.2.2.2.1.1 job_met
/-- **Under further settings.** -/
theorem told_shown (c : K.listing.ToldConstant N L S Y X d text) (hush : x.Hushes X) : K.listing.Shows N L (K.listing.toldJob N L S Y X) M :=
  let h := told_kinded k c hush; h.1.shown k h.2 c.2.2.2.1.1 (by
    unfold Key.toldJob Key.fullJob; cases K.listing.terms.prompted; exacts [job_met, rfl])
end Readable
