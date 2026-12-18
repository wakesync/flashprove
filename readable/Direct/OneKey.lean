-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- One key of the text: what the pages owe, and what follows. -/
import Direct.BatchKeys
import Direct.HonestFormatText
import Direct.HonestBatchKey
noncomputable section
namespace Readable
open KL KL.Klv KL.Bridge Direct Roll
namespace Inputs
variable {x : Inputs} (plain : x.Plain) {T : Texts}
include plain
theorem Plain.twinned (fits : x.fits) : x.Twinned := fun _ e => ⟨(once_twinned plain e).1, (once_twinned plain e).2, batch_twinned fits e⟩
variable {K N L S Y d text} (k : x.Keyed (Program.compiles (Labels.files N)) K N L)
include k
section
variable (c : K.listing.Constant N L S Y d text)
include c
/-- **The key is valid, and plans serve it.** -/
theorem stock_key (certs : Certificates) (n : K.Numbers) (all : x.unshown = []) :
    let v := K.listing.variant N L (K.listing.job N L S Y) (pairMeaning (K.listing.slim N).unfed L) none
    (v.Valid ∧ (v.kept.sealed []).isSome ∧ v.files.RowsApart) ∧
    ∃ P, (v.key.Lends N v.picks v.asides P ∧ ∀ X ∈ [P, Statements.withCommonTape P], Key.Served v.files.schedules X ∧ v.Planned X) ∧
      K.listing.Voiced x N L (K.listing.job N L S Y) (pairMeaning (K.listing.slim N).unfed L) P := by
  intro v
  obtain ⟨⟨snug, one, menu⟩, sizes, stock, ends, roomy, data, blank, -⟩ := id c
  obtain ⟨-, once, -⟩ := key_formed (H := {}) plain (plain.twinned k.fits) k.key n.1 n.2.2.2 fun _ => rfl
  obtain ⟨valid, planned⟩ := k.formed.stock certs snug one menu ⟨once_sound k.key k.formed.tidy once (n.2.2.2 · |>.1) fun _ e => (stock_state plain k c e).proves,
    batch_shown k c all⟩ sizes stock ends
  obtain ⟨mask, masks, batch⟩ := k.stock_proved (X := pairMeaning (K.listing.slim N).unfed L) c (stock_kinded k c all).1
  have o := k.formed.orderly snug
  have lists : (K.listing.job N L S Y).Lists K.listing N := by
    have kind := k.formed.kind (H := {}) (A := ⟨fun _ => {}, {}, [], [], []⟩)
    unfold Key.job; cases e : K.listing.shared
    · exact flat_lists o.apart.of_cons (by simpa [e, Key.papers, Key.thin, Key.papersBy, stock.1] using kind)
    · exact packed_lists o.apart.of_cons stock.1
  obtain ⟨_, z, y, ⟨kept, vows⟩, served, voiced⟩ := key_planned k.checked plain (plain.twinned k.fits) k.key
    (fun T e => and_assoc.1 ⟨(stock_state plain k c e).proved, batch T e⟩) masks n valid.1.passes.toRuns
    (lists.placed snug o.told o.apart) lists snug.blind
  refine ⟨valid, y.scrolls, ⟨⟨_, _, kept, ⟨z⟩, y, vows, rfl⟩, fun X m => ?_⟩, voiced⟩
  obtain ⟨s, promised⟩ := served X m
  exact ⟨s, planned X s.1.1 ⟨s.2.1.2, s.2.2.1.1⟩ roomy ⟨data.1, data.2, promised⟩ blank⟩
end
variable {X} (c : K.listing.ToldConstant N L S Y X d text) (hush : x.Hushes X)
include c hush
/-- **The same under further settings.** -/
theorem told_key (certs : Certificates) (n : K.Numbers) : let v := K.listing.toldVariant N L S Y X text
    (v.Valid ∧ (v.kept.sealed []).isSome ∧ v.files.RowsApart) ∧
    ∃ P, (v.key.Lends N v.picks v.asides P ∧ ∀ X ∈ [P, Statements.withCommonTape P], Key.Served v.files.schedules X ∧ v.Planned X) ∧
      K.listing.Voiced x N L (K.listing.toldJob N L S Y X) (X.meaning (K.listing.slim N).unfed L) P := by
  intro v
  obtain ⟨⟨snug, one, menu⟩, tells, -, data, -⟩ := id c
  obtain ⟨-, once, -⟩ := key_formed (H := {}) plain (plain.twinned k.fits) k.key n.1 n.2.2.2 fun _ => rfl
  obtain ⟨valid, planned⟩ := k.formed.further certs snug one menu ⟨once_sound k.key k.formed.tidy once (n.2.2.2 · |>.1) fun _ e => (told_state plain k c e).proves,
    told_shown k c hush⟩ tells
  obtain ⟨mask, masks, batch⟩ := k.told_proved (X := X.meaning (K.listing.slim N).unfed L) c (told_kinded k c hush).1
  have o := k.formed.orderly snug; have lists := k.formed.toldLists (S := S) (Y := Y) (X := X) snug
  obtain ⟨_, z, y, ⟨kept, vows⟩, served, voiced⟩ := key_planned k.checked plain (plain.twinned k.fits) k.key
    (fun T e => and_assoc.1 ⟨(told_state plain k c e).proved, batch T e⟩) masks n valid.1.passes.toRuns
    (lists.placed snug o.told o.apart) lists snug.blind_told
  refine ⟨valid, y.scrolls, ⟨⟨_, _, kept, ⟨z⟩, y, vows, rfl⟩, fun X m => ?_⟩, voiced⟩
  obtain ⟨s, promised⟩ := served X m
  exact ⟨s, planned X s.1.1 ⟨s.2.1.2, s.2.2.1.1⟩ ⟨data.1, data.2, promised⟩⟩
end Inputs
end Readable
