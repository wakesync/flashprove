-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The key of a class: what the pages give. -/
import Direct.ClassKeyed
import Direct.ClassFunctions
import Direct.ClassLodges
import Direct.ClassShown
import Direct.ClassStated
import Direct.HonestClassKey
noncomputable section
namespace Readable.Inputs
open KL KL.Klv KL.Bridge Direct Roll
/-- The text's words, tiles and pages lie as L says. -/
def Sited (x : Inputs) (C : Menu.Class) (lines : String) (K : Key) (L : Setup) : Prop :=
  ∀ Y, C.once.shapes = .ok Y → @Menu.Class.Sited C.once Y (C.once.depth lines) (L.laid.getD 0 [])
variable {x : Inputs} {C lines T}
theorem class_once_twinned (m : x.menu = some (C, lines)) (e : x.texts = .ok T) : ∃ y, Blinds T.modelProof y ∧ OnceTwinned y T.modelFrame := by
  obtain ⟨_, -, rfl⟩ := x.texts_menu m e; exact ⟨_, Menu.Class.blinds_once, Menu.Class.once_twinned⟩
theorem class_batch_twinned (m : x.menu = some (C, lines)) (e : x.texts = .ok T) :
    ∃ y, Blinds T.batch y ∧ BatchTwinned y T.modelFrame.copy T.guardFrame.copy := by
  obtain ⟨_, -, rfl⟩ := x.texts_menu m e; exact ⟨_, Menu.Class.blinds, Menu.Class.twinned⟩
variable {passes K N L S Y d text} (k : x.ClassKeyed C lines passes K N L) (c : K.listing.blinded.ClassConstant N L S Y d text) (s : x.Sited C lines K L)
include k c s
theorem class_once (e : x.texts = .ok T) (rows : T.modelFrame.rows.sum ≠ 0) :
    ∃ y W, Blinds T.modelProof y ∧ ProvesClass y T.modelFrame W (pairMeaning (K.listing.blinded.slim N).unfed L).Format := by
  obtain ⟨_, a, rfl⟩ := x.texts_menu k.menu e
  exact ⟨_, _, Menu.Class.blinds_once, Menu.Class.proves_once (K := C.once) (x.menu_terms k.menu).2 (once_declares k c (s _ a)) rows⟩
theorem class_onceProved (e : x.texts = .ok T) : WordedProved T.modelProof (.commit x false) T.modelFrame (pairMeaning (K.listing.blinded.slim N).unfed L).Format := by
  obtain ⟨_, a, rfl⟩ := x.texts_menu k.menu e
  exact Menu.Class.proved_once (K := C.once) (x.menu_terms k.menu).2 (once_declares k c (s _ a)) (.tiled k.menu a)
    (by unfold Menu.Class.held; rw [Menu.Class.share_once]; exact .tiled k.menu a)
theorem class_kind {Z} (e : C.once.shapes = .ok Z) (o : K.OfClass C Z) : ClassKind C Z C.receiving L (K.listing.blinded.job N L S Y) :=
  let _ := C.once.depth lines
  fun sets => have l := Menu.Class.lodges sets (s Z e) k.layout.2.1 k.layout.2.2; ⟨_, l, functions k c o sets l⟩
theorem class_shown (w : K.Worded) (laid : K.blinded.batch.Laid) (M) : K.listing.ShowsWorded N L (K.listing.blinded.job N L S Y) M := by
  obtain ⟨Z, e, o, gives⟩ := x.ofClass k.menu k.key; have kind : ClassKind .. := @class_kind _ _ _ _ _ _ _ _ _ _ _ k c s _ e o
  have means : let J := K.listing.blinded.job N L S Y; (∀ m, ∀ q ∈ J.b.tabs, q.One (J.b.data ++ J.E m) J.b.Format) ∧
      ∀ u, (pairMeaning (K.listing.blinded.slim N).unfed L).Format u → J.b.Format (weightsAt L u) := by
    obtain ⟨⟨-, one, -⟩, sizes, -⟩ := c; revert sizes; unfold Key.job; cases K.listing.blinded.shared <;> intro sizes
    exacts [⟨(one.flat_means sizes).owes.one, (one.flat_means sizes).format⟩, ⟨(one.packed_means sizes).owes.one, (one.packed_means sizes).format⟩]
  exact kind.shown o w gives k.formed laid k.checked (c.some.imp fun u h => ⟨means.2 u h, h.1.2⟩) means.1 c.2.2.2.2.2.1.1
theorem class_batchProved (e : x.texts = .ok T) (M) :
    ∃ mask, x.Masks (K.listing.blinded.job N L S Y) mask ∧ BatchWorded K N L (K.listing.blinded.job N L S Y) M mask T.batch (.batch x) (x.choices "proof") := by
  obtain ⟨Z, z, o, -⟩ := x.ofClass k.menu k.key; have kind : ClassKind .. := @class_kind _ _ _ _ _ _ _ _ _ _ _ k c s _ z o
  obtain ⟨_, y, rfl⟩ := x.texts_menu k.menu e; cases z.symm.trans y
  obtain ⟨⟨snug, -⟩, sizes, ⟨p, -⟩, -, -, data, -⟩ := c
  have := full_moded (S := S) (Y := Y) k.formed snug fun _ e => (congrArg (bif · then _ else _) e).symm.trans sizes
  rw [Key.fullJob, p] at this; exact ⟨_, .inr (.inl ⟨C, _, k.menu, rfl⟩),
    kind.proved (.classBatch k.menu z) (.classBatch k.menu z) o k.formed this (o.terms ▸ p) data.1⟩
end Readable.Inputs
