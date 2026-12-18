-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Direct.KinClass
import Emit.ClassTwin
import Proofs.Family.Entrant
import Proofs.Family.Switched

/-! The classes in integers. Each has a commitment of its own. -/
noncomputable section
set_option maxRecDepth 100000
open KL KL.Bridge Readable Proofs.Multiples
namespace Readable.ClassFamily
variable (F : ClassFamily) {P D E key} (laid : (F.room 0).setup = ⟨⟨[], [E]⟩, .menu P D⟩) (two : Switches P D E key)
include laid two in
attribute [local irreducible] Room.labels Room.setup in
theorem lined [x : F.Expands] {files} (b : F.Built files) : Lines b.closed := fun made => by
  have l : (b.closed.V.contents 0).layout = _ := laid
  refine Bool.rec (switched _ made (by rw [l]; exact ⟨rfl, rfl⟩) (by rw [l]; exact two)) (guards _ made ?_)
  obtain ⟨K, e, t⟩ := x.keys 0 (Program.compiles files); have c := F.constants 0 files _ _ e t; have k := (F.inputs 0).keyed e t c.1 (F.apart 0).1
  have is : b.key 0 = K.listing.blinded := Except.ok.inj ((b.expands 0).symm.trans ((congrArg _ e).trans (congrArg _ (F.inputs 0).shown)))
  have : (b.closed.V.rooms.setup 0).meaning.Shaped = _ := .trans ?_ (funext fun s => propext ((Inputs.class_guard k (c.2 k).2).2 s))
  · rw [this]; exact @corner (_) k.layout.2.1
  · show (b.variant files 0).files.meaning.Shaped = _
    simp only [Roster.Parts.variant, Final.PublicFiles.meaning, Key.files, F.whole.2, is]; rfl
def sizes (g : Bool) : List ℕ := bif g then [2 ^ 28, 2 ^ 23, 2 ^ 20, 8] else [2 ^ 32, 2 ^ 28, 2 ^ 20, 3152]
/-- **A class.** -/
def entrant (n : ℕ) {mark} (marked : Says.digest (Dsl.tag ++ Dsl.commitmentText F.parameters.value).toUTF8.toList = mark)
    (sized : (∃ Y, (F.kind 0).once.shapes = .ok Y ∧ ((F.kind 0).once.laid Y).1.sizes = sizes false) ∧ (@guardFrame (F.room 0).inputs.outline).sizes = sizes true) {R} (root : (F.room 0).root = some R)
    (roots : ∀ i, (F.room i).root = (F.room 0).root ∧ ∀ a ∈ ["twin", "root", "root-link"], (F.room i).inputs.choices a = (F.room 0).inputs.choices a) : Entrant :=
  { F.toRoster, (⟨19 + n, 4 + n, 7 + n, 4⟩ : Ticket), (⟨mark, sizes, R, 18990⟩ : Pooled) with
    Runs := F.Expands, built _ files := F.built files certificates, slots := _, rooted i := (roots i).1.trans root
    marked := ⟨marked, Bool.rec (Inputs.sized_menu (F.inputs 0).menu fun _ y => let ⟨_, u, v⟩ := sized.1; Except.ok.inj (u.symm.trans y) ▸ v) (sized.2 ▸ Inputs.sized_guard)⟩
    formed _ files := ⟨quiet _, F.lined laid two _, fun i => (roots i).elim (F.twinning (F.built files certificates) i)⟩ }
end Readable.ClassFamily
