-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- A closed key's tie to its spec. -/
import Consts.Texts.Ties
import Direct.Constant
import Direct.RoomLabels
import Emit.Room
namespace Readable.Room
open KL KL.Klv KL.Bridge
open _root_.Texts (spelling Labelled Like)
/-- What a suite asks of its spec. -/
theorem plain {s : Statements.Spec} (a : s.toSpec.readsPlainly s.contents) (b : s.blocks.length ≤ 1 ∧ s.judging.isNone) : s.blocks.length ≤ 1 ∧ Statements.readsPlainly s ∧ s.judging = none :=
  ⟨b.1, a, Option.isNone_iff_eq_none.1 b.2⟩
variable (r : Room) (files : ℕ → ByteArray) (K : Key) (H : Hiding) (A : Asides)
/-- What the tie reads of the key: its numbers, and that no file of the safeguard has bytes. -/
structure Fits (Z : Papers) : Prop where
  same : let T := K.slim (r.labels files K); T.terms = Z.terms ∧ T.slots = Z.slots ∧ T.spans = Z.spans ∧ T.lists.isEmpty = Z.lists.isEmpty ∧ T.scores = Z.scores ∧ T.hottest = Z.hottest
  terms : K.terms = r.inputs.terms
  unspelt : (∀ q ∈ K.safeguard.commit.listed files, ∀ a low, q.2 ≠ .digit a low 8) ∧ spelling Z = []
  strings : K.strings ≠ []
  laid : r.setup.laid.length = 1
  labels : r.Apart
def further (more : Bool) : Option (Says.Further × String) := if more then some (.ofText (K.papers (r.labels files K) H A) r.setup r.text "", r.text) else none
variable {r files K} {Z : Papers} (f : r.Fits files K Z)
include f
section
attribute [local irreducible] hexDigest Setup.reading Says.digest Says.made namesOnce around setup indexNamed proofNamed
theorem Fits.ends (g) : let T := K.papers (r.labels files K) H A; let l := (if g then T.guard else T.model).frame; l.drop (l.length - 64) = hexDigest (reading T r.setup g) := by
  have (a b c d q) (s : ℕ) : r.setup.reading false a b c d q s = r.setup.reading false a b c d q 0 := by unfold Setup.reading; simp only [Bool.false_eq_true, if_false]
  cases g <;> refine (_root_.Texts.cut (Says.length_hexDigest _)).2.2.trans ?_ <;> rw [← f.terms, reading]
  exacts [by rw [this, this _ _ _ _ _ (Index.spare _)]; rfl, rfl]
theorem Fits.tied (tidy : r.setup.tidy.isEmpty) : tied (K.papers (r.labels files K) H A) r.setup := decide_eq_true ⟨.inl tidy, f.ends H A⟩
theorem Fits.labelled (t : Bridge.tied (K.papers (r.labels files K) H A) r.setup) : Labelled (K.papers (r.labels files K) H A) r.setup r.text := by
  have ⟨a, b, c⟩ := indexesPlain (files := files) (K := K) f.labels; let T := K.papers (r.labels files K) H A
  have u (y : T.model.part.near.isSome) : T.model.indexFrame = (r.labels files K).indexLabel false := if_pos (Option.isSome_map.symm.trans y)
  have v (y : T.guard.part.near.isSome) : T.guard.indexFrame = (r.labels files K).indexLabel true := if_pos (Option.isSome_map.symm.trans y)
  exact ⟨⟨_, Says.length_hexDigest _, rfl⟩, ⟨_, Says.length_hexDigest _, rfl⟩, rfl, decide_eq_true ⟨fun _ => a, List.forall_mem_cons.2 ⟨fun y => u y ▸ b _,
    List.forall_mem_singleton.2 fun y => v y ▸ b _⟩, fun y z => u y ▸ v z ▸ c⟩, t⟩
end
theorem Fits.like : Like (K.papers (r.labels files K) H A) Z := ⟨f.same, List.filterMap_eq_nil_iff.2 fun q _ => by
  split; swap; · rfl
  rename_i e; exact (f.unspelt.1 _ (mem_of_lookup e) _ _ rfl).elim, f.unspelt.2⟩
/-- **The tie**, from the closed tests and those of the layout. -/
theorem Fits.ties {x more} (room : _root_.Texts.Room x Z r.inputs.lineup r.text more) : let v : Variant := ⟨K, r.labels files K, H, A, r.setup, r.further files K H A more⟩; let T := v.files.schedules
    Bridge.tied T r.setup → Blocks.readFaults T r.setup = [] → Blocks.rowFaults T r.setup = [] → Cards.holdsAll T r.setup → Statements.hasFreeTensor v.files →
    v.Tied x r.text ∧ (∀ q ∈ v.further, q.1.takes T r.setup r.text) ∧ (pair T r.setup).length = 1 := fun e a b c d =>
  have ⟨t, s, u, w, o⟩ := _root_.Texts.Room.tied (L := r.setup) room f.laid (f.like H A) (f.labelled H A e) (fun e => f.strings (congrArg (·.labels) e)) a b c
  ⟨⟨t, s, ⟨(Option.all_eq_true ..).2 fun q m => (u q m).1, d⟩, decide_eq_true w⟩, fun q m => (u q m).2, o⟩
end Readable.Room
