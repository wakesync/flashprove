-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Twins of rooms for any function. -/
import Direct.KinOnce
import Direct.LinkedTwins
import Direct.RoomMade
noncomputable section
set_option backward.isDefEq.respectTransparency.types false
namespace Readable
open KL
/-- What the weights' commitment reads of the texts. -/
def Texts.weighed (T : Texts) := (T.modelFrame, T.modelProof, T.layout.map fun L => (L.only .weight, L.word))
theorem Inputs.weighed_eq {x y : Inputs} : x.texts.map (·.committing) = y.texts.map (·.committing) → x.texts.map (·.weighed) = y.texts.map (·.weighed) := by
  cases x.texts <;> cases y.texts <;> simp +contextual [Except.map, Texts.committing, Texts.weighed]
namespace Room
/-- **Both rooms have the same weights' programs and layout.** -/
structure Weighs (r r' : Room) : Prop where
  (texts : r.inputs.texts.map (·.weighed) = r'.inputs.texts.map (·.weighed)) (ends : r.laid = r'.laid)
  drawn : let f (x : Inputs) := Bridge.drawing x.terms.toManner x.lineup; f r.inputs = f r'.inputs
  choices : ∀ a ∈ ["ranges", "link", "twin", "root", "root-link"], r.inputs.choices a = r'.inputs.choices a
variable {r r' r'' : Room}
theorem Akin.weighs (h : r.Akin r') (c : ∀ a ∈ ["twin", "root", "root-link"], r.inputs.choices a = r'.inputs.choices a) : r.Weighs r' :=
  ⟨Inputs.weighed_eq h.once.1, congrArg (·.2) h.labels, (congrArg (Bridge.drawing · _) h.once.2).trans h.lineup.2.1,
    List.forall_mem_append (l₁ := ["ranges", "link"]).2 ⟨fun a u => h.choices a (List.mem_append_left ["guard", "guard-link"] u), c⟩⟩
theorem Shares.weighs (h : r.Shares r') (c : ∀ a ∈ ["ranges", "link", "twin", "root", "root-link"], r.inputs.choices a = r'.inputs.choices a)
    (f : r.inputs.modelFile = r'.inputs.modelFile) : r.Weighs r' := by
  obtain ⟨M, m, -⟩ := (Option.any_eq_true ..).1 h.fits.1; obtain ⟨M', m', -⟩ := (Option.any_eq_true ..).1 h.fits.2
  have e : M.alone = M'.alone := by have := h.model; rw [m, m'] at this; exact Option.some.inj this
  obtain ⟨_, t⟩ := Inputs.texts_model m; obtain ⟨_, t'⟩ := Inputs.texts_model m'
  have s := Prod.mk.inj (M.once_eq.1.trans (e ▸ M'.once_eq.1.symm)); have o := (only_eq M).trans (e ▸ (only_eq M').symm)
  refine ⟨?_, h.ends, h.drawn, c⟩
  simp only [t, t', Except.map, Texts.weighed, Option.map, s, o, f]; rfl
namespace Weighs
variable (h : r.Weighs r')
include h
theorem via (k : r''.Weighs r') : r.Weighs r'' :=
  ⟨h.texts.trans k.texts.symm, h.ends.trans k.ends.symm, h.drawn.trans k.drawn.symm, fun a m => (h.choices a m).trans (k.choices a m).symm⟩
theorem rootedLike : r.RootedLike r' := by
  have k : r.inputs.texts.map (·.modelFrame) = r'.inputs.texts.map (·.modelFrame) ∧ r.setup.only .weight = r'.setup.only .weight ∧ r.setup.word = r'.setup.word := by
    have := h.texts; revert this; unfold setup; rw [h.ends]
    rcases r.inputs.texts with _ | ⟨_, _, _, _, _, _, _ | _⟩ <;> rcases r'.inputs.texts with _ | ⟨_, _, _, _, _, _, _ | _⟩ <;>
      simp +contextual [Except.map, Except.toOption, Texts.weighed]
  refine ⟨⟨k.1, k.2.1, fun C => ?_⟩, fun a m => h.choices a (List.mem_append_right ["ranges", "link", "twin"] m)⟩
  simp only [laidAs, Bridge.Setup.reading, Bridge.Layout.bytes, k, Bool.false_eq_true, if_false, if_true, show ∀ r : Room, r.setup.lineup = r.inputs.lineup from fun _ => rfl,
    show Bridge.drawing .. = _ from h.drawn]
theorem same : r.inputs.Same r'.inputs false := .of_eq <| by
  have := h.texts; have c := h.choices; simp only [List.forall_mem_cons] at c; revert this; unfold Inputs.once
  cases r.inputs.texts <;> cases r'.inputs.texts <;> simp +contextual [Except.map, Texts.weighed, c]
variable {passes K K'} (k : Readable.key r.inputs passes = .ok K) (k' : Readable.key r'.inputs passes = .ok K')
include k k'
theorem weights_eq : K.weights = K'.weights ∧ ∀ C n, twinKey r.inputs C n r.inputs.choices = twinKey r'.inputs C n r'.inputs.choices := by
  obtain ⟨T, o⟩ := key_opened k; obtain ⟨T', o'⟩ := key_opened k'; have e := h.texts; have c := h.choices
  have a := (Inputs.sides o.texts k).1; have a' := (Inputs.sides o'.texts k').1
  simp only [o.texts, o'.texts, Except.map, Texts.weighed, Except.ok.injEq, Prod.mk.injEq, List.forall_mem_cons] at e c a; simp only [e, c] at a
  exact ⟨Except.ok.inj (a.symm.trans a'), fun _ _ => by simp only [twinKey, o.texts, o'.texts, c, e, bind, Except.bind]⟩
theorem twinKey_eq (n) : twinKey r.inputs K.weights n r.inputs.choices = twinKey r'.inputs K'.weights n r'.inputs.choices :=
  have e := h.weights_eq k k'; e.1 ▸ e.2 ..
theorem shown_eq : (r.shown K).weights = (r'.shown K').weights := by
  have e := (h.weights_eq k k').1; have := Bridge.drawing_framed h.drawn; revert this; unfold shown
  cases r.inputs.lineup <;> cases r'.inputs.lineup <;> first | exact fun _ => e | exact fun _ => congrArg (fun C : Committed => { C with commit := C.commit.blinded }) e | nofun
end Weighs
end Room
namespace Roster
variable {S S' : Roster} {R proofs files}
/-- A set on the same weights has the same twin. -/
theorem HasRoot.along (h : S.HasRoot R proofs) : let r := S'.room 0; (r.root = some R ∧ r.parts R) → r.Weighs (S.room 0) →
    (∀ passes, ∃ K, key r.inputs passes = .ok K) → S'.HasRoot R proofs := fun named s some => ⟨named, fun passes =>
  let ⟨_, J, k', e, n⟩ := h.expands passes; let ⟨K, k⟩ := some passes; ⟨K, J, k, (s.twinKey_eq k k' _).trans e, n⟩⟩
/-- **All rooms write the twin of the first.** -/
theorem Built.oneTwin (b : S.Built files) {i} : let r := S.room i; let r' := S.room 0
    r.Weighs r' → r.root = r'.root → r.twinning files = r'.twinning files := by
  intro r r' s root
  obtain ⟨_, k, e⟩ := map_ok (b.expands i); obtain ⟨_, k', e'⟩ := map_ok (b.expands 0)
  exact b.twinsAlike s.rootedLike.1 (e ▸ e' ▸ s.shown_eq k k') root fun a m => s.choices a (List.mem_append_right ["ranges", "link"] m)
end Roster
end Readable
