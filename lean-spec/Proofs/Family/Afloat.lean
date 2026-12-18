-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Direct.KinOpen
import Floats.Key
import Floats.Weighs
import Proofs.Family.Entrant
import Proofs.Family.Loose

/-! Sets in bf16 as entrants. -/
noncomputable section
namespace Readable.OpenFamily
open KL KL.Bridge Proofs.Multiples Bfloat
/-- No one-time rule reads the last gains. -/
def Spares (Z : Bf16.Frame) : Prop := ∀ B b e n q, let X : Bf16.Whole := ⟨Z, B, b, e, n, q, false⟩; unread X.sets X.once X.onceData "last/gain"
/-- The first room commits as M does. -/
structure Afloat (F : OpenFamily) (M : Bfloat) : Prop where
  texts : let x := (F.room 0).inputs; (∃ batch v, x.texts = .ok ⟨stackFrame, guardFrame, Bfloat.modelProof x.modelFile, guardProof x.guardFile, batch, v, Bfloat.laidOut kinds [] oracles⟩) ∧ x.terms = M.terms
  lineup : ∃ b e n, (F.room 0).inputs.lineup = .exact M.frame b e n ∨ ∃ K, (F.room 0).inputs.lineup = .far M.frame b e n K
  (fit : fitting ∧ supported) (asked : F.format = Bfloat.inFormat ∧ F.shape = inShape)
  meant : ∀ K N, (F.job 0 K N).2 = K.meant N (F.room 0).setup F.further
  done : ∀ [F.Expands] files, F.Done files
theorem Exact.afloat {F : OpenFamily} {M} (h : F.Exact M) : F.Afloat (M 0) := let ⟨⟨_, _, _, u⟩, _⟩ := h.inputs 0; let _ := M 0
  ⟨⟨⟨_, _, u.texts.1⟩, u.texts.2⟩, ⟨_, _, _, .inl u.1.1⟩, ⟨u.2.1, u.2.2.1⟩, ⟨h.asked.1, h.asked.2.1⟩, fun _ _ => congrArg (·.2) (h.job ..), h.done certificates⟩
namespace Afloat
variable {F : OpenFamily} {M : Bfloat} (h : F.Afloat M)
include h
theorem laid : (F.room 0).setup.toLayout = Bfloat.laidOut kinds [] oracles := by obtain ⟨⟨_, _, t⟩, -⟩ := h.texts; rw [Room.setup, t]; rfl
theorem bare (g) : (F.room 0).inputs.bare g := by obtain ⟨_, _, _, l | ⟨_, l⟩⟩ := h.lineup <;> simp [Inputs.bare, l]
abbrev built [F.Expands] (files) := (h.done files).built certificates
theorem cornered [F.Expands] (files) : Cornered ((h.built files).closed.V.rooms.setup 0).meaning.Shaped := by
  have e : ((h.built files).closed.V.rooms.setup 0).meaning.Shaped = inShape := by
    rw [← h.asked.2, ← (h.done files 0).1.2, h.meant]; show ((h.built files).variant files 0).files.meaning.Shaped = _
    simp only [Roster.Parts.variant, Final.PublicFiles.meaning, Key.files, Key.meant]; cases F.further <;> rfl
  rw [e, ← show _ = inShape from funext fun _ => propext inShape_iff]; exact corner (of_decide_eq_true h.fit.1).1.2
theorem bitten [F.Expands] (free : Spares M.frame) (files) : let c := (h.built files).closed; let T := (c.V.contents 0).schedules; let L := (c.V.contents 0).layout
    Formed T L ∧ pairBlank T L = [] → Leaves (c.V.format false) := fun made => by
  obtain ⟨u, m, n, a⟩ := lying.axes (fitted (of_decide_eq_true h.fit.1).1.1) all_laid _ (named_end (q := ("last/gain", [M.frame.width])) (by simp [endSizes]))
  have one (x : Spot) a b : linear (x.entry a b) := by unfold Spot.entry Spot.term linear; dsimp only; split <;> rfl
  have l : ((h.built files).closed.V.contents 0).layout.toLayout = _ := h.laid
  refine leaves _ (key := "last/gain") (l := [0, 0]) (u := u) made ⟨show ¬(F.room 0).inputs.lineup matches .menu .. by obtain ⟨_, _, _, l | ⟨_, l⟩⟩ := h.lineup <;> simp [l], by rw [l]; rfl⟩ ?_ (fun P p => ?_) ⟨by rw [l]; exact m, n, a ▸ by simp [tops]⟩
  · rw [l]; exact List.forall_mem_append.2 ⟨List.forall_mem_map.2 fun _ _ => one .., List.forall_mem_map.2 fun _ _ => one ..⟩
  · replace p : P ∈ ((F.room 0).inputs.lineup.members ..)[0]? := p
    obtain ⟨_, _, _, l | ⟨_, l⟩⟩ := h.lineup <;> rw [l] at p <;> cases p <;> exact loose (free ..)
variable (free : Spares M.frame) (s : Ticket) (c : Pooled)
  (marked : Says.digest (Dsl.tag ++ Dsl.commitmentText F.parameters.value).toUTF8.toList = c.mark ∧ ∀ g, (bif g then guardFrame else stackFrame).sizes = c.sizes g)
  (root : (F.room 0).root = some c.root ∧ ∀ i, (F.room i).root = (F.room 0).root ∧ ∀ a ∈ ["twin", "root", "root-link"], (F.room i).inputs.choices a = (F.room 0).inputs.choices a)
/-- **A set in bf16.** -/
def entrant : Entrant :=
  { F.toRoster, s, c with
    Runs := F.Expands, built _ := h.built, slots := _, rooted i := (root.2 i).1.trans root.1
    marked := ⟨marked.1, fun g q m => by obtain ⟨⟨_, _, t⟩, -⟩ := h.texts; rw [Inputs.once, t] at m; rw [← marked.2]; cases g <;> cases m <;> rfl⟩
    formed _ files := ⟨(h.done files).quiet _, fun l => Bool.rec (h.bitten free _ l.2.1) (Proofs.Multiples.guards _ l (h.cornered _)),
      fun i => (h.built files).oneTwin ((F.akin i).weighs (root.2 i).2) (root.2 i).1⟩ }
/-- **Two sets on one frame.** -/
theorem kin {F' : OpenFamily} {M'} (h' : F'.Afloat M') {free' s' marked' root'} (weighs : (F.room 0).Weighs (F'.room 0)) (e : M.alone = M'.alone) :
    let f (S : OpenFamily) := let r := S.room 0; (r.number true, r.file true, S.further)
    (s.safeguard = s'.safeguard → M.once' = M'.once' ∧ f F = f F') →
    (∀ g, s.number g = s'.number g → (let parts t := (Dsl.modelText t, bif g then Dsl.guardText t else "", (Dsl.readKey t).toOption.elim "" (Dsl.commitmentText ·.2.1)); parts (F.room 0).text = parts (F'.room 0).text) ∧
      F.spec.part (bif g then .constraints else .model) = F'.spec.part (bif g then .constraints else .model)) →
    (h.entrant free s c marked root).Kin (h'.entrant free' s' c marked' root') := by
  intro f guard texts
  obtain ⟨⟨_, _, t⟩, p⟩ := h.texts; obtain ⟨⟨_, _, t'⟩, p'⟩ := h'.texts
  have u := weighed_eq e (h.fit.2.trans h'.fit.2.symm); simp only [Bfloat.weighed, Prod.mk.injEq] at u
  have q n : (F.room 0).inputs.terms.toManner = (F'.room 0).inputs.terms.toManner := p ▸ p' ▸ congrArg (·.terms.toManner) (guard n).1
  refine ⟨⟨rfl, weighs.rootedLike⟩, ⟨weighs.same, h.bare _, h'.bare _⟩, fun g n => ⟨⟨(texts g n).1,
    (Room.same_weights t t' ⟨rfl, congrArg some u.2.2.1.symm⟩).2 g (by cases g; exacts [weighs.drawn, q n])⟩, fun x y files => ?_, (texts g n).2⟩, fun n => ?_⟩
  · refine (@Done.rule _ x _ (@h.done x _) _ _ (h.bare g)).trans (.trans ?_ (@Done.rule _ y _ (@h'.done y _) _ _ (h'.bare g)).symm)
    rw [h.asked.1, h.asked.2, h'.asked.1, h'.asked.2]
    cases g; exacts [congrArg some u.2.2.2, congrArg some (congrArg (·.2.2) (parts_same h.fit.2 h'.fit.2 (guard n).1))]
  · have k := (guard n).2; simp only [f, Prod.mk.injEq] at k
    exact Prod.ext (Prod.ext k.1 k.2.1) (Prod.ext (Prod.ext (h.laid.trans (u.2.2.1.trans h'.laid.symm)) (drawing_inj weighs.drawn).1) (Prod.ext (q n) k.2.2))
end Afloat
variable (F : OpenFamily) (M : Bfloat)
def modelled := (M.alone, F.spec.families, F.spec.modelAlone, F.spec.contents, F.parameters.value.field "commitment")
def guarding := let r := F.room 0; (M.once', (r.number true, r.file true, F.further), F.spec.blocks)
/-- A commitment to weights, by a set for each safeguard. -/
structure Fleet extends Pooled where
  (head : ℕ → OpenFamily) (model : ℕ → Bfloat) (free : Spares (model 0).frame)
  marked : Says.digest (Dsl.tag ++ Dsl.commitmentText (head 0).parameters.value).toUTF8.toList = mark
/-- **What a set of the fleet owes**: closed tests. -/
structure Sails (C : Fleet) (s : Ticket) : Prop extends F.Afloat M where
  (weighs : (F.room 0).Weighs ((C.head 0).room 0)) (named : let r := F.room 0; r.root = some C.root ∧ r.parts C.root)
  roots : ∀ i, (F.room i).root = (F.room 0).root ∧ ∀ a ∈ ["twin", "root", "root-link"], (F.room i).inputs.choices a = (F.room 0).inputs.choices a
  whole : Dsl.Inputs.whole ⟨F.spec.toSpec, F.parameters.value, F.entry 0, [], F.spec.contents⟩ (F.room 0).text
  tests : (F.modelled M, F.guarding M, (Dsl.atKey F.parameters.value (F.entry 0)).fields.lookup "commitment", guardFrame.sizes, stackFrame.sizes) =
    ((C.head 0).modelled (C.model 0), (C.head s.safeguard).guarding (C.model s.safeguard), some ((C.head 0).parameters.value.field "commitment"), C.sizes true, C.sizes false)
namespace Sails
variable {F M} {F' : OpenFamily} {M' C s s'} (h : F.Sails M C s) (h' : F'.Sails M' C s')
def entrant : Entrant := h.toAfloat.entrant (by rw [show M.frame = (C.model 0).frame from congrArg (·.frame) (Prod.mk.inj (Prod.mk.inj h.tests).1).1]; exact C.free) s C.toPooled
  ⟨by rw [← C.marked, Dsl.commitmentText, Dsl.commitmentText, show F.parameters.value.field _ = _ from congrArg (·.1.2.2.2.2) h.tests]; rfl,
    Bool.rec (congrArg (·.2.2.2.2) h.tests) (congrArg (·.2.2.2.1) h.tests)⟩ ⟨h.named.1, h.roots⟩
theorem kin : h.entrant.Kin h'.entrant := by
  obtain ⟨a, t⟩ := Prod.mk.inj h.tests; obtain ⟨b, t⟩ := Prod.mk.inj t; obtain ⟨a', t'⟩ := Prod.mk.inj h'.tests; obtain ⟨b', t'⟩ := Prod.mk.inj t'
  replace a := a.trans a'.symm; replace b (n : s.safeguard = s'.safeguard) := b.trans (n ▸ b'.symm)
  refine h.toAfloat.kin _ _ _ _ _ h'.toAfloat (h.weighs.via h'.weighs) (congrArg (·.1) a) (fun n => ⟨congrArg (·.1) (b n), congrArg (·.2.1) (b n)⟩) fun g n =>
    Roster.texts (S := F.toRoster) (S' := F'.toRoster) g (List.forall_mem_cons.2 ⟨⟨h.whole, congrArg (·.1) t⟩, List.forall_mem_singleton.2 ⟨h'.whole, congrArg (·.1) t'⟩⟩)
      ⟨congrArg (·.2.1) a, congrArg (·.2.2.1) a, congrArg (·.2.2.2.1) a, fun u => congrArg (·.2.2) (b (by cases u; exact n))⟩
include h in
theorem hasRoot (x : F.Expands) (first : (C.head 0).HasRoot C.root C.proofs) : F.HasRoot C.root C.proofs :=
  first.along h.named h.weighs fun passes => (x.keys 0 passes).imp fun _ => And.left
end Sails
end Readable.OpenFamily
