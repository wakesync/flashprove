-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Direct.KinOpen
import Emit.OpenTwins
import Sets.HiddenBf16.Marks
import Sets.HiddenBf168K.Root
import Proofs.Family.Entrant
import Proofs.Family.Loose

/-! The sets of the class in bf16. -/
noncomputable section
set_option maxRecDepth 100000
open KL KL.Bridge Readable Proofs.Multiples
namespace Readable.OpenFamily.Blends
variable {F : OpenFamily} {M} (h : F.Blends M)
abbrev built [F.Expands] (files) := (h.done certificates files).built certificates
theorem lines [F.Expands] (free : ∀ B q, ∀ X ∈ (F.room 0).inputs.lineup.blend B q, unread X.late.sets X.late.once X.onceData "last/gain") (files) : Lines (h.built files).closed := fun made => by
  let _ := M 0; obtain ⟨⟨_, _, _, k⟩, -⟩ := h.inputs 0; have fit := (of_decide_eq_true k.2).1; have is := k.1.1
  refine Bool.rec ?_ (guards _ made ?_); swap
  · have e : ((h.built files).closed.V.rooms.setup 0).meaning.Shaped = inShape := by
      rw [← h.asked.2.1, ← (h.done certificates files 0).1.2, work, h.job.2]; show ((h.built files).variant files 0).files.meaning.Shaped = _
      simp only [Roster.Parts.variant, Final.PublicFiles.meaning, Key.files, h.job.1]; rfl
    rw [e]; have := corner fit.2; simp only [inShape_iff] at this; exact this
  obtain ⟨u, m, n, a⟩ := Mixed.lying.axes (Bfloat.fitted fit.1) Bfloat.all_laid _ (Mixed.named_end (q := ("last/gain", [(M 0).frame.width])) (by simp [Mixed.endSizes, Bfloat.endSizes]))
  have one (x : Spot) a b : linear (x.entry a b) := by unfold Spot.entry Spot.term linear; dsimp only; split <;> rfl
  have l : ((h.built files).closed.V.contents 0).layout.toLayout = Bfloat.laidOut Mixed.kinds Mixed.more Mixed.oracles := by show (F.room 0).setup.toLayout = _; rw [Room.setup, k.texts.1]; rfl
  refine leaves _ (key := "last/gain") (l := [0, 0]) (u := u) made.2.1 ⟨show ¬(F.room 0).inputs.lineup matches .menu .. by simp [is], by rw [l]; rfl⟩ ?_ (fun P p => ?_) ⟨by rw [l]; exact m, n, a ▸ by simp [tops]⟩
  · rw [l]; exact List.forall_mem_append.2 ⟨List.forall_mem_map.2 fun _ _ => one .., List.forall_mem_map.2 fun _ _ => one ..⟩
  · replace p : P ∈ ((F.room 0).inputs.lineup.members ..)[0]? := p
    rw [is] at p free; cases p; exact loose (free _ _ _ rfl)
end Readable.OpenFamily.Blends
namespace Sets.HiddenBf16
def clan : Bool → OpenFamily | false => family 59 opened | true => HiddenBf168K.family 59 opened
variable (n n' : Bool)
def models : ∀ n, Fin ((clan n).last + 1) → Mixed | false => mixed | true => HiddenBf168K.mixed
theorem first : let F := clan n; let r := F.room; let p := F.parameters.value; (F.Blends (models n) ∧ ((r 0).root = some rooted ∧ (r 0).parts rooted) ∧
    (∀ i, (r i).root = (r 0).root ∧ ∀ a ∈ ["twin", "root", "root-link"], (r i).inputs.choices a = (r 0).inputs.choices a) ∧ Dsl.Inputs.whole ⟨F.spec.toSpec, p, F.entry 0, [], F.spec.contents⟩ (r 0).text) ∧
    p.field "commitment" = parameters.field "commitment" ∧ (Dsl.atKey p (F.entry 0)).fields.lookup "commitment" = some (parameters.field "commitment") := by
  cases n
  exacts [⟨⟨owes .., named, roots, wholes 0 (by decide)⟩, rfl, made.1⟩, ⟨⟨HiddenBf168K.owes .., HiddenBf168K.named, HiddenBf168K.roots, HiddenBf168K.wholes 0 (by decide)⟩, made.2⟩]
theorem like : let x := ((clan n).room 0).inputs; (models n 0).once' = (mixed 0).once' ∧ (x.modelFile = (inputs 0).modelFile ∧ x.guardFile = (inputs 0).guardFile) ∧ x.lineup = lineup 0 := by
  cases n <;> exact ⟨rfl, ⟨rfl, rfl⟩, rfl⟩
def entrant : Entrant := have h := (first n).1.1
  { (clan n).toRoster, (⟨17 + n.toNat, 3, 6, 4⟩ : Ticket), (⟨mark, sizes, rooted, proofs⟩ : Pooled) with
    Runs := (clan n).Expands, built _ := h.built, slots := _, rooted i := ((first n).1.2.2.1 i).1.trans (first n).1.2.1.1
    marked := ⟨by rw [Dsl.commitmentText, (first n).2.1]; exact marked, fun g q m => by
      let _ := models n 0; obtain ⟨⟨_, _, _, k⟩, -⟩ := h.inputs 0; rw [Inputs.once, k.texts.1] at m; cases n <;> cases g <;> cases m <;> kern⟩
    formed _ files := ⟨(h.done certificates files).quiet _, h.lines ((like n).2.2 ▸ spares) files,
      fun i => (h.built files).oneTwin (((clan n).akin i).weighs ((first n).1.2.2.1 i).2) ((first n).1.2.2.1 i).1⟩ }
theorem kin : (entrant n).Kin (entrant n') ∧ ((clan n).room 0).Weighs ((clan n').room 0) := by
  obtain ⟨⟨h, -, -, b⟩, -, c⟩ := first n; obtain ⟨⟨h', -, -, b'⟩, -, c'⟩ := first n'; obtain ⟨o, f, l⟩ := like n; obtain ⟨o', f', l'⟩ := like n'
  obtain ⟨⟨_, _, _, k⟩, -⟩ := h.inputs 0; obtain ⟨⟨_, _, _, k'⟩, -⟩ := h'.inputs 0
  obtain ⟨t, q⟩ := k.akin k' (o.trans o'.symm) ⟨f.1.trans f'.1.symm, f.2.trans f'.2.symm⟩
  have p := k.parts k' (o.trans o'.symm)
  have u : ((clan n).room 0).setup = ((clan n').room 0).setup := by
    have a := (@Inputs.Blends.texts (models n 0) _ _ _ _ k).1; have a' := (@Inputs.Blends.texts (models n' 0) _ _ _ _ k').1
    rw [Room.setup, Room.setup, l, l', a, a']; rw [a, a'] at t; exact congrArg (Setup.mk · _) (Option.some.inj (congrArg (·.2.2.2.2) (Except.ok.inj t)))
  have w n : ((clan n).room 0).Weighs (at' 0) := by cases n; exacts [weighs 0, HiddenBf168K.weighs 0]
  have weighs := (w n).via (w n')
  have bare n g : ((clan n).room 0).inputs.bare g := by rw [Inputs.bare, (like n).2.2]; cases g <;> rfl
  have labels n : (entrant n).guarded.1 = ((room 0).number true, (room 0).file true) := by cases n <;> rfl
  refine ⟨⟨⟨rfl, weighs.rootedLike⟩, ⟨weighs.same, bare .., bare ..⟩, fun g _ => ?_, fun _ => Prod.ext ((labels n).trans (labels n').symm) (Prod.ext (Prod.ext (congrArg (·.toLayout) u) (congrArg (·.framed.bytes) (l.trans l'.symm))) (Prod.ext q (h.job.1.trans h'.job.1.symm)))⟩, weighs⟩
  have t := Roster.texts (S := (clan n).toRoster) (S' := (clan n').toRoster) g (List.forall_mem_cons.2 ⟨⟨b, c⟩, List.forall_mem_singleton.2 ⟨b', c'⟩⟩) (by cases n <;> cases n' <;> exact ⟨rfl, rfl, rfl, fun _ => rfl⟩)
  refine ⟨⟨t.1, fun _ _ _ _ => congrArg₂ (Setup.reading · g _ _ _ 1 · _) u q⟩, fun x y files => ?_, t.2⟩
  refine (@OpenFamily.Done.rule _ x _ (@OpenFamily.Blends.done _ x _ h certificates files) _ _ (bare n g)).trans (.trans ?_ (@OpenFamily.Done.rule _ y _ (@OpenFamily.Blends.done _ y _ h' certificates files) _ _ (bare n' g)).symm)
  rw [h.asked.1, h.asked.2.1, h'.asked.1, h'.asked.2.1]
  cases g; exacts [congrArg (some ·.2.1) p, congrArg (some ·.2.2) p]
end Sets.HiddenBf16
