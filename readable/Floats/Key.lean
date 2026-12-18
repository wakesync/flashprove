-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- A key in bf16 is valid and has plans; a set of such keys. -/
import Floats.KeyKinds
import Floats.Shown
import Direct.OpenFamily
import Direct.Alike
noncomputable section
namespace Readable
open KL KL.Klv KL.Bridge KL.Says Direct Direct.Once Roll Model Bfloat
/-- What the commitments read of the function. -/
@[reducible] def Bfloat.once' (M : Bfloat) : Bfloat :=
  { M with slots := 0, spans := 0, atOnce := 0, unshown := [], packed := false, terms.rows := 0, terms.shut := 0 }
def Bfloat.inFormat [Bfloat] (w : Blocks.Rows) : Prop := Dy.whole.Format (weightsIn w)
def Bfloat.parts [Bfloat] :=
  (fun a b => (stackFrame, modelProof a, guardFrame, guardProof b, some (laidOut kinds [] oracles)), Bfloat.inFormat, inShape)
theorem Bfloat.parts_eq (M : Bfloat) (h : supported) : @parts M = @parts M.once' := by
  have : @supported M.once' = supported := h.symm ▸ by
    obtain ⟨a, b, c, d, e, f, g, i, j, k, l, m, -, n⟩ := of_decide_eq_true h
    exact decide_eq_true ⟨a, b, c, d, e, f, g, i, j, k, l, m, Nat.zero_le _, n⟩
  unfold parts modelProof Format.floats; rw [this]; refine Eq.symm ?_; kern
theorem Bfloat.parts_same {M M' : Bfloat} (h : @supported M) (h' : @supported M') (e : M.once' = M'.once') :
    @parts M = @parts M' :=
  (M.parts_eq h).trans ((congrArg (@parts) e).trans (M'.parts_eq h').symm)
section
variable [M : Bfloat] {x : Inputs} {K : Key} {N L more d text b e n} (u : x.Exact b e n)
include u
theorem Inputs.Exact.ready : x.Seated ∧ x.Twinned ∧ ∀ T, x.texts = .ok T → T.layout.isSome := by
  refine ⟨by rw [Inputs.Seated, u.1.1], fun T t => ?_, fun T t => ?_⟩ <;> cases u.texts.1.symm.trans t; swap; · rfl
  exact ⟨twinned, guard_twinned, run_twinned rfl ⟨_, _, seating.den, body.den⟩, by
    rintro _ (_ | ⟨_, _ | ⟨_, _ | ⟨_, ⟨⟩⟩⟩⟩) <;> exact ⟨rfl, rfl⟩⟩
variable (k : x.Made (Program.compiles (Labels.files N)) K N L) (c : K.listing.ExactConstant N L Dy.whole more d text)
include k c
/-- **The key is valid, and plans serve it.** -/
theorem Inputs.Exact.key (certs : Certificates) (hush : Hushed more) : let v := K.listing.exactVariant N L Dy.whole more text
    v.Sealed ∧ ∃ X, v.Plans X ∧ v.key.Voiced x N L (v.key.exactJob N Dy.whole more) (v.key.exactMeant N L more) X := by
  obtain ⟨t, -, laid⟩ := u.given k; obtain ⟨_, kind⟩ := u.kind k c hush; obtain ⟨⟨_, y⟩, -⟩ := batched k.key u.runs
  obtain ⟨sound, proved⟩ := once_both u.2.1 rfl c t (.inl ⟨_, _, _, u.1⟩) laid
  obtain ⟨valid, planned⟩ := c.key k.formed certs (k.sound (fun _ e => by cases u.texts.1.symm.trans e; exact sound)
    (kind.shown y k.formed k.checked))
  obtain ⟨mask, masks, batch⟩ : ∃ mask, x.Masks _ mask ∧ BatchProved x K N L _ (K.listing.exactMeant N L more) mask (Bfloat.batchText x.queryWork _) _ :=
    ⟨_, .inr (.inr (.inl ⟨_, .inl ⟨_, _, _, u.1⟩, _, _, _, fun m e => (kind.twins m e).mono fun _ => And.left, rfl⟩)),
      kind.proved y k.formed (.exact ⟨_, _, _, u.1⟩) (c.moded k.formed)⟩
  refine ⟨valid, k.plans (mask := mask) (fun _ e => ?_) masks valid.1 (c.laid k.formed) planned⟩
  cases u.texts.1.symm.trans e; exact ⟨proved.1, proved.2, batch⟩
theorem Inputs.Exact.meant : let R := K.listing.exactMeant N L more; (R.Format = Bfloat.inFormat ∧ R.Shaped = inShape) ∧
    (K.listing.exactVariant N L Dy.whole more text).files.functions.length = 1 := by
  obtain ⟨t, l, laid⟩ := u.given k; obtain ⟨a, s⟩ := c.stated laid (of_decide_eq_true u.2.1).1.2 (ends_match u.2.1 rfl c t)
  exact ⟨⟨funext fun w => propext (a w), funext fun w => propext ((s w).trans inShape_iff)⟩,
    congrArg List.length (Ends.Lineup.whole_members (U := L.lineup) (by rw [l]; rfl) :)⟩
end
theorem Inputs.Exact.akin {x y : Inputs} {M M' b e n b' e' n'} (u : @x.Exact M b e n) (v : @y.Exact M' b' e' n') (same :
    M.once' = M'.once')
    (files : x.modelFile = y.modelFile ∧ x.guardFile = y.guardFile) :
    x.texts.map (·.committing) = y.texts.map (·.committing) ∧ x.terms.toManner = y.terms.toManner := by
  rw [(@texts M _ _ _ _ u).1, v.texts.1, (@texts M _ _ _ _ u).2, v.texts.2, files.1, files.2]
  exact ⟨congrArg Except.ok (congrFun₂ (Prod.mk.inj (parts_same u.2.2.1 v.2.2.1 same)).1 _ _), congrArg (·.terms.toManner) same⟩
/-- **All that a set in bf16 owes**: closed tests. -/
structure OpenFamily.Exact (F : OpenFamily) (M : Fin (F.last + 1) → Bfloat) : Prop where
  inputs : ∀ i, let _ := M i; (∃ b e n, (F.room i).inputs.Exact b e n) ∧ Hushed F.further ∧ (M i).once' = (M 0).once'
  job : ∀ i K N, let _ := M i; F.job i K N = (K.exactJob N Dy.whole F.further, K.exactMeant N (F.room i).setup F.further)
  asked : let _ := M 0; F.format = Bfloat.inFormat ∧ F.shape = inShape ∧ F.restricted = fun _ => false
  constants : ∀ i files passes K, let _ := M i; let r := F.room i; let N := r.labels files K.listing
    K.tested r.inputs F.most F.places (i = 0) →
    r.inputs.Made passes K N r.setup → K.listing.ExactConstant N r.setup Dy.whole F.further (F.stated i) r.text
attribute [local irreducible] Room.setup OpenFamily.key in
theorem OpenFamily.Exact.done {F : OpenFamily} [F.Expands] {M} (h : F.Exact M) (certs : Certificates) (files) : F.Done files := by
  intro i; obtain ⟨⟨_, _, _, v⟩, -⟩ := h.inputs 0; obtain ⟨⟨_, _, _, u⟩, hush, same⟩ := h.inputs i
  obtain ⟨-, e⟩ := Prod.mk.inj (parts_same u.2.2.1 v.2.2.1 same); obtain ⟨e, e'⟩ := Prod.mk.inj e
  let _ := M i; have k := F.made files i; have c := h.constants i files _ _ (F.tested files i) k
  obtain ⟨⟨a, b⟩, one⟩ := u.meant (N := F.labels files i) k c; obtain ⟨x, y, z⟩ := h.asked
  rw [show F.work files i = _ from h.job .., x, y, z]
  exact ⟨⟨a.trans e, b.trans e'⟩, ⟨c.ok.1, one⟩, c.2.2.2, u.key (N := F.labels files i) k c certs hush⟩
end Readable
