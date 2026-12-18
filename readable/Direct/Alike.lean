-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Keys of one model share their one-time programs. -/
import Direct.Keyed
import Direct.Constant
import Direct.Guarded
import Consts.Quote
noncomputable section
namespace Readable
open KL KL.Klv KL.Bridge KL.Says Direct Roll
/-- What the safeguard's commitment reads of a model, and what the weights' reads. -/
@[reducible] def Model.once (M : Model) : Model := { M with slots := 0, spans := 0, unshown := [], packed := false, spanAxes := [], terms.rows := 0, terms.shut := 0 }
@[reducible] def Model.alone (M : Model) : Model := { M.once with terms := ⟨⟨0, false, 0, 0, 0, false, false, false, none, {}, none⟩, 0, 0, 0⟩ }
def inFormat [M : Model] (w : Blocks.Rows) : Prop := (Ends.Model.ofTen M.settings).Format (weightsIn w)
open Direct.Once in
def inShape [M : Outline] (s : Blocks.Rows) : Prop := let y := rawAt s 1; let q := M.terms; let token k := Among 0 (q.vocabulary - 1) (figureAt y k)
  (∀ n < 8 * (stepRows * rowWords), Among (-128) 127 (rawAt s 0 n)) ∧ (∀ n < 8 * rowWords, Among (-32896) 32639 (y n)) ∧ (∀ k < q.question, token (2 + k)) ∧
    ∀ n ∈ q.prompted, (∀ k < n, token (3 + q.question + k)) ∧ ∀ x ∈ q.start, figureAt y (3 + q.question) = x
theorem inShape_iff [Outline] {s} : RowsFit (rawAt s 0) (rawAt s 1) ↔ inShape s := ⟨fun ⟨a, b, c, d⟩ => ⟨a, b, c, d⟩, fun ⟨a, b, c, d⟩ => ⟨a, b, c, d⟩⟩
theorem Model.once_eq (M : Model) : (@modelFrame M, @modelProof M) = (@modelFrame M.alone, @modelProof M.alone) ∧
    (let _ := M; (guardFrame, guardProof, laidOut, inFormat, inShape)) = let _ := M.once; (guardFrame, guardProof, laidOut, inFormat, inShape) := by
  constructor; kern; dsimp only; kern
namespace Inputs
variable {x y : Inputs} {passes K K' N L S Y}
theorem texts_model {M : Model} (e : x.model = some M) : ∃ b, x.texts = .ok ⟨modelFrame, guardFrame, modelProof x.modelFile, guardProof x.guardFile, b, verdicts, laidOut⟩ := by
  unfold model texts at *; revert e; cases x.lineup <;> rintro ⟨⟩ <;> exact ⟨_, rfl⟩
theorem terms_model {M : Model} (e : x.model = some M) : M.terms = x.terms := by revert e; unfold model; cases x.lineup <;> rintro ⟨⟩ <;> rfl
theorem plain_of (f : x.fits) : x.Plain := by unfold fits model Plain at *; revert f; cases x.lineup <;> first | exact fun _ => rfl | nofun
theorem halves {M : Model} (m : x.model = some M) (e : key x passes = .ok K) : let run (f : Frame) (t : Text) (a b : String) := do
      pure (f.committed (← t.expandChecked (x.choices a) passes) (← (linkText f).expandChecked (x.choices b) passes))
    run modelFrame (modelProof x.modelFile) "ranges" "link" = .ok K.weights ∧ run guardFrame (guardProof x.guardFile) "guard" "guard-link" = .ok K.safeguard := by
  obtain ⟨_, t⟩ := texts_model m; rw [key, t] at e
  obtain ⟨_, ⟨⟩, e⟩ := except_ok e; obtain ⟨_, -, e⟩ := except_ok e; obtain ⟨_, a, e⟩ := except_ok e; obtain ⟨_, b, e⟩ := except_ok e; obtain ⟨_, c, e⟩ := except_ok e; obtain ⟨_, d, ⟨⟩⟩ := except_ok e
  simp only [a, b, c, d]; exact ⟨rfl, rfl⟩
variable {M M' : Model} (m : x.model = some M) (m' : y.model = some M') (e : key x passes = .ok K) (e' : key y passes = .ok K')
include m m' e e'
theorem weights_eq (same : M.alone = M'.alone) (c : ∀ a ∈ ["ranges", "link"], x.choices a = y.choices a) (f : x.modelFile = y.modelFile) : K.weights = K'.weights := by
  have a := (halves m e).1; have b := (halves m' e').1; have := M.once_eq.1.trans (same ▸ M'.once_eq.1.symm)
  simp only [List.forall_mem_cons, Prod.mk.injEq] at a c this; rw [f, c.1, c.2.1, this.1, this.2] at a; exact Except.ok.inj (a.symm.trans b)
theorem safeguard_eq (same : M.once = M'.once) (c : ∀ a ∈ ["guard", "guard-link"], x.choices a = y.choices a) (f : x.guardFile = y.guardFile) : K.safeguard = K'.safeguard := by
  have a := (halves m e).2; have b := (halves m' e').2; have := M.once_eq.2.trans (same ▸ M'.once_eq.2.symm)
  simp only [List.forall_mem_cons, Prod.mk.injEq] at a c this; rw [f, c.1, c.2.1, this.1, this.2.1] at a; exact Except.ok.inj (a.symm.trans b)
end Inputs
namespace Key
variable (K : Key) (N : Labels) (L : Bridge.Setup) (S : Ends.Model) (Y : Ends.Honesty) (X : Option Further)
/-- Under the stock safeguard, or under further settings. -/
def meant : Meaning := X.elim (pairMeaning (K.slim N).unfed L) (·.meaning (K.slim N).unfed L)
def under (text : String) : Variant := K.variant N L (X.elim (K.job N L S Y) (K.toldJob N L S Y)) (K.meant N L X) (X.map (·, text))
def Constants (d : Dsl.Inputs) (text : String) : Prop := match X with | none => K.Constant N L S Y d text | some X => K.ToldConstant N L S Y X d text
end Key
/-- **Format and shape** are those of the model. -/
theorem Inputs.Keyed.meant {x : Inputs} {passes K N L S Y X d text} {M : Model} (k : x.Keyed passes K N L) (m : x.model = some M) (c : K.listing.Constants N L S Y X d text) :
    L.toLayout = laidOut ∧ (K.listing.meant N L X).Format = inFormat ∧ (K.listing.meant N L X).Shaped = inShape := by
  obtain ⟨_, t⟩ := Inputs.texts_model m; have laid := (Option.some.inj (k.layout.2 _ t)).symm
  have f := k.fits; rw [Inputs.fits, m] at f; obtain ⟨fit, cut, v, -⟩ := of_decide_eq_true f
  have q : K.terms = M.terms := let ⟨_, o⟩ := key_opened k.key; (congrArg (·.terms) o.is).trans (Inputs.terms_model m).symm
  have one : Single L S Y := by cases X; exacts [c.1.2.1, c.1.2.1]
  have s : (∀ B q, (S.at B q).Format = (Ends.Model.ofTen M.settings).Format) ∧ Matches (S.at Ends.oneSlot K.terms.toManner) := by
    have a := matches_ten cut v; have b := matches_every cut v
    have := one.models; rw [Setup.models, k.layout.1] at this; rw [q]; revert m this; unfold Inputs.model; cases x.lineup <;> rintro ⟨⟩ ⟨⟩
    exacts [⟨fun _ _ => rfl, a⟩, ⟨fun _ _ => rfl, b ..⟩]
  let U := (K.listing.slim N).unfed
  have whole : (pairMeaning U L).Format = inFormat := funext fun w => by
    show Bridge.Whole L.toLayout _ w = _; rw [laid, pair, one.pair]; exact propext ((whole_iff ..).trans (iff_of_eq (congrFun (s.1 ..) _)))
  refine ⟨laid, ?_⟩; cases X
  · exact ⟨whole, funext fun g => propext (.trans (guards_iff fit.2 g (laid ▸ only_guard :) (one.pair U _) s.2 (c.2.2.2.1 _ (by erw [one.pair]; exact .head _)) (show M.terms.prompted = _ from q ▸ c.2.2.1.1)) inShape_iff)⟩
  · exact ⟨whole ▸ funext fun w => propext ⟨And.left, (Further.loose · (by rw [one.branch]; exact c.2.2.2.2.free.1))⟩,
      funext fun g => propext (.trans (shaped_iff fit.2 g (laid ▸ only_guard :) (one.pair U _) s.2 c.2.1.sides.1 c.2.1.sides.2.1 c.2.2.1.1 c.2.2.1.2) inShape_iff)⟩
end Readable
