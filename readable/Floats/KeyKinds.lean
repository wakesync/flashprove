-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The key of inputs in bf16, and the kind of its batch. -/
import Floats.Kind
import Floats.Heard
import Floats.Once
import Direct.Made
import Direct.BatchModed
noncomputable section
namespace Readable
open KL KL.Klv KL.Bridge KL.Says Direct Roll Model Bfloat
variable [M : Bfloat] (x : Inputs) (more : Option Further)
/-- The inputs are those of this function, and pass the tests on sizes. -/
def Inputs.Exact (b e n : ℕ) : Prop :=
  (x.lineup = .exact M.frame b e n ∧ M = x.floats M.frame n) ∧ fitting ∧ supported ∧ Dy.batch.longest = M.spans
/-- The settings tell the bits that the text shows. -/
def Bfloat.Hushed : Prop := more.elim (M.unshown = []) fun X => ShowsBits X.toTelling X.place
variable {x more} {passes} {K : Key} {N L d text b e n} (u : x.Exact b e n) (k : x.Made passes K N L)
omit M in
theorem Key.ExactConstant.sizes {W} (c : K.ExactConstant N L W more d text) : ∃ H A v, let T :=
    { (K.papers N H A).unfed with verdicts := v }
    (if K.batch.lists = [] then flatSizes T L else packedSizes T L) = [] := by cases more <;> exact ⟨_, _, _, c.1.1.sizes⟩
omit M in
theorem Key.ExactConstant.moded {W} (c : K.ExactConstant N L W more d text) (f : K.Formed N L) :
    (K.exactJob N W more).Moded K N := by
  obtain ⟨_, _, _, z⟩ := c.sizes; have e := f.shared_eq
  have := full_moded (S := W.ends) (Y := nobody) f c.ok.1 fun p s => (if_neg (by simpa [p, s] using e)).symm.trans z
  suffices h : (K.floatJob N W).Moded K N by cases more; exacts [h, h.told]
  have l := f.floatLists (W := W) c.ok.1; revert l this; unfold Key.floatJob Key.fullJob Key.job; rw [e]
  by_cases none : K.batch.lists = []
  · rw [if_pos none, none]; cases K.terms.prompted <;> exact fun h l => ⟨l, h.shapes, h.mode, h.few⟩
  · rw [if_neg none, List.isEmpty_eq_false_iff.2 none, Option.not_isSome_iff_eq_none.1 (mt f.spans.2.2.2.2 none)]
    exact fun h l => ⟨l, h.shapes, h.mode, h.few⟩
include u
theorem Inputs.Exact.texts : x.texts = .ok ⟨stackFrame, guardFrame, Bfloat.modelProof x.modelFile, guardProof x.guardFile,
    Bfloat.batchText x.queryWork x.batchFile, verdicts, Bfloat.laidOut kinds [] oracles⟩ ∧ x.terms = M.terms := by
  obtain ⟨⟨l, is⟩, -⟩ := u; generalize M.frame = Z at l is; subst is; rw [Inputs.texts, l]; exact ⟨rfl, rfl⟩
theorem Inputs.Exact.runs : x.Runs seating (@body M) :=
  ⟨u.texts.2, _, _, _, fun _ t => by cases u.texts.1.symm.trans t; exact ⟨rfl, rfl, rfl, rfl⟩⟩
include k
theorem Inputs.Exact.given : K.listing.terms = M.terms ∧ L.lineup = .exact M.frame b e n ∧
    L.toLayout = Bfloat.laidOut kinds [] oracles :=
  let ⟨⟨_, y⟩, _⟩ := batched k.key u.runs; ⟨y.terms, k.layout.1.trans u.1.1, (Option.some.inj (k.layout.2 _ u.texts.1)).symm⟩
variable (c : K.listing.ExactConstant N L Dy.whole more d text)
include c
theorem Inputs.Exact.suits : Dy.Suits := have ⟨_, _, ok, t⟩ := c.ok; have y := ok.2.2.1
  { supported := u.2.2.1, frame := ok.2.1, cards := eight u.2.1, slots := y.2.2.1, spans := y.2.2.2.1, ok, longest := u.2.2.2
    terms := t.trans (u.given k).1 }
/-- **The kind.** -/
theorem Inputs.Exact.kind (hush : Hushed more) : ∃ recv, FloatKind recv L (K.listing.exactJob N Dy.whole more) := by
  have _ := u.suits k c; have e : Dy.batch = _ := c.ok.2.1; have data := c.data.1; obtain ⟨t, -, laid⟩ := u.given k
  have fit := And.intro (fit u.2.1) (of_decide_eq_true u.2.1).1.2
  have lines := (ends_match u.2.1 rfl c t).lines; have cut := (of_decide_eq_true u.2.1).2.1
  obtain ⟨H, A, v, z⟩ := c.sizes
  have behind n (p : n ∈ M.terms.prompted) : Behind.ok Dy.ends (Behind.floats Dy.whole n) Dy.whole.late.toBranch := by
    rw [← t] at p; have none := k.formed.spans.2.2.2.2 (Option.isSome_of_mem p)
    cases more; · cases c.1.2.1.symm.trans p
    have := c.1.1.lone; rw [Key.sizesOf, if_pos none] at this
    exact (Lone.judges (by exact ⟨this.1, this.2⟩) ((if_pos none).symm.trans c.1.1.sizes) (if_pos (Option.isSome_of_mem p)) p
      (c.1.2.1.behind n p).1).ok.1
  have even (p : M.terms.prompted.isSome) : 2 ∣ M.slots := let ⟨n, p⟩ := Option.isSome_iff_exists.1 p; ⟨_, (behind n p).2.2.1.1⟩
  have stock (e : more = none) : M.terms.prompted = none := by subst e; exact t ▸ c.1.2.1
  clear c; revert data; unfold Key.exactJob Key.floatJob; rw [Key.sizesOf] at e
  by_cases none : K.listing.batch.lists = []
  · rw [if_pos none] at e ⊢; have flat : M.packed = false := congrArg (·.packed) e; rw [t]
    refine fun data => ⟨toOne, laid, fit, ?_, lines, even, cut, fun m _ => Dy.makes_alone flat ⟨_, _, Dy.heard_alone, ?_⟩⟩
    · cases more <;> cases M.terms.prompted <;> exact fun _ => id
    cases more
    · revert m data; rw [stock rfl]
      exact fun data m _ => Dy.computes_alone fit (data m) (fun _ => id) flat ⟨hush, stock rfl⟩ ⟨rfl, List.subset_append_left ..⟩
    · have := fun b d f => Dy.computes_told_alone (b := b) fit d f flat hush behind
      revert m data this; unfold Dy.behind
      cases M.terms.prompted <;> exact fun data m _ h => h _ (data m) (fun _ => id) ⟨rfl, List.subset_append_left ..⟩
  · rw [if_neg none] at e ⊢; replace z := (if_neg none).symm.trans z; have packed : M.packed := congrArg (·.packed) e
    have p : M.terms.prompted = .none := t ▸ Option.not_isSome_iff_eq_none.1 (mt k.formed.spans.2.2.2.2 none)
    obtain ⟨⟨-, -, n, -, -, admits⟩, -⟩ := packed_sizes _ _ z
    replace n : Readable.volume spans = (K.listing.slim N).unfed.slots := by
      refine .trans ?_ (show Dy.batch.cards * Dy.batch.slots * Dy.batch.spans = _ from e ▸ n)
      show M.cards * (M.slots * (M.spans * 1)) = _; ring
    have s : M.spans = (K.listing.slim N).unfed.spans := congrArg (·.spans) e
    refine fun data => ⟨toSpans, laid, fit, by cases more <;> exact fun _ => id, lines, even, cut, ?_⟩
    cases more <;> intro _ m l <;> have y := Dy.listing_of_fits m.2 (congrFun l false) e n <;>
      have y' := Dy.depths_of_fits m.2 (congrFun l false) s (congrFun l true) n <;>
      refine Dy.makes_shared packed y fun _ h => ⟨_, _, Dy.heard_shared h, ?_⟩
    · exact Dy.computes_shared fit (data m) (fun _ => id) packed (e ▸ admits m) (e ▸ .refl _) p ⟨y, y'⟩ hush rfl
    · exact Dy.computes_told_shared fit (data m) (fun _ => id) packed (e ▸ admits m) (e ▸ .refl _) p ⟨y, y'⟩ hush rfl
end Readable
