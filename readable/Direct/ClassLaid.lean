-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The layout of a class, as its proofs read it. -/
import Direct.ClassRanged
import Direct.TilesLay
import Lots.SurveySights
noncomputable section
namespace Readable.Menu.Class
open Direct Model List Wording
open KL.Bridge (Entry Tidy neat tensors)
variable (K : Class) (Y : Shapes)
def given : Parameters := K.with (batchParameters 8 0)
def wording : Wording := ⟨fun name => ((K.given.words.lookup name).getD default).1, K.share, (K.laid Y).2.2.first⟩
def sets (name : String) : Option Values := (setsBy (K.laid Y).2.1 Y).lookup name
def setsFor (x : Shape) : List (ℤ × ℤ) := setsOf x.name x.bits (x.name ∈ doubled (K.laid Y).2.1)
/-- Tensor j of the tree T has the shape x. -/
def Houses (T : Tree) (j : ℕ) (x : Shape) : Prop := ∃ i : ℕ, ∃ o ∈ Y[i]?, T ∈ (K.laid Y).2.1[i]? ∧ x ∈ o.2[j]?
variable [KL.Menu.Depth]
def inner : List (String × String) := @within (K.outline allChannels) _
def survey : KL.Lots.Survey := (K.wording Y).survey (K.sets Y) K.given (K.laid Y).2.1 K.inner
/-- **Tests** of the published entries, beside their normal form C. -/
structure Surveyed (C : KL.Lots.Site) (filed : List (Entry × ℕ × KL.Even.Cuts)) (more : List Entry) : Prop where
  fits : (K.wording Y).Fits K.given (K.laid Y).2.1 K.inner
  row : let k := (K.laid Y).2.2; k.tensors[0]!.part = 0 ∧ k.tensors[0]!.first = 0 ∧ K.share ≤ k.parts[0]!.2
  (alike : KL.Lots.Filed prime C (K.survey Y) filed more) (lined : KL.Lots.Lined C (K.survey Y) filed)
  words : ∀ z ∈ (K.wording Y).readings, (C.sees z.1 ∧ ∃ q ∈ filed, q.1.n = z.1.n) ∧ ∀ q ∈ z.2, (q.1, (K.wording Y).first q.1, q.2) ∈ K.given.words
  weights : ∀ T j x, K.Houses Y T j x → let A := x.rows ++ x.columns; (piecesFit (K.sets Y) T j A (K.setsFor Y x) ∧ x.name ∈ (bookings K.host.layers).map (·.1)) ∧
    ∀ n cut, (x.name, n, cut) ∈ bookings K.host.layers → (C.sees ((K.wording Y).sight T j n (groupsOf cut A)) ∧ ∃ q ∈ filed, q.1.n = n) ∧
      (K.wording Y).shapeFits T j A cut.1
def Sited (E : List Entry) : Prop := ∃ C filed more, E = filed.map (·.1) ++ more ∧ K.Surveyed Y C filed more
variable [Setting]
def _root_.Readable.Menu.Reading.Filed (r : Reading) : Prop := ∀ q ∈ (Wording.reads ⟨0, 0, 0⟩ ⟨.weight, 0, ""⟩ r).2,
  InFile q.1 q.2 ∧ firstOf q.1 % Setting.parameters.share + q.2 ≤ Setting.parameters.share
/-- **What the entries E say of rows u that hold the words.** -/
structure Laid (E : List Entry) (u : Direct.Values) : Prop where
  tidy : Tidy (p := HashCore.F128.p128) (neat E) u ↔ Neat (K.laid Y).2.1 K.inner (K.sets Y) u ∧ WordsRanged
  few : ∀ T ∈ (K.laid Y).2.1, ∀ x ∈ T.areas, x.tensors.length < prime
  filed : (∀ q ∈ modelReadings, q.2.Filed) ∧ ∀ i < KL.Menu.layers, ∀ q ∈ layerReadings s!"layer{i}", q.2.Filed
  words : Sane → HasWording wordOf (tensors .weight E u)
  weights : Sane → ∀ T j x, K.Houses Y T j x → let A := x.rows ++ x.columns; ∀ n cut, (x.name, n, cut) ∈ bookings K.host.layers → ∀ η, InRange η →
    tensors .weight E u n.layer n.key (((groupsOf cut A).map bare).map (index · η)) = ind (Alive A η) * T.tensor u [j, index (bare A) η]
  ranged : Neat (K.laid Y).2.1 K.inner (K.sets Y) u → ∀ T j x, K.Houses Y T j x → T.Fine ∧ T.fits → let A := x.rows ++ x.columns; Fitted A →
    K.setsFor Y x ≠ [] → ∀ η, InRange η → Once.Among (weightRange x.name x.bits).1 (weightRange x.name x.bits).2 (T.tensor u [j, index (bare A) η])
variable {K Y}
omit [KL.Menu.Depth] [Setting] in
theorem booked_kind {n q} (m : q ∈ bookings n) : q.2.1.kind = .weight := by
  simp only [bookings, mem_append, mem_map, mem_flatMap] at m; rcases m with ⟨_, -, rfl⟩ | ⟨_, -, _, -, _, -, rfl⟩ <;> rfl
theorem Sited.laid {E u P} (h : K.Sited Y E) (e : Setting.parameters = K.with P ∧ P.cards = 8)
    (words : wordsV = (K.laid Y).2.2.words 8 (2 ^ 25) K.share u) : K.Laid Y E u := by
  obtain ⟨C, filed, more, rfl, h⟩ := h
  have a : Setting.parameters.words = K.given.words := e.1 ▸ rfl
  have s : (K.wording Y).Seated u := ⟨e.1 ▸ e.2, e.1 ▸ rfl, funext fun _ => by rw [firstOf, a]; rfl, fun j (lt : j < K.share) c b => by
    have := lt.trans_le h.row.2.2
    rw [words, Kept.words, KL.clip, if_pos (InBox.in (.cons lt (.cons b .nil)))]
    simp [cellOf, h.row.1, h.row.2.1, Nat.div_eq_of_lt this, Nat.mod_eq_of_lt this, wording, -getElem!_eq_getElem?_getD]⟩
  have f : (K.wording Y).Fits Setting.parameters (K.laid Y).2.1 K.inner := e.1 ▸ ⟨⟨e.2, h.fits.1.2⟩, h.fits.2, h.fits.3, h.fits.4, h.fits.5, h.fits.6⟩
  have v : K.survey Y = (K.wording Y).survey (K.sets Y) Setting.parameters (K.laid Y).2.1 K.inner := e.1 ▸ rfl
  have read {n r} (m : (K.wording Y).reads n r ∈ (K.wording Y).readings) : r.Filed ∧ (Sane → r.Holds wordOf fun l =>
      (KL.Bridge.read (filed.map (·.1) ++ more) (fun _ => u) n l).valMinAbs) := by
    obtain ⟨⟨b, c⟩, d⟩ := h.words _ m; rw [← a] at d
    refine ⟨fun q k => have := d q (by cases r <;> exact k); ⟨s.inFile f this, s.share ▸ s.first ▸ (of_decide_eq_true (f.words _ this).2.1).2⟩,
      fun t => s.reads (fun q k => (f.words _ (d q k)).2.1) ?_⟩
    have := KL.Lots.sees_holds h.alike (v ▸ s.runs f t) b c; cases r <;> exact this
  have one q m := read (n := ⟨.weight, 0, Prod.fst q⟩) (r := q.2) (mem_append_left _ (mem_map_of_mem m))
  have two i l q m := read (n := ⟨.weight, i + 1, Prod.fst q⟩) (r := q.2) (mem_append_right _ (mem_flatMap.2 ⟨i, mem_range.2 l, mem_map_of_mem m⟩))
  have mem {T j x} : K.Houses Y T j x → T ∈ (K.laid Y).2.1 := fun ⟨_, _, _, k, _⟩ => mem_of_getElem? k
  refine ⟨(KL.Lots.tidy_iff h.alike h.lined Wording.masked).trans (v ▸ s.holds_iff f), fun T m x k => (of_decide_eq_true (f.areas T m x k)).2.2.2.1.2.1.trans (by decide),
    ⟨fun q m => (one q m).1, fun i l q m => (two i l q m).1⟩, fun t => ⟨fun q m => (one q m).2 t, fun i l q m => (two i l q m).2 t⟩,
    fun t T j x k n cut b η r => ?_, fun t T j x k c fit some η r => ?_⟩
  · obtain ⟨⟨c, d⟩, g⟩ := (h.weights T j x k).2 n cut b
    rw [tensors, ZMod.coe_valMinAbs, map_map, ← show n.kind = _ from booked_kind b]
    exact s.sight (f.areas T (mem k)) g (KL.Lots.sees_holds h.alike (v ▸ s.runs f t) c d) r
  obtain ⟨⟨d, b⟩, g⟩ := h.weights T j x k; obtain ⟨⟨_, n, cut⟩, b, (e : _ = x.name)⟩ := mem_map.1 b
  exact tensor_among t (mem k) (f.areas T (mem k)) c.1 c.2 s.cards (g n cut (e ▸ b)).2 d some fit r
end Readable.Menu.Class
