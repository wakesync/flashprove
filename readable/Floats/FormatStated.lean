-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- What the format of weights in bf16 states of the committed matrix. -/
import Floats.Format
import Floats.Booking
import Direct.CommitNames
set_option linter.unusedSectionVars false
noncomputable section
namespace Readable.Format
open Direct KL KL.Spec KL.Nemotron Model List
open KL.Bf16 hiding numbers Shape
variable [Setting]
variable [M : Bfloat] {X : Bf16.Whole}
local notation "Z" => Bfloat.frame
omit [Setting] in
theorem spells (ok : Bfloat.supported) : (∀ i, ∀ q ∈ words Z i, ∃ g ∈ Bfloat.layerGroups, g.1 = q.1 ∧ Spells (dict X (owned q.1)) q.2 g.2) ∧
    ∀ q ∈ lastShapes Z ++ (framed X).endShapes, ∃ g ∈ Bfloat.endGroups, g.1 = q.1 ∧ Spells (dict (framed X) (owned q.1)) q.2 g.2 := by
  have h i : (Z).hidden i = 0 := by have := of_decide_eq_true ok; simp_all [Frame.hidden]
  have e {X own ixs gs} (h : ∀ η e, (∀ q ∈ dict X own, e q.1 = index q.2 η) → vals e ixs = gs.map (index · η)) : Spells (dict X own) ixs gs :=
    fun η e m => h η e fun _ => m.get
  unfold words Bfloat.layerGroups Bfloat.wordGroups
  cases (Z).bound <;> simp [shapes, h, farShapes, lastShapes, Whole.endShapes, Bfloat.matrixGroups, Bfloat.endGroups, owned, -Prod.exists] <;> and_intros <;>
    refine e fun η e h => ?_ <;> simp only [dict, forall_mem_cons, cond] at h <;> simp [h, channel, Bfloat.coordinates, index_append, Bfloat.side, axis]
/-- **The format of weights in bf16.** -/
theorem states_floats (fit : Bfloat.Fit) (frame : X.1 = Z) (lines : X.ends.lines = M.terms.vocabulary) :
    States Bfloat.stackFrame ((Bfloat.oracles.map (·.2)).zip Bfloat.layout) floats.V fun w => X.Format (Bfloat.weightsIn w) := by
  obtain ⟨Y, rfl⟩ : ∃ Y, X = framed Y := ⟨X, by cases X; cases frame; rfl⟩
  have fst := map_fst_zip (l₁ := Bfloat.oracles.map (·.2)) (l₂ := Bfloat.layout) (by simpa using Bfloat.all_laid); have f := Bfloat.fitted fit.1
  refine states_of (by rw [flatMap_def, fst]; simpa [outline, Function.comp_def] using f.all.nodup_iff.1 f.nodup)
    (fun q m x u a k => (Bfloat.bare_stock q (.tail _ m) x u a k).2) fun numbers advice weight given found => ?_
  let L : Beside := fun θ W => Based (framed Y).onceData W ∧ ∃ w ϑ, Holding Bfloat.stackFrame ((Bfloat.oracles.map (·.2)).zip Bfloat.layout) numbers w ϑ ∧
    (∀ i ≠ advice, θ i = ϑ i) ∧ W.weights = Bfloat.weightsIn w
  refine (tells_floats (Y := Y) (L := L) (fun few ok => ?_) _ ⟨by simp, by simp, rfl, found.apart⟩
    fun θ θ' s W l => l.imp_right (.imp fun _ => .imp fun _ => .imp_right (.imp_left fun k i n => (funext fun _ => s _ _ (absurd · n)).trans (k i n)))).mono
    fun y ⟨ok, p, t⟩ => ⟨p, t.advice, fun w θ k => ⟨fun c => ?_, fun ⟨a, W, b, e, c⟩ => (t.fill θ W ⟨b, w, θ, k, fun _ _ => rfl, e⟩ ⟨e ▸ a, c⟩).imp fun _ z =>
      ⟨fun i n => funext fun l => z.1 i l (absurd · n), z.2 _ (fun _ _ _ => rfl) ⟨by simp, by simp⟩⟩⟩⟩
  · have named := Bfloat.booked_named ok (by have := of_decide_eq_true ok; simp_all)
    suffices one : ∀ {name i key gs D ixs}, (name, ⟨.weight, i, key⟩, gs) ∈ Bfloat.booking → Spells D ixs gs → Weighs _ L D (weight name) i key ixs from
      ⟨⟨lines, ok⟩, fun _ _ => And.left, fun i hi q m => let ⟨_, a, b, c⟩ := (spells ok).1 i q m; b ▸ one (Bfloat.booked_layer hi a) (b ▸ c),
        fun q m => let ⟨_, a, b, c⟩ := (spells ok).2 q m; b ▸ one (Bfloat.booked_end a) (b ▸ c)⟩
    intro name i key gs D ixs m s
    obtain ⟨x, a, rfl, -⟩ := Bfloat.mem_declared.2 ⟨_, m, rfl, rfl⟩; obtain ⟨l, a, u⟩ := mem_flatten.1 a
    rw [← fst] at a; obtain ⟨q, v, rfl⟩ := mem_map.1 a; rw [← map_fst_zip found.length.ge] at v; clear a; obtain ⟨q, a, rfl⟩ := mem_map.1 v
    obtain ⟨j, b⟩ := getElem?_of_mem u; obtain ⟨g, -, G, ax, c⟩ := found.each q a (x, j) (mem_zipIdx_iff_getElem?.2 b); dsimp only at *; subst c
    obtain ⟨n, d⟩ := getElem?_of_mem (of_mem_zip a).1; obtain ⟨d, k⟩ := getElem?_zip_eq_some.1 d
    obtain ⟨o, d, e⟩ := Option.map_eq_some_iff.1 (getElem?_map.symm.trans d)
    obtain ⟨u, v⟩ := Bfloat.booked_limbs fit d (e ▸ b :) k m (named _ m)
    have few := e ▸ few o (mem_of_getElem? d); have lt := (List.getElem?_eq_some_iff.1 b).1
    refine ⟨g, ⟨_, G⟩, fun θ W ⟨_, w, _, h, y, z⟩ η _ r l lt => ?_, fun θ W ⟨_, w, _, h, y, _⟩ _ _ => ?_, fun _ _ l => l.1.small⟩
    · rw [s _ _ r, Atom.V.limb, y _ (found.other _), G.reads, headD, h q a, ax, u, ← e]; exact (v w η r.range l lt).symm.trans (congrArg _ (congrFun₃ z i key _).symm)
    · unfold Atom.V.limb; rw [y _ (found.other _), G.reads, headD, h q a]; exact held_units.counted few.le (lt.trans few) ..
  obtain ⟨kinds, V, b, e⟩ := based_once (Y := Y) ⟨lines, ok⟩ (T := Bfloat.weightsIn w) fun _ _ _ => Bridge.least_small (p := Readable.prime) (by decide +kernel) _
  obtain ⟨g, h⟩ := ((t.sound θ c).2 cells_apart.1).world fun q m x => nomatch (kinds q m).symm.trans (cells_apart.2 _ x)
  obtain ⟨b, r, same, -⟩ := h V b
  replace e : (g V).weights = _ := (funext₂ fun i key => same ⟨.weight, i, key⟩ fun x => nomatch cells_apart.2 _ x).trans e
  exact ⟨e ▸ (r ⟨b, w, θ, k, fun _ _ => rfl, e⟩).1, _, b, e, (r ⟨b, w, θ, k, fun _ _ => rfl, e⟩).2⟩
end Readable.Format
