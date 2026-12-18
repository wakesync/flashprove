-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- What the format of layers with several kinds states of the committed matrix. -/
import Mixed.Format
import Mixed.Booking
import Floats.FormatStated
set_option linter.unusedSectionVars false
noncomputable section
namespace Readable.Format
open Direct KL KL.Spec KL.Nemotron Model List
open KL.Bf16 hiding numbers Shape
open KL.Bf16.Mix
variable [Setting] [M : Mixed] {Y : Bf16.Whole}
local notation "Z" => Bfloat.frame
abbrev mixRows := (Mixed.oracles.map (·.2)).zip (Bfloat.layout Mixed.oracles)
/-- The world has the weights that the oracles hold. -/
def mixBeside (Y : Bf16.Whole) (numbers : List ℕ) (advice : ℕ) : Beside := fun θ W => Based (framed Y).onceData W ∧
  ∃ w ϑ, Holding (Bfloat.stackFrame Mixed.oracles) mixRows numbers w ϑ ∧ (∀ i ≠ advice, θ i = ϑ i) ∧ W.weights = Mixed.weightsIn w
omit [Setting] in
theorem even (ok : Mixed.supported) : Mixed.Even := by
  obtain ⟨a, b, -, d, e, f⟩ := of_decide_eq_true ok; exact ⟨⟨a, by simpa using b⟩, ⟨d, e⟩, by simpa using f⟩
omit [Setting] in
theorem spells_further : (∀ q ∈ further, ∃ g ∈ Mixed.furtherGroups, g.1 = q.1 ∧ Spells (mixDict (held q.1)) q.2 g.2) ∧
    Spells (mixDict false) (each [tenant]) [Mixed.tenants.rows ++ Mixed.tenants.columns] := by
  refine ⟨?_, .one (by simp [mixDict]) .nil⟩
  have e : Mixed.sharedNeurons = Mixed.sharedNeurons.take 3 ++ Mixed.sharedNeurons.drop 3 := (take_append_drop ..).symm
  simp [further, Sizes.plan, Scan.part, Experts.part, Scan.shapes, Scan.matrices, Experts.shapes, Mixed.furtherGroups, Mixed.scanGroups,
    Mixed.stepGroups, Mixed.manyGroups, Mixed.xGroups, Mixed.bcGroups, held, Scan.channels, Scan.sides, Scan.heads', Experts.fellows, each, -Prod.exists]
  and_intros <;> repeat first | exact .nil | refine .one (by simp [mixDict]) ?_ | refine .two (by simp [mixDict]) (by simp [mixDict]) ?_ |
    refine e ▸ .two (A := Mixed.sharedNeurons.take 3) (by simp [mixDict]) (by simp [mixDict]) ?_
omit [Setting] in
theorem mixRows_fst : mixRows.map (·.1) = Mixed.oracles.map (·.2) := map_fst_zip (by simpa using Bfloat.all_laid)
variable (fit : Mixed.Fit) {numbers : List ℕ} {advice : ℕ} {weight : String → Atom.V} {given : Atom.V → Prop}
  (found : WeightsNamed mixRows numbers advice weight given)
include fit found
theorem weighs_mixed (few : ∀ x ∈ Mixed.oracles, x.2.length < 2 ^ 32) (ok : Mixed.supported) {name i key gs D ixs}
    (m : (name, ⟨.weight, i, key⟩, gs) ∈ Mixed.booking) (s : Spells D ixs gs) :
    Weighs given (mixBeside Y numbers advice) D (weight name) i key ixs := by
  obtain ⟨x, a, rfl, -⟩ := (Mixed.mem_declared fit.2.2).2 ⟨_, m, rfl, rfl⟩; obtain ⟨l, a, u⟩ := mem_flatten.1 a
  rw [← mixRows_fst] at a; obtain ⟨q, v, rfl⟩ := mem_map.1 a; rw [← map_fst_zip found.length.ge] at v; clear a; obtain ⟨q, a, rfl⟩ := mem_map.1 v
  obtain ⟨j, b⟩ := getElem?_of_mem u; obtain ⟨g, -, G, ax, c⟩ := found.each q a (x, j) (mem_zipIdx_iff_getElem?.2 b); dsimp only at *; subst c
  obtain ⟨n, d⟩ := getElem?_of_mem (of_mem_zip a).1; obtain ⟨d, k⟩ := getElem?_zip_eq_some.1 d
  obtain ⟨o, d, e⟩ := Option.map_eq_some_iff.1 (getElem?_map.symm.trans d)
  obtain ⟨u, v⟩ := Mixed.booked_limbs fit d (e ▸ b :) k m (Mixed.booked_named (even ok) _ m)
  have few := e ▸ few o (mem_of_getElem? d); have lt := (List.getElem?_eq_some_iff.1 b).1
  refine ⟨g, ⟨_, G⟩, fun θ W ⟨_, w, _, h, y, z⟩ η _ r l lt => ?_, fun θ W ⟨_, w, _, h, y, _⟩ _ _ => ?_, fun _ _ l => l.1.small⟩
  · rw [s _ _ r, Atom.V.limb, y _ (found.other _), G.reads, headD, h q a, ax, u, ← e]; exact (v w η r.range l lt).symm.trans (congrArg _ (congrFun₃ z i key _).symm)
  · unfold Atom.V.limb; rw [y _ (found.other _), G.reads, headD, h q a]; exact held_units.counted few.le (lt.trans few) ..
theorem mixLies (lines : (framed Y).ends.lines = M.terms.vocabulary) (few : ∀ x ∈ Mixed.oracles, x.2.length < 2 ^ 32) (ok : Mixed.supported) :
    MixLies Y given (mixBeside Y numbers advice) weight := have s := (sizes ok).1.1
  ⟨⟨⟨lines, s⟩, fun _ _ => And.left,
    fun i hi q m => let ⟨_, a, b, c⟩ := (spells s).1 i q m; b ▸ weighs_mixed fit found few ok (Mixed.booked_layer hi (mem_append_left _ a)) (b ▸ c),
    fun q m => let ⟨_, a, b, c⟩ := (spells s).2 q m; b ▸ weighs_mixed fit found few ok (Mixed.booked_end (mem_append_left _ a)) (b ▸ c)⟩, ok,
    fun i hi q m => let ⟨_, a, b, c⟩ := spells_further.1 q m; b ▸ weighs_mixed fit found few ok (Mixed.booked_layer hi (mem_append_right _ a)) (b ▸ c),
    weighs_mixed fit found few ok (Mixed.booked_end (mem_append_right _ (.head _))) spells_further.2⟩
/-- **The format of layers with several kinds**, but for the vacancies. -/
theorem makes_mixed (lines : (framed Y).ends.lines = M.terms.vocabulary) : Makes (mixed.V weight ⟨advice, 0, #[], #[]⟩) fun y : Unit × V =>
    (Mixed.supported ∧ ∀ x ∈ Mixed.oracles, x.2.length < 2 ^ 32) ∧ y.2.Fine given ∧ y.2.advice = advice ∧
    ∀ w θ, Holding (Bfloat.stackFrame Mixed.oracles) mixRows numbers w θ → (y.2.Holds θ → Housing (framed Y) (Mixed.weightsIn w)) ∧
      (Housing (framed Y) (Mixed.weightsIn w) → ∃ θ', (∀ i ≠ advice, θ' i = θ i) ∧ y.2.Holds θ') := by
  refine (tells_mixed (mixLies fit found lines) _ ⟨by simp, by simp, rfl, found.apart⟩
    fun θ θ' s W l => l.imp_right (.imp fun _ => .imp fun _ => .imp_right (.imp_left fun k i n => (funext fun _ => s _ _ (absurd · n)).trans (k i n)))).mono
    fun y ⟨ok, p, t⟩ => ⟨ok, p, t.advice, fun w θ k => ⟨fun c => ?_, fun ⟨⟨a, W, b, e, c⟩, d⟩ =>
      (t.fill θ W ⟨b, w, θ, k, fun _ _ => rfl, e⟩ ⟨⟨e ▸ a, c⟩, e ▸ d⟩).imp fun _ z =>
      ⟨fun i n => funext fun l => z.1 i l (absurd · n), z.2 _ (fun _ _ _ => rfl) ⟨by simp, by simp⟩⟩⟩⟩
  obtain ⟨kinds, V, b, e⟩ := based_once (Y := Y) ⟨lines, (sizes ok.1).1.1⟩ (T := Mixed.weightsIn w) fun _ _ _ => Bridge.least_small (p := Readable.prime) (by decide +kernel) _
  obtain ⟨g, h⟩ := ((t.sound θ c).2 mixCells_apart.1).world fun q m x => nomatch (kinds q m).symm.trans (mixCells_apart.2 _ x)
  obtain ⟨b, r, same, -⟩ := h V b
  replace e : (g V).weights = _ := (funext₂ fun i key => same ⟨.weight, i, key⟩ fun x => nomatch mixCells_apart.2 _ x).trans e
  replace r := r ⟨b, w, θ, k, fun _ _ => rfl, e⟩
  exact ⟨⟨e ▸ r.1.1, _, b, e, r.1.2⟩, e ▸ r.2⟩
end Readable.Format
