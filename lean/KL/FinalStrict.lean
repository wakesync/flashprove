-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalStrict.lean: what the fix strict holds in bf16: even groups of heads, plain routers and one width. The walk reads the fix off the spec (KL/DslWalkFloats). -/
import KL.FinalFar
import KL.WidthHolds
namespace KL.Final
open KL.Klv KL.Bridge KL.Ends FlashProve FlashProve.Compiler VerifiableInference
/-- What the parts of the fix give. -/
def Strictly (frame : Bf16.Whole) (weights : Spec.Tensors) : Prop := let Z := frame.Z; let numbers := Bf16.numbers weights
  (Z.groups → ∃ k < min Z.heads Z.sources, frame.Even weights (k + 1)) ∧
  (Z.routers → ∀ layer < Z.layers, Z.hidden layer = 0 → numbers layer "dense" [0, 0] = 1 → ∀ expert < Z.experts, ∀ channel < Z.width, numbers layer "router" [expert, channel] = 0) ∧
  (Z.narrow → ∃ n, frame.Narrow weights n)
theorem Proof.strictly {T L text} (suits : Says.suits T L text) {Z b e} (floats : L.lineup.framed.core = .exact Z b e 0) {P} (m : P ∈ pair T L) {w} (F : P.branch.Format w) :
    ∃ X : Bf16.Whole, X.Z = Z ∧ X.ends.vocabulary = P.ends.vocabulary ∧ Strictly X w := by
  have f := (of_decide_eq_true suits).2.2
  have use {X : Bf16.Whole} (F : X.Format w) (ok : X.Z.ok X.B) (few : X.Z.sources < 2 ^ 100) : Strictly X w :=
    ⟨fun y => F.even y ⟨ok.2.2.2.2.1, few⟩, fun y _ hi k d _ a _ b => F.unrouted y hi k d a b, fun y => F.narrow y ok⟩
  simp only [pair, pairAt, Bridge.Setup.members] at m
  revert floats f m; generalize L.lineup = U; cases U <;> rintro ⟨⟩ m f <;> cases List.mem_singleton.1 m <;> replace f := of_decide_eq_true f
  · exact ⟨_, rfl, rfl, use F f.1 f.2.1⟩
  · exact ⟨_, rfl, rfl, use F f.1.2.1.1 (f.1.2.1.2.2.2.1.trans_lt (by norm_num))⟩
/-- **The fix strict holds** at all weights that the extractor gives, in short and long bf16, for the parts that the line-up names. One secret number of key heads serves all layers, and a head reads its share's source or adds nothing.
A dense layer with room for experts has a router of zeros. All norms have one whole width and one epsilon, and nothing adds to the stream from that width on. Epsilon's value, muted layers, heads and channels stay free. -/
theorem strictHolds {setup : Setup} {pin texts text tokens} (read : setup.Read pin texts (some text) tokens) {frame blocks entries} (floats : setup.layout.lineup.framed.core = .exact frame blocks entries 0) (weights : setup.Weights) :
    ∃ whole : Bf16.Whole, whole.Z = frame ∧ weights.function.map (·.ends.vocabulary) = some whole.ends.vocabulary ∧ Strictly whole weights.tensors := by
  obtain ⟨b, m, F⟩ := weights.plain.2.2.1.1
  obtain ⟨P, k, rfl⟩ := Option.map_eq_some_iff.1 (List.getElem?_map.symm.trans m)
  rw [show weights.function = some P from k]
  exact (Proof.strictly (Proof.suits read fun _ _ m => by rw [m] at floats; cases floats) floats (List.mem_of_getElem? k) F).imp fun _ h => ⟨h.1, congrArg some h.2.1.symm, h.2.2⟩
/-- **In the frame with all kinds** all three parts hold, and a secret bit names each block's kind, and the other kind adds 0 to the stream. State space and squared neurons add nothing past the width either, the norm in state space divides by the size of a group, and a layer picks from one expert up to the bound. Kinds that the frame doesn't lay count with plain weights. -/
theorem oneKindHolds {setup : Setup} {pin texts text tokens} (read : setup.Read pin texts (some text) tokens) {frame sizes blocks entries atOnce} (mixed : setup.layout.lineup = .hybrid frame sizes blocks entries atOnce) (weights : setup.Weights) :
    frame.strict = (true, true, true) ∧ ∃ whole : Bf16.Whole, whole.Z = frame ∧ weights.function.map (·.ends.vocabulary) = some whole.ends.vocabulary ∧ let laid := sizes.filled frame weights.tensors
      Strictly whole laid ∧ ∀ layer < frame.layers, Says.Blend.Housed whole sizes laid layer (Bf16.numbers laid layer) := by
  obtain ⟨b, m, F⟩ := weights.plain.2.2.1.1
  obtain ⟨P, k, rfl⟩ := Option.map_eq_some_iff.1 (List.getElem?_map.symm.trans m)
  have f := (of_decide_eq_true (Proof.suits read fun _ _ m => by rw [m] at mixed; cases mixed)).2.2
  rw [show weights.function = some P from k]; replace k : P ∈ pair setup.schedules setup.layout := List.mem_of_getElem? k
  simp only [pair, pairAt, Bridge.Setup.members, mixed] at k f; cases List.mem_singleton.1 k
  obtain ⟨⟨z, strict, -, lone, mix⟩, few, -⟩ := of_decide_eq_true f; have G := (Bf16.Mix.Sizes.whole mix F).frame
  exact ⟨strict, _, rfl, rfl, ⟨fun y => G.even y ⟨z.1.2.2.2.2.1, few⟩, fun y _ hi k d _ a _ b => G.unrouted y hi k d a b, fun y => G.narrow y z.1⟩, fun _ => Says.Blend.housed_laid (X := ⟨_, _, _, _, _, _, _⟩) F z mix (congrArg (·.2.2) strict) fun _ => by simp [Bf16.Frame.hidden, show frame.alone = [] from lone]⟩
end KL.Final
