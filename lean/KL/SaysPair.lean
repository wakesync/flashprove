-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/SaysPair.lean: the programs of the exact and the far function on one bound frame. -/
import KL.CardsSays
namespace KL.Says
open StatementLanguage hiding Model
/-- The attention of a layer's first block. -/
def mixer (a : Architecture) (i : ℕ) : Option Attention := StatementLanguage.Layer.attention (a.layers.getD i [])
/-- The long program is the short one with 16 times the context and some heads idle, whose lines in the output map are 0. -/
def OneModel (a b : Architecture) (N : ℕ → Bf16.Layer) : Prop := b = { a with context := 16 * a.context, layers := b.layers } ∧ b.layers.map (·.tail) = a.layers.map (·.tail) ∧ ∀ i < a.layers.length, ∃ A ∈ mixer a i, ∃ B ∈ mixer b i,
  (∃ n, (a.layers.getD i []).head? = some (Floats.block [.attention A] n) ∧ (b.layers.getD i []).head? = some (Floats.block [.attention B] n)) ∧
  B = { A with grouping := B.grouping } ∧ ∀ h < A.heads, let read (A : Attention) := A.grouping.group A.heads A.keyHeads h
    read B = read A ∨ read B = none ∧ ∀ d < a.width, ∀ c < A.size, N i "o" [d, h, c] = 0
theorem paired_model {X : Far.Whole} {w} (F : X.Format w) (ok : X.ok) (deep : 0 < X.Z.layers) : OneModel (Strict.program X.near w false) (Strict.program X.near w true) (Strict.numbers X.near w) := by
  refine ⟨rfl, by simp [Strict.program, Floats.twoBlocks, Floats.shape, Strict.parts], fun i hi => ?_⟩
  replace hi : i < X.Z.layers := hi.trans_eq (by simp [Strict.program, Floats.twoBlocks, Floats.shape]; rfl)
  have few : 0 < X.Z.sources ∧ X.Z.sources < 2 ^ 100 := ⟨ok.2.1.1.2.2.2.2.1, ok.2.1.2.2.2.1.trans_lt (by norm_num)⟩
  have wide := (Strict.narrow (X := X.near) F ⟨ok.2.1.1, few.2⟩ deep).1.2
  simp only [mixer, Strict.program, Floats.twoBlocks, Floats.shape, layer_at hi, show X.near.Z = X.Z from rfl]
  refine ⟨_, rfl, _, rfl, ⟨_, rfl, rfl⟩, rfl, fun h hh => ?_⟩
  by_cases even : X.near.Z.groups; · exact .inl (by simp only [Floats.heads, even, if_true])
  replace hh : h < X.Z.heads := hh.trans_eq (if_neg even)
  rw [show Strict.numbers X.near w i "o" = Bf16.numbers w i "o" from funext fun _ => by simp [Strict.numbers, even]]
  replace even : ¬X.Z.groups := even
  simp only [even, Strict.listed, if_true, if_false, Bool.false_eq_true, show X.near.Z = X.Z from rfl]
  obtain ⟨g, lt, one⟩ := Bf16.Whole.Format.sources (X := X.near) F hi few hh
  simp only [Floats.heads, Grouping.group, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hh, Option.map_some, Option.getD_some]
  refine (Bf16.Whole.Format.heard (X := X.near) F hi ok.bound few hh).imp (fun k => ?_) fun k => ⟨List.find?_eq_none.2 fun j m => by simp [k.1 j (List.mem_range.1 m)], fun d hd => k.2 d (hd.trans_le wide)⟩
  rw [show Floats.sourceOf .. = g from (List.findIdx_eq (by simpa)).2 ⟨by simp [one g lt], fun j m => by simp [one j (m.trans lt), m.ne]⟩]
  exact List.find?_range_eq_some.2 ⟨by simp [k g lt, one g lt], by simpa, fun j m => by simp [k j (m.trans lt), one j (m.trans lt), m.ne]⟩
open KL.Klv KL.Bridge KL.Ends in
/-- The texts of a short and a long line-up on one frame read the same numbers as one model. -/
theorem one_model {T T' : Papers} {L L' : Setup} {whole whole'} (h : suits T' L' whole') (same : L.lineup.framed.core = L'.lineup.framed.core) (kinds : ¬L.lineup.afar ∧ L'.lineup.afar) {w} (F : ∀ P ∈ pair T' L', P.branch.Format w) :
    ∃ a b N, (programs T L whole).map (· w) = [(a, .floats N)] ∧ (programs T' L' whole').map (· w) = [(b, .remote N)] ∧ OneModel a b N := by
  replace h := (of_decide_eq_true h).2.2
  obtain ⟨Y, U⟩ := L; obtain ⟨Y', U'⟩ := L'
  obtain ⟨_, _, _, _, _, _, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := Lineup.afar_not same (by simp [kinds]); swap; · exact absurd rfl kinds.1
  simp only [programs, pair, pairAt, Setup.members, readers, Lineup.whole, Lineup.distant, Option.toList, List.map] at h F ⊢
  generalize stated .. = S, unshared T' _ = B at h F ⊢
  replace h := of_decide_eq_true h
  have k := paired_model (F _ (.head _)) h.1 h.2.2.1
  refine ⟨_, _, _, ?_, rfl, k⟩
  exact congrArg ([·]) (Prod.ext (by simp only [Strict.program]; rfl) (congrArg _ (by unfold Strict.numbers; rfl)))
end KL.Says
