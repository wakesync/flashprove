-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/BridgeTurns.lean: one committed word with the plainest weights and the words that menu and pins ask. -/
import KL.BridgeOnto
import KL.PinBlank
import KL.MixTotal
namespace KL.Bridge
open _root_.KL.Even Spec Ends
def turnFaults (m : ℕ) (shape : List ℕ) (laid : List Entry) (word : List Term) (d : ℕ) (zeros : List (List Aff)) (first : List Entry) (Y : Bf16.Whole) (door : Door := .shut) : List String := need Y.keepable (fun _ => "pins that no weights keep") ++ (if Y.Z.fixes = [] ∧ Y.Z.pinned = [] then [] else
  need ((withinAxes laid Y.once Y.sets ∧ (neat first).isEmpty) ∧ Y.pieced) (fun _ => "the menu's rows") ++ ontoBy door m shape laid word d zeros)
def blendFaults (m : ℕ) (shape : List ℕ) (laid : List Entry) (word : List Term) (d : ℕ) (zeros : List (List Aff)) (first : List Entry) (Y : Bf16.Mix.Whole) (door : Door := .shut) : List String :=
  need Y.keepable (fun _ => "pins that no weights keep") ++ (need ((withinAxes laid Y.late.once Y.late.sets ∧ (neat first).isEmpty) ∧ Y.pieced) (fun _ => "the menu's rows") ++
    ontoBy door m shape laid word d zeros)
variable {p : ℕ} [Big p]
theorem Agree.zero {laid} {x : List ℕ → ZMod p} {w i key} (h : Agree laid (tensors .weight laid x) w) (k : key ≠ "unused") (z : w i key = 0) : tensors .weight laid x i key = 0 := funext fun l => by
  cases f : laid.find? (·.n = ⟨.weight, i, key⟩); · simp [tensors, read, f]
  rename_i y; have e : y.n = ⟨.weight, i, key⟩ := by simpa using List.find?_some f
  by_cases c : List.Forall₂ (fun g i => i < volume (tops g)) y.groups l; swap; · simp [tensors, read, f, c]
  have := h y (List.mem_filter.2 ⟨List.mem_of_find?_eq_some f, by simp [e, k]⟩) l (by
    rw [List.forall₂_iff_get] at c ⊢; exact ⟨by simp [tops, Entry.axes, c.1], fun j a b => by have := c.2 j (c.1 ▸ a) a; simp [tops, Entry.axes] at this ⊢; omega⟩)
  rw [e] at this; exact this.trans (congrFun z l)
theorem blank_turns {shape laid word d zeros first door} {Y : Bf16.Whole} (pr : (p : ℤ) = prime) (ok : Y.Z.ok Y.B) (few : Y.ends.lines < 2 ^ 100) (c : Lying p shape laid word d zeros Y.blank first)
    (f : turnFaults p shape laid word d zeros first Y door = []) : ∃ w : List ℕ → ZMod p, (clip shape w = w ∧ Tidy (neat first) w) ∧
    (Y.Format (tensors .weight laid w) ∧ ∃ W, Lies Y.blank W ∧ ∀ i key, key ∉ ["unused", "turn_q", "turn_k", "dense", "head/unused", "numbers1", "numbers2", "last/numbers"] → W.weights i key = 0 → tensors .weight laid w i key = 0) ∧ ∀ e, Ok e → sumT (fun _ => w) e word 0 = d ∧ ∀ a ∈ zeros, w (a.map (Aff.val e)) = 0 := by
  obtain ⟨_, a, ⟨W, lies, v, -⟩, b⟩ := c
  obtain ⟨free, f⟩ := List.append_eq_nil_iff.1 f; replace free := need_nil.1 free; split at f
  · exact ⟨_, a, ⟨v ▸ Bf16.Whole.blank_plain ok few free lies ‹_›, W, lies, fun _ _ _ z => v ▸ z⟩, b⟩
  obtain ⟨f, o⟩ := List.append_eq_nil_iff.1 f; obtain ⟨⟨r, bare⟩, k⟩ := of_decide_eq_true (need_nil.1 f)
  obtain ⟨T, F, small, own⟩ := Bf16.Whole.blank_kept ok few free lies k
  obtain ⟨sets, q⟩ := F
  obtain ⟨x, u, same, word⟩ := ontoBy_ok pr o _ small
  have v := agree_passes r same (fun i k l => least_small pr _) Bf16.Whole.once_kind sets q
  exact ⟨x, ⟨u, List.isEmpty_iff.1 bare ▸ nofun⟩, ⟨⟨v.2, v.1⟩, W, lies, fun i key n z => same.zero (n <| · ▸ .head _) ((own i key (n <| .tail _ ·)).trans z)⟩, word⟩
theorem blank_blend {shape laid word d zeros first door} {Y : Bf16.Mix.Whole} (pr : (p : ℤ) = prime) (ok : Y.Z.ok Y.B) (t : Y.Total) (few : Y.ends.lines < 2 ^ 100) (c : Lying p shape laid word d zeros Y.blank first)
    (f : blendFaults p shape laid word d zeros first Y door = []) : ∃ w : List ℕ → ZMod p, (clip shape w = w ∧ Tidy (neat first) w) ∧ Y.Format (tensors .weight laid w) ∧ ∀ e, Ok e → sumT (fun _ => w) e word 0 = d ∧ ∀ a ∈ zeros, w (a.map (Aff.val e)) = 0 := by
  obtain ⟨_, -, ⟨_, all, -⟩, -⟩ := c; obtain ⟨W, all⟩ := Bf16.Mix.Whole.blank_whole t all
  obtain ⟨free, f⟩ := List.append_eq_nil_iff.1 f; obtain ⟨f, o⟩ := List.append_eq_nil_iff.1 f; obtain ⟨⟨r, bare⟩, k⟩ := of_decide_eq_true (need_nil.1 f)
  obtain ⟨T, F, small, own⟩ := Bf16.Whole.blank_kept ok few (need_nil.1 free) (all.mono (List.subset_append_left ..)) k
  obtain ⟨sets, q⟩ := Bf16.Mix.Whole.blank_format t all F own
  obtain ⟨x, u, same, word⟩ := ontoBy_ok pr o _ small
  have v := agree_passes r same (fun i k l => least_small pr _) Bf16.Whole.once_kind sets q
  exact ⟨x, ⟨u, List.isEmpty_iff.1 bare ▸ nofun⟩, ⟨v.2, v.1⟩, word⟩
end KL.Bridge
