-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The axes, words, weights, switches and public tensors of the families of a class. -/
import Direct.MenuZone
import Direct.Seating
import Direct.Twins.MenuSchedule
import KL.BroadBody
import KL.HybridBody
import KL.MenuTidy
noncomputable section
set_option linter.unusedSectionVars false
open scoped Classical
namespace Readable.Direct
open KL KL.Spec Model Readable.Menu Function
open KL.Menu (Depth)
open Nemotron (Axis.tile Axis.keyspan Axis.key)
variable [Setting] {Z : Zone} {x : Both} {D : Dict} {A : Axes} {p : Prop} {layer family kind key : String} {i : ℕ} {v : Var}

/-! ## Axes -/
def intsHeads : Axes := [boundedOf "head0" 8, axis "head1" 2, axis "head2" 2]
def intsExperts : Axes := [boundedOf "expert0" 16, axis "expert1" 4]
def intsAxles : Axles := ⟨"ints", "", boundedOf "query" 16, intsHeads, intsExperts⟩
def intsDense (layer : String) : Axes := [boundedOf "n0" 4 (layer ++ "/dense"), boundedOf "n0_groups" 64 (layer ++ "/dense_groups")]
def intsRouted : Axes := [axis "routed0" 1, boundedOf "routed0_groups" 64]
def wideAxles : Axles := ⟨"wide", "wide/", axis "one_query" 1, [boundedOf "wide_head0" 32, axis "head1" 2, axis "head2" 2], [boundedOf "wide_expert" 32]⟩
def wideDense (layer : String) : Axes :=
  [boundedOf "wide_dense" 4 (layer ++ "/wide/dense"), boundedOf "wide_dense_groups" 64 (layer ++ "/wide/dense_groups")]
def wideChosen (layer : String) : Axis := boundedOf "wide_rank" 8 (layer ++ "/wide/chosen")
def superByte (layer : String) : Axis := boundedOf "byte" 3 (layer ++ "/bytes")
section
variable [Depth]
@[reducible] def superBounds : Hybrid.Bounds := ⟨boundedOf "group" 8, boundedOf "member0" 8, boundedOf "key_head" 32, boundedOf "query0" 4,
  boundedOf "pick" Depth.picks.2, boundedOf "expert" 64, boundedOf "m0" (8192 / Depth.grain), [axis "s0" 1, boundedOf "s0_groups" 32], Depth.grain, 1, []⟩
/-- A kind with the parts of which it has just one, and masks that aren't empty if a kind is on. -/
def nesting : List (String × String × List String) := [("ints", "block", ["plain", "experts"]), ("wide", "block", ["plain", "experts"]),
  ("super", "layer", ["state_space", "through"]), ("super", "state_space", ["narrow", "wide"]), ("super", "layer", ["attention", "experts"]),
  ("super", "experts", ["two_bytes", "three_bytes"])] ++ if Depth.far then [("ints", "block", ["near", "far"])] else []
def needed (layer : String) : List (String × String × List String) :=
  [("ints", "block", ["query", "head0", layer ++ "/dense", layer ++ "/dense_groups"]), ("ints", "experts", ["expert0", "routed0_groups"]),
    ("super", "state_space", ["group", "member0"]), ("super", "attention", ["query0", "key_head"]), ("super", "experts", ["pick", "expert", "m0", "s0_groups"]),
    ("wide", "block", ["wide_head0", layer ++ "/wide/dense", layer ++ "/wide/dense_groups"]),
    ("wide", "experts", ["wide_expert", "wide_group", layer ++ "/wide/chosen"])]
abbrev leads := [("ints", "block"), ("super", "layer"), ("wide", "block")]
/-- **What is known of masks and switches**, by the format of the weights and by their declaration. -/
class Orderly : Prop where
  model : ∀ q ∈ modelMasks, Limit q.2.1 q.2.2.1
  layer : ∀ i < KL.Menu.layers, ∀ q ∈ layerMasks, Limit (s!"layer{i}" ++ "/" ++ q.1) q.2
  sizes : 1 < Depth.picks.2 ∧ 1 < 8192 / Depth.grain ∧ 0 < Depth.grain
  owner : ∀ q ∈ leads, Switch "start" q.1 "family"
  switch : ∀ i < KL.Menu.layers, ∀ q ∈ kinds, ∀ k ∈ q.2, Switch s!"layer{i}" q.1 k
  parts : ∀ i < KL.Menu.layers, ∀ q ∈ nesting, let up := Up s!"layer{i}" q.1; (up q.2.1 ↔ ∃ k ∈ q.2.2, up k) ∧ q.2.2.Pairwise fun a b => ¬(up a ∧ up b)
  lead : ∀ i < KL.Menu.layers, ∀ q ∈ leads, Up s!"layer{i}" q.1 q.2 → Up "start" q.1 "family" ∧ ∀ j < i, Up s!"layer{j}" q.1 q.2
  needs : Lit "d0" 0 ∧ ∀ i < KL.Menu.layers, ∀ q ∈ needed s!"layer{i}", Up s!"layer{i}" q.1 q.2.1 → ∀ m ∈ q.2.2, Lit m 0
  further : ∀ i < KL.Menu.layers, ∀ k ∈ ["q", "k", "o", "down"], Up s!"layer{i}" "wide" k → Up s!"layer{i}" "wide" "block"
  bytes : ∀ i < KL.Menu.layers, ∀ b < 3, Lit (s!"layer{i}" ++ "/bytes") b ↔ Up s!"layer{i}" "super" "two_bytes" ∧ b < 2 ∨ Up s!"layer{i}" "super" "three_bytes"
  groups : Depth.far → ∀ i < KL.Menu.layers, Up s!"layer{i}" "super" "state_space" → ∀ j < 8, Lit "group" j
/-- The text's name of the rules' layer i + 1. -/
class LayerNo (layer : String) (i : outParam ℕ) : Prop where
  (name : layer = s!"layer{i}") (lt : i < KL.Menu.layers)
section
variable [O : Orderly]
instance kinds1 : Limit "head_byte" 3 := O.model (_, _, _, _) (by repeat constructor)
instance kinds2 : (zoneAt layer p).Marks [boundedOf "head_byte" 3] := marks_bounded
instance kinds3 : Limit "query" 16 := O.model (_, _, _, _) (by repeat constructor)
instance kinds4 : (zoneAt layer p).Marks [boundedOf "query" 16] := marks_bounded
instance kinds5 : Limit "head0" 8 := O.model (_, _, _, _) (by repeat constructor)
instance kinds6 : (zoneAt layer p).Marks [boundedOf "head0" 8] := marks_bounded
instance kinds7 : Limit "expert0" 16 := O.model (_, _, _, _) (by repeat constructor)
instance kinds8 : (zoneAt layer p).Marks [boundedOf "expert0" 16] := marks_bounded
instance kinds9 : Limit "routed0_groups" 64 := O.model (_, _, _, _) (by repeat constructor)
instance kinds10 : (zoneAt layer p).Marks [boundedOf "routed0_groups" 64] := marks_bounded
instance kinds11 : Limit "group" 8 := O.model (_, _, _, _) (by repeat constructor)
instance kinds12 : (zoneAt layer p).Marks [boundedOf "group" 8] := marks_bounded
instance kinds13 : Limit "member0" 8 := O.model (_, _, _, _) (by repeat constructor)
instance kinds14 : (zoneAt layer p).Marks [boundedOf "member0" 8] := marks_bounded
instance kinds15 : Limit "key_head" 32 := O.model (_, _, _, _) (by repeat constructor)
instance kinds16 : (zoneAt layer p).Marks [boundedOf "key_head" 32] := marks_bounded
instance kinds17 : Limit "query0" 4 := O.model (_, _, _, _) (by repeat constructor)
instance kinds18 : (zoneAt layer p).Marks [boundedOf "query0" 4] := marks_bounded
instance kinds19 : Limit "expert" 64 := O.model (_, _, _, _) (by repeat constructor)
instance kinds20 : (zoneAt layer p).Marks [boundedOf "expert" 64] := marks_bounded
instance kinds21 : Limit "s0_groups" 32 := O.model (_, _, _, _) (by repeat constructor)
instance kinds22 : (zoneAt layer p).Marks [boundedOf "s0_groups" 32] := marks_bounded
instance kinds23 : Limit "wide_head0" 32 := O.model (_, _, _, _) (by repeat constructor)
instance kinds24 : (zoneAt layer p).Marks [boundedOf "wide_head0" 32] := marks_bounded
instance kinds25 : Limit "wide_expert" 32 := O.model (_, _, _, _) (by repeat constructor)
instance kinds26 : (zoneAt layer p).Marks [boundedOf "wide_expert" 32] := marks_bounded
instance kinds27 : Limit "wide_group" 64 := O.model (_, _, _, _) (by repeat constructor)
instance kinds28 : (zoneAt layer p).Marks [boundedOf "wide_group" 64] := marks_bounded
instance kinds29 : Limit "pick" Depth.picks.2 := O.model (_, _, _, _) (by repeat constructor)
instance kinds30 : (zoneAt layer p).Marks [boundedOf "pick" Depth.picks.2] := marks_bounded rfl O.sizes.1
instance kinds31 : Limit "m0" (8192 / Depth.grain) := O.model (_, _, _, _) (by repeat constructor)
instance kinds32 : (zoneAt layer p).Marks [boundedOf "m0" (8192 / Depth.grain)] := marks_bounded rfl O.sizes.2.1
instance kinds33 : (zoneAt layer p).Marks [boundedOf "other_wide_head0" 32 "wide_head0"] := marks_bounded
instance kinds34 : Switch "start" "ints" "family" := O.owner (_, _) (by repeat constructor)
instance kinds35 : Switch "start" "super" "family" := O.owner (_, _) (by repeat constructor)
instance kinds36 : Switch "start" "wide" "family" := O.owner (_, _) (by repeat constructor)
variable [Y : LayerNo layer i]
include Y
theorem Orderly.bound {key n} (m : (key, n) ∈ layerMasks := by decide) : Limit (layer ++ ("/" ++ key)) n := by
  rw [Y.name, ← String.append_assoc]; exact O.layer i Y.lt _ m
instance kinds37 : Limit (layer ++ "/bytes") 3 := O.bound (key := "bytes")
instance kinds38 : (zoneAt layer p).Marks [boundedOf "byte" 3 (layer ++ "/bytes")] := marks_bounded
instance kinds39 : Limit (layer ++ "/dense") 4 := O.bound (key := "dense")
instance kinds40 : (zoneAt layer p).Marks [boundedOf "n0" 4 (layer ++ "/dense")] := marks_bounded
instance kinds41 : Limit (layer ++ "/dense_groups") 64 := O.bound (key := "dense_groups")
instance kinds42 : (zoneAt layer p).Marks [boundedOf "n0_groups" 64 (layer ++ "/dense_groups")] := marks_bounded
instance kinds43 : Limit (layer ++ "/wide/dense") 4 := O.bound (key := "wide/dense")
instance kinds44 : (zoneAt layer p).Marks [boundedOf "wide_dense" 4 (layer ++ "/wide/dense")] := marks_bounded
instance kinds45 : Limit (layer ++ "/wide/dense_groups") 64 := O.bound (key := "wide/dense_groups")
instance kinds46 : (zoneAt layer p).Marks [boundedOf "wide_dense_groups" 64 (layer ++ "/wide/dense_groups")] := marks_bounded
instance kinds47 : Limit (layer ++ "/wide/chosen") 8 := O.bound (key := "wide/chosen")
instance kinds48 : (zoneAt layer p).Marks [boundedOf "wide_rank" 8 (layer ++ "/wide/chosen")] := marks_bounded
theorem Orderly.switches (m : ∃ q ∈ kinds, q.1 = family ∧ kind ∈ q.2 := by simp [kinds]) : Switch layer family kind :=
  let ⟨q, a, b, c⟩ := m; Y.name ▸ b ▸ O.switch i Y.lt q a _ c
/-- One of two parts is on if the whole is, else none. -/
theorem Orderly.two {whole a b} (m : (family, whole, [a, b]) ∈ nesting := by simp [nesting]) :
    (Up layer family whole ↔ Up layer family a ∨ Up layer family b) ∧ ¬(Up layer family a ∧ Up layer family b) := by
  rw [Y.name]; simpa using O.parts i Y.lt _ m
end
end
instance kinds49 : Names inGroup ["n2", "n3"] := .of_eq (by decide +kernel) (by unfold Bare; decide +kernel)
instance kinds50 [KindZone Z] : Z.Marks inGroup := KindZone.marks _
instance kinds51 : Names Hybrid.headChannels ["channel0", "channel1"] := .of_eq (by decide +kernel) (by unfold Bare; decide +kernel)
instance kinds52 [KindZone Z] : Z.Marks Hybrid.headChannels := KindZone.marks _
instance kinds53 : Names Hybrid.states ["state0", "state1", "state2"] := .of_eq (by decide +kernel) (by unfold Bare; decide +kernel)
instance kinds54 [KindZone Z] : Z.Marks Hybrid.states := KindZone.marks _
instance kinds55 : Names Hybrid.entries ["entry0", "entry1"] := .of_eq (by decide +kernel) (by unfold Bare; decide +kernel)
instance kinds56 [KindZone Z] : Z.Marks Hybrid.entries := KindZone.marks _
instance kinds57 : Names Hybrid.quarters ["quarter0", "quarter1"] := .of_eq (by decide +kernel) (by unfold Bare; decide +kernel)
instance kinds58 [KindZone Z] : Z.Marks Hybrid.quarters := KindZone.marks _
instance kinds59 : Names Hybrid.inQuarter ["latent1", "latent2", "latent3", "latent"] := .of_eq (by decide +kernel) (by unfold Bare; decide +kernel)
instance kinds60 [KindZone Z] : Z.Marks Hybrid.inQuarter := KindZone.marks _
instance kinds61 : Name Model.key "key" := ⟨rfl, rfl, rfl⟩
instance kinds62 : Name other "other" := ⟨rfl, rfl, rfl⟩
instance kinds63 : Name Hybrid.tap "tap" := ⟨rfl, rfl, rfl⟩
instance kinds64 : Name Hybrid.side "side" := ⟨rfl, rfl, rfl⟩
instance kinds65 : Name Hybrid.strand "strand" := ⟨rfl, rfl, rfl⟩
instance kinds66 : Name Broad.angles "angles" := ⟨rfl, rfl, rfl⟩
instance kinds67 : Name Broad.rank "wide_rank" := ⟨rfl, rfl, rfl⟩
instance kinds68 {K} : Name (Menu.byte K) "three" := by unfold Menu.byte; split <;> exact ⟨by decide +kernel, rfl, rfl⟩
instance kinds69 [KindZone Z] : Z.Marks [pair] := KindZone.marks _
instance kinds70 [KindZone Z] : Z.Marks coordinate := KindZone.marks _
instance kinds71 [KindZone Z] : Z.Marks [three] := KindZone.marks _
instance kinds72 [KindZone Z] : Z.Marks [Model.pos] := KindZone.marks _
instance kinds73 [KindZone Z] : Z.Marks [Model.key] := KindZone.marks _
instance kinds74 [KindZone Z] : Z.Marks [other] := KindZone.marks _
instance kinds75 [KindZone Z] : Z.Marks [axis "head1" 2] := KindZone.marks _
instance kinds76 [KindZone Z] : Z.Marks [axis "head2" 2] := KindZone.marks _
instance kinds77 [KindZone Z] : Z.Marks [axis "one_query" 1] := KindZone.marks _
instance kinds78 [KindZone Z] : Z.Marks [axis "expert1" 4] := KindZone.marks _
instance kinds79 [KindZone Z] : Z.Marks [axis "routed0" 1] := KindZone.marks _
instance kinds80 [KindZone Z] : Z.Marks [axis "s0" 1] := KindZone.marks _
instance kinds81 [KindZone Z] : Z.Marks [axis "member1" 2] := KindZone.marks _
instance kinds82 [KindZone Z] : Z.Marks [axis "query1" 4] := KindZone.marks _
instance kinds83 [KindZone Z] : Z.Marks [axis "eighth" 8] := KindZone.marks _
instance kinds84 [KindZone Z] : Z.Marks [Hybrid.tap] := KindZone.marks _
instance kinds85 [KindZone Z] : Z.Marks [Hybrid.side] := KindZone.marks _
instance kinds86 [KindZone Z] : Z.Marks [Hybrid.strand] := KindZone.marks _
instance kinds87 [KindZone Z] : Z.Marks [Broad.angles] := KindZone.marks _
instance kinds88 [KindZone Z] {K} : Z.Marks [Menu.byte K] := KindZone.marks _
instance (priority := low) kinds89 {u} [Z.Marks [u]] [Z.Marks A] : Z.Marks (u :: A) := inferInstanceAs (Z.Marks ([u] ++ A))
instance kinds90 : Stands Ints.three [three] 7 := stands
instance kinds91 : Stands Ints.three [Menu.byte Ints.codeFinest] 7 := stands
instance kinds92 : Stands Ints.two [Menu.byte Ints.codeFine] 8 := stands
instance kinds93 : Stands Llama.member inGroup 17 := stands
instance kinds94 : Stands Axis.key [Model.key] 5 := stands

/-! ## Words -/
section
variable [Depth]
/-- **The words in a world** that names the key κ k by k, and has the mask split for parts and groups at once. -/
structure Wording (κ : String → String) (split : String) (x : Both) : Prop where
  model : ∀ key r, (κ key, r) ∈ modelReadings → x.Reads ⟨.weight, 0, key⟩ r
  layer : ∀ i < KL.Menu.layers, ∀ key r, key ≠ "mask/" ++ split ++ "*" → (κ key, r) ∈ layerReadings s!"layer{i}" → x.Reads ⟨.weight, i + 1, key⟩ r
  split : split ≠ "" → ∀ i < KL.Menu.layers, x.Split ⟨.weight, i + 1, "mask/" ++ split ++ "*"⟩ (s!"layer{i}" ++ ("/" ++ split))
def wideKey (key : String) : String := if KL.Menu.Parts.shared key then key else "wide/" ++ key
abbrev PlainWording := Wording id ""
abbrev IntsWording := Wording id "dense"
abbrev WideWording := Wording wideKey "wide/dense"
theorem Wording.of (h : HasWording wordOf x.W.weights) : PlainWording x := ⟨fun _ _ => h.model _, fun i lt _ _ _ => h.layer i lt _, nofun⟩
/-- A family's words at a place. -/
structure SiteWords (w : Worded) (place : String) (i : ℕ) (x : Both) : Prop where
  arrays : ∀ q ∈ w.arrays, ∀ key ∈ q.2, x.Reads ⟨.weight, i, "words/" ++ key⟩ (.flat s!"{place}/{w.family}/{key}" q.1)
  short : ∀ key ∈ w.short, x.Reads ⟨.weight, i, "words/" ++ key⟩ (.single [s!"{place}/{w.family}/{key}"])
  long : ∀ key ∈ w.long, x.Reads ⟨.weight, i, "words/" ++ key⟩ (.single [s!"{place}/{w.family}/{key}" ++ "/low", s!"{place}/{w.family}/{key}" ++ "/high"])
/-- Names that all families share. -/
class Sharing' (κ : String → String) : Prop where
  same : ∀ key, κ ("mask/" ++ key) = "mask/" ++ key ∧ κ ("model/" ++ key) = "model/" ++ key
instance kinds95 : Sharing' id := ⟨fun _ => ⟨rfl, rfl⟩⟩
instance kinds96 : Sharing' wideKey := ⟨fun _ => by constructor <;> exact if_pos (by simp [KL.Menu.Parts.shared])⟩
theorem wideKey_words : wideKey ("words/" ++ key) = "wide/" ++ "words/" ++ key := by
  rw [wideKey, if_neg (by simp [KL.Menu.Parts.shared]), String.append_assoc]
theorem SiteWords.of {w : Worded} {κ : String → String} (e : ∀ key, κ ("words/" ++ key) = w.lead ++ "words/" ++ key)
    (h : ∀ key r, (κ ("words/" ++ key), r) ∈ w.readings layer → x.Reads ⟨.weight, i, "words/" ++ key⟩ r) : SiteWords w layer i x :=
  ⟨fun _ a _ b => h _ _ (e _ ▸ Worded.array a b), fun _ b => h _ _ (e _ ▸ Worded.one b (.head _)), fun _ b => h _ _ (e _ ▸ Worded.two b (.head _))⟩
theorem words_ne {s} : "words/" ++ key ≠ "mask/" ++ s ++ "*" := fun e => by simpa using congrArg (·.toList.head?) e
namespace Wording
theorem intsStart {s} (h : Wording id s x) : SiteWords intsStart "start" 0 x := .of (κ := id) (fun _ => rfl) fun _ _ m => h.model _ _ (by simp only [modelReadings, List.mem_append, m, true_or, or_true])
theorem intsLayer [Y : LayerNo layer i] {s} (h : Wording id s x) : SiteWords intsLayer layer (i + 1) x := 
  .of (κ := id) (fun _ => rfl) fun _ _ m => h.layer _ Y.lt _ _ words_ne (by simp only [layerReadings, ← Y.name, List.mem_append, m, true_or, or_true])
theorem intsTurns {s} (h : Wording id s x) (m : key ∈ ["cos", "sin"]) : x.Reads ⟨.weight, 0, "words/" ++ key⟩ (.flat ("model/ints/" ++ key) [32 * longest, 64]) := 
  h.model _ _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_append_left _ (List.mem_flatMap.2 ⟨_, m, .head _⟩))))
theorem live {s} (h : Wording id s x) : x.Reads ⟨.weight, 0, "live/experts"⟩ (.cycle "mask/expert0" 8 16 4) := h.model _ _ (List.mem_append_right _ (.head _))
theorem warm {s} (h : Wording id s x) (far : Depth.far) : x.Reads ⟨.weight, 0, "words/warm"⟩ (.flat "model/ints/warm" [32]) := 
  h.model _ _ (List.mem_append_right _ (List.mem_cons_of_mem _ (by simp [far])))
section
variable (h : WideWording x) (near : Depth.far = false)
include h near
theorem wideStart : SiteWords wideStart "start" 0 x := .of (fun _ => wideKey_words) fun _ _ m => h.model _ _ (List.mem_append_right _ (List.mem_cons_of_mem _ (by simp [near, m])))
theorem wideLayer [Y : LayerNo layer i] : SiteWords wideLayer layer (i + 1) x := 
  .of (fun _ => wideKey_words) fun _ _ m => h.layer _ Y.lt _ _ words_ne (List.mem_append_right _ (by rw [← Y.name]; simp [near, m]))
theorem wideTurns (m : key ∈ ["cos", "sin"]) : x.Reads ⟨.weight, 0, "words/" ++ key⟩ (.flat ("model/wide/" ++ key) [32 * longest, 2, 2, 64] true) := 
  h.model _ _ (wideKey_words ▸ List.mem_append_left _ (List.mem_append_right _ (List.mem_append_left _ (List.mem_flatMap.2 ⟨_, m, .tail _ (.head _)⟩))))
theorem dealt [Y : LayerNo layer i] (m : key ∈ ["bias", "bonus"]) : x.Reads ⟨.weight, i + 1, "words/" ++ key⟩ (.dealt s!"{layer}/{"wide"}/{key}" 32 8) := 
  h.layer _ Y.lt _ _ words_ne (List.mem_append_right _ (by
    rw [← Y.name, wideKey_words, if_neg (by simp [near])]; exact List.mem_append_right _ (List.mem_map_of_mem m)))
theorem last : x.Reads ⟨.weight, 0, "live/last"⟩ (.last "model/wide/last") := h.model _ _ (List.mem_append_right _ (List.mem_cons_of_mem _ (by
  rw [show wideKey _ = "wide/live/last" by decide +kernel]; simp [near])))
end
variable {κ s} [Sharing' κ] (h : Wording κ s x)
include h
theorem number (m : key ∈ modelNumbers) : x.Reads ⟨.weight, 0, "model/" ++ key⟩ (.flat ("model/" ++ key) [1]) := h.model _ _ (by
  rw [(Sharing'.same (κ := κ) _).2]; exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem m))))
theorem star {name n grain} (m : (key, name, n, grain) ∈ modelMasks) : x.Reads ⟨.weight, 0, "mask/" ++ key ++ "*"⟩ (.cycle ("mask/" ++ name) 1 n grain) := 
  h.model _ _ (by rw [String.append_assoc, (Sharing'.same (κ := κ) _).1, ← String.append_assoc]; iterate 5 refine List.mem_append_left _ ?_
                  exact List.mem_flatMap.2 ⟨_, m, .tail _ (.head _)⟩)
theorem star' [Y : LayerNo layer i] {n} (m : (key, n) ∈ layerMasks) (ne : key ≠ s) :
    x.Reads ⟨.weight, i + 1, "mask/" ++ key ++ "*"⟩ (.cycle ("mask/" ++ (layer ++ ("/" ++ key))) 1 n 1) := 
  h.layer _ Y.lt _ _ (by simpa using ne) (by
    rw [String.append_assoc, (Sharing'.same (κ := κ) _).1, ← String.append_assoc, ← Y.name, ← String.append_assoc (s₁ := layer)]
    iterate 3 refine List.mem_append_left _ ?_
    exact List.mem_flatMap.2 ⟨_, List.mem_map_of_mem m, .tail _ (.head _)⟩)
variable [Orderly]
theorem owner (m : family ∈ ["ints", "super", "wide"]) (e) :
    (KL.Menu.word 0 ("mask/" ++ family ++ "/" ++ "family")).val x.W e = if Up "start" family "family" then 1 else 0 := by
  have : Switch "start" family "family" := by simp only [List.mem_cons, List.not_mem_nil, or_false] at m; rcases m with rfl | rfl | rfl <;> infer_instance
  refine switch_val (h.model _ _ ?_) e
  rw [String.append_assoc, String.append_assoc, (Sharing'.same (κ := κ) _).1, ← String.append_assoc, ← String.append_assoc]
  iterate 4 refine List.mem_append_left _ ?_
  exact List.mem_append_right _ (List.mem_flatMap.2 ⟨_, List.mem_map_of_mem m, .head _⟩)
theorem switch [Y : LayerNo layer i] (e) (m : ∃ q ∈ kinds, q.1 = family ∧ kind ∈ q.2 := by simp [kinds]) :
    (KL.Menu.word (i + 1) ("mask/" ++ family ++ "/" ++ kind)).val x.W e = if Up layer family kind then 1 else 0 := by
  have := Orderly.switches (layer := layer) m; obtain ⟨q, a, rfl, b⟩ := m
  have star : ∀ q ∈ kinds, ∀ k ∈ q.2, k.toList.getLast? ≠ some '*' ∧ k.toList ≠ [] := by unfold kinds; split <;> decide +kernel
  refine switch_val (h.layer _ Y.lt _ _ (fun c => (star q a _ b).1 ?_) ?_) e
  · have := congrArg (·.toList.getLast?) c; simp only [String.toList_append] at this
    rwa [List.getLast?_append_of_ne_nil _ (star q a _ b).2, List.getLast?_append_of_ne_nil _ (by decide)] at this
  rw [String.append_assoc, String.append_assoc, (Sharing'.same (κ := κ) _).1, ← String.append_assoc, ← String.append_assoc, ← Y.name]
  iterate 2 refine List.mem_append_left _ ?_
  exact List.mem_append_right _ (List.mem_flatMap.2 ⟨_, a, List.mem_map_of_mem b⟩)
end Wording
end

variable [M : Outline]
instance kinds97 : Name Menu.share "share" := ⟨rfl, rfl, rfl⟩
instance kinds98 : Name keySpan "keyspan" := ⟨rfl, rfl, rfl⟩
instance kinds99 : Name fold "fold" := ⟨rfl, rfl, rfl⟩
instance kinds100 : Name Hybrid.home "home" := ⟨rfl, rfl, rfl⟩
instance kinds101 {l} [Names A l] : Names (row :: A) ("row" :: "tile_row" :: l) := by
  unfold row; split; exacts [.wider (.cons_cons _ (.cons _ (.refl _))), .wider (.cons _ (.refl _))]
instance kinds102 [KindZone Z] : Z.Marks [card] := KindZone.marks _
instance kinds103 [KindZone Z] : Z.Marks [owner] := KindZone.marks _
instance kinds104 [KindZone Z] : Z.Marks [span] := KindZone.marks _
instance kinds105 [KindZone Z] : Z.Marks [Menu.share] := KindZone.marks _
instance kinds106 [KindZone Z] : Z.Marks [keySpan] := KindZone.marks _
instance kinds107 [KindZone Z] : Z.Marks [fold] := KindZone.marks _
instance kinds108 [KindZone Z] : Z.Marks [row] := KindZone.marks _
instance kinds109 [KindZone Z] : Z.Marks [Hybrid.home] := KindZone.marks _

/-! ## Weights: key, kind, the axes index by index, and all axes -/
abbrev WeightList := List (String × String × List Axes × Axes)
/-- Those of ints and wide, with the indices of queries and keys, of experts by cards, and the groups of neurons. -/
def blockWeights (A : Axles) (Q H : List Axes) (E : Axis → Axes) (N N' : Axes) : WeightList :=
  let D := channels; let c := [[pair], coordinate]; let three := [[Menu.byte Ints.codeFinest], D]; let two := [inGroup, [Menu.byte Ints.codeFine], D]
  let wide := Menu.coded Ints.codeFinest; let fine := Menu.coded Ints.codeFine; let own := owner :: A.experts
  [("q", "block", Q ++ c ++ three, A.queries ++ wide), ("k", "block", H ++ c ++ three, A.keys ++ wide), ("v", "block", H ++ c ++ three, A.keys ++ wide),
    ("first_k", "block", H ++ c, A.keys), ("first_v", "block", H ++ c, A.keys), ("o", "block", D :: Q ++ c, D ++ A.queries),
    ("gate", "block", N :: two, N ++ inGroup ++ fine), ("up", "block", N :: two, N ++ inGroup ++ fine), ("down", "block", [D, N, inGroup], D ++ (N ++ inGroup)),
    ("router", "experts", [E Menu.share, D], Menu.share :: A.experts ++ D), ("routed_gate", "experts", E owner :: N' :: two, own ++ (N' ++ inGroup) ++ fine),
    ("routed_up", "experts", E owner :: N' :: two, own ++ (N' ++ inGroup) ++ fine),
    ("routed_down", "experts", [E owner, D, N', inGroup], own ++ D ++ (N' ++ inGroup))]
def intsWeights (layer : String) : WeightList :=
  blockWeights intsAxles [[intsAxles.query], intsHeads] [intsHeads] (· :: intsExperts) (intsDense layer) intsRouted
def wideQueries : List Axes := [[axis "one_query" 1, boundedOf "wide_head0" 32, axis "head1" 2], [axis "head2" 2]]
def wideHeads : List Axes := [[boundedOf "wide_head0" 32, axis "head1" 2], [axis "head2" 2]]
def wideWeights (layer : String) : WeightList :=
  blockWeights wideAxles wideQueries wideHeads ([boundedOf "wide_expert" 32, ·]) (wideDense layer) [boundedOf "wide_group" 64] ++
  [("second_o", "o", channels :: wideQueries ++ [[pair], coordinate], channels ++ wideAxles.queries),
    ("second_down", "down", [channels, wideDense layer, inGroup], channels ++ (wideDense layer ++ inGroup))]
open Readable.Menu.Hybrid in
def superWeights [B : Hybrid.Bounds] (layer : String) : WeightList :=
  let D := channels; let H := [[B.group], [B.member, axis "member1" 2]]; let X := H ++ [headChannels]; let BC := [[B.group], [side], states]; let W := [[three], D]
  let Q := [[B.query, axis "query1" 4], [B.keyHead], entries]; let K := [[B.keyHead], entries]; let L := quarters ++ inQuarter
  let E := [[home], [B.expert]]; let own := [[owner], [B.expert]]; let N := routedNeurons; let S := sharedNeurons
  let cut (key : String) := [(key ++ "_keep", [[axis "eighth" 8]]), (key ++ "_least", [[axis "eighth" 8]])]
  [("state_space", [("x", X ++ W), ("x_taps", X ++ [[tap]]), ("x_bias", X), ("bc", BC ++ W), ("bc_taps", BC ++ [[tap]]), ("bc_bias", BC), ("z", X ++ W),
      ("z_scale", X), ("step", H ++ W), ("step_scale", H), ("step_bias", H), ("rate", H), ("skip", H), ("floor", H)]),
    ("attention", [("q", Q ++ W), ("k", K ++ [D]), ("v", K ++ [D]), ("o", D :: Q)] ++ cut "o"),
    ("experts", [("router", E ++ [D]), ("router_scale", E), ("bonus", E), ("expert_scale", E), ("latent", [L, D]), ("grade", own ++ [N]),
      ("down", own ++ [[strand], inQuarter, N]), ("routed_out", [D, L]), ("shared_up", S :: W), ("shared_down", [D, S]), ("shared_down_scale", [D])] ++
      cut "shared_down" ++ [("up", own ++ [N, [superByte layer], L])]),
    ("narrow", ("out", D :: X) :: cut "out"), ("wide", ("wide_out", D :: X) :: cut "wide_out")].flatMap fun (kind, l) =>
    l.map fun (key, g) => (key, kind, g, g.flatten)
/-- The weights of a family's layer have these names in layer i of the rules. -/
def BookedAt [Booked] (κ : String → String) (layer family : String) (i : ℕ) (l : WeightList) : Prop := ∀ q ∈ l,
  Booked.on s!"{layer}/{family}/{q.1}" ⟨.weight, i, κ q.1⟩ (q.2.2.1.map Readable.bare) (laidOn (kindView layer family q.2.1) q.2.2.2)
/-- Reads one of them. -/
theorem Does.booked [Booked] {name n g m} (b : Booked.on name n g (laidOn m A)) (big : ∀ u ∈ laidOn m A, 1 < u.size ∨ u.masks = []) :
    Does (Readable.weight.V name) fun w l => (l = [.weight w] ∧ Bordered w (laidOn m A)) ∧ ∀ H tabs, Tells H l [] (fun _ => True) tabs (NamedOn · n g (laidOn m A) w) := 
  weight'.mono fun w _ ⟨e, o, G, _, _, k⟩ => ⟨⟨e, (k _ _ _ b).1⟩, fun _ _ => e ▸ .weightOn G (o ▸ b) big (k _ _ _ b) (.nil fun _ => And.right)⟩
theorem makes_superByte [Fact Sane] : Makes (Hybrid.byte.V layer) (· = superByte layer) := makes_bounded.mono fun _ => And.left

variable {B : Batch} [S : Classy B] [R : Menu.Reach]
instance kinds110 {l} [Names A l] : Names (allSpans :: A) ("span" :: "all_spans" :: l) := by
  unfold allSpans; split; exacts [.wider (.cons _ (.refl _)), .wider (.cons_cons _ (.cons _ (.refl _)))]
instance kinds111 [KindZone Z] : Z.Marks [allSpans] := KindZone.marks _
instance kinds112 : Stands (Axis.keyspan B) [keySpan] 4 := ⟨rfl, by have := S.spans; simp [keySpan, spanAxis, axis]; omega⟩
instance kinds113 : Stands (@Axis.tile _ (KL.Menu.fold B) B) [row, fold] 19 := ⟨rfl, by
  have := S.spans; simp only [volume_cons, volume_nil, mul_one, row, fold, axis, Axis.tile, Fold.on, Fold.half, cond, this.1]
  exact (Nat.sub_add_cancel (Nat.mul_pos (by omega) (by omega))).symm⟩
include S in
theorem seats_tiled (h : KL.Menu.seats B) : B.tiled ∧ @Folds _ (KL.Menu.fold B) B ∧ B.longest = B.spans ∧ B.spans ≤ Spec.Reach.spans := by
  have a := S.cards; have b := S.slots; have := B.longest_is; unfold KL.Menu.seats at h; unfold Batch.tiled Batch.wide Batch.broad
  refine (fun k => ⟨k.1, @Folds.mk _ (KL.Menu.fold B) B fun _ => k.2.1, k.2.2⟩ : _ ∧ (B.spans = 2 * (B.spans / 2) ∧ _) ∧ _ → _) ?_
  rcases Spec.Reach.is with ⟨q, p, -⟩ | ⟨q, p, -⟩ <;> simp only [p, q, Bool.false_eq_true, false_and, or_false, true_and, cond] at h ⊢ <;> omega
include S in
theorem volume_allSpans (h : KL.Menu.seats B) : allSpans.size = Spec.Reach.spans := by
  unfold allSpans; split; · rfl
  have := S.spans.1; rcases Spec.Reach.is with ⟨q, p, -⟩ | ⟨q, -⟩ <;> simp_all [KL.Menu.seats, span, axis]
section
variable [Fact Sane]
theorem makes_parts {name mask} : Makes (inParts.V name (2 ^ 15) 128 mask) fun A => A = [boundedOf name 4 mask, boundedOf (name ++ "_groups") 64 (mask ++ "_groups")] ∧
    Limit mask 4 ∧ Limit (mask ++ "_groups") 64 := makes_bounded.bind fun _ a => makes_bounded.bind fun _ b => .pure (by simp_all [boundedOf])
theorem makes_inGroups {name mask g n} (e : 2 ^ 13 / g = n + 2) : Makes (inParts.V name (2 ^ 13) g mask) fun A =>
    A = [axis name 1, boundedOf (name ++ "_groups") (n + 2) (mask ++ "_groups")] ∧ Limit (mask ++ "_groups") (n + 2) := by
  unfold inParts.V; rw [e]; exact makes_bounded.bind fun _ b => .pure (by simp_all)
include S
theorem makes_intsAxles : Makes Integer.axles.V (· = intsAxles) := by
  unfold Integer.axles.V; rw [S.cards.2]
  exact makes_bounded.bind fun _ a => makes_bounded.bind fun _ b => makes_bounded.bind fun _ c => .pure (by rw [a.1, b.1, c.1]; rfl)
theorem makes_intsDense : Makes (Integer.dense.V layer) (· = intsDense layer ++ inGroup) := makes_parts.bind fun _ a => .pure (by simp [a.1, intsDense, toString, String.append_assoc])
theorem makes_intsRouted : Makes Integer.routed.V (· = intsRouted ++ inGroup) := (makes_inGroups rfl).bind fun _ a => .pure (a.1 ▸ rfl)
theorem makes_wideAxles : Makes Broad.axles.V (· = wideAxles) := by
  unfold Broad.axles.V; rw [S.cards.2]; exact makes_bounded.bind fun _ a => makes_bounded.bind fun _ b => .pure (by rw [a.1, b.1]; rfl)
theorem makes_wideDense : Makes (Broad.dense.V layer) (· = wideDense layer ++ inGroup) := makes_parts.bind fun _ a => .pure (by simp [a.1, wideDense, toString, String.append_assoc])
theorem makes_wideRouted : Makes Broad.routed.V (· = boundedOf "wide_group" 64 :: inGroup) := makes_bounded.bind fun _ a => .pure (a.1 ▸ rfl)
theorem makes_wideChosen : Makes (Broad.chosen.V layer) (· = wideChosen layer) := makes_bounded.mono fun _ => And.left
theorem makes_headInputs : Makes headInputs.V (· = boundedOf "head_byte" 3 :: channels) := makes_bounded.bind fun _ a => .pure (a.1 ▸ rfl)
theorem makes_kind {y : Site.V} : Makes (Site.kind.V y kind layer) (· = { y with layer, m := kindView layer y.toAxles.family kind }) := makes_view.bind fun _ a => .pure (a.1 ▸ rfl)
end
/-- A site's word, by its name. -/
theorem makes_siteShort {y : Site.V} {w} (m : key ∈ Worded.short w) (o : w.family = y.toAxles.family) (short : ¬(key.endsWith "_eps" ∨ key.endsWith "_target")) :
    Makes (Site.word.V y key []) fun a => Single' a ∧ ∀ x D i, SiteWords w y.layer i x → Is x D a ((Ints.wordOf i ("words/" ++ key)).val x.W) := by
  unfold Site.word.V; rw [if_neg short]; exact (makes_short le_rfl).mono fun _ h => ⟨h.1, fun x D i s => (h.2 x D i _).1 (o ▸ s.short _ m)⟩
theorem makes_siteLong {y : Site.V} {w} (m : key ∈ Worded.long w) (o : w.family = y.toAxles.family) (long : key.endsWith "_eps" ∨ key.endsWith "_target") :
    Makes (Site.word.V y key []) fun a => Single' a ∧ ∀ x D i, SiteWords w y.layer i x → Is x D a ((Ints.wordOf i ("words/" ++ key)).val x.W) := by
  unfold Site.word.V; rw [if_pos long]; exact (makes_long (by decide)).mono fun _ h => ⟨h.1, fun x D i s => (h.2 x D i _).1 (o ▸ s.long _ m)⟩
theorem makes_siteWords {y : Site.V} (b : Sized A) (short : ¬(key.endsWith "_eps" ∨ key.endsWith "_target")) : Makes (Site.word.V y key A) fun a =>
    ∃ u : Atom.V, a = u ∧ ShowsOn u A fun η => wordOf s!"{y.layer}/{y.toAxles.family}/{key}" (index (Readable.bare A) η) := by
  unfold Site.word.V; rw [if_neg short]; exact makes_words b le_rfl

/-! ## Public tensors -/
variable (B) (L : Starts)
abbrev tileVar : Var := @Axis.tile _ (KL.Menu.fold B) B
def HasTiles (x : Both) : Prop := Based (@Spec.tileData _ (KL.Menu.fold B) B) x.W ∧ Lays B L x.W
/-- The span counted from the request's first. -/
def fromFirst (e : Env) : ℕ := e B.span - B.first L (e B.card) (e B.slot) (e B.span)
/-- How requests are seated, for tensors without masks. -/
structure Seated' (Q : Seating.V) : Prop where
  byPosition : ∀ {x D a f}, Is x D a f → D.Valid → Seats.dict B ⊆ D → (∀ u ∈ a.axes, stem u.name ≠ stem "listed_span") →
    Is x D (Q.byPosition a) fun e => f (update e B.span (fromFirst B L e))
  axes : ∀ a, (∀ u ∈ a.axes, stem u.name ≠ stem "listed_span") → a.axes ⊆ (Q.byPosition a).axes ∧ (Q.byPosition a).axes ⊆ tokens ++ a.axes ∧
    (Tensor.reads.V a = [] → Tensor.reads.V (Q.byPosition a) = [])
  once : ∀ {a}, a.axes ⊆ tokens → Makes (Q.once a) fun b => b.axes ⊆ tokens ∧ ∀ φ, (∀ θ, Has a θ φ) → ∀ θ, Has b θ φ
  foreign : ∀ {y ψ}, Shows y [row, fold, span, keySpan] ψ → Makes (Q.foreign y [row, fold] keySpan) fun b => b.axes ⊆ [card, slot, row, fold] ∧
    ∀ θ, Has b θ (sumOn [span, keySpan] fun η => ψ η * if η keySpan < B.first L (η card) (η slot) (η span) then 1 else 0)
structure Commons (C : Menu.Common.V) : Prop extends Seated' B L C.layout where
  tiles : (Tensor.reads.V C.tiles = [] ∧ C.tiles.axes = [row, fold, span, keySpan]) ∧ ∀ x, HasTiles B L x →
    Is x [(tileVar B, [row, fold]), (B.span, [span]), (Axis.keyspan B, [keySpan])] C.tiles ((@Spec.triangle _ (KL.Menu.fold B) B).val x.W)
  rows : (Tensor.reads.V C.rows = [] ∧ C.rows.axes = [row, fold, span]) ∧ ∀ x, HasTiles B L x →
    Is x [(tileVar B, [row, fold]), (B.span, [span])] C.rows ((@Spec.inRow _ (KL.Menu.fold B) B).val x.W)
  later : (C.later.axes ⊆ [card, slot, row, fold, Model.pos, Model.key] ∧ [row, fold, Model.pos, Model.key] ⊆ C.later.axes) ∧ ∀ x, HasTiles B L x →
    Is x [(B.slot, [slot]), (B.card, [card]), (tileVar B, [row, fold]), (Spec.pos, [Model.pos]), (Axis.key, [Model.key])] C.later
      ((@Spec.later _ (KL.Menu.fold B) B).val x.W)
/-- A family's public tensors. -/
structure Placed' (y : Site.V) (angles : Axes) : Prop extends Commons B L y.toCommon where
  first : y.first.axes ⊆ tokens ∧ ∀ x, HasTiles B L x → Is x (Seats.dict B) y.first ((Llama.atStart B).val x.W)
  notFirst : y.notFirst.axes ⊆ tokens ∧ ∀ x, HasTiles B L x → Is x (Seats.dict B) y.notFirst ((Llama.pastStart B).val x.W)
  swap : ∃ u : Atom.V, y.swap = u ∧ u.reads = [] ∧ Shows u [pair, other] fun η => ([0, -1, 1, 0].getD (index [pair, other] η) 0 : ℤ)
  cos : ∃ u : Atom.V, y.cos = u ∧ u.reads = [] ∧ Shows u angles fun η => wordOf ("model/" ++ y.toAxles.family ++ "/cos") (index angles η)
  sin : ∃ u : Atom.V, y.sin = u ∧ u.reads = [] ∧ Shows u angles fun η => wordOf ("model/" ++ y.toAxles.family ++ "/sin") (index angles η)
variable {B L}
theorem Match.tok {η e} (m : Match D η e) {a} (k : (v, [a]) ∈ D := by simp [Seats.dict]) : η a = e v := by simpa using (m.get k).symm
include S in
theorem folded_get (h : KL.Menu.seats B) {j} (lt : j ≤ (tileVar B).top) : let _ := KL.Menu.fold B; Menu.folded[j]? = some (tileRow j, tileColumn j) := by
  have e := (@Folds.out _ (KL.Menu.fold B) B (seats_tiled h).2.1 rfl).1; have s := S.spans
  have p := Stands.size (v := tileVar B) (A := [row, fold]); simp only [volume_cons, volume_nil, mul_one, row, fold, axis] at p
  have (n k) (f : ℕ → ℕ → ℕ × ℕ) : ((List.range n).flatMap fun a => (List.range k).map (f a)) = (List.range (n * k)).map fun j => f (j / k) (j % k) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [List.range_succ, List.flatMap_append, ih, Nat.succ_mul, List.range_add, List.map_append, List.map_map, List.flatMap_singleton]
      refine congrArg _ (List.map_congr_left fun d m => ?_); have := List.mem_range.1 m
      simp [mul_comm n, Nat.mul_add_div (show 0 < k by omega), Nat.div_eq_of_lt this, Nat.mod_eq_of_lt this]
  intro Y; rw [Menu.folded, this, List.getElem?_map, List.getElem?_range (by simp only [fold, axis]; omega)]
  simp only [tileRow, tileColumn, Fold.row, Fold.column, Y, Fold.on, Fold.half, cond, Option.map, fold, axis, s.1] at e ⊢
  rw [← e]; by_cases a : j % (M.spans / 2 + 1) ≤ j / (M.spans / 2 + 1); · iterate 3 erw [if_pos a]
  iterate 3 erw [if_neg a]
  by_cases b : j % (M.spans / 2 + 1) = M.spans / 2; exacts [by iterate 3 erw [if_pos b], by iterate 3 erw [if_neg b]]
theorem seated'_alone (flat : B.packed = false) : Seated' B L alone.V := by
  refine ⟨fun h _ _ _ => h.congr fun _ _ _ => by simp [fromFirst, Batch.first, flat], fun _ _ => ⟨fun _ => id, List.subset_append_right .., id⟩,
    fun h => .pure ⟨h, fun _ => id⟩, fun _ => .pure ⟨nofun, fun θ => ?_⟩⟩
  simpa [Batch.first, flat, sumOn] using show Has 0 θ _ from Has.number (c := (0 : ℕ)) (by simp)
include S
/-- The value of KL's byPosition. -/
theorem val_byPosition' {W e f} (h : Lays B L W) (ok : Ok e) (seats : KL.Menu.seats B) (o : v = B.own ∨ v = B.listed) {φ : ℕ → ℤ}
    (s : ∀ u, u = B.span ∨ u = v → ∀ j, (f u).val W (update e u j) = φ j) : (Spec.byPosition B v f).val W e = φ (fromFirst B L e) := by
  have p : e Spec.pos ≤ 31 := ok _; have := Batch.first_le (B := B) (L := L) (a := e B.card) (s := e B.slot) (j := e B.span)
  rw [val_byPosition (seats_tiled seats).1.broad h ok o (g := fun r => φ (r / 32)) fun u k j => by rw [s u k, show (32 * j + e Spec.pos) / 32 = j by omega]]
  simp only [Nemotron.row, Batch.start, fromFirst, show (32 * e B.span + e Spec.pos) / 32 = e B.span by omega]; congr 1; omega
theorem makes_common {Q} (h : Seated' B L Q) (seats : KL.Menu.seats B) : Makes (common.V Q) fun C => C.layout = Q ∧ Commons B L C := by
  let _ := KL.Menu.fold B; obtain ⟨tl, _, -⟩ := seats_tiled seats; have s := S.spans
  have none {y : Atom.V} (r : y.reads = []) : Tensor.reads.V y = [] := List.eq_nil_iff_forall_not_mem.2 (by simp [mem_reads, r])
  have b : Bare ([row, fold] ++ [span, keySpan]) := Names.bare; have b' : Bare ([row, fold] ++ [span]) := Names.bare
  have b1 : Bare [row, fold] := Names.bare; have b2 : Bare [span, keySpan] := Names.bare; have b3 : Bare [span] := Names.bare
  refine (showsOn_mapOf b.sized).bind fun y ⟨u, _⟩ => (showsOn_mapOf b'.sized).bind fun z ⟨w, _⟩ => (makes_sparse b1).bind ?_
  rintro _ ⟨d, rfl, -, hd⟩; refine (makes_marking Names.bare).bind fun o ho => (makes_sparse b1).bind ?_
  rintro _ ⟨c, rfl, -, hc⟩; have u' := u.shows b; have w' := w.shows b'; rw [bare_eq b1, bare_eq b2] at u'; rw [bare_eq b1, bare_eq b3] at w'
  refine (h.foreign u').bind fun q ⟨qa, hq⟩ => .pure ⟨rfl, ?_⟩
  have both x (k : HasTiles B L x) : Is x [(tileVar B, [row, fold]), (B.span, [span]), (Axis.keyspan B, [keySpan])] y ((Spec.triangle B).val x.W) :=
    .shows u' fun η e m => by
      have t := tile_from tl (m.ok _); have j : e (Axis.keyspan B) < M.spans := ((Nat.lt_succ_of_le (m.ok _)).trans_eq (key_count tl)).trans_eq s.1
      rw [← m.get (.head _), val_triangle k.1 m.ok tl, List.getD, List.getElem?_map, folded_get seats (m.ok _)]
      simp only [index, m.tok (v := B.span) (a := span), m.tok (v := Axis.keyspan B) (a := keySpan), volume_cons, volume_nil, one_mul, add_zero,
        Option.map, Option.getD, mul_one, show keySpan.size = M.spans from rfl]
      push_cast; congr 1; refine propext ⟨fun u => ?_, fun u => by rw [u.1, u.2, mul_comm]⟩
      have a := congrArg (· / M.spans) u; have b := congrArg (· % M.spans) u
      simp only [mul_comm _ M.spans, Nat.mul_add_div (zero_lt_one.trans s.2), Nat.mul_add_mod, Nat.div_eq_of_lt, Nat.mod_eq_of_lt, j, s.1 ▸ t.2.2.2.2] at a b
      exact ⟨a, b⟩
  refine ⟨h, ⟨⟨none u.1.2, u'.1⟩, both⟩, ⟨⟨none w.1.2, w'.1⟩, fun x k => .shows w' fun η e m => ?_⟩, ⟨fun a => ?_, fun a => ?_⟩, fun x k => ?_⟩
  · rw [← m.get (.head _), val_inRow k.1 m.ok, List.getD, List.getElem?_map, folded_get seats (m.ok _)]; simp [m.tok (v := B.span) (a := span)]
  · have := @qa a; simp only [mem_add, mem_mul, hd.1, ho.1, hc.1, List.mem_cons] at this ⊢; tauto
  · simp only [mem_add, mem_mul, hd.1, ho.1, hc.1, List.mem_cons]; tauto
  refine .of ((((hd.2 _).mul (ho.2 _)).add (hc.2 _)).add (hq _)) fun η e m => ?_
  have t := tile_from tl (m.ok (tileVar B)); have := Batch.first_le (B := B) (L := L) (a := e B.card) (s := e B.slot) (j := tileRow (e (tileVar B)))
  have r := Match.sumOn (E := [(B.span, [span]), (Axis.keyspan B, [keySpan])]) (f := fun η => (y : Tensor.V).val x.θ η * if η keySpan < B.first L (η card) (η slot) (η span) then 1 else 0)
    (g := fun e => if e B.span = tileRow (e (tileVar B)) ∧ e (Axis.keyspan B) = tileColumn (e (tileVar B)) then
      if e (Axis.keyspan B) < B.first L (e B.card) (e B.slot) (e B.span) then 1 else 0 else 0) (Dict.valid _) (fun η e m => by
      rw [(both x k).2 η e (m.mono (by simp)), val_triangle k.1 m.ok tl, m.tok (v := B.span) (a := span),
        m.tok (v := Axis.keyspan B) (a := keySpan), m.tok (v := B.card) (a := card), m.tok (v := B.slot) (a := slot)]; split_ifs <;> simp) m
  have p : e Spec.pos ≤ 31 := m.ok _; have p' : e Axis.key ≤ 31 := m.ok _
  rw [val_unseen tl k.2 m.ok k.1, (sumOn_congr (l := [span, keySpan]) m.range fun ξ i _ => congrArg (· * _) ((u'.2 x.θ).2 ξ i).symm).trans r, ← m.get (v := tileVar B) (by simp)]
  simp only [List.getElem!_toArray, List.getElem!_eq_getElem?_getD, folded_get seats (m.ok _), Option.getD, index, m.tok (v := Spec.pos) (a := Model.pos),
    m.tok (v := Axis.key) (a := Model.key), volume_cons, volume_nil, show Model.key.size = 32 from rfl, decide_eq_true_eq,
    show (32 * 1 * e Spec.pos + (1 * e Axis.key + 0)) / 32 = e Spec.pos by omega, show (32 * 1 * e Spec.pos + (1 * e Axis.key + 0)) % 32 = e Axis.key by omega]
  have n {u v : Var} (h : u.name ≠ v.name) : (u = v) = False := eq_false fun e => h (e ▸ rfl)
  simp [Spec.summed, ite_and, @n B.span (Axis.keyspan B) nofun, @n (tileVar B) B.span nofun, @n (tileVar B) (Axis.keyspan B) nofun,
    @n B.card B.span nofun, @n B.card (Axis.keyspan B) nofun, @n B.slot B.span nofun, @n B.slot (Axis.keyspan B) nofun,
    show tileRow (e (tileVar B)) < B.spans - 1 + 1 by omega, show tileColumn (e (tileVar B)) < B.spans - 1 + 1 by omega]
  simp only [tileVar] at *; split_ifs <;> first | omega | simp
theorem makes_site [Fact Sane] {X : Axles} {C last} (h : Commons B L C) (seats : KL.Menu.seats B) (b : Bare A) : Makes (Axles.site.V X C A last) fun y => Placed' B L y A ∧
    y.toAxles = X ∧ y.toCommon = C ∧ y.last = last ∧ y.layer = "start" ∧ y.m = kindView "start" X.family "family" := by
  have V := Dict.valid (Seats.dict B)
  have seat {a} {φ : ℕ → F} (k : ∀ θ, Has a θ fun η => φ (index position η)) (s : a.axes ⊆ position) {z : Var → Spec.Ex} (g : ℕ → ℤ) (c : ∀ j, φ j = g j)
      (o : ∀ u W e j, u = B.span ∨ u = B.listed → Spec.Ex.val W (z u) (update e u j) = g (32 * j + e Spec.pos)) : Makes (C.layout.once (C.layout.byPosition a)) fun b =>
      b.axes ⊆ tokens ∧ ∀ x, HasTiles B L x → Is x (Seats.dict B) b ((Spec.byPosition B B.listed z).val x.W) := by
    have n u (m : u ∈ a.axes) : stem u.name ≠ stem "listed_span" := fun e =>
      absurd ((Names.sub (A := position)).subset (List.mem_map_of_mem (s m))) (by rw [e]; decide +kernel)
    have i x := h.byPosition (x := x) (f := fun e => g (32 * e B.span + e Spec.pos)) (.of (k _) fun η e m => by
      simp [c, S.position, index, m.tok (v := B.span) (a := span), m.tok (v := Spec.pos) (a := Model.pos), show Model.pos.size = 32 from rfl]) V (fun _ => id) n
    refine (h.once fun u m => (List.mem_append.1 ((h.axes a n).2.1 m)).elim id fun m => .tail _ (.tail _ (s m))).mono fun b q => ⟨q.1, fun x t => ?_⟩
    refine .of (q.2 ((C.layout.byPosition a).val x.θ) (fun θ => ⟨(i x).1, fun η r => ?_⟩) _) fun η e m => ((i x).2 η e m).trans ?_
    · obtain ⟨e, m⟩ := V.env r; exact ((i { x with θ }).2 η e m).trans ((i x).2 η e m).symm
    · rw [val_byPosition' t.2 m.ok seats (.inr rfl) (φ := fun j => g (32 * j + e Spec.pos)) fun u k j => o u _ e j k]; simp [Batch.span, Spec.pos]
  refine (makes_marking Names.bare).bind fun y k => (seat (φ := fun j => if decide (j = 0) then 1 else 0) k.2 (fun _ m => k.1 ▸ m) (fun j => if j = 0 then 1 else 0) (by simp) ?_).bind fun _ a =>
    (seat (φ := fun j => -(if decide (j = 0) then 1 else 0) + (1 : ℕ)) (fun θ => (k.2 θ).neg.add .ofNat) ?_ (fun j => 1 - if j = 0 then 1 else 0) (by simp [neg_add_eq_sub]) ?_).bind fun _ a' =>
    (showsOn_numbers (Bare.sized Names.bare)).bind fun _ s => (showsOn_told b.sized).bind fun _ c => (showsOn_told b.sized).bind fun _ c' =>
    makes_view.bind fun _ m => .pure ⟨⟨h, a, a', ⟨_, rfl, s.1.1.2, s.1.shows Names.bare⟩, ⟨_, rfl, c.2.1.2, by simpa only [bare_eq b] using! c.2.shows b⟩,
      _, rfl, c'.2.1.2, by simpa only [bare_eq b] using! c'.2.shows b⟩, rfl, rfl, rfl, rfl, m.1⟩
  · rintro _ _ _ _ (rfl | rfl) <;> simp [Batch.span, Batch.listed, Spec.pos]
  · intro u m; rw [mem_add, mem_neg, k.1] at m; exact m.resolve_right nofun
  · rintro _ _ _ _ (rfl | rfl) <;> simp [Batch.span, Batch.listed, Spec.pos]
theorem Placed'.moved {y layer m} (h : Placed' B L y A) : Placed' B L { y with layer, m } A := { h with }
theorem makes_inSlot {a} (h : KL.Menu.seats B) : Makes (inSlot.V a) fun b => (∀ u ∈ b.axes, u = span ∨ u ∈ a.axes ∧ u ≠ allSpans) ∧
    ∀ θ φ, Has a θ φ → (span ∈ a.axes → span = allSpans) → Has b θ fun η => φ (update η allSpans (η span)) := by
  have b : Bare [allSpans] := Names.bare; have b' : Bare [span] := Names.bare
  unfold inSlot.V; split
  · refine .pure ⟨fun u m => ?_, fun θ φ k _ => (k.rename b b' (by simpa)).congr fun η _ => congrArg φ (funext fun w => ?_)⟩
    · obtain ⟨w, j, rfl⟩ := (mem_rename b b').1 m; by_cases e : w = allSpans <;> simp [newName, e, beq_false_of_ne, j]
    · by_cases e : w = allSpans <;> simp [newName, e, beq_false_of_ne]
  rename_i ne; have ne' : span ≠ allSpans := fun e => ne (e ▸ rfl)
  refine (makes_mapOf (List.forall_mem_append.2 ⟨b', b⟩) (by simp [span, axis])).bind fun y s => .pure ⟨fun u m => ?_, fun θ φ k _ =>
    (((s.2 θ).mul k).summed (List.nodup_singleton _) b).congr fun η r => ?_⟩
  · simp only [mem_summed b, mem_mul, s.1, List.mem_append, List.mem_singleton] at m; tauto
  · have lt : η span < M.spans := r _ (zero_lt_one.trans S.spans.2); have := (seats_tiled h).2.2.2; have := S.spans.1
    simp [sumOn, update_of_ne ne', lt, volume_allSpans h, show η span < Spec.Reach.spans by omega]
end Readable.Direct
