-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The hybrid family's axes and masks, weight by weight. -/
import Direct.SuperSteps
noncomputable section
set_option linter.unusedSectionVars false
namespace Readable.Menu.Said
open Direct Direct.Once Finset Function KL.Spec
open KL (Var Env Ok)
open KL.Menu (Depth)
open Format (limbsFor)
local notation "𝔽" => Direct.F
namespace Super
open KL.Super.Hybrid
open KL.Nemotron (each Axis.limb)
@[reducible] def sample (g : ℕ) : Depth := ⟨.made ⟨1, true, true, true, 24, g, 64, 1024, [], []⟩ ""⟩
def table : List (String × ℕ) := [("x", 7), ("x_taps", 6), ("x_bias", 5), ("bc", 7), ("bc_taps", 6), ("bc_bias", 5), ("z", 7), ("z_scale", 5), ("step", 7),
  ("step_scale", 3), ("step_bias", 3), ("rate", 3), ("skip", 3), ("floor", 3), ("q", 7), ("k", 6), ("v", 6), ("o", 5), ("o_keep", 1), ("o_least", 1), ("router", 6),
  ("router_scale", 2), ("bonus", 2), ("expert_scale", 2), ("latent", 6), ("grade", 4), ("down", 4), ("routed_out", 6), ("shared_up", 7), ("shared_down", 4),
  ("shared_down_scale", 6), ("shared_down_keep", 1), ("shared_down_least", 1), ("up", 6), ("out", 5), ("out_keep", 1), ("out_least", 1), ("wide_out", 5),
  ("wide_out_keep", 1), ("wide_out_least", 1)]
def bounded : List (ℕ × String × String) := [(6, "d0", "d0"), (8, "group", "group"), (9, "member0", "member0"), (17, "query0", "query0"),
  (16, "key_head", "key_head"), (23, "pick", "pick"), (22, "expert", "expert"), (24, "m0", "m0"), (25, "s0", "s0_groups")]
def ownKinds := ["layer", "state_space", "through", "narrow", "wide", "attention", "experts", "two_bytes", "three_bytes"]
theorem range_eq {layer key : String} {bits} : weightRange s!"{layer}/{"super"}/{key}" bits = weightRange s!"{""}/{"super"}/{key}" bits ∨ backwards key ≠ [key] :=
  or_iff_not_imp_right.2 fun h => by
    simp only [weightRange, toString, backwards_append, not_not.1 h, show backwards "super" = ["super"] by decide +kernel]; rfl
variable [Setting] (g i : ℕ) (key kind : String) (L : List (Var × Axes))
def maskFor (n : ℕ) : Option (String × Nm) := if n = 37 then some (s!"layer{i}" ++ "/bytes", ⟨.weight, i + 1, "mask/bytes*"⟩)
  else (bounded.lookup n).map fun q => (q.2, ⟨.weight, 0, "mask/" ++ q.1 ++ "*"⟩)
def rowFor (x : Var × Axes) : Row := let j := x.2.findIdx? (!·.masks.isEmpty); let A := bare x.2; let k := j.getD 0
  ⟨x.1, A[k]!, A.drop (k + 1), j.bind fun _ => maskFor i x.1.name, A.take k⟩
def tabled : Bool := rowsOk (L.map (rowFor i)) ∧ (L.map (rowFor i)).all fun r => r.mask.isSome → volume r.pre = 1 ∧ if r.var.name = 37 then r.lead.size = 3 ∧ volume r.post = 1
  else ∀ q ∈ bounded.lookup r.var.name, (q.1, q.2, r.lead.size, volume r.post) ∈ @modelMasks (sample g)
def switchAt : String × Nm := (s!"{s!"layer{i}"}/{"super"}/{kind}", ⟨.weight, i + 1, KL.Super.Hybrid.key kind⟩)
section
variable [Depth]
def Flag (s : String × Nm) : Prop := Bound s.1 1 ∧ ∀ W : KL.Spec.World, Told W.weights → Reads W s.2 (.flat ("mask/" ++ s.1) [1])
structure Near : Prop where
  (filing : Filing) (masks : modelMasks = @modelMasks (sample g)) (lt : i < KL.Menu.layers)
variable {g i key kind L} {s : String × Nm} {H : Tabs 𝔽 → Tensors → Prop} {W : KL.Spec.World} (n : Near g i)
theorem Flag.val (h : Flag s) {θ} (k : knows H [] θ W) (e) : wordOf ("mask/" ++ s.1) 0 = (KL.Spec.Ex.leaf s.2 [.num 0]).val W e :=
  (h.2 W k.2.1 [0] (by simp [InBox])).symm
include n
theorem Near.flag (m : kind ∈ ownKinds) : Flag (switchAt i kind) := have u : ("super", ownKinds) ∈ kinds := .tail _ (.tail _ (.head _))
  ⟨n.filing.switch i n.lt _ u _ m, fun W h => (h.layer n.lt (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
    (List.mem_flatMap.2 ⟨_, u, List.mem_map_of_mem m⟩))))).1⟩
theorem Near.family : Flag ("start/super/family", ⟨.weight, 0, KL.Super.Hybrid.key "family"⟩) :=
  ⟨n.filing.owner "super" (by simp), fun W h => (h.model (by simp [modelReadings, switchReadings, KL.Super.Hybrid.key, toString])).1⟩
theorem Near.rows (t : tabled g i L) : ∀ r ∈ L.map (rowFor i), ∀ m ∈ r.mask, Bound m.1 r.lead.size ∧
    ∀ W : KL.Spec.World, Told W.weights → Reads W m.2 (.cycle ("mask/" ++ m.1) (volume r.pre) r.lead.size (volume r.post)) := fun r a m b => by
  obtain ⟨p, q⟩ := of_decide_eq_true (List.all_eq_true.1 (of_decide_eq_true t).2 r a) (Option.isSome_of_mem b)
  have b : m ∈ maskFor i r.var.name := by obtain ⟨x, -, rfl⟩ := List.mem_map.1 a; exact (Option.bind_eq_some_iff.1 b).choose_spec.2
  rw [p]; unfold maskFor at b; split at b
  · cases b; rw [if_pos ‹_›] at q; rw [q.1, q.2]
    exact ⟨n.filing.layer i n.lt ("bytes", 3) (.head _), fun W h => (h.layer n.lt (by simp [layerReadings, maskReadings, layerMasks, toString, String.append_assoc])).1⟩
  obtain ⟨y, u, rfl⟩ := Option.map_eq_some_iff.1 b
  rw [if_neg ‹_›, ← n.masks] at q
  refine ⟨n.filing.model _ (q y u), fun W h => (h.model ?_).1⟩
  iterate 5 apply List.mem_append_left
  exact List.mem_flatMap.2 ⟨_, q y u, .tail _ (.head _)⟩
@[reducible] def Near.scene (H : Tabs 𝔽 → Tensors → Prop) (t : tabled g i L) (h : Flag s) : Scene :=
  Said.scene (sw := [s]) (N := knows H []) (of_decide_eq_true t).1 ⟨fun r a m b => (n.rows t r a m b).1, List.forall_mem_singleton.2 h.1⟩
    fun _ W k => ⟨k.1.small, fun r a m b => (n.rows t r a m b).2 W k.2.1, List.forall_mem_singleton.2 (h.2 W k.2.1)⟩
end
variable [M : Outline] [B : Hybrid.Bounds] [Shape]
def entry : String × List Axes × Axes := ((superWeights s!"layer{i}").lookup key).getD default
def laid : Axes := laidOn (viewOf s!"layer{i}" "super" (entry i key).1) (entry i key).2.2
def rowsOf : List (Var × Axes) :=
  (if key = "floor" then (Axis.limb 4, [Model.axis "limb4" 4]) else (Axis.limb 3, [limbsFor 32896])) :: (vars key).zip (entry i key).2.1
abbrev seat : Gating := gating ((rowsOf i key).map (rowFor i)) [switchAt i (item key).1]
/-- The first variable with a mask, or else the first, has the switch. -/
def marks : List Label := let ns := (vars key).map (·.name); let first := (ns.find? (· ∈ bounded.map (·.1))).getD ns.head!
  ns.flatMap fun n => (n, 0) :: if n = first then [(n, 1)] else []
def Sits (Γ : Gating) : Prop := Γ.Sizes (laid i key) (marks key) ∧
  (((superWeights s!"layer{i}").lookup key).isSome ∧ spelt Γ [] (each (vars key)) (laid i key) ((entry i key).2.1.map bare) (marks key) : Bool)
def Plain : Prop := let q := item key
  Sits i key (seat i key) ∧ Gates (seat i key) (beneath (i + 1) q.1) (vars key) (marks key) ∧ ((tabled g i (rowsOf i key) ∧ q.1 ∈ ownKinds) ∧
    (backwards key = [key] ∧ weightRange s!"{""}/{"super"}/{key}" (superBits key) = (q.2.least, q.2.most)) ∧ ((-2 ^ 26 ≤ q.2.least ∧ q.2.least ≤ 0) ∧ 0 ≤ q.2.most ∧ q.2.most ≤ 2 ^ 26) ∧
    ((Hybrid.longestLine.lookup key).isSome ∨ key = "up" ↔ (short 0 key).isSome) ∧ (key.endsWith "_keep" → let v := KL.Super.Axis.eighth
      (vars key = [v] ∧ marks key = [(33, 0), (33, 1)]) ∧ (v, bare (laid i key)) ∈ (seat i key).D ∧ (seat i key).among [(v, [])] (marks key ++ marks key) = [(33, 1)]) : Bool)
def scaled : List Label := if key = "shared_down" then marks "shared_down_scale" else []
def Lined (n : ℕ) : Prop := let Γ := seat i key; let q := (item key).2; let us := marks key
  let x := (Hybrid.longestLine.lookup key).getD (0, [], 0); let y := (short (i + 1) key).getD ("", [], 0, 1, 0); let K := beneath (i + 1) y.1
  let ls := offOf (on' Γ q.line) (us ++ us) ++ scaled key ++ scaled key; let most := x.1 ^ 2 * x.2.2
  (short (i + 1) key = some y ∧ Spans Γ K ((bare (laid i key)).rtake (if key = "up" then n + 1 else n)) q.line ∧ Gates Γ K q.lines ls (y.1 ≠ "")) ∧
  (Spans Γ K x.2.1 y.2.1 ∧ Γ.Sizes x.2.1 (labelsOf Γ y.2.1)) ∧
  y.2.2.2.1 = (if key = "shared_down" then leaf (i + 1) "shared_down_scale" else if key = "latent" then Γ.ex (999, 1) else 1) ∧
  ((labelsOf Γ q.line ⊆ us ∧ covered Γ ls (us.filter (· ∈ ls) ++ [])) ∧ (covered Γ [(999, 1)] us ∧ ∀ v ∈ x.2.1, v.copy = 0) ∧
    (key ≠ "up" → y.2.2.1 = .num most ∧ (limbsFor (2 ^ most.size)).size = y.2.2.2.2) : Bool)
def Tapped : Prop := let Γ := seat i key; let q := item key; let us := marks key; let K := beneath (i + 1) q.1
  Limbed Γ (limbsFor 32896) (laid i key) (vars key) us ∧ Spans Γ K [Hybrid.tap] q.2.line ∧ (Γ.among (on' Γ q.2.line) us = [] ∧ labelsOf Γ q.2.line = []) ∧
    Gates Γ K q.2.lines (offOf (on' Γ q.2.line) us)
def long : List (String × ℕ) := [("x", 7), ("bc", 7), ("z", 7), ("step", 7), ("q", 7), ("k", 6), ("v", 6), ("o", 5), ("router", 6), ("latent", 6), ("grade", 4),
  ("down", 4), ("routed_out", 6), ("shared_up", 7), ("shared_down", 4), ("up", 6), ("out", 5), ("wide_out", 5)]
def counters : List (Var × Axes) := [(d, M.channels), (group, [B.group]), (expert, [B.expert]), (KL.Super.Hybrid.pick, [B.pick]), (piece, [Model.axis "byte" 3])]
/-- What the kernel checks. -/
def Checked : Prop := let every := ("", 4) :: (table.map (·.1)).product [0, 1, 2, 3]
  ((∀ x ∈ table, Plain g i x.1) ∧ (∀ x ∈ long, Lined i x.1 x.2) ∧ ∀ key ∈ ["x_taps", "bc_taps"], Tapped i key) ∧
  (Sits i "shared_down_scale" (seat i "shared_down") ∧ Sits i "skip" (seat i "floor") ∧ laid i "skip" = laid i "floor" ∧ marks "skip" = marks "floor") ∧
  (vars "floor" = [group, head] ∧ (item "floor").1 = "state_space" ∧ Limbed (seat i "floor") (Model.axis "limb4" 4) (laid i "floor") [group, head] (marks "floor")) ∧
  (order ⊆ every ∧ every ⊆ order ∧ table.filter (short 0 ·.1 |>.isSome) = long ∧ (Hybrid.longestLine.lookup "up").isNone ∧ tabled g i counters : Bool)
omit [Setting] M B [Shape] in
/-- The bounds on lines, without their axes. -/
def lengths : List (String × ℕ × ℕ) := ["step", "x", "bc", "z", "q", "shared_up"].map (·, 3680, 4096) ++ ["k", "v"].map (·, 64 * 32896, 4096) ++
  [("router", 260800, 4096), ("latent", 23000, 4096), ("wide_out", 9955842, 8), ("out", 2 ^ 18, 8), ("o", 2 ^ 18, 96), ("shared_down", 196608, 5376),
    ("grade", 389, 1), ("down", 4100, 1), ("routed_out", 2 ^ 17, 1)]
omit [Setting] M B in
def capped : Bool := let x := (lengths.lookup key).getD (0, 0); let y := (short 0 key).getD ("", [], 0, 1, 0); let most := x.1 ^ 2 * x.2
  key ≠ "up" → y.2.2.1 = .num most ∧ (limbsFor (2 ^ most.size)).size = y.2.2.2.2
omit [Setting] M B [Shape] in
theorem lookup_map {α β} (f : α → β) (d) : ∀ l : List (String × α), ((l.map fun q => (q.1, f q.2)).lookup key).getD (f d) = f ((l.lookup key).getD d)
  | [] => rfl
  | (a, b) :: l => by rw [List.map_cons, List.lookup_cons, List.lookup_cons]; cases key == a; exacts [lookup_map f d l, rfl]
theorem cap (h : capped key) : let x := (Hybrid.longestLine.lookup key).getD (0, [], 0); let y := (short (i + 1) key).getD ("", [], 0, 1, 0); let most := x.1 ^ 2 * x.2.2
    key ≠ "up" → y.2.2.1 = .num most ∧ (limbsFor (2 ^ most.size)).size = y.2.2.2.2 := fun k => by
  have e := lookup_map key (fun x : ℕ × Axes × ℕ => (x.1, x.2.2)) (0, [], 0) Hybrid.longestLine
  have s : let d := ("", [], 0, 1, 0); let y := (short (i + 1) key).getD d; let z := (short 0 key).getD d; y.2.2.1 = z.2.2.1 ∧ y.2.2.2.2 = z.2.2.2.2 := by
    unfold short; rw [if_neg k, if_neg k]; split_ifs <;> exact ⟨rfl, rfl⟩
  have := of_decide_eq_true h k
  rw [show lengths = Hybrid.longestLine.map fun q => (q.1, q.2.1, q.2.2.2) from rfl, e] at this
  rw [s.1, s.2]; exact this
omit [Setting] M B [Shape] in
theorem caps (hg : g = 256 ∨ g = 384) : ∀ x ∈ long, @capped x.1 (sized g) := by
  rcases hg with rfl | rfl
  all_goals
    repeat' first | refine List.forall_mem_cons.2 ⟨?_, ?_⟩ | exact fun _ m => nomatch m
    all_goals as_aux_lemma => same_terms
omit M B [Shape] in
theorem checked [Depth] (hg : g = 256 ∨ g = 384) {terms slots spans} : @Checked _ g i (outlined terms slots spans) (@superBounds _ (sample g)) (sized g) := by
  unfold Checked Plain Lined Tapped Sits Limbed Spans Gates Gating.Sizes
  refine ⟨⟨?_, fun x m => ⟨?_, ?_, ?_, decide_eq_true ⟨of_decide_eq_true ?_, of_decide_eq_true ?_,
    @cap _ i x.1 (outlined terms slots spans) (@superBounds _ (sample g)) (sized g) (caps g hg x m)⟩⟩, ?_⟩, ?_⟩
  all_goals
    try revert x
    rcases hg with rfl | rfl
  all_goals
    repeat' first | apply And.intro | refine List.forall_mem_cons.2 ⟨?_, ?_⟩ | exact fun _ m => nomatch m
    all_goals as_aux_lemma => same_terms
end Super
end Readable.Menu.Said
