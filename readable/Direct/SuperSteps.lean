-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- What the format states of one weight of the hybrid family. -/
import Direct.SuperParts
noncomputable section
set_option linter.unusedSectionVars false
namespace Readable.Menu.Said.Super
open Direct Direct.Once Finset Function KL.Spec KL.Super.Hybrid
open KL (Var Env Ok)
open KL.Nemotron (each Axis.limb)
open KL.Menu (Depth)
open Format (limbsFor adviceAxes)
local notation "𝔽" => Direct.F
local notation "up" m => StateT.lift (StateT.lift m)
variable [Setting]
def labelsOf (Γ : Gating) (vs : List Var) : List Label := (vs.map (·.name, 0)).filter Γ.has
def on' (Γ : Gating) (vs : List Var) : Dict := Γ.part (vs.map (·.name))
def covered (Γ : Gating) (us ls : List Label) : Bool := us.all fun u => Γ.has u → ls.any fun z => Γ.has z ∧ same u z
/-- Sums over the axes X are sums over vs under the masks K. -/
def Spans (Γ : Gating) (K : Masks) (X : Axes) (vs : List Var) : Prop := masksOn K vs = (labelsOf Γ vs).map Γ.ex ∧
  (bare X = (on' Γ vs).axes ∧ (on' Γ vs).axes.Nodup ∧ (on' Γ vs).map (·.1) = vs ∧ vs.Nodup : Bool)
/-- The gates of vs are open just if those of us are. -/
def Gates (Γ : Gating) (K : Masks) (vs : List Var) (us : List Label) (switch := true) : Prop := let ls := (if switch then [(999, 1)] else []) ++ labelsOf Γ vs
  (Cutting.gates [] K vs).flatMap factors = ls.map Γ.ex ∧ (ls.all Γ.has ∧ covered Γ ls us ∧ covered Γ us ls : Bool)
variable {c : Scene} {K : Masks} {vs : List Var} {us zs : List Label} {θ : Tabs 𝔽} {W : KL.Spec.World} {e : Env} {A X : Axes} {s : Bool} {f : KL.Spec.World → Env → ℤ} {a : Tensor.V}
theorem Gates.iff (h : Gates c.toGating K vs us s) (n : c.N θ W) (he : Ok e) : Ajar (Cutting.gates [] K vs) W e ↔ c.Open W us e :=
  let ⟨x, y, z⟩ := of_decide_eq_true h.2; (ajar_iff h.1 x n he).trans ⟨opens z, opens y⟩
theorem Gates.met {q : Room} (h : Gates c.toGating K q.axes us s) (n : c.N θ W) :
    (Cutting.ask [] K q).Met W ↔ ∀ e, Ok e → c.Open W us e → Spelled q.limbs ((Cutting.read [] K q.a).val W e) := forall₂_congr fun _ he => imp_congr_left (h.iff n he)
theorem Gates.nil {x} (h : Gates c.toGating K vs us s) (n : c.N θ W) (p : Cutting.plain K x) (fr : x.free ⊆ vs ∧ vs ⊆ x.free) :
    (K.rules { zero := [x] }).Hold W ↔ ∀ e, Ok e → c.Open W us e → ((Cutting.read [] K x).val W e : 𝔽) = 0 :=
  (Cutting.zeros_iff (P := []) (by simpa)).trans (List.forall_mem_singleton.trans
    (forall₂_congr fun _ he => imp_congr_left ((Cutting.gates_congr fun _ => ⟨(fr.1 ·), (fr.2 ·)⟩).trans (h.iff n he))))
/-- Without the ranges. -/
def Part.rest (p : Part) : Group := Part.group { p with core := { zero := p.core.zero } }
theorem Part.met_iff {p : Part} (b : p.core.bits = []) : Rules.Hold { within := p.core.within } W ∧ p.rest.Met W ↔ p.group.Met W :=
  and_left_comm.trans (and_assoc.symm.trans (and_congr_left' (Cutting.split_iff (P := []) b).symm))
theorem gate_one (k : ∀ u ∈ zs, c.has u ∧ u ∈ us) (o : c.Open W us e) : c.gate W zs e = 1 := List.prod_eq_one (List.forall_mem_map.2 fun u m => o u (k u m).2 (k u m).1)
theorem Spans.val (h : Spans c.toGating K X vs) {x} (he : Ok e) :
    (Cutting.read [] K (.sums vs x)).val W e = summed vs (fun e => c.gate W (labelsOf c.toGating vs) e * (Cutting.read [] K x).val W e) e := by
  refine (masked_sums (of_decide_eq_true h.2).2.2.2 he).trans ?_; rw [h.1]; simp only [List.map_map]; rfl
theorem Spans.count (h : Spans c.toGating K X vs) (z : c.Sizes X (labelsOf c.toGating vs)) (n : c.N θ W) (he : Ok e) : counted X = (Cutting.read [] K (.sums vs 1)).val W e := by
  obtain ⟨x, y, t, -⟩ := of_decide_eq_true h.2
  rw [h.val he, counted_val part_sub x y z (fun u m => ?_) n he, show List.map _ (c.part _) = vs from t]; · simp
  obtain ⟨m, k⟩ := List.mem_filter.1 m; obtain ⟨v, m', rfl⟩ := List.mem_map.1 m; obtain ⟨q, j, rfl⟩ := List.mem_map.1 (t ▸ m' :)
  exact ⟨k, q, part_sub j, rfl⟩
/-- A sum of what is 0 where it is dead. -/
theorem Spans.sees (h : Spans c.toGating K X vs) {x} (g : Sees c a us us fun W => (Cutting.read [] K x).val W) (sub : labelsOf c.toGating vs ⊆ us)
    (k : (∀ θ W, c.N θ W → ∀ e, Ok e → ¬c.Open W us e → (Cutting.read [] K x).val W e = 0) ∨ c.among (on' c.toGating vs) us = labelsOf c.toGating vs) :
    let ls := offOf (on' c.toGating vs) us; Sees c (Tensor.summed.V a X) ls ls fun W => (Cutting.read [] K (.sums vs x)).val W := by
  obtain ⟨p, y, t, -⟩ := of_decide_eq_true h.2
  have m u (i : u ∈ c.among (on' c.toGating vs) us) : c.has u ∧ u ∈ us := have := List.mem_filter.1 (List.mem_dedup.1 i); ⟨(of_decide_eq_true this.2).1, this.1⟩
  refine (g.across _ part_sub p y rfl fun u i => (m u i).2).congr fun θ W n e he _ => congrArg _ ?_
  rw [h.val he, show List.map _ (c.part _) = vs from t]
  refine summed_congr he fun e' o _ => k.elim (fun k => ?_) fun k => k ▸ rfl
  by_cases l : c.Open W us e'
  · exact congrArg (· * _) ((gate_one m l).trans (gate_one (fun u i => ⟨(List.mem_filter.1 i).2, sub i⟩) l).symm)
  · simp [k θ W n e' o l]
theorem covered_self : covered c.toGating us (zs ++ us) := List.all_eq_true.2 fun u m => decide_eq_true fun k =>
  List.any_eq_true.2 ⟨u, List.mem_append_right _ m, by simp [k, same]⟩
variable [Fact Sane] [Outline] [Stating] [Depth] [Shape] {H : Tabs 𝔽 → Tensors → Prop} {i : ℕ} {key name : String} {w : Atom.V} {bits : ℕ} {g : List Axes}
theorem some_of {α} {m : GV α} {x : Group} (h : Says (knows H []) m x.Met) : Says (knows H []) m (x.Some []) :=
  h.pull (Twin []) (fun _ _ _ => knows.twin) (fun _ W k => ⟨W, ⟨k.1, rfl⟩, fun c => ⟨W, ⟨k.1, rfl⟩, c⟩⟩) fun _ _ _ => id
theorem none_hold : (K.rules {}).Hold W := fun _ _ => ⟨nofun, nofun, nofun⟩
/-- The weight of this key is seen. -/
structure Seen (c : Scene) (i key) (w : Atom.V) (A : Axes) (us : List Label) : Prop where
  (bordered : Bordered w A) (sizes : c.Sizes A us) (sized : Sized A) (sees : Sees c w us us fun W => (leaf i key).val W)
  dead : ∀ θ W, c.N θ W → Small W ∧ ∀ e, Ok e → ¬c.Open W us e → (leaf i key).val W e = 0
theorem seen (h : Weighs c.N w name bits A ⟨.weight, 256 + i, key⟩ g) (k : spelt c.toGating [] (each (vars key)) A g us) (z : c.Sizes A us) : Seen c i key w A us :=
  ⟨h.bordered, z, (spelt_sized k z).1, h.sees _ _ _ k z, fun θ W n => ⟨(h.val θ W n).1, fun _ => h.dead _ _ _ k z n⟩⟩
variable (h : Seen c i key w A us) (G : Gates c.toGating (beneath i (item key).1) (vars key) us)
include h
theorem Seen.left {E} : Seen (c.and E) i key w A us := ⟨h.1, h.2, h.3, h.4.left, fun θ W n => h.5 θ W n.1⟩
theorem Seen.squares (p : Spans c.toGating K X vs) (sub : labelsOf c.toGating vs ⊆ us) : let ls := offOf (on' c.toGating vs) (us ++ us)
    Sees c (Tensor.summed.V (w * w) X) ls ls fun W => (Cutting.read [] K (.sums vs (leaf i key * leaf i key))).val W :=
  p.sees (h.sees.mul h.sees) (List.subset_append_of_subset_left _ sub) (.inl fun θ W n e he o =>
    mul_eq_zero_of_left ((h.dead θ W n).2 e he fun l => o (Gating.open_append.2 ⟨l, l⟩)) _)
theorem Seen.bound {β} {k : Unit → GV β} {R C most ls} (q : Room) (N : c.N = knows H []) (S : Sees c a ls zs f) (d : covered c.toGating ls (us.filter (· ∈ ls) ++ zs))
    (G : Gates c.toGating K q.axes ls s) (n : (limbsFor most).size = q.limbs) (val : ∀ θ W, c.N θ W → ∀ e, Ok e → (f W e : 𝔽) = (Cutting.read [] K q.a).val W e)
    (next : Adds c.N (k ()) R C) : Adds c.N ((up confinedTo.V A a) >>= fun y => StateT.lift (Format.notNegative.V y most) >>= k) R
      fun W => (Part.group { K, rooms := [q] }).Some [] W ∧ C W := .confined S h.sizes.within d fun t => .next (N ▸ some_of (N ▸ (Adds.spelled S t).congr fun θ W o => by
    simp +contextual only [Group.Met, Part.group, none_hold, List.map_singleton, List.forall_mem_singleton, G.met o, n, val θ W o, true_and])) next
include G
theorem Seen.range (n : c.N θ W) (t : let q := (item key).2; (-2 ^ 26 ≤ q.least ∧ q.least ≤ 0) ∧ 0 ≤ q.most ∧ q.most ≤ 2 ^ 26) :
    (ranged i key).Hold W ↔ (part i key 0).group.Met W := by
  show _ ↔ (Part.group (ite ..)).Met W; dsimp only at t; split; · exact (and_iff_left fun _ m => nomatch m).symm
  simp only [Group.Met, Part.group, none_hold, List.map_cons, List.forall_mem_cons, Gates.met (q := ⟨_, vars key, _, _⟩) G n, ranged, within_iff, List.map_nil,
    List.not_mem_nil, false_imp_iff, implies_true, and_true, true_and, ← forall_and]
  refine forall₂_congr fun e he => ?_
  have b := (between_iff (n := 4) (x := (leaf i key).val W e) (by omega) (t.1.2.trans t.2.1) (by omega)).trans (among_small ((h.dead θ W n).1 ..) (by omega) (by omega))
  simp only [Cutting.read_sub, Cutting.read_num, Ex.val_sub, Ex.val_num, Int.cast_sub]
  refine ⟨fun k _ => b.2 k, fun k => by_cases (b.1 <| k ·) fun o => ?_⟩
  rw [show W _ _ = 0 from (h.dead θ W n).2 e he o]; exact ⟨t.1.2, t.2.1⟩
theorem Seen.keep {v} (e : vars key = [v] ∧ us = [(v.name, 0), (v.name, 1)]) (s : (v, bare A) ∈ c.D) (x : c.among [(v, [])] (us ++ us) = [(v.name, 1)])
    (still : (c.ex (v.name, 1)).free = []) : Says c.N (StateT.lift (Format.rule.V (w - Tensor.fix.V w A 0)))
      (Part.group { K := beneath i (item key).1, core := { zero := [leaf i key - .leaf ⟨.weight, 256 + i, key⟩ [.num 0]] } }).Met := by
  have F := h.sees.fix v us (k := 0) s h.sized.1 (.inl h.sizes) (by simp [e.2]) (Nat.zero_le _) x (by simp [e.2])
  rw [show offOf [(v, [])] us = [] by simp [e.2, offOf]] at F
  have S := h.sees.sub F; rw [List.append_nil] at S
  refine (Adds.zero S (tight S (fun u m b _ => (bears_sub h.sees.fair F.fair).2 (.inl (h.bordered.bears.2 b))) h.sizes.within (by
    simpa [covered] using covered_self (c := c) (us := us) (zs := [])))).2.congr fun θ W n => ?_
  rw [Group.Met, and_iff_left nofun, Part.group, G.nil n rfl (by rw [leaf, e.1]; exact ⟨fun _ => id, fun _ => id⟩)]
  refine forall₃_congr fun η _ o => ?_
  have u : (v.name, 1) ∈ c.among [(v, [])] (us ++ us) := x ▸ .head _
  have : (c.ex (v.name, 1)).val W (update η v 0) = 1 := (Ex.val_free _ (by simp [still])).trans
    (o _ (by simp [e.2]) (of_decide_eq_true (List.mem_filter.1 (List.mem_dedup.1 u)).2).1)
  simp [Gating.gate, this, leaf, e.1, Cutting.read_leaf, Cutting.ex]
/-- Room for limbs ahead of the axes A. -/
def Limbed (Γ : Gating) (limb : Axis) (A : Axes) (vs : List Var) (us : List Label) : Prop := let v := Axis.limb limb.size; let L : Dict := (v, [limb]) :: on' Γ vs; let us' := (26, 0) :: us
  Γ.Sizes (adviceAxes limb A) us' ∧ ((L ⊆ Γ.D ∧ L.axes.Nodup ∧ (bare (adviceAxes limb A)).Perm L.axes ∧ us'.map (·.1, 0) ⊆ L.map (·.1.name, 0) ∧ L.map (·.1.name, 0) ⊆ us') ∧
    (on' Γ vs).map (·.1) = vs ∧ v ∉ vs ∧ Γ.among [(v, [])] ((26, 0) :: us') = [] ∧ offOf [(v, [])] us' = us : Bool)
omit h G in
theorem steady (N : c.N = knows H []) (θ W) (n : c.N θ W) : Based [] W ∧ ∀ U, Twin [] W U → c.N θ U := by rw [N] at *; exact ⟨n.1, fun _ => n.twin⟩
omit h G in
theorem dark_tight (S : Sees c a us zs f) (k : us ⊆ zs) : Tight c a us zs := fun _ _ _ _ _ _ _ => or_iff_not_imp_right.2 fun o u m => not_not.1 o u (k m)
theorem Seen.taps {β} {k : Unit → GV β} {R most} (N : c.N = knows H []) (l : Limbed c.toGating (limbsFor 32896) A (vars key) us) (t : 0 ≤ most ∧ most < 128 ^ 3)
    (p : Spans c.toGating (beneath i (item key).1) X (item key).2.line) (x : let vs := (item key).2.line; c.among (on' c.toGating vs) us = [] ∧ labelsOf c.toGating vs = [])
    (G' : Gates c.toGating (beneath i (item key).1) (item key).2.lines (offOf (on' c.toGating (item key).2.line) us)) (next : ∀ N : Knows, Adds N (k ()) R fun _ => True) :
    Adds c.N (StateT.lift (Format.number.V A 32896) >>= fun z => StateT.lift (Format.rule.V (z * z - w * w)) >>= fun _ =>
      StateT.lift (Format.between.V (Tensor.summed.V z X) 0 most (most - 0)) >>= k) R ((taps i key most).group.Some []) := by
  obtain ⟨⟨s, d, ax, m⟩, e, o, u, v⟩ := of_decide_eq_true l.2
  refine (Adds.cells (m := 3) ⟨.cell, 256 + i, key ++ "/limbs0"⟩ [] _ _ nofun rfl (by simp) (fun _ _ t _ => t) (fun _ _ t => t.1.small) (steady N) h.sized rfl s d ax l.1 m ⟨rfl, e.symm ▸ o⟩ u v
    (C := (Super.taps i key most).rest.Met) fun z Y Z => ?_).congr fun θ W n => exists_congr fun U => and_congr_right' (e.symm ▸ Part.met_iff (p := Super.taps i key most) rfl)
  rw [e] at Z; have S := (Z.mul Z).sub (h.left.sees.mul h.left.sees)
  refine ((Adds.zero S (dark_tight S (by simp [List.subset_def]))).2.next ((Adds.among (Spans.sees (c := c.and Y) (x := sizesOf i key) p (Z.congr (by simp [sizesOf, Cutting.read_leaf, Cutting.ex]))
      (by simp [Scene.and, x.2]) (.inr (x.1.trans x.2.symm))) (covered_self (zs := [])) ⟨le_rfl, t.1⟩).next (next _))).congr fun θ U ⟨n', _⟩ => ?_
  have fr : (sizesOf i key).free = vars key ++ (vars key ++ (vars key ++ [])) ∧ (leaf i key).free = vars key := by
    have (n : Nm) (l : List KL.Spec.Ix) : (KL.Spec.Ex.leaf n (l ++ each (vars key))).free = (KL.Spec.Ex.leaf n l).free ++ vars key := by simp [Ex.free, each, List.flatMap_map]
    exact have k := this ⟨.cell, 0, key⟩ []; ⟨congrArg₂ _ k (congrArg₂ _ k (congrArg₂ _ k rfl)), k⟩
  rw [Group.Met, Super.taps, Part.rest, Part.group, G.nil n' rfl (by
    show (sizesOf i key).free ++ (sizesOf i key).free ++ ([] ++ ((leaf i key).free ++ (leaf i key).free)) ⊆ _ ∧ _ ⊆ (sizesOf i key).free ++ _ ++ _; simp [fr])]
  simp only [List.map_cons, List.forall_mem_cons, Gates.met (q := ⟨_, (item key).2.lines, _, _⟩) G' n', Gating.open_append, and_self, and_true, List.map_nil, List.not_mem_nil,
    false_imp_iff, implies_true, ← forall_and, ← between_iff (n := 3) (by simpa using t.2) t.1 (by omega)]
  simp [Scene.and, sizesOf, leaf, Cutting.read_leaf, Cutting.ex]
omit h G in
theorem floor {β} {k : Unit → GV β} {R y} (N : c.N = knows H []) (h : Seen c i "floor" w A us) (h' : Seen c i "skip" y A us) (e : vars "floor" = [group, head])
    (G : Gates c.toGating (beneath i "state_space") [group, head] us) (l : Limbed c.toGating (Model.axis "limb4" 4) A [group, head] us) (next : ∀ N : Knows, Adds N (k ()) R fun _ => True) :
    let limb := Model.axis "limb4" 4
    Adds c.N (StateT.lift (Format.limbs.V limb A 1) >>= fun z => (up numbers.V [limb] [1, 2, 4, 8]) >>= fun x : Atom.V =>
      StateT.lift (Format.rule.V (w - Tensor.summed.V (x * z) [limb])) >>= fun _ =>
      let most := (List.range 4).foldl (fun x i => x * (1 + ↑(2 ^ 2 ^ i - 1 : ℕ) * Tensor.fix.V z [limb] i)) 1 * 32735
      forIn [most + y, most - y] PUnit.unit (fun room _ => (up confinedTo.V A room) >>= fun y => StateT.lift (Format.notNegative.V y (2 ^ 25)) >>= fun _ =>
        pure (.yield ⟨⟩)) >>= k) R ((floors i).group.Some []) := by
  obtain ⟨⟨s, d, ax, m⟩, t, o, u, v⟩ := of_decide_eq_true l.2
  have b : Bare [Model.axis "limb4" 4] := List.forall_mem_singleton.2 ⟨rfl, rfl⟩
  refine (Adds.cell ⟨.cell, 256 + i, "floor/limbs0"⟩ [] _ _ nofun rfl (by simp) (fun _ _ t _ => t) (fun _ _ t => t.1.small) (steady N) ⟨fitted_append.2 ⟨b.sized.1, h.sized.1⟩, List.forall_mem_cons.2 ⟨rfl, h.sized.2⟩⟩
    (by norm_num) s d ax l.1 m (C := (floors i).rest.Met) fun z Y Z => .made (makes_numbers' b) fun x X => ?_).congr
      fun θ W n => exists_congr fun U => and_congr_right' (by rw [List.map_cons, t]; exact Part.met_iff (p := floors i) rfl)
  rw [List.map_cons, t] at Z
  have S := h.left.sees.sub (v ▸ sees_limbs (worth := (2 ^ ·)) Z X.1 (s (.head _)) ⟨rfl, o⟩ u)
  have F j (le : j ≤ 3) := v ▸ Z.fix (A := [Model.axis "limb4" 4]) (Axis.limb 4) _ (k := j) (s (.head _)) b.sized.1 (.inr ⟨b.unmasked, rfl⟩) (by simp) le u nofun
  have one j le (k : ℕ) := (Sees.ofNat (k := 1)).add ((Sees.natCast (k := k)).mul (F j le))
  have M := (((((Sees.ofNat (k := 1)).mul (one 0 (by omega) 1)).mul (one 1 (by omega) 3)).mul (one 2 (by omega) 15)).mul (one 3 (by omega) 255)).mul (Sees.ofNat (k := 32735))
  have d {ls zs : List Label} (k : ls ⊆ us) : covered c.toGating ls (us.filter (· ∈ ls) ++ zs) := List.all_eq_true.2 fun u m => decide_eq_true fun j =>
      List.any_eq_true.2 ⟨u, List.mem_append_left _ (List.mem_filter.2 ⟨k m, decide_eq_true m⟩), by simp [j, same]⟩
  simp only [List.forIn_cons, List.forIn_nil, bind_assoc, pure_bind]
  refine ((Adds.zero S (dark_tight S (by simp [List.subset_def]))).2.next (.confined (M.add h'.left.sees) h.sizes.within (d (by simp)) fun t => (Adds.spelled (M.add h'.left.sees) t).next
      (.confined (M.sub h'.left.sees) h.sizes.within (d (by simp)) fun t => (Adds.spelled (M.sub h'.left.sees) t).next (next _)))).congr fun θ U ⟨n', _⟩ => ?_
  rw [Group.Met, floors, Part.rest, Part.group, G.nil n' rfl (by rw [leaf, e]; exact ⟨by show [group, head, group, head, group, head, group, head, group, head] ⊆ _; simp, List.subset_append_left ..⟩)]
  simp only [List.map_cons, List.forall_mem_cons, Gates.met (q := ⟨_, [group, head], _, _⟩) G n', Gating.open_append, and_self, and_true, List.map_nil, List.not_mem_nil,
    false_imp_iff, implies_true, List.nil_append, List.append_nil, show (limbsFor (2 ^ 25)).size = 4 by decide +kernel]
  simp [Scene.and, leaf, Cutting.read_leaf, Cutting.ex, MambaRules.floorBit, MambaRules.heads, Gating.gate, mul_comm (32735 : 𝔽), KL.Nemotron.cell, Model.axis]
end Readable.Menu.Said.Super
