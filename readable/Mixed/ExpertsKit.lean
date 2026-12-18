-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- What the half with several experts declares, and steps for its proofs. -/
import Dyadic.Experts
import Dyadic.Firm
import Mixed.ExpertsShape
import Mixed.Groups
import Mixed.Homed
import Mixed.Twins.Experts
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.ambiguousOpen false
namespace Readable.Direct.Dy
open KL KL.Spec KL.Bf16 Model Readable.Model Readable.Bfloat Bfloat Readable.Mixed Function
open KL.Bf16.Mix (Experts)
open Nemotron (tok each)
variable [M : Mixed] (i : ℕ) (z : Spec.Dy)
local notation "Z" => M.frame
local notation "E" => several
def rankSites : List (Bool × Bf16.Site × Spec.Dy) := [(true, Experts.scores E batch i, Experts.scoreSum E Z batch i z),
  (true, Experts.ranks E batch i, Experts.rankSum E batch i), (true, Experts.shares batch i, Experts.shareSum E batch i)]
def latentSum : Spec.Dy := times Z i (Experts.given Z batch i z "latent_gain") "latent_in" (each [Experts.entry E])
def sharedSum : Spec.Dy := times Z i (Experts.given Z batch i z "shared_gain") "shared_up" (Experts.fellows E)
def neuronSites : List (Bool × Bf16.Site × Spec.Dy) := [(true, Experts.rows E batch i, latentSum i z), (false, Experts.commons E batch i, sharedSum i z),
  (false, Experts.squares E batch i, Experts.riseSum E batch i), (true, Experts.totals E batch i, Experts.totalSum E batch i)]
/-- The sites, with their sums. -/
def manySites := rankSites i z ++ neuronSites i z
def rankNames : List Nm := ["sigmoids", "ranks", "shares"].map (⟨.cell, i, ·⟩) ++ wordNames (Experts.rankWords batch i) ++
  wordNames (Experts.pickWords E batch i) ++ [⟨.cell, i, "picks"⟩, ⟨.long, i, "live/bit"⟩] ++ (rankSites i 0).flatMap (siteNames ·.2.1)
def manyNames : List Nm := ["latent", "gathered"].map (⟨.cell, i, ·⟩) ++ rankNames i ++ siteNames (Experts.rows E batch i) ++
  ([Experts.commons E batch i, Experts.squares E batch i].flatMap fun s => s.table.table :: siteNames s) ++
  siteNames (Experts.totals E batch i) ++ [⟨.long, i, "lift/short"⟩]
/-- The grids of live and lift. -/
def Lively (W : Spec.World) : Prop := ∀ e, Ok e →
  Bf16.Grid 0 ((weights i "live" (each [Experts.turn])).val W e) ∧ Bf16.Grid 70 ((weights i "lift" (each [Experts.inch])).val W e)
abbrev Pooled (W : Spec.World) : Prop := Based (longData Z batch ++ Experts.longs E Z batch) W ∧ Based (Experts.data E) W ∧ Lively i W
abbrev pickDict : Dict := (Experts.pick E, [pick]) :: tokDict
abbrev latentDict : Dict := (Experts.entry E, latent) :: tokDict
abbrev fellowDict : Dict := [(Experts.band E, sharedNeurons.take 3), (Experts.inch, sharedNeurons.drop 3)]
abbrev pickedDict : Dict := (Experts.neuron E, pickedNeurons) :: pickDict
abbrev heldBy : Var × Axes := (Experts.member E, [owner, Mixed.member])
macro "valued" : tactic => `(tactic| (simp only [Dy.val_sub, Dy.val_add, Dy.val_mul, Dy.val_one, Dy.val_two, Dy.val_whole, Dy.val_ofNat, Dy.val_zero,
  Nat.cast_one, Nat.cast_ofNat] <;> try rfl))
variable [Setting] [Booked] [S : Short] [Manifold]
def Ranks (x : Both) : Prop := (∀ R ∈ (Experts.rules E Z batch i z).take 6 ++ [exactly (Experts.ranking E batch i)], R.Hold x.W) ∧
  (x.honest → Firms (rankSites i z) x.W)
def Gathers (x : Both) : Prop := (∀ R ∈ Experts.rules E Z batch i z, R.Hold x.W) ∧ (x.honest → Firms (manySites i z) x.W)
variable {i z} {name : String} {n : Normed.V}
section
variable {β : Type} {H R : Known} {C : β → Prop} {names : List Nm} {post : β → Known} {D : Dict} {g : List Axes} {A : Axes}
theorem Equals.over {x a} (F : Dict) {vs} {z : Spec.Dy} (h : Equals x (F ++ D) a (z.val x.W)) {us l} [Listed (F ++ D) us l]
    (p : A.Perm F.axes := by simp [Dict.axes]) (V : us.Nodup ∧ (l.map stem).Nodup := by decide +kernel) (e : vs = F.map (·.1) := by rfl) :
    Equals x D (Tensor.summed.V a A) ((z.sums vs).val x.W) := e ▸ h.sums F (Dict.valid _ V) p
theorem Equals.along {x a v} {z : Spec.Dy} (h : Equals x ((v, A) :: D) a (z.val x.W)) {us l} [Listed ((v, A) :: D) us l]
    (V : us.Nodup ∧ (l.map stem).Nodup := by decide +kernel) : Equals x D (Tensor.summed.V a A) ((z.sum v).val x.W) :=
  Equals.sums [(v, A)] h (Dict.valid ((v, A) :: D) V) (by simp [Dict.axes])
/-- A table with one site, on tokens and the axes A. -/
theorem Yields.site (s : Bf16.Site) {hashed fill slots l} {j : List Site.V → XV β} [Names (card :: [] ++ tokens.tail ++ A) l] (V : D.Valid)
    (p : Spells D s.table.ixs g) (k : ∀ y, Sited D g (card :: [] ++ tokens.tail ++ A) hashed s y → y.table.table.name = name →
      Yields (fun x => H x ∧ Spread x s.table.table g y.table) (j [y]) C names R post)
    (a : g.flatten.Perm (card :: [] ++ tokens.tail ++ A) := by exact .of_eq rfl) (n : (l.map stem).Nodup := by decide +kernel)
    (h : s.first = 0 ∧ s.width = s.entry.width ∧ s.entry ∈ Bf16.entries := by exact ⟨rfl, Nat.zero_add _, by listed⟩) :
    Yields H (siteTable.V name [s.entry] A hashed [] tokens.tail fill slots >>= j) C (s.table.table :: names)
      (fun x => s.laid.Hold x.W ∧ R x) post := by
  refine .mono (.bind (.siteTable' [s] s.table V p (covers_of a n) (fun v m => Names.bare (A := card :: [] ++ tokens.tail ++ A) v (.tail _ m)) nofun
    ⟨by simp [h.1, starts], fun _ => rfl, by simp [h.2]⟩) (fun _ _ => trivial) (R' := R) ?_) .rfl fun x _ => by simp
  rintro _ ⟨_ | ⟨u, ⟨⟩⟩, a⟩
  exact Declares.mono (k _ u (a _ (.head _))) fun _ _ q => ⟨q.1, q.2.1, q.2.2.mono (fun x m => ⟨m.1, m.2 _ (.head _)⟩) .rfl (fun _ _ => .rfl) fun _ => id⟩
/-- A weight of the layer, on the variables vs. -/
theorem Yields.weigh (key : String) (D : Dict) {ixs} {j : Tensor.V → XV β} (b : ∀ q ∈ manyGroups, Booked.float s!"{name}/{q.1}" ⟨.long, i, q.1⟩ q.2)
    (p : Spells D ixs g) (k : ∀ w : Tensor.V, w.axes = g.flatten → Yields (fun x => H x ∧ Equals x D w ((weights i key ixs).val x.W)) (j w) C names R post)
    (m : (key, g) ∈ manyGroups := by simp [manyGroups]) : Yields H (read.V name key >>= j) C names R post :=
  .reading (b _ m) fun _ _ e => Declares.mono (k _ e) fun _ _ q =>
    ⟨q.1, q.2.1, q.2.2.mono (fun x m => ⟨m.1, m.2.equals p⟩) .rfl (fun _ _ => .rfl) fun _ => id⟩
theorem Yields.squared (s : Bf16.Site) {key l S'} [Names (card :: [] ++ tokens.tail ++ A) l] (V : D.Valid) (p : Spells D s.table.ixs g) (z : Spec.Dy)
    (point : z.point ≤ s.entry.point) (k : ∀ x, H x → Equals x D S' (z.val x.W))
    (a : g.flatten.Perm (card :: [] ++ tokens.tail ++ A) := by exact .of_eq rfl) (n : (l.map stem).Nodup := by decide +kernel)
    (h : s.first = 0 ∧ s.width = s.entry.width ∧ s.entry ∈ Bf16.entries := by exact ⟨rfl, Nat.zero_add _, by listed⟩) (v : s.entry.shape = .square := by rfl) :
    Yields H (Mixed.squared.V name key s.entry A S') (fun _ => True) (s.table.table :: siteNames s) (fun x => s.laid.Hold x.W ∧ Summed false s z x)
      fun y x => Equals x D y (s.value.val x.W) ∧ Homed s!"{name}/{key}" s x := by
  unfold Mixed.squared.V
  exact .mono (.site s V p (fun y u e => .closeAfter (.bind (.equals' u z point none nofun fun x m => ⟨m.2, k x m.1, .none⟩) (fun _ => id) fun _ _ =>
    .pure trivial fun x m => ⟨(m.2.1.1 (by simp [Bf16.Site.roles, v])).equals p, u.homed e m.2.2 m.1.2⟩)) a n h) (by simp [siteNames]) (by simp)
end
theorem summed_iff {l : List (Bool × Bf16.Site × Spec.Dy)} {x : Both} : (∀ q ∈ l, q.2.1.laid.Hold x.W ∧ Summed q.1 q.2.1 q.2.2 x) ↔
    (∀ q ∈ l, (q.2.1.rules q.2.2).Hold x.W) ∧ (x.honest → Firms l x.W) := by
  simp only [rules_iff, Summed, Firms]
  exact ⟨fun h => ⟨fun q m => ⟨(h q m).1, (h q m).2.1⟩, fun o q m => (h q m).2.2 o⟩, fun h q m => ⟨(h.1 q m).1, (h.1 q m).2, fun o => h.2 o q m⟩⟩
end Readable.Direct.Dy
