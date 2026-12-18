-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The value of the scan (KL.Bf16.Mix.Scan.scanOf), and names for its factors. -/
import Mixed.Twins.Scan
import Mixed.Lags
set_option linter.unusedSectionVars false
noncomputable section
namespace Readable.Direct.Dy
section
open List TermOf Mixed
variable [Setting] {a : Tensor.V} {A : Axes}
theorem makes_store {s : Scan.V} {name} (b : Bare A) :
    Makes (Scan.store.V s name a A) fun y => (∀ x ∈ Scan.all.V s, x.Good) → ∀ θ f, Has a θ f → Has y θ f := by
  refine .bind (makes_stored b) fun y h => .pure fun G θ f k => h.2.2 θ f ?_
  refine Has.intro k.1.axes (forall_mem_append.2 ⟨k.1.within, forall_mem_singleton.2 ⟨⟨⟨by simp, forall_mem_map.2 fun x m => ?_⟩,
    forall_mem_map.2 fun x m => ?_⟩, fun v m z => ?_⟩⟩) (Subset.refl _) fun η r => ?_
  · rw [(G x m).sized, axes_named (G x m).axes.2.1]
    exact ⟨by simp [sizes, Function.comp_def], forall_mem_map.2 fun v i => ((G x m).axes.2.1 v i).2⟩
  · rw [(G x m).sized]; exact (good_atom.1 ((Has.self (θ := θ) (G x m)).named (G x m).axes fun _ i _ => i).1).1
  · obtain ⟨_, i, j⟩ := mem_vars.1 m; obtain ⟨x, -, rfl⟩ := mem_map.1 i; obtain ⟨w, -, rfl⟩ := mem_map.1 j; cases z
  · rw [map_append, sum_append, ← k.sum r]; simp [closed, show ∀ fs, body ⟨0, fs⟩ θ = fun _ => 0 from fun _ => funext fun _ => by simp [body], sumOn_zero]
end
open KL KL.Spec Finset Function Readable.Model Model Readable.Bfloat Bfloat Readable.Mixed Mixed
open Bf16.Mix (Scan)
open Nemotron (tok each Axis.keyspan Axis.key)
variable [Setting] {x : Both} {D : Dict}
/-- The values of a tensor get a name. -/
theorem Yields.naming [Booked] {β H C names R post n ixs g k a} {u : XV β} (V : D.Valid) (p : Spells D ixs g) (laid : g.flatten.Perm D.axes) (z : Spec.Dy)
    (point : z.point ≤ k) (s : ∀ x, H x → Equals x D a (z.val x.W)) (h : Yields (fun x => H x ∧ x.Nil (.leaf n ixs k - z)) u C names R post)
    (kind : n.kind = .long := by rfl) : Yields H u C (n :: names) (fun x => x.Nil (.leaf n ixs k - z) ∧ R x) post := by
  let φ θ (η : Place) := a.rat θ fun v => if v ∈ D.axes then η v else 0
  have val x (m : H x) η e (u : Match D η e) : φ x.θ η = z.val x.W e := (s x m).2 _ e ⟨fun v w => by show ite .. < _; split; exacts [u.range v w, w], u.ok,
    fun q i => (u.same q i).imp_left (·.trans (index_congr fun v j => (if_pos (List.mem_flatMap.2 ⟨q, i, j⟩)).symm))⟩
  have P : Proper D.axes := ⟨V.nodup, V.bare, fun v m => let ⟨q, i, j⟩ := List.mem_flatMap.1 m
    pos_of_volume (by rw [V.size q i]; omega) v j⟩
  refine Declares.note (.long φ n g k D.axes) (fun _ _ _ => ⟨⟨⟨P, fun θ η ξ e => congrArg (a.rat θ) (funext fun v => ite_congr rfl (e v) fun _ => rfl)⟩, rfl⟩,
    rfl, rfl, rfl, rfl⟩) <| Declares.mono h fun _ _ q => ⟨q.1, List.forall_mem_cons.2 ⟨trivial, q.2.1⟩, .long V p
      ⟨laid.nodup_iff.2 V.nodup, laid.subset, fun _ m _ => laid.symm.subset m⟩ z val (fun _ _ _ _ => grid_of_point point ..)
      (q.2.2.mono (fun x m => ⟨m.1, fun e o => ?_⟩) .rfl (by simp) fun _ => id) kind⟩
  obtain ⟨η, u⟩ := V.place o
  rw [Dy.val_sub, Dy.val_leaf, p η e u, ← m.2 η u.range, val x m.1 η e u, sub_self]
theorem Equals.named {a n z : _} (h : Equals x D a (Spec.Dy.val x.W · z)) (k : x.Nil (n - z)) : Equals x D a (n.val x.W) :=
  h.congr fun _ e m => (sub_eq_zero.1 ((Dy.val_sub ..).symm.trans (k e m.ok))).symm
variable [M : Mixed] [S : Short] [T : Spanned] [K : Scans] {i : ℕ}
abbrev onX : Dict := [(scan.group, [group]), (scan.member, members), (Scan.lane64, headChannels)]
abbrev onState : Dict := [(scan.group, [group]), (Scan.states, Mixed.states)]
abbrev onBC : Dict := (Scan.which, [either]) :: onState
abbrev groupDict : Dict := (scan.group, [group]) :: tokDict
abbrev floorDict : Dict := (Scan.which, [either]) :: groupDict
theorem Equals.scanOf {s : Scan.V} {query window key : Spec.Dy} {unit : ℕ → Spec.Dy}
    (hx : Equals x (onX ++ tokDict) s.x ((scan.xs batch i).value.val x.W))
    (bc : Equals x (onBC ++ tokDict) s.bc (((scan.lows batch i).part "size").val x.W))
    (q : Equals x headDict s.query ((query * .two (-19)).val x.W)) (o : Equals x headDict s.octave ((key * .two (-40)).val x.W))
    (u : ∀ c ≤ 1, Equals x groupDict (Tensor.fix.V s.unit [either] c) ((unit c).val x.W))
    (w : Equals x (keyDict ++ headDict) s.windows (window.val x.W))
    (skip : Equals x headDict s.skip ((Bf16.weights i "scan_skip" (each scan.heads') * Scan.down.out.on (scan.steps batch i) * .two (-14)).val x.W)) :
    Equals x (onX ++ tokDict) (Scan.y.V s) ((scan.scanOf batch i query unit window key).val x.W) := by
  have side c (le : c ≤ 1) : Equals x (onState ++ tokDict) (Tensor.fix.V s.bc [either] c) ((scan.sideEx batch i c).val x.W) :=
    (bc.fix _ (Dict.valid (onBC ++ tokDict)) le).congr fun _ _ _ => by
      simp [Scan.sideEx, Bf16.Site.part, Dy.val_leaf, Scan.lows, Bf16.site, Scan.sides, Nemotron.row, update_of_ne, Batch.card, Batch.slot, Batch.span, Spec.pos, Scan.which]
  have a := Equals.earlier (E := [(scan.group, [group]), (scan.member, members)]) (z := key * .two (-40) * unit 0)
    ((o.mul ((u 0 zero_le_one).mono (by amid))).congr fun _ _ _ => by simp) (Dict.valid _)
  have b := Equals.sum Scan.states (A := Mixed.states) (D := keyDict ++ groupDict) (((side 1 le_rfl).mono (by amid)).mul
    ((Equals.earlier (side 0 zero_le_one) (Dict.valid _)).mono (by amid))) (Dict.valid _)
  have c := Equals.sums keyDict (D := onX ++ tokDict) (z := window * Scan.ofKey batch (key * .two (-40) * unit 0) *
    .sum Scan.states (scan.sideEx batch i 1 * Scan.ofKey batch (scan.sideEx batch i 0)) * Scan.ofKey batch (scan.xs batch i).value)
    (((((w.mono (by amid)).mul (a.mono (by amid))).mul (b.mono (by amid))).mul (Equals.earlier hx (Dict.valid _))).congr fun _ _ _ => by simp)
    (Dict.valid _) (A := keys) .rfl
  exact (((((q.mono (by amid)).mul ((u 1 le_rfl).mono (by amid))).mul c).add ((skip.mono (by amid)).mul hx))).congr fun _ _ _ => by
    simp only [Scan.scanOf, Dy.val_add, Dy.val_mul]; rfl
end Readable.Direct.Dy
