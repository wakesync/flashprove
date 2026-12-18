-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Lines under a gauge, in the families ints and wide. -/
import Direct.ClassReach
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2000000
namespace Readable.Menu.Said
open Direct Direct.Once Finset Function Model KL.Spec Scope
open KL (Var Env Ok)
open KL.Menu (Depth)
open KL.Nemotron (each)
open KL.Ints (is gaugeAxis gaugeFine gaugeFinest pB cB pI cI)
open KL.Llama (pA cA member)
local notation "𝔽" => Direct.F
variable [Setting] [Outline] [Stating] [Depth] {H} {b : Bool} {i : ℕ} {key : String} {weight} {N : Knows} [Fact Sane] [Menu.Reach] [Hybrid.Bounds] {c} (r : Ready H weight c)
  (lt : i < KL.Menu.layers)
include r lt in
theorem says_lines (near : b → Depth.far = false) (m : key ∈ kinKeys b) :
    Says (knows H (blockData b)) (lines.V (blockScope weight b i) key (weight s!"{s!"layer{i}"}/{kin b}/{key}")) fun W =>
      (rangeItem b (i + 1) key).Holds W ∧ (key ∈ gaugedKeys → (gaugeOf b (i + 1) key).Some (blockData b) W) := by
  refine (says_range r lt (fun _ _ => id) m).next ?_
  simp only [List.forIn_cons, List.forIn_nil]
  by_cases g : key ∈ gaugedKeys; swap
  · have : without "routed_" key ∉ ["q", "k", "v"] ∧ without "routed_" key ∉ ["gate", "up"] := by clear * - m g; revert key; cases b <;> decide +kernel
    simp only [this, g, if_false, pure_bind, false_imp_iff]; exact .pure trivial
  simp only [g, true_imp_iff]
  let G := gaugeOf b (i + 1) key; let n : Nm := ⟨.cell, i + 1, lead b ++ key ++ "/root"⟩; let x := nth G.asks 0
  let K := if key ∈ ["q", "k", "v"] then gaugeFinest else gaugeFine; let vs := lineVars b key ++ [gaugeAxis K.length, ⟨8191, 6⟩]; let ixs := (each vs).map (cut b).ix
  let rest := match G.core.zero with | [.add _ x] => x | _ => 0
  have s : (G.core.zero, G.core.bits) = ([.add (.leaf ⟨.cell, i + 1, lead b ++ key ++ "/ints_gauge"⟩ ixs) rest], []) ∧ (x.a :: x.gates).all (·.names.all (·.key ≠ n.key)) ∧
      (key ∉ ["q", "k"] → G.core.within = [] ∧ G.asks.tail = []) := by
    fin_cases g <;> cases b <;> exact ⟨by evident, by evident, by first | exact (absurd (by decide) ·) | exact fun _ => ⟨by evident, by evident⟩⟩
  refine .group G s.1 (coherent_block b) (n := n) (C := fun W => x.Met W ∧ (key ∈ ["q", "k"] → ∃ U, But _ n W U ∧ (∀ q ∈ G.core.within, Item.Holds q U) ∧ ∀ q ∈ G.asks.tail, q.Met U) ∧ True)
    (by fin_cases g <;> cases b <;> evident) (by fin_cases g <;> cases b <;> evident) (fun N k => ?_) (fun W v ⟨a, o, _⟩ => ?_)
    fun W v a o => ⟨o _ (.head _), fun _ => ⟨W, ⟨⟨v, rfl⟩, fun _ _ => rfl⟩, a, fun q m => o q (.tail _ m)⟩, trivial⟩
  swap
  · by_cases q : key ∈ ["q", "k"]
    · obtain ⟨U, u, y, z⟩ := o q; exact ⟨U, u, y, List.forall_mem_cons.2 ⟨u.met s.2.1 a, z⟩⟩
    · exact ⟨W, ⟨⟨v, rfl⟩, fun _ _ => rfl⟩, (s.2.2 q).1 ▸ nofun, List.forall_mem_cons.2 ⟨a, fun _ m => nomatch (s.2.2 q).2 ▸ (show _ ∈ G.asks.tail from m)⟩⟩
  have h θ W o := (k θ W o).1.1
  obtain ⟨_, w, -⟩ := r.weighs lt m h; obtain ⟨⟨u, v⟩, -⟩ := r.seated lt h key m
  let c' := r.at lt h key
  have p : Placed c' .. := block_placed _ _ _ _ near; have X := Weighs.sees (c := c') _ _ _ w u v
  have reach m y := says_reach (y := y) r lt h near m w.bordered.2.1 fun θ W o => (k θ W o).2
  let A := laidOf b key i; let feature := (A.drop (A.length - 7)).head!
  generalize weight _ = a at *
  have e : (Atom.sized.V a).splitAt (a.axes.length - channels.length - 1) = (A.take (A.length - 7), feature :: channels) := by
    rw [w.bordered.2.1, w.bordered.1.1]; obtain ⟨_, _, _, rfl, -⟩ := r.sizes; fin_cases g <;> cases b <;> evident
  let T := KL.Spec.Ex.upTo K.length fun a => is (gaugeAxis K.length) a * .upTo K.length fun j => .num ((K.getD a []).getD j 0) * is (if K.length = 3 then KL.Ints.three else KL.Ints.two) j
  let us := labelled b key vs; let os := labelled b key (lineVars b key); let pad := padOf b key; let cell := KL.Ints.held (i + 1) (lead b ++ key ++ "/ints_gauge") ixs
  show Says c'.N _ _
  rw [e]; obtain ⟨a₁, a₂, a₃, rfl, -⟩ := r.sizes; let _ := outlined a₁ a₂ a₃
  fin_cases g <;> cases b <;> (
    first | rw [if_pos (by decide +kernel), if_neg (c := without _ _ ∈ _) (by decide +kernel)] | rw [if_neg (by decide +kernel), if_pos (c := without _ _ ∈ _) (by decide +kernel)]
    simp only [bind_assoc, pure_bind, ite_bind]
    table z; as z (List.getD _ · 0) T
    apply Adds.stored (c := c') (us' := us) pad ixs; seen; evident; evident; evident; intro y ax Y
    replace Y : Sees c' y us us fun W => cell.val W := Y.congr fun θ W o e he l => by
      have d := (k θ W o).1.2 e he; revert d; apply l.elim; value
      simp only [List.forall_mem_cons, Gating.gate, List.map, List.prod_nil, summed]; spell_out; intro l d
      simp [KL.Spec.Ex.val, update_apply, KL.Aff.val, KL.volume, KL.tops, sum_range_succ, -mul_ite, -ite_mul] at l d ⊢
      simp only [l] at d; push_cast at d; linear_combination -d
    word t; apply Adds.confined (os := os) (c := c'); seen; exact Gating.Sizes.within (by evident); evident; intro tight
    apply Adds.next; apply Adds.notNegative (t := tight); seen; evident; answer; focus (agree; done)
    refine .when (fun m => ?_) (.pure trivial); first | exact absurd m (by decide) | exact reach m y ax Y)
end Readable.Menu.Said
