-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Steps on O in a row: from a first state on, the present claim leads to a goal. -/
import Direct.Sheet
set_option linter.unusedSectionVars false
noncomputable section
namespace Readable.Direct
variable [Setting] {μ μ₁ : Meanings} {o o₁ : Oracles.V} {s s₁ s₂ : State} {G G' : Prop} {r r' : F} {β : Type} {m : StateT Oracles.V V β}
structure Leads (μ : Meanings) (o : Oracles.V) (s : State) (G : Prop) (μ₁ : Meanings) (o₁ : Oracles.V) (s₁ : State) (r : F) : Prop where
  (later : o.Later μ s μ₁ o₁ s₁) (fine : o₁.Fine μ₁ s₁) (goal : o₁.Holds μ₁ s₁ r → G)
namespace Leads
theorem start (h : o.Fine μ s) (r) : Leads μ o s (o.Holds μ s r) μ o s r := ⟨later_refl, h, id⟩
variable (h : Leads μ o s G μ₁ o₁ s₁ r)
include h
theorem state : s₁.Fine := h.fine.state.1
theorem congr (e : r' = r) : Leads μ o s G μ₁ o₁ s₁ r' := e ▸ h
theorem use {taken left facts gained Q} (a : Spec m μ₁ o₁ s₁ taken left facts gained) (g : ∀ b μ₂ o₂ s₂,
    Leads μ o s (G ∧ gained b μ₂) μ₂ o₂ s₂ (r - taken + left b μ₂) → o₁.Later μ₁ s₁ μ₂ o₂ s₂ → facts b μ₂ o₂ s₂ → Q b (o₂, s₂)) : wp m (o₁, s₁) Q :=
  wp_mono (a (r - taken) h.fine) fun b _ ⟨_, l, f, d, e⟩ =>
    g b _ _ _ ⟨later_trans h.later l, f, fun k => (e k).imp_left fun k => h.goal (by simpa using k)⟩ l d
theorem pass {facts Q} (a : Spec m μ₁ o₁ s₁ 0 0 facts) (g : ∀ b μ₂ o₂ s₂,
    Leads μ o s G μ₂ o₂ s₂ r → o₁.Later μ₁ s₁ μ₂ o₂ s₂ → facts b μ₂ o₂ s₂ → Q b (o₂, s₂)) : wp m (o₁, s₁) Q :=
  h.use a fun b _ _ _ k => g b _ _ _ ⟨k.1, k.2, fun x => (k.3 (by simpa using x)).1⟩
theorem gains {δ} (g : Gains s₁ s₂ δ) : Leads μ o s G μ₁ o₁ s₂ (r - δ μ₁) :=
  ⟨later_trans h.later (fine_gains h.fine g).2, (fine_gains h.fine g).1, fun k => h.goal
    ⟨by linear_combination k.1 - g.worth μ₁, { k.2 with bounded := fun z m a => k.2.bounded z m (g.keeps _ a) }⟩⟩
theorem luck (g : s₁.worth μ₁ + o₁.worth μ₁ + r' = 0 → s₁.worth μ₁ + o₁.worth μ₁ + r = 0 ∧ G') : Leads μ o s (G ∧ G') μ₁ o₁ s₁ r' :=
  ⟨h.1, h.2, fun k => ⟨h.goal ⟨(g k.1).1, k.2⟩, (g k.1).2⟩⟩
end Leads
theorem key_later {sheet : Sheet} {y} (h : o.Later μ s μ₁ o₁ s₁) (m : y ∈ o.sheets[sheet.number]?) : key o₁ sheet = key o sheet := by
  obtain ⟨y', m', e, -⟩ := h.sheets _ y m
  simp [key, getElem!_def, Option.mem_def.1 m, Option.mem_def.1 m', e]
theorem SecretV.Picks.lin {x : SecretV} (h : x.Picks) : Lin x.entry := by
  obtain ⟨ι, e⟩ := h; rw [show x.entry = fun y l => y (ι l) from funext₂ e]; exact ⟨fun _ _ => rfl, fun _ _ => rfl⟩
theorem SecretV.Picks.square {x : SecretV} (h : x.Picks) (l) : x.at μ 2 l = x.at μ 1 l ^ 2 := by
  obtain ⟨ι, e⟩ := h; simp [SecretV.at, e]
theorem SecretV.Stops.each {x : SecretV} {c w n} {a : ℕ → ℕ → ℕ → F} (h : x.Stops [w, n]) : Under x.stop fun y =>
    ∑ card ∈ .range c, ∑ k ∈ .range w, ∑ v ∈ .range n, a card k v * x.entry y [card, k, v] := fun y y' e =>
  Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun k u => Finset.sum_congr rfl fun v t =>
    congrArg _ (h _ [k, v] (.cons (Finset.mem_range.1 u) (.cons (Finset.mem_range.1 t) .nil)) y y' e)
end Readable.Direct
