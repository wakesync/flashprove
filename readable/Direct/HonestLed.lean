-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Honest steps on O in a row, which may change the registers of sets. -/
import Direct.HonestMove
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical
attribute [-instance] Readable.Direct.decoded Readable.Direct.strict
namespace Readable.Direct
variable [Setting] {A : Aim} {o o₁ : Oracles.V} {s s₁ s₂ : State} {L L₁ : Ledger} {t t' : Hid → Meanings → F} {β : Type}
  {m : StateT Oracles.V V β} {k k' : Mind}
def scratchNames : List String := ["leaves", "counts", "products"]
/-- The ledger with those registers of k. -/
def Ledger.adopt (L : Ledger) (k : Mind) : Ledger := L.think fun u => { u with get := fun n => if n ∈ scratchNames then k.get n else u.get n }
theorem Ledger.adopt_congr (e : ∀ n ∈ scratchNames, k'.get n = k.get n) : L.adopt k' = L.adopt k := by simp +contextual only [adopt, e]
theorem Ledger.adopt_self : L.adopt L.mind = L := by simp only [adopt, think, ite_self]
theorem scratch_kept {o₂ L₂} (a : o₁.After s₁ L₁ o₂ s₂ L₂) : ∀ n ∈ scratchNames, L₂.mind.get n = L₁.mind.get n :=
  fun n h => a.registers n (by revert n; decide)
/-- The claim has gained the rider t. -/
structure Led (o : Oracles.V) (s : State) (L : Ledger) (o₁ : Oracles.V) (s₁ : State) (L₁ : Ledger) (t : Hid → Meanings → F) : Prop where
  (sure : o₁.Sure s₁ L₁) (after : o.After s (L.adopt L₁.mind) o₁ s₁ L₁) (frame : o.Frame L o₁ s₁ L₁)
  old : ∀ y ∈ o.sheets, y.all.key < 2 * s.count
  holds : ∀ h (D : Decoding) μ, L₁.Allows h D μ → L₁.valid h → ∀ r, o.Holds μ s r → o₁.Holds μ s₁ (r + t h μ)
namespace Led
theorem start (h : o.Sure s L) : Led o s L o s L 0 := let ⟨_, _, f⟩ := h.shape
  ⟨h, Ledger.adopt_self.symm ▸ after_refl.1, after_refl.2.1, fun y m => (f.sheets.1 y m).all.2.2.2, fun _ _ _ _ _ _ => by simp⟩
variable (h : Led o s L o₁ s₁ L₁ t)
include h
theorem state : s₁.Fine := let ⟨_, _, f⟩ := h.sure.shape; f.state.1
theorem congr (e : ∀ x (D : Decoding) μ, L₁.Allows x D μ → L₁.good x → t' x μ = t x μ) : Led o s L o₁ s₁ L₁ t' :=
  { h with holds := fun x D μ a v r g => e x D μ a ⟨a.path, v⟩ ▸ h.holds x D μ a v r g }
theorem next {o₂ L₂} (sure : Oracles.V.Sure o₂ s₂ L₂) (a : o₁.After s₁ L₁ o₂ s₂ L₂) (f : o.Frame L o₂ s₂ L₂) (g : ∀ x (D : Decoding) μ, L₂.Allows x D μ →
    L₂.valid x → ∀ r, o₁.Holds μ s₁ (r + t x μ) → o₂.Holds μ s₂ (r + t' x μ)) : Led o s L o₂ s₂ L₂ t' :=
  ⟨sure, Ledger.adopt_congr (scratch_kept a) ▸ after_trans h.after a, f, h.old, fun x D μ u v r z =>
    g x D μ u v r (h.holds x D μ (a.allows x D μ u).1 (a.le.good x ⟨u.path, v⟩).2 r z)⟩
theorem use {taken : Hid → Meanings → F} {left : β → Hid → Meanings → F} {facts Q} (a : Serves A m o₁ s₁ L₁ taken left facts) (g : ∀ b o₂ s₂ L₂,
    Led o s L o₂ s₂ L₂ (t - taken + left b) → o₁.After s₁ L₁ o₂ s₂ L₂ → facts b o₂ s₂ L₂ → Q b (o₂, s₂) L₂) : hp A m (o₁, s₁) L₁ Q := by
  refine fun k q => a h.sure k fun b _ _ w => q _ _ _ ?_
  obtain ⟨u, v, f, d, e⟩ := w
  exact g b _ _ _ (h.next u v (frame_trans h.after v h.frame f :) fun x D μ p q r z => by
    have := e x D μ p q (r + (t x μ - taken x μ)) (by rwa [add_assoc, sub_add_cancel]); rwa [add_assoc] at this) v d
theorem pass {facts Q} (a : Serves A m o₁ s₁ L₁ 0 0 facts) (g : ∀ b o₂ s₂ L₂,
    Led o s L o₂ s₂ L₂ t → o₁.After s₁ L₁ o₂ s₂ L₂ → facts b o₂ s₂ L₂ → Q b (o₂, s₂) L₂) : hp A m (o₁, s₁) L₁ Q :=
  h.use (taken := 0) (left := 0) a fun b _ _ _ u => g b _ _ _ (by simpa using u)
theorem gains {δ} (g : Gains s₁ s₂ δ) : Led o s L o₁ s₂ L₁ fun x μ => t x μ - δ μ := let ⟨u, v, f, _⟩ := sure_gains h.sure g
  h.next u v (frame_trans h.after v h.frame f :) fun x D μ p _ r z => by
    have f := (h.sure.fine x D μ p).1
    exact ⟨by linear_combination z.1 + g.worth μ, (stable f g.fine g.pending v.count fun _ _ _ => rfl).2.2.2 z.2⟩
theorem think {f} (e : ∀ n ∉ "operand" :: scratchNames, (f L₁.mind).get n = L₁.mind.get n) : Led o s L o₁ s₁ (L₁.think f) t := by
  obtain ⟨u, g, -⟩ := sure_think h.sure (f := f) fun n m => e n (by revert n; decide)
  have a := h.after
  refine ⟨u, ⟨?_, fun x D μ p => (a.allows x D μ (g.allows p)).imp_left fun q => { q with }, fun n m => ?_, a.own,
    fun key l m => let ⟨p, q⟩ := a.wrote key l m; ⟨(g.wrote key l p).1, fun x => ((g.wrote key l p).2 x).trans (q x)⟩,
    fun i m => (congrFun (e "rows" (by decide)) i).trans (a.rows i m), a.count, a.fixed, a.sheets, a.new⟩, fun i y p y' q => ?_, h.old,
    fun x D μ p => h.holds x D μ (g.allows p)⟩
  · exact { a.le with same := fun x y z => { a.le.same x y { z with } with } }
  · by_cases c : n ∈ scratchNames; · exact (if_pos c).symm
    exact (e n (by simp_all)).trans ((a.registers n m).trans ((if_neg c).trans (if_neg c).symm))
  · simpa only [Mind.Blank, Mind.written, Ledger.think, e "written" (by decide)] using h.frame i y p y' q
theorem trans {o₂ L₂} (g : Led o₁ s₁ L₁ o₂ s₂ L₂ t') : Led o s L o₂ s₂ L₂ (t + t') :=
  have k := h.think (f := fun _ => (L₁.adopt L₂.mind).mind) fun n m => if_neg (List.not_mem_of_not_mem_cons m)
  k.next g.sure g.after (frame_trans k.after g.after k.frame g.frame :) fun x D μ u v r z => by
    have := g.holds x D μ u v _ z; rwa [add_assoc] at this
/-- A new sheet gets an area, which the prover fills with v after a step f. -/
theorem filled {name grain masked shape Q} {f : Mind → Mind} {v} (e : ∀ n ∉ "operand" :: scratchNames, (f L₁.mind).get n = L₁.mind.get n) (settled : L₁.Settled v)
    {go : Sheet → SecretV → StateT Oracles.V V β} (g : ∀ sheet x o₂ s₂, let L₂ := L₁.think fun u => (f u).fill x v
      Led o s L o₂ s₂ L₂ t → L₂.Has x v → x.Picks → x.Stops shape → x.shape = cardCount :: shape → hp A (go sheet x) (o₂, s₂) L₁ Q) :
    hp A (newSheet.V name grain masked >>= fun sheet => Sheet.add.V sheet shape >>= go sheet) (o₁, s₁) L₁ Q := by
  let _ := A.judge
  refine hp_bind (h.pass serves_newSheet ?_)
  rintro sheet o₂ s₂ _ k a ⟨rfl, -, n, -⟩
  refine hp_bind (k.pass serves_add ?_)
  rintro x _ _ _ k - ⟨rfl, rfl, picks, -, -, -, e', y, m, first, -, -, ex, rfl, area, blank, stops⟩
  have k := k.think e
  have key : x.key = y.all.key := ex ▸ rfl
  have new := a.new _ y m (by simp [n]); have := h.after.count
  obtain ⟨u, a, has, b⟩ := sure_fill k.sure (y := { y with size := first + shape.prod }) (i := sheet.number)
    (by simp [Array.getElem?_modify, m.out]) key area le_rfl (by simpa only [Mind.Blank, Mind.written, Ledger.think, e "written" (by decide)] using blank)
    (v := v) fun l _ => ((settled.mono (Ledger.le_think f)).map (· l)).but
  refine g sheet x _ _ (k.next u a (fun i z p z' q => (k.frame i z p z' q).imp_left fun w c lo hi d r => b _ _ _ (.inl ?_) (w c lo hi d r))
    fun _ _ _ _ _ _ => id) has picks stops e'
  have := h.old z (Array.mem_of_getElem? p); omega
end Led
end Readable.Direct
