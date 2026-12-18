-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- What G's steps need of its claim. The same statements serve soundness and completeness. -/
import Third.Move
import Direct.Slab
import Direct.FingerprintTests
set_option linter.unusedSectionVars false
noncomputable section
namespace Readable.Direct.Thd
open Finset Sumcheck Readable.Chain Chain
variable [Setting]
/-- A way to judge steps over G, on states of its own. -/
class Walk where
  W : Type
  (G : W → Third.V) (s : W → State)
  go : ∀ {β}, GV β → W → (β → W → Prop) → Prop
  mono : ∀ {β} {m : GV β} {w Q Q'}, go m w Q → (∀ b w', Q b w' → Q' b w') → go m w Q'
  pure : ∀ {β} {b : β} {w Q}, Q b w → go (pure b) w Q
  bind : ∀ {α β} {m : GV α} {f : α → GV β} {w Q}, go m w (fun a w' => go (f a) w' Q) → go (m >>= f) w Q
  fail : ∀ {β w Q}, go (StateT.lift V.fail : GV β) w Q
  get : ∀ {w Q}, Q (G w) w → go StateT.get w Q
export Walk (W go)
section
variable [Walk] {α β : Type} {w : W} {l : List α}
namespace Walk
theorem «then» {m : GV α} {f : α → GV β} {P Q} (h : go m w P) (g : ∀ a w', P a w' → go (f a) w' Q) : go (m >>= f) w Q := bind (mono h g)
theorem map {m : GV α} {f : α → β} {Q} (h : go m w fun a => Q (f a)) : go (f <$> m) w Q := by
  rw [← bind_pure_comp]; exact «then» h fun _ _ => pure
theorem require {b : Prop} {Q} (h : b → Q () w) : go (StateT.lift (V.require b)) w Q := by
  by_cases c : b
  · rw [show V.require b = Pure.pure () from funext₂ fun _ _ => if_pos c]; exact pure (h c)
  · rw [show V.require b = V.fail from funext₂ fun _ _ => if_neg c]; exact fail
theorem foldlM {b : β} {f : β → α → GV β} (I : List α → β → W → Prop) (start : I [] b w)
    (step : ∀ done a rest b w, l = done ++ a :: rest → I done b w → go (f b a) w (I (done ++ [a]))) : go (l.foldlM f b) w (I l) := by
  suffices ∀ rest done b w, l = done ++ rest → I done b w → go (rest.foldlM f b) w (I l) from this l [] b w rfl start
  intro rest; induction rest with
  | nil => exact fun done b w e h => pure (by simpa [e] using h)
  | cons a rest ih => exact fun done b w e h => «then» (step _ _ _ _ _ e h) fun _ _ => ih _ _ _ (by simp [e])
theorem mapM {f : α → GV β} (I : List α → List β → W → Prop) (start : I [] [] w)
    (step : ∀ done a rest bs w, l = done ++ a :: rest → I done bs w → go (f a) w fun b => I (done ++ [a]) (bs ++ [b])) :
    go (l.mapM f) w (I l) := by
  suffices ∀ rest done bs w, l = done ++ rest → I done bs w → go (rest.mapM f) w fun cs => I l (bs ++ cs) from this l [] [] w rfl start
  intro rest; induction rest with
  | nil => exact fun done b w e h => pure (by simpa [e] using h)
  | cons a rest ih =>
    intro done b w e h; rw [List.mapM_cons]
    exact «then» (step _ _ _ _ _ e h) fun _ _ q => «then» (ih (done ++ [a]) _ _ (by simp [e]) q) fun _ _ u => pure (by simpa using u)
end Walk
variable [Judge]
/-- I P w r: the state w is in order if r is added to its claim, which then gives P. Luck is spent on θ.
What is given holds for an honest prover, ρ are the masks, and operands read only open tables. -/
structure Deck where
  (I : Prop → W → Load → Prop) (θ : Tabs Direct.F) (ρ : Load Values) (G : Third.V) (Open : ℕ → Prop) (Given : Load Prop → Prop)
  state : ∀ {P w r}, I P w r → (Walk.s w).Fine ∧ ∃ used, Walk.G w = { G with used }
  mono : ∀ {P P' w r}, I P w r → (Strictly → P → P') → I P' w r
  hence : ∀ {E E' : Load Prop}, Given E → (∀ θ, E θ → E' θ) → Given E'
  swap : ∀ {E P w} {r r' : Load}, Given E → (∀ θ, E θ → r' θ = r θ) → I P w r → I (E θ → P) w r'
  gains : ∀ {β P w} {r : Load} {m : V β} {Q : β → State → Prop} (δ : β → Meanings → F),
    (wp m (Walk.s w) fun b s' => Q b s' ∧ Gains (Walk.s w) s' (δ b)) → I P w r →
    go (StateT.lift m) w fun b w' => Q b (Walk.s w') ∧ I P w' fun θ => r θ - δ b fun _ => ρ θ
  batches : ∀ {P w n} {r : Load} {R : ℕ → Load}, Given (∀ i < n, R i · = 0) → I P w r → go (StateT.lift (V.coins n (degreeRisk 1))) w fun k w' =>
    k.size = n ∧ I (P ∧ ∀ i < n, R i θ = 0) w' fun θ => r θ + ∑ i ∈ range n, k i * R i θ
  move : ∀ {P w ss} {r : Load} {y : ℕ → Operands}, (∀ θ θ', (∀ i, Open i → θ i = θ' i) → ∀ n i, y n i θ = y n i θ') →
    I P w (fun θ => r θ + valueAll ss (y · · θ)) → go (StateT.lift (V.operands y)) w fun _ w₁ => go (moveG.V ss) w₁ fun x w' =>
      Moved ss x.point x.left ∧ I P w' fun θ => r θ + owedAll ss (y · · θ) x.left
namespace Deck
variable {Φ : Deck} {P : Prop} {r r' : Load}
theorem congr (h : Φ.I P w r) (e : ∀ θ, r' θ = r θ) : Φ.I P w r' := funext e ▸ h
theorem idle {m : V β} {Q : β → Prop} (step : ∀ s : State, s.Fine → wp m s fun b s' => Q b ∧ Gains s s' 0) (h : Φ.I P w r) :
    go (StateT.lift m) w fun b w' => Q b ∧ Φ.I P w' r :=
  Walk.mono (Φ.gains (fun _ => 0) (step _ (Φ.state h).1) h) fun _ _ => .imp_right (congr · fun _ => (sub_zero _).symm)
theorem gives {m : V β} {Q} (step : Thd.Sumcheck.Gives m Q) (h : Φ.I P w r) : go (StateT.lift m) w fun b w' => Q b ∧ Φ.I P w' r :=
  idle (fun _ f => step.wp fun _ q => ⟨q, .refl f⟩) h
theorem known {x} (h : Φ.I P w fun θ => r θ + x) : go (StateT.lift (V.addKnown x)) w fun _ w' => Φ.I P w' r :=
  Walk.mono (Φ.gains (Q := ⊤) (fun _ _ => x) (wp_mono (wp_addKnown (Φ.state h).1) fun _ _ g => ⟨trivial, g⟩) h)
    fun _ _ q => congr q.2 fun _ => (add_sub_cancel_right ..).symm
end Deck
theorem wp_luckyBatch {J : Type} {n s C} (c : J → F) (a : J → ℕ → F) (h : ∀ (k : CoinV) u o, k.size = n →
    (Strictly → (∀ j, c j + ∑ i ∈ range n, k i * a j i = 0) → ∀ j, c j = 0 ∧ ∀ i < n, a j i = 0) → C k (State.at s u o)) :
    wp (V.coins n (degreeRisk 1)) s C := by
  by_cases e : Strictly; · cases e; exact wp_batch c a fun k u o x y => h k u o x fun _ => y
  exact wp_coins_all fun k u o x _ => h k u o x (absurd · e)
end

/-! ## Between blocks, and soundness -/
def _root_.Readable.Chain.Third.V.Fine (G : Third.V) : Prop := ∀ k, IsLinearMap F (G.parked.2 k)
/-- The worth of the claim, for these masks. -/
def _root_.Readable.Chain.Third.V.worth (G : Third.V) (ρ : Values) : F := G.parked.1 + G.parked.2.sum fun k w => w fun l => ρ l ^ k.2
@[reducible] def strictWalk : Walk := ⟨Third.V × State, (·.1), (·.2), wp, wp_mono, wp_pure, wp_bind, wp_lift wp_fail, wp_get⟩
attribute [local instance] strictWalk
def Deck.sound (θ : Tabs Direct.F) (ρ : Load Values) (G : Third.V) (s : State) : Deck where
  I P w r := (∃ used, w.1 = { G with used }) ∧ (∃ δ, Gains s w.2 δ) ∧ (w.2.worth (fun _ => ρ θ) + r θ = 0 → P)
  θ; ρ; G
  Open := ⊤
  Given := ⊤
  state h := ⟨h.2.1.choose_spec.fine, h.1⟩
  mono h g := ⟨h.1, h.2.1, g strictly ∘ h.2.2⟩
  hence _ _ := trivial
  swap _ e h := ⟨h.1, h.2.1, fun x y => h.2.2 (e _ y ▸ x)⟩
  gains δ m := fun ⟨a, ⟨_, b⟩, d⟩ => wp_lift (wp_mono m fun _ _ q => ⟨q.1, a, ⟨_, b.trans q.2⟩, fun x => d (by
    rw [q.2.worth] at x; linear_combination x)⟩)
  batches := fun {_ w _ r R} _ ⟨a, ⟨_, b⟩, d⟩ => wp_lift (wp_batch (fun _ : Unit => w.2.worth (fun _ => ρ θ) + r θ) (fun _ i => R i θ)
    fun _ _ _ e luck => ⟨e, a, ⟨_, b.to_at ..⟩, fun x => (luck (fun _ => (add_assoc ..).trans x) ()).imp_left d⟩)
  move := fun {_ _ _ r y} _ ⟨⟨_, a⟩, ⟨_, b⟩, d⟩ => wp_lift (wp_think (wp_mono (wp_moveG b.fine (fun _ => ρ θ) (r θ) (y · · θ))
    fun _ _ ⟨⟨u, e⟩, x, ⟨_, g⟩, z⟩ => ⟨x, ⟨u, by rw [e, a]⟩, ⟨_, b.trans g⟩, fun v => d (by simpa only [add_assoc] using z (by rwa [add_assoc]))⟩))
/-- **A block over G**, seen from the claim over the prime. -/
theorem wp_block {β θ ρ G} {s : Direct.State} {v : GV β} {r : Load} {r' : β → Load} {P : β → Prop} {Q : β → State → Prop} (fine : s.Fine) (lin : G.Fine)
    (h : ∀ Φ : Deck, Φ.θ = θ ∧ Φ.ρ = ρ ∧ Φ.G = G ∧ Φ.Open = ⊤ ∧ Φ.Given = ⊤ → ∀ A w, Φ.I A w r →
      go v w fun b w' => Q b w'.2 ∧ Φ.I (A ∧ P b) w' (r' b)) :
    wp (runG.V v G) s fun y s' => Direct.Gains s s' 0 ∧ (∃ used t, y.2 = State.park t { G with used } ∧ Q y.1 t) ∧ y.2.Fine ∧
      (y.2.worth (ρ θ) + r' y.1 θ = 0 → G.worth (ρ θ) + r θ = 0 ∧ P y.1) :=
  wp_runG (wp_mono (h (.sound θ ρ G (.start G s)) ⟨rfl, rfl, rfl, rfl, rfl⟩ _ _ ⟨⟨_, rfl⟩, ⟨_, .refl lin⟩, id⟩)
    fun _ _ ⟨q, ⟨u, e⟩, ⟨_, g⟩, k⟩ => ⟨back_gains fine g.pending, ⟨u, _, by rw [e], q⟩, g.fine, k⟩)
end Readable.Direct.Thd
