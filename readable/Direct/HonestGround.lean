-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The ground under the descent, for the honest prover. -/
import Direct.Floor
import Direct.HonestSpot
import Direct.HonestKit
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical
attribute [-instance] Readable.Direct.decoded
namespace Readable.Direct
open KL hiding State
open Finset
variable [Setting]


@[reducible] def Aim.walk (A : Aim) : Walk := letI := A.judge; {
  W := All × Ledger
  go m w Q := hp A m w.1 w.2 fun b s L => Q b (s, L)
  mono h g := hp_mono h fun _ _ _ => g _ _
  pure h := hp_pure h
  bind h := hp_bind h
  fail := fun _ _ => trivial }
/-- **The ground**: from a on, with y owed above and the rider r. -/
def Firm (a : Spot') (light : Prop) (y : Owing) (K : Readings) (w : All × Ledger) (r : Rider) : Prop :=
  ∃ ν, let a' : Spot' := ⟨w.1, w.2, ν⟩; a.Past a' light ∧ a'.Base ∧ (a'.Claim fun h D μ => y h D μ + r (a.L.tables h)) ∧
    ∀ q ∈ K, ∃ id x, w.1.1.Has id x ∧ q = (x.z, x.read)
variable {A : Aim} {a : Spot'} {light : Prop} {y : Owing} {K : Readings} {w : All × Ledger} {r r' : Rider} {β : Type}
namespace Firm
theorem start (h : a.Base) (g : a.Claim fun h D μ => y h D μ + r (a.L.tables h)) : Firm a light y [] (a.w, a.L) r := ⟨a.ν, .refl, h, g, nofun⟩
theorem heavy (h : Firm a light y K w r) : Firm a False y K w r := h.imp fun _ => .imp_left fun p => { p with light := nofun }
/-- A new origin, and the way back. -/
theorem here (h : Firm a light y K w r) : ∃ ν, a.Past ⟨w.1, w.2, ν⟩ light ∧ ∀ l, Firm ⟨w.1, w.2, ν⟩ l y K w r :=
  let ⟨ν, q⟩ := h; ⟨ν, q.1, fun _ => ⟨_, .refl, q.2.1, q.1.tables ▸ q.2.2⟩⟩
theorem back {a'} (p : a.Past a' light) (h : Firm a' light y K w r) : Firm a light y K w r := let ⟨ν, q⟩ := h; ⟨ν, p.trans q.1, q.2.1, p.tables ▸ q.2.2⟩
theorem congr (h : Firm a light y K w r) (e : ∀ x, a.L.good x → r' (a.L.tables x) = r (a.L.tables x)) : Firm a light y K w r' :=
  h.imp fun _ q => ⟨q.1, q.2.1, fun x D μ m v => by dsimp only; rw [e x ⟨(q.1.means m).1.path, q.1.valid m v⟩]; exact q.2.2.1 x D μ m v, q.2.2.2⟩
/-- **A step of O**, in the widest form. -/
theorem onO {m : OV β} {Q : β → All × Ledger → Prop} (h : Firm a light y K w r) (step : ∀ ν, let b : Spot' := ⟨w.1, w.2, ν⟩; a.Past b light → b.Base →
    hp A m (b.o, b.s) b.L fun x p L => p.1.Sure p.2 L ∧ b.o.After b.s b.L p.1 p.2 L ∧ b.o.Frame b.L p.1 p.2 L ∧ (light → b.o.Light b.s b.L p.1 p.2 L) ∧
      ∃ r' : Rider, (∀ g (D : Decoding) μ, (b.below p.1 p.2 L).Means g D μ → L.valid g → ∀ z, b.o.Holds μ b.s (z + r (a.L.tables g)) → p.1.Holds μ p.2 (z + r' (a.L.tables g))) ∧
        (Firm a light y K ((b.below p.1 p.2 L).w, L) r' → Q x ((b.below p.1 p.2 L).w, L))) : A.walk.go (fromO m) w Q := by
  let _ := A.judge
  obtain ⟨ν, p, b, c, n⟩ := h; obtain ⟨⟨S, B, d, i, o, s⟩, L⟩ := w
  refine hp_lift (hp_lift (hp_lift (hp_lift (hp_mono (step ν p b) ?_))))
  rintro x q L' ⟨u, v, f, l, r', e, k⟩; refine k ?_
  obtain ⟨p', b'⟩ := b.below u v f l
  exact ⟨ν, p.trans p', b', fun g D μ m t => add_right_comm (y g D μ) _ _ ▸ e g D μ m t _ (add_right_comm (y g D μ) _ _ ▸ c g D μ (p'.means m) (p'.valid m t)), n⟩
/-- A lemma in the form Serves. -/
theorem serves {m : OV β} {taken : [Decoding] → _} {left : [Decoding] → _} {facts} {Q : β → All × Ledger → Prop} (h : Firm a light y K w r)
    (step : Serves A m w.1.2.o w.1.2.s w.2 @taken @left facts) (next : ∀ ν, let b : Spot' := ⟨w.1, w.2, ν⟩; a.Past b light → b.Base →
      ∀ x o s L, facts x o s L → (light → b.o.Light b.s b.L o s L) ∧ ∃ r' : Rider, (∀ g (D : Decoding) μ, (b.below o s L).Means g D μ → b.Means g D μ → b.L.valid g →
        r (a.L.tables g) + left x g μ = r' (a.L.tables g) + taken g μ) ∧ (Firm a light y K ((b.below o s L).w, L) r' → Q x ((b.below o s L).w, L))) :
    A.walk.go (fromO m) w Q := letI := A.judge; h.onO fun ν p b => hp_mono (step b.sure) <| by
  rintro x q L ⟨u, v, f, t, e⟩; obtain ⟨l, r', k, n⟩ := next ν p b x _ _ _ t; have p' := (b.below u v f l).1
  exact ⟨u, v, f, l, r', fun g D μ m c z o => by
    have := e g D μ m.1 c (z + r (a.L.tables g) - taken g μ) (by simpa using o)
    rwa [show z + r _ - taken g μ + left x g μ = z + r' _ by linear_combination k g D μ m (p'.means m) (p'.valid m c)] at this, n⟩
/-- **A step of P** without messages. -/
theorem onP {m : V β} {Q : β → All × Ledger → Prop} (h : Firm a light y K w r) (step : ∀ ν, let b : Spot' := ⟨w.1, w.2, ν⟩; a.Past b light → b.Base → b.s.Fine →
    hp A m b.s b.L fun x s L => L = b.L ∧ ∃ δ, Gains b.s s δ ∧ ∃ r' : Rider, (∀ g (D : Decoding) μ, (b.below b.o s L).Means g D μ → a.L.good g →
      r (a.L.tables g) = r' (a.L.tables g) + δ μ) ∧ (Firm a light y K ((b.below b.o s L).w, L) r' → Q x ((b.below b.o s L).w, L))) :
    A.walk.go (fromP m) w Q := letI := A.judge; h.onO fun ν p b => by
  obtain ⟨_, _, fine⟩ := b.sure.shape
  refine hp_lift (hp_mono (step ν p b fine.state.1) ?_)
  rintro x s _ ⟨rfl, δ, g, r', e, k⟩; obtain ⟨u, v, f, l⟩ := sure_gains b.sure g
  exact ⟨u, v, f, fun _ => l, r', fun z D μ m c t o => (holds_gains (b.sure.fine z D μ m.1).1 g).2 (by
    rwa [add_assoc, ← e z D μ m (p.after.le.good z ⟨m.1.path, c⟩)]), k⟩
theorem idle {m : V β} {P : β → Prop} (h : Firm a light y K w r) (step : ∀ s, s.Fine → hp A m s w.2 fun x s' L => L = w.2 ∧ Gains s s' 0 ∧ P x) :
    A.walk.go (fromP m) w fun x w' => P x ∧ Firm a light y K w' r :=
  letI := A.judge; h.onP fun _ _ _ f => hp_mono (step _ f) fun _ _ _ q => ⟨q.1, _, q.2.1, r, fun _ _ _ _ _ => (add_zero _).symm, fun u => ⟨q.2.2, u⟩⟩
/-- A step of the prover that leaves the lasting registers. -/
theorem think {f} (h : Firm a light y K w r) (keeps : w.2.mind.Keeps (f w.2.mind)) :
    A.walk.go (fromP (V.ghost f)) w fun _ w' => w' = (w.1, w.2.think f) ∧ Firm a light y K w' r := letI := A.judge; h.onO fun _ _ b =>
  let ⟨u, v, f, l⟩ := sure_keeps b.sure keeps; hp_lift (hp_ghost ⟨u, v, f, fun _ => l, r, fun _ _ _ _ _ _ => id, fun k => ⟨rfl, k⟩⟩)
theorem tables (h : Firm a light y K w r) : w.2.tables = a.L.tables ∧ w.2.Settled a.L.tables := let ⟨_, p, b, _⟩ := h; ⟨p.tables, p.tables ▸ b.tables⟩
/-- Operands from the tables are settled. -/
theorem operands {u} (h : Firm a light y K w r) : A.walk.go (fromP (V.operands u)) w fun _ w' => Firm a light y K w' r ∧
    ∀ n i, (w'.2.mind.operand n i = fun g => u n i (a.L.tables g)) ∧ w'.2.Settled (w'.2.mind.operand n i) := by
  refine A.walk.mono (h.think fun _ _ ne => Function.update_of_ne ne ..) ?_
  rintro _ _ ⟨rfl, k⟩
  refine ⟨k, fun n i => (and_iff_left_of_imp fun e => e ▸ k.tables.2.map _).2 ?_⟩
  rw [← h.tables.1]; simp [Ledger.think, Mind.operand, Mind.operands]; rfl
theorem joins {R : Rider} (zero : ∀ x, a.L.good x → R (a.L.tables x) = 0) : @Joins _ A.walk (Firm a light y) (Firm a light y) R := fun w r _ h => letI := A.judge
  A.walk.mono (h.idle (P := fun _ => True) fun s f => hp_wp (wp_coins_all fun _ _ _ _ _ => ⟨rfl, (Gains.refl f).to_at .., trivial⟩))
    fun _ _ k => k.2.congr fun x g => by simp [zero x g]
end Firm
end Readable.Direct
