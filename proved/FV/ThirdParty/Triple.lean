-- Aeneas, by Son Ho, Jonathan Protzenko, Aymeric Fromherz and Sidney Congard.
-- Its file has no copyright line.
/- The one-sided triple «x ⦃ r => P r ⦄ok»: if the model's call ended in ok with a value, P holds of it. Nothing is said of a panic, an overflow or a call that doesn't end.
   Adapted from Aeneas (https://github.com/AeneasVerif/aeneas, commit 86158eb), file backends/lean/Aeneas/Std/WP.lean.
   Licence: Apache-2.0, see third_party/aeneas/LICENSE. Modified by Anthropic, December 2026 (it speaks of ospec in place of dspec, with proofs to match; the bind rule for step is new, and the loop rule has no measure). -/
import Aeneas
open Aeneas Aeneas.Std Result WP
set_option autoImplicit false

namespace Tie

universe u

/-- What holds where x ended well. -/
def ospec {α : Type u} (x : Result α) (p : Post α) : Prop := ∀ y, x = .ok y → p y

theorem spec_ospec (α : Type u) (x : Result α) (p : Post α) : spec x p → ospec x p := by
  intro s y e
  subst e
  exact (WP.spec_ok _).1 s

theorem ospec_mono' {α : Type u} {P₁ : Post α} {m : Result α} {P₀ : Post α} (h : ospec m P₀) : qimp P₀ P₁ → ospec m P₁ :=
  fun hq y e => hq _ (h y e)

/-- A bind that ended well: its parts did. -/
theorem o_bind_inv {α β : Type u} {x : Result α} {f : α → Result β} {y : β} (h : (do let a ← x; f a) = ok y) : ∃ a, x = ok a ∧ f a = ok y := by
  cases x with
  | ret r => exact ⟨r, rfl, by simpa using h⟩
  | vis i k =>
    rw [bind_tc_vis] at h
    exact absurd h vis_not_ok
  | div =>
    rw [bind_tc_div] at h
    exact absurd h div_not_ok

theorem ospec_mono {α : Type u} {P Q : α → Prop} {m : Result α} (h : ospec m P) (k : ∀ x, P x → Q x) : ospec m Q := fun y e => k y (h y e)
theorem ospec_bind {α β : Type} {k : α → Result β} {Q : β → Prop} {m : Result α} {P : α → Prop} (h : ospec m P) (g : ∀ x, P x → ospec (k x) Q) : ospec (m >>= k) Q :=
  fun y e => let ⟨a, c, d⟩ := o_bind_inv e; g a (h a c) y d

def qimp_ospec {α β : Type u} (P : α → Prop) (k : α → Result β) (Q : β → Prop) : Prop := ∀ x, P x → ospec (k x) Q

theorem ospec_bind' {α β : Type u} {k : α → Result β} {Pₖ : Post β} {m : Result α} {Pₘ : Post α} :
    ospec m Pₘ → qimp_ospec Pₘ k Pₖ → ospec (Std.bind m k) Pₖ := by
  intro hm hk y e
  obtain ⟨a, c, d⟩ := o_bind_inv (x := m) (f := k) e
  exact hk a (hm a c) y d

@[simp]
theorem qimp_ospec_uncurry' {α₀ α₁ β} (P : α₀ → α₁ → Prop) (k : α₀ × α₁ → Result β) (Q : β → Prop) :
    qimp_ospec (uncurry' P) k Q ↔ ∀ x, qimp_ospec (P x) (curry k x) Q := by
  simp [qimp_ospec, curry]

@[simp]
theorem qimp_ospec_unit {α} (P : Unit → Prop) (k : Unit → Result α) (Q : α → Prop) : qimp_ospec P k Q ↔ (P () → ospec (k ()) Q) :=
  ⟨fun h => h (), fun h _ => h⟩

@[simp]
theorem qimp_ospec_exists {α β γ} (P : γ → α → Prop) (k : α → Result β) (Q : β → Prop) :
    qimp_ospec (fun x => ∃ y, P y x) k Q ↔ ∀ x, qimp_ospec (P x) k Q := by
  simp only [qimp_ospec, forall_exists_index]
  exact ⟨fun h y x hp => h x y hp, fun h x y hp => h y x hp⟩

theorem qimp_ospec_iff {α β} (P : α → Prop) (k : α → Result β) (Q : β → Prop) : qimp_ospec P k Q ↔ ∀ x, imp (P x) (ospec (k x) Q) := by
  simp [qimp_ospec, imp]

@[simp]
theorem ospec_ok {α : Type u} {p : Post α} (x : α) : ospec (ok x) p ↔ p x :=
  ⟨fun h => h x rfl, fun h _ e => (Result.ok_injective e) ▸ h⟩

/-- A failure owes nothing. -/
@[simp]
theorem ospec_fail {α : Type u} {p : Post α} (e : Error) : ospec (fail e : Result α) p := fun _ h => absurd h fail_not_ok

/-- The library's step splits «let (a, b) ← ..» only in a goal headed by qimp_spec, so the bind rule is dressed as one. -/
def Unmet {α β : Type u} (P : α → Prop) (k : α → Result β) (Q : β → Prop) (x : α) : Prop := P x ∧ ¬ ospec (k x) Q
def Never {β : Type u} (_ : β) : Prop := False

theorem unmet_iff {α β : Type u} (P : α → Prop) (k k' : α → Result β) (Q : β → Prop) : qimp_spec (Unmet P k Q) k' Never ↔ qimp_ospec P k Q :=
  ⟨fun h x p => Classical.byContradiction fun n => (spec_imp_exists (h x ⟨p, n⟩)).elim fun _ e => e.2, fun h x u => (u.2 (h x u.1)).elim⟩

theorem ospec_bind_step {α β : Type u} {k : α → Result β} {Pₖ : Post β} {m : Result α} {Pₘ : Post α} :
    ospec m Pₘ → qimp_spec (Unmet Pₘ k Pₖ) k Never → ospec (Std.bind m k) Pₖ :=
  fun h g => ospec_bind' h ((unmet_iff _ _ _ _).1 g)

attribute [step_simps] ospec_ok ospec_fail

#register_spec_info {
    spec_name := ``Tie.ospec
    arity := 3
    program_index := 1
    post_index := 2
    mk_spec_mono := ``Tie.ospec_mono'
    mk_spec_mono_skip_args := 2
    mk_spec_bind := ``Tie.ospec_bind_step
    mk_spec_bind_skip_args := 4
    uncurry_elim_tactics := #[
      ``Tie.unmet_iff, ``Tie.qimp_ospec_unit, ``Std.WP.qimp_unit,
      ``Tie.qimp_ospec_exists, ``Std.WP.qimp_exists,
      ``Std.WP.forall_unit, ``true_imp_iff
    ]
    qimp_elim_tactics := #[
      ``Tie.qimp_ospec_iff, ``Std.WP.qimp_iff,
      ``Std.WP.imp_and_iff, ``Std.uncurry_apply_pair,
      ``Std.WP.uncurry'_eq, ``Std.WP.uncurry'_pair,
      ``Std.WP.imp_exists_iff,
      ``Std.WP.forall_unit, ``true_imp_iff]
    to_mvcgen := none
    liftings := #[
      { from_statement := ``Std.WP.spec
        conversion_thm := ``Tie.spec_ospec
        conversion_thm_inferred_args := 3 }
    ]
  }

/-! ## The notation «f x ⦃ z => P z ⦄ok», read like the library's -/

scoped syntax:54 term:55 " ⦃ " term+ " => " term " ⦄ok" : term
scoped syntax:54 term:55 " ⦃ " term " ⦄ok" : term

open Lean in
macro_rules
  | `($e ⦃ $x => $p ⦄ok) => do
    let s ← `($e ⦃ $x => $p ⦄)
    let some s' ← Macro.expandMacro? s | Macro.throwError "⦄ok: the library's macro for ⦃ ⦄ gave nothing"
    match s' with
    | `($_ $e $post) => `(Tie.ospec $e $post)
    | _ => Macro.throwError s!"⦄ok: unexpected form {s'}"

open Lean in
macro_rules
  | `($e ⦃ $x $xs:term* => $p ⦄ok) => do
    let s ← `($e ⦃ $x $xs:term* => $p ⦄)
    let some s' ← Macro.expandMacro? s | Macro.throwError "⦄ok: the library's macro for ⦃ ⦄ gave nothing"
    match s' with
    | `($_ $e $post) => `(Tie.ospec $e $post)
    | _ => Macro.throwError s!"⦄ok: unexpected form {s'}"
  | `($e ⦃ $p ⦄ok) => `(Tie.ospec $e $p)

/-! ## Loops -/

variable {α β σ : Type}

section
open Lean.Order Aeneas.Data.Coinductive
unseal Result
/-- For fixpoint induction, on loops and on recursive Rust functions. -/
theorem ospec_admissible (p : Post α) : admissible (fun x : Result α => ospec x p) := by
  intro c hc h y e
  by_contra hp
  have all : ∀ a, c a → a ⊑ (Result.div : Result α) := by
    intro a ca
    have le := le_csup hc ca
    rw [e] at le
    rcases (ITree.le_unfold (E := RustEffect) a (ITree.ret y)).mp le with d | ⟨r, e1, e2⟩ | ⟨i, t1, t2, _, e2, _⟩
    · rw [show a = Result.div from d]
    · exact absurd (h a ca y (e1.trans e2.symm)) hp
    · exact absurd (show Result.vis i t2 = ok y from e2.symm) vis_not_ok
  have le := csup_le hc all
  rw [e] at le
  exact div_not_ok (ITree.le_div_is_div (E := RustEffect) _ le).symm
seal Result
end

/-- Any loop, from an invariant alone. -/
theorem loop_inv {body : σ → Result (ControlFlow σ β)} {Q : β → Prop} {s : σ} (I : σ → Prop) (h0 : I s)
    (hb : ∀ s, I s → body s ⦃ r => match r with | .cont s' => I s' | .done y => Q y ⦄ok) : loop body s ⦃ Q ⦄ok := by
  revert s
  apply loop.fixpoint_induct body (motive := fun f => ∀ {s}, I s → ospec (f s) Q)
  · exact Lean.Order.admissible_pi_apply (fun s x => I s → ospec x Q) fun s =>
      Lean.Order.admissible_pi _ fun _ => ospec_admissible Q
  · intro f ih s hs
    refine ospec_bind' (hb s hs) ?_
    rintro (s' | y) h
    · exact ih h
    · exact (ospec_ok _).2 h

end Tie
