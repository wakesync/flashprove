-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Tensors without masks, read on the variables of the rules. -/
import Direct.ClassPieces
noncomputable section
set_option linter.unusedSectionVars false
namespace Readable.Menu.Said
open Direct Direct.Once Finset Function Model KL.Spec
open KL (Var Env Ok)
open Format (limbsFor)
local notation "𝔽" => Direct.F
variable [Setting] {N : Knows} {D : Dict} {a b : Tensor.V} {f g : KL.Spec.World → Env → ℤ} {A : Axes} {u v : Var} {x y : Axis} {k : ℕ}
def Seen (N : Knows) (D : Dict) (a : Tensor.V) (f : KL.Spec.World → Env → ℤ) : Prop := a.Good ∧ ∀ θ W, N θ W → ∀ η e, Match D η e → a.val θ η = f W e
namespace Seen
theorem of {φ : Tabs 𝔽 → Place → 𝔽} (h : ∀ θ, Has a θ (φ θ)) (s : ∀ θ W, N θ W → ∀ η e, Match D η e → φ θ η = f W e) : Seen N D a f :=
  ⟨(h 0).1, fun θ W n η e m => ((h θ).2 η m.range).trans (s θ W n η e m)⟩
theorem congr (h : Seen N D a f) (s : ∀ θ W, N θ W → ∀ e, Ok e → (f W e : 𝔽) = g W e) : Seen N D a g := ⟨h.1, fun θ W n η e m => (h.2 θ W n η e m).trans (s θ W n e m.ok)⟩
theorem add (h : Seen N D a f) (h' : Seen N D b g) : Seen N D (a + b) fun W e => f W e + g W e :=
  of (fun _ => (Has.self h.1).add (.self h'.1)) fun θ W n η e m => by simp [h.2 θ W n η e m, h'.2 θ W n η e m]
theorem mul (h : Seen N D a f) (h' : Seen N D b g) : Seen N D (a * b) fun W e => f W e * g W e :=
  of (fun _ => (Has.self h.1).mul (.self h'.1)) fun θ W n η e m => by simp [h.2 θ W n η e m, h'.2 θ W n η e m]
theorem sub (h : Seen N D a f) (h' : Seen N D b g) : Seen N D (a - b) fun W e => f W e - g W e :=
  of (fun _ => (Has.self h.1).sub (.self h'.1)) fun θ W n η e m => by simp [h.2 θ W n η e m, h'.2 θ W n η e m]
theorem pow (h : Seen N D a f) : Seen N D (a ^ k) fun W e => f W e ^ k := of (fun _ => (Has.self h.1).pow) fun θ W n η e m => by simp [h.2 θ W n η e m]
theorem ofNat : Seen N D (OfNat.ofNat k) fun _ _ => k := of (fun _ => .ofNat) (by simp)
theorem natCast : Seen N D (k : Tensor.V) fun _ _ => k := of (fun _ => .natCast) (by simp)
theorem lone {z} (h : Lone a z) (s : ∀ θ W, N θ W → ∀ e, Ok e → z = f W e) : Seen N D a f := of h.2 fun θ W n _ e m => s θ W n e m.ok
variable (V : D.Valid)
include V
theorem proper (m : (v, A) ∈ D) : Proper A := ⟨(List.nodup_flatMap.1 V.nodup).1 _ m, fun w i => V.bare w (List.mem_flatMap.2 ⟨_, m, i⟩), fun w i =>
  Nat.pos_of_ne_zero fun o => (V.size _ m).symm.trans (List.prod_eq_zero (List.mem_map.2 ⟨w, i, o⟩)) |> Nat.succ_ne_zero _⟩
theorem along (m : (v, A) ∈ D) {η e} (r : Match D η e) {φ : Place → 𝔽} {ψ : Env → ℤ} (h : ∀ ξ e', Match D ξ e' → φ ξ = ψ e') :
    sumOn A φ η = (∑ i ∈ range (v.top + 1), ψ (update e v i) : ℤ) := by
  simpa [Dict.axes, summed] using r.over (E := [(v, A)]) V (by simpa using m) fun ξ e' x _ => h ξ e' x
theorem fix (m : (v, A) ∈ D) (le : k ≤ v.top) (h : Seen N D a f) : Seen N D (Tensor.fix.V a A k) fun W e => f W (update e v k) :=
  of (fun _ => (Has.self h.1).fix (proper V m)) fun θ W n η e r => (along V m r (ψ := fun e => if e v = k then f W e else 0) fun ξ e' s => by
    simp [s.get m, h.2 θ W n ξ e' s]).trans (by simp [Nat.lt_succ_of_le le])
/-- A run of the entries of x, on y. -/
theorem picked (m : (v, [x]) ∈ D) (m' : (u, [y]) ∈ D) (ne : u ≠ v) {n} (h : Seen N D a f) :
    Makes (mapOf.V [y] [x] (List.range' k n) >>= fun z => pure (Tensor.summed.V (z * a) [x])) (Seen N D · fun W e => f W (update e v (k + e u))) := by
  have p := proper V m; have q := proper V m'
  refine (makes_mapOf' (A := [y]) (List.forall_mem_append.2 ⟨q.2.1, p.2.1⟩)).bind fun z ⟨s, l, t⟩ => .pure (of (fun θ => ((s.2 θ).mul (.self h.1)).summed p.1 p.2.1) fun θ W o η e r => ?_)
  have lt {ξ e} (r : Match D ξ e) : e u < n := by have := V.size _ m'; have := r.ok u; simp at *; omega
  have := t (k + e u) (by simpa using lt r); rw [V.size _ m] at this
  refine (along V m r (ψ := fun e => if e v = k + e u then f W e else 0) fun ξ e' s => ?_).trans (by simp [ne, this])
  rw [← s.get m, ← s.get m', h.2 θ W o ξ e' s]; simp [lt s]
variable [Outline] [Stating]
theorem spelled {most} (h : Seen N D a f) : Says N (StateT.lift (Format.notNegative.V a most)) fun W => ∀ e, Ok e → Spelled (limbsFor most).size (f W e) :=
  ((Adds.notNegative' h.1.toFair (fun v m k => (h.1.plain v m k).elim) fun θ θ' W n n' η r _ => let ⟨e, m⟩ := V.env r
    (h.2 θ W n η e m).trans (h.2 θ' W n' η e m).symm).mono fun _ _ => trivial).congr fun θ W n =>
    have e ϑ (o : N ϑ W) := V.forall_iff (P := fun η => a.Lit η → Spelled (limbsFor most).size (a.val ϑ η)) fun η e m => by rw [h.2 ϑ W o η e m, imp_iff_right h.1.lit]
    ⟨fun k => (e θ n).1 (k θ n), fun k ϑ o => (e ϑ o).2 k⟩
theorem zero (h : Seen N D a f) : let C W := ∀ e, Ok e → (f W e : 𝔽) = 0; Says N (holds.V a) C ∧ Says N (StateT.lift (Format.rule.V a)) C :=
  have e θ W (o : N θ W) := V.forall_iff (P := fun η => a.Lit η → a.val θ η = 0) fun η e m => by rw [h.2 θ W o η e m, imp_iff_right h.1.lit]
  ⟨.holds h.1.toFair (fun v m k => (h.1.plain v m k).elim) e, .rule h.1.toFair (fun v m k => (h.1.plain v m k).elim) e⟩
end Seen
macro "seen_plain" : tactic => `(tactic| repeat' with_reducible first
  | assumption | exact Seen.ofNat | exact Seen.natCast | apply Seen.pow | apply Seen.sub | apply Seen.add | apply Seen.mul)
/-- Words on axes without masks. -/
theorem makes_plain {name shape swap n ixs gs} (h : ∀ θ W, N θ W → Reads W n (.flat name shape swap)) (le : bitsOf (backwards name) ≤ 48) (b : Bare A)
    (k : (Reading.flat name shape swap).counts A gs) (s : Spells D ixs gs) : Makes (fitted.V name A) (Seen N D · fun W => (KL.Spec.Ex.leaf n ixs).val W) := by
  rw [fitted.V, wordsOf.V, if_pos le]
  exact (showsOn_told b.sized).bind fun y z => .pure (.of (z.2.shows b).2 fun θ W o η e m => by rw [b.unmasked.bare]; exact ((h θ W o).at k m.range).trans (s η e m ▸ rfl))
/-- A bound of the rules that has no masks. -/
def Roomy (q : Room) (W : KL.Spec.World) : Prop := ∀ e, Ok e → Spelled q.limbs (q.a.val W e)
def Nought (a : KL.Spec.Ex) (W : KL.Spec.World) : Prop := ∀ e, Ok e → (a.val W e : 𝔽) = 0
omit [Setting] in
theorem zeros_hold {l W} : Rules.Hold { zero := l } W ↔ ∀ a ∈ l, Nought a W :=
  ⟨fun h a m e he => Cutting.cast_nil.1 ((h e he).zero a m), fun h e he => ⟨fun a m => Cutting.cast_nil.2 (h a m e he), nofun, nofun⟩⟩
omit [Setting] in
theorem met_plain {q W} : (Cutting.ask [] Once.unmasked q).Met W ↔ Roomy q W := by
  simp [Ask.Met, Roomy, Cutting.ask, Cutting.read, Cutting.ex, sums_unmasked, Ajar, Cutting.gates, show Once.unmasked.switch = 1 from rfl, show ∀ v, Once.unmasked.find v = none from fun _ => rfl]
namespace Lone
variable {p q : 𝔽}
theorem join {c r} (h : Lone a p) (g : Lone b q) (m : ∀ v, v ∈ c.axes ↔ v ∈ a.axes ∨ v ∈ b.axes) (k : ∀ θ, Has c θ fun _ => r) : Lone c r :=
  ⟨List.eq_nil_iff_forall_not_mem.2 fun w i => by simpa [h.1, g.1] using (m w).1 i, k⟩
theorem add (h : Lone a p) (g : Lone b q) : Lone (a + b) (p + q) := h.join g (fun _ => mem_add) fun θ => (h.2 θ).add (g.2 θ)
theorem sub (h : Lone a p) (g : Lone b q) : Lone (a - b) (p - q) := h.join g (fun _ => mem_sub) fun θ => (h.2 θ).sub (g.2 θ)
theorem mul (h : Lone a p) (g : Lone b q) : Lone (a * b) (p * q) := h.join g (fun _ => mem_mul) fun θ => (h.2 θ).mul (g.2 θ)
theorem one : Lone 1 1 := ⟨rfl, fun _ => Has.ofNat.congr (by simp)⟩
end Lone
theorem has_added {α θ} {l : List α} {φ : α → Place → 𝔽} {ys} (h : List.Forall₂ (fun x y => Has y θ (φ x)) l ys) : Has (added.V ys) θ fun η => (l.map (φ · η)).sum := by
  have (s ψ) (k : Has s θ ψ) : Has (ys.foldl (· + ·) s) θ fun η => ψ η + (l.map (φ · η)).sum := by
    induction h generalizing s ψ with
    | nil => exact k.congr (by simp)
    | cons z _ ih => exact (ih _ _ (k.add z)).congr (by simp [add_assoc])
  exact (this 0 _ Has.ofNat).congr (by simp)
theorem says_zero [Outline] [Stating] {U} {N : Tabs 𝔽 → U → Prop} {φ} (h : ∀ θ, Has a θ φ) : Says N (holds.V a) fun _ => ∀ η, InRange η → φ η = 0 :=
  .holds (h 0).1.toFair (fun v m k => ((h 0).1.plain v m k).elim) fun θ _ _ => forall₂_congr fun η r => by rw [(h θ).2 η r, imp_iff_right (h 0).1.lit]
theorem says_nought [Outline] [Stating] {U} {N : Tabs 𝔽 → U → Prop} {p : 𝔽} (h : ∀ θ, Has a θ fun _ => p) : Says N (holds.V a) fun _ => p = 0 :=
  (says_zero h).congr fun _ _ _ => ⟨(· 0 .zero), fun k _ _ => k⟩
end Readable.Menu.Said
