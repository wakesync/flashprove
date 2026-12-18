-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The twins of a page. -/
import Direct.Twins.Stack
import Direct.RerunMath
import Direct.Played
import Prover.Rerun
noncomputable section
namespace Readable.Direct
open KL
section
variable [Setting] {ω : World}
omit [Setting] in
/-- Maps between arrays of given shapes have numbers. -/
theorem numbered (a b : List ℕ) : ∃ f : ℕ → Values → Values, ∀ Φ : Values → Values, ∃ n, ∀ x, f n x = clip b (Φ (clip a x)) := by
  classical
  obtain ⟨g, onto⟩ := exists_surjective_nat (({l // l ∈ box a} → F) → {l // l ∈ box b} → F)
  refine ⟨fun n x l => if h : l ∈ box b then g n (x ·) ⟨l, h⟩ else 0, fun Φ => ?_⟩
  obtain ⟨n, e⟩ := onto fun x l => Φ (fun i => if h : i ∈ box a then x ⟨i, h⟩ else 0) l
  exact ⟨n, fun x => funext fun l => by simp [e, mem_box, clip]; rfl⟩
def applies (a b : List ℕ) (Φ : Values → Values) (p : ArrV) : V LeafV := pure { shape := b, entry := Φ (clip (tops a) p) }
open Classical in
def V.polynomialIn (w y : LeafV) (n : ℕ) : V (ArrV → V LeafV) := fun k s => .any fun l =>
  let Φ := (numbered (tops w.shape) (tops y.shape)).choose l.sum
  if clip (tops w.shape) w = w → Along n w (clip (tops y.shape) y) Φ then k (applies w.shape y.shape Φ) s else .fail
/-- Copies hold the arrays σ, as far as these are seen. -/
def Copied (ω : World) (seen : Seen → Prop) (copy : Std.HashMap ℕ ℕ) (σ : Leaves F) : Prop :=
  ∀ i, seen (.leaf i) → (Itself i → Itself (copy.getD i i)) ∧ ω.Holds (copy.getD i i) (σ i)
theorem defineAgain_plays {ρ last result t st} (l : List Definition) (scoped' : ∀ q ∈ l, ω.Scopes q.2.1 q.2.2)
    (coins : ∀ x, ω.has x → ∀ k n, ω.seen (.coin k n) → x.ρ k = ρ k) : ∀ {copy σ ω' s copy' s'}, ω ≤ ω' → Copied ω' ω.seen copy σ → Means ω' s st →
    defineAgain l copy s = .ok copy' s' → (∀ ω'', ω' ≤ ω'' → Copied ω'' ω.seen copy' (rerun ρ l σ) → Means ω'' s' st → Acted last result s'.script ω'' t) →
    Acted last result s.script ω' t := by
  induction l with
  | nil => intro _ _ _ _ _ _ _ c m run go; cases run; exact go _ le_rfl c m
  | cons q l ih =>
    intro copy σ ω' s _ _ le c m run go
    obtain ⟨a, b, d⟩ := scoped' q (.head _)
    have seen i u := c i ((a i u).resolve_right id)
    have inScope : ω'.Scopes q.2.1 (q.2.2.map (.reid fun i => copy.getD i i)) := ⟨fun i u => by
      rw [ids_reid] at u; obtain ⟨j, v, rfl⟩ := List.mem_map.1 u; exact .inl (seen j v).2.1, fun k u => (b k (names_reid .. ▸ u)).imp fun _ => le.2.2.1 _,
      List.forall_mem_map.2 fun t u => (free_reid _ t).symm ▸ d.1 t u, d.2⟩
    have value x (u : ω'.has x) : bodyVal x.τ x.ρ q.2.1 [] (q.2.2.map (.reid fun i => copy.getD i i)) = bodyVal σ ρ q.2.1 [] q.2.2 :=
      congrArg _ (funext fun _ => (sumT_reid ..).trans (sumT_congr _ (fun i v => (seen i v).2.2 x u)
        (fun k v => let ⟨n, v⟩ := b k v; coins x (le.2.1 x u) k n v) fun _ _ _ _ => rfl))
    have up := ω'.le_and [.leaf s.script.computed] fun τ _ _ _ => τ s.script.computed = bodyVal σ ρ q.2.1 [] q.2.2
    refine .define (fun _ => inScope) (fun _ => value) (Plays.of (ih (fun y u => scoped' y (.tail _ u)) (le.trans up) (fun i u => ?_) (m.define (fun _ => inScope) fun _ => value) run fun _ v => go _ (up.trans v)))
    rw [Std.HashMap.getD_insert]; dsimp only; split
    · cases eq_of_beq ‹_›; exact ⟨fun _ => computed_itself s.script, .inr (.head _), fun _ v => v.2.trans (by simp)⟩
    · rw [Function.update_of_ne (by rintro rfl; simp at *)]; exact ⟨(c i u).1, .inl (c i u).2.1, fun x v => (c i u).2.2 x v.1⟩
@[den] theorem den_polynomialIn {w y w' y' n} (h : den ω w w') (g : den ω y y') : den ω (polynomialIn w y n) (V.polynomialIn w' y' n) := by
  intro ω le s st _ _ k last result m run go
  replace h := Sem.mono le h; replace g := Sem.mono le g
  ran [polynomialIn] at run; obtain ⟨-, plain, few, rfl, rfl⟩ := run
  have tame l : Tame l := by simp [Tame, Parameters.lazy, ← m.parameters, plain]
  generalize e : dependent _ _ = x at few go
  have kept q (u : q ∈ x.1) := m.steps _ (Array.mem_toList_iff.1 (mem_dependent (e ▸ u))) _ _ _ rfl (tame _)
  obtain ⟨z, same, Φ, is, along⟩ : ∃ z : Point, (∀ x, ω.has x → Steady ω.seen x z) ∧ ∃ Φ, ((∃ x, ω.has x) → Φ = fun p => rerun z.ρ x.1 (Function.update z.τ w.id p) y.id) ∧ Along n w' y' Φ := by
    by_cases some : ∃ x, ω.has x
    · obtain ⟨z, u⟩ := some
      have := along (fun _ _ _ v => (m.steps _ (Array.mem_toList_iff.1 v) _ _ _ rfl (tame _)).2 z u) w.id y.id
      rw [e, h.2.2 z u, g.2.2 z u] at this
      exact ⟨z, (m.steady · z · u), _, fun _ => rfl, this.1, fun a b l => (this.2 a b l).mono few⟩
    · exact ⟨⟨0, 0, 0, 0, 0⟩, fun x u => (some ⟨x, u⟩).elim, fun _ => y', (absurd · some), rfl, fun _ _ _ => .const _⟩
  obtain ⟨i, code⟩ := (numbered (tops w'.shape) (tops y'.shape)).choose_spec Φ
  refine .any [i] ?_
  dsimp only; rw [List.sum_singleton, funext code, if_pos (along.clip ·)]
  refine go _ le_rfl _ _ (fun ω₁ l₁ p p' d => ?_) m
  simp only [applies, clip_clip]
  have : den ω₁ (define "point" ⟨w.shape, p⟩ : P Leaf) (V.define ⟨w'.shape, p'⟩) := den_define ⟨h.1, d.2⟩
  refine den_bind (M := P) (g := fun q : LeafV => V.define ⟨y'.shape, Φ q⟩) this fun ω₂ l₂ q q' c ω₃ l₃ s st _ _ k last result m run go => ?_
  obtain ⟨copy, _, r, run⟩ := ok_bind.1 run
  have le := l₁.trans (l₂.trans l₃); replace c := Sem.mono l₃ c
  refine defineAgain_plays (σ := Function.update z.τ w.id q') x.1 (fun q u => (kept q u).1) (fun x u => (same x u).2) le (fun i u => ?_) m r fun ω₄ l₄ copied m =>
    have := copied y.id g.2.1.2.1
    den_define (a := Leaf.mk (copy.getD y.id y.id) y.shape) (b := ⟨y'.shape, Φ q'⟩) ⟨g.1, den_leaf (a := ⟨copy.getD y.id y.id, y.shape⟩)
      (b := { shape := y'.shape, entry := Φ q' }) ⟨g.1, ⟨this.1 g.2.1.1, this.2.1, nofun⟩, fun v u =>
      (this.2.2 v u).trans (by rw [is ⟨v, (le.trans l₄).2.1 v u⟩])⟩⟩ _ le_rfl _ _ _ _ _ _ _ m run fun _ v => go _ (l₄.trans v)
  obtain rfl | ne := eq_or_ne i w.id
  · simpa using ⟨fun _ => c.2.1.1, c.2.1.2.1, c.2.2⟩
  · rw [Function.update_of_ne ne, show Std.HashMap.getD _ i i = i by simp [Std.HashMap.getD_insert, ne.symm]]
    exact ⟨id, le.2.2.1 _ u, fun v a => (same v (le.2.1 v a)).1 i u⟩
open Classical in
theorem wp_polynomialIn [Judge] {w y : LeafV} {n s Q} (boxed : clip (tops w.shape) w = w)
    (h : ∀ Φ, Along n w (clip (tops y.shape) y) Φ → Q (applies w.shape y.shape Φ) s) : wp (V.polynomialIn w y n) s Q :=
  fun _ _ a => Judge.any fun _ => holds_ite fun c => a _ _ (h _ (c boxed))
section
open Finset
local notation "c" => Setting.parameters.cards
/-- The claim at the delegation point, for outputs y. -/
def oldClaim (wholes : List SecretV) (sizes : List ℕ) (μ : Meanings) (y : Values) : F := ((wholes.zip (sizes.zip (starts sizes))).map fun q =>
  ∑ card ∈ range c, ∑ i ∈ range q.2.1, y [card, q.2.2 + i] * q.1.at μ 1 [card, i]).sum - y [0, sizes.sum]
def linePowers (g : ℕ → F) (t : F) : F := ∑ k ∈ range 64, t ^ (k + 1) * g k
/-- The point of the line through w, where m holds the mask. -/
def onLine (rows : ℕ) (w m : Values) (t : F) : Values := fun l => w l + t * clip (tops [rows, c]) (fun l => m [l[1]!, 64 + l[0]!]) l
end
def coefficients (f : F → F) : ℕ → F := Classical.epsilon fun g => ∀ t, f t - linePowers g t = f 0
/-- What steps without messages return. -/
def V.result (m : V LeafV) : Values := match m (fun y _ => .accept [y]) .start with | .accept [y] => y | _ => 0
@[den] theorem den_line {a : (Arr → P Leaf) × Secret × Leaf × List Secret × List ℕ} {b} : den ω a b → den ω (hint "line" a) (V.ghost fun m => m.say fun h l =>
    coefficients (fun t => oldClaim b.2.2.2.1 b.2.2.2.2 (m.meanings h) (b.1 ⟨[], onLine b.2.2.1.shape[0]! b.2.2.1 (m.of b.2.1 h) t⟩).result) l[0]! + m.of b.2.1 h [0, l[0]!]) :=
  fun _ => den_hint
end
twin_structure Line
twin drawLine Line.claim claimWords alongLine
end Readable.Direct
