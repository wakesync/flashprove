-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
Hide/Twin2/StopL.lean: Stop through the wrapper for links: steps at a ghost with a link's step. About definitions, not programs.
-/
import Hide.Twin2.LessL
set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace FlashProve.Compiler.Twin2
open VerifiableInference FlashProve.Compiler.Twin
variable {I : Interface} {LinkFile P G Z Z' Q : Type}

theorem More.image {Inv : P → (G → ℝ≥0∞) → Prop} {Inv' : Q → (G → ℝ≥0∞) → Prop} {m : G → ℝ≥0∞} {k k₀ : G → PMF (Option (Z × P))} {δ : ℝ≥0∞} (h : More Inv m k k₀ δ) (φ : Z × P → Z' × Q)
    (sum : ∀ (q : Q) (w : Z × P → G → ℝ≥0∞), (∀ z, (φ z).2 = q → Inv z.2 (w z)) → ∀ c : Z × P → Prop, (∀ z, c z → (φ z).2 = q) → Inv' q fun g => ∑' z, if c z then w z g else 0) :
    More Inv' m (fun g => (k g).map (Option.map φ)) (fun g => (k₀ g).map (Option.map φ)) δ where
  le g z o := by rw [map_some, map_some]; exact ENNReal.tsum_le_tsum fun a => by split_ifs; exacts [h.le g a o, le_rfl]
  lost := by simpa only [map_none] using h.lost
  next z := by
    have := sum z.2 (fun a g => m g * k₀ g (some a)) (fun a _ => h.next a) (z = φ ·) fun a e => e ▸ rfl
    simp only [map_some, ← ENNReal.tsum_mul_left, mul_ite, mul_zero]
    convert this

/-- Steps with links. -/
def linkSteps (k : Steps I P G) (link : G → P → ℕ → PMF (Option (LinkFile × P))) (budget : LinkBudget) : Steps (I.withLinks LinkFile) (List Served × P) G where
  query g p x := (k.query g p.2 x).map (Option.map fun y => (y.1, p.1, y.2))
  batch g p b := if budget.Allows p.1 b.mode then match b.mode with
      | none => (link g p.2 (p.1.count .link + 1)).map (Option.map fun y => ((none, some (.inr y.1), b.corrupted.map (·, none)), p.1 ++ [.link], y.2))
      | some mode => (k.batch g p.2 ⟨mode, b.members⟩).map (Option.map fun y => ((some mode, some (.inl y.1.2.1), y.1.2.2.map fun own => (own.1, some own.2)), p.1 ++ [.batch], y.2))
    else (PMF.pure (some ((), p.2))).map (Option.map fun y => ((b.mode, none, b.corrupted.map (·, none)), p.1 ++ [.refused], y.2))
  part g p turn a := (batchAt p.1 turn).elim ((PMF.pure (some (none, p.2))).map (Option.map fun y => (y.1, p.1, y.2))) fun n => (k.part g p.2 n a).map (Option.map fun y => (y.1, p.1, y.2))

def ghostLink (k : Steps I P G) (s) (link : G → P → ℕ → PMF (Option (LinkFile × P))) (t : (k.world s).State) (n : ℕ) : OptionT PMF (LinkFile × (k.world s).State) :=
  OptionT.mk ((link t.2 t.1 n).map (Option.map fun y => (y.1, y.2, t.2)))

variable (k : Steps I P G) (s : PMF (Option (Commitment × I.Published × P × G))) (link : G → P → ℕ → PMF (Option (LinkFile × P))) (budget : LinkBudget)

def ghostStart : PMF (Option (Commitment × I.Published × (List Served × P) × G)) := s.map (Option.map fun y => (y.1, y.2.1, ([], y.2.2.1), y.2.2.2))

theorem linkSteps_less : Less ((linkSteps k link budget).world (ghostStart s)) ((k.world s).withLinks (ghostLink k s link) budget) (fun t => (t.1.1, t.1.2, t.2)) id (fun t u => (t.1.1, t.1.2, t.2) = u) (fun _ => True) ∧
    Less ((k.world s).withLinks (ghostLink k s link) budget) ((linkSteps k link budget).world (ghostStart s)) id (fun t => (t.1.1, t.1.2, t.2)) (fun u t => u = (t.1.1, t.1.2, t.2)) fun _ => True := by
  have two : ∀ {A B C B' C' D : Type} (p : PMF (Option A)) (f : A → B) (f' : B → C) (f'' : C → D) (g : A → B') (g' : B' → C') (g'' : C' → D), (∀ a, f'' (f' (f a)) = g'' (g' (g a))) →
      ((p.map (Option.map f)).map (Option.map f')).map (Option.map f'') = ((p.map (Option.map g)).map (Option.map g')).map (Option.map g'') := fun p f f' f'' g g' g'' e => by
    simp only [maps_one]; exact congrArg (fun h => p.map (Option.map h)) (funext e)
  have st : ((k.world s).withLinks (ghostLink k s link) budget).start.run.map (Option.map fun x => (x.1, x.2.1, id x.2.2)) =
      ((linkSteps k link budget).world (ghostStart s)).start.run.map (Option.map fun x => (x.1, x.2.1, x.2.2.1.1, x.2.2.1.2, x.2.2.2)) := by
    rw [run_start]; exact maps_eq _ fun _ => rfl
  have q : ∀ t : (List Served × P) × G, (∀ x, (((k.world s).withLinks (ghostLink k s link) budget).query (t.1.1, t.1.2, t.2) x).run.map (Option.map fun y => (y.1, id y.2)) =
        (((linkSteps k link budget).world (ghostStart s)).query t x).run.map (Option.map fun y => (y.1, y.2.1.1, y.2.1.2, y.2.2))) ∧
      (∀ x, (((k.world s).withLinks (ghostLink k s link) budget).batch (t.1.1, t.1.2, t.2) x).run.map (Option.map fun y => (y.1, id y.2)) =
        (((linkSteps k link budget).world (ghostStart s)).batch t x).run.map (Option.map fun y => (y.1, y.2.1.1, y.2.1.2, y.2.2))) ∧
      ∀ n x, (((k.world s).withLinks (ghostLink k s link) budget).part (t.1.1, t.1.2, t.2) n x).run.map (Option.map fun y => (y.1, id y.2)) =
        (((linkSteps k link budget).world (ghostStart s)).part t n x).run.map (Option.map fun y => (y.1, y.2.1.1, y.2.1.2, y.2.2)) := fun t => by
    refine ⟨fun x => (congrArg (PMF.map _) (run_then _ _)).trans (two _ _ _ _ _ _ _ fun _ => rfl), fun ⟨move, members⟩ => ?_, fun n x => ?_⟩
    · show _ = PMF.map _ (PMF.map _ (ite _ _ _))
      by_cases a : budget.Allows t.1.1 move
      · rw [if_pos a]
        cases move with
        | none => rw [run_link _ _ _ _ _ a]; exact two _ _ _ _ _ _ _ fun _ => rfl
        | some mode => rw [run_batch _ _ _ _ _ a]; exact two _ _ _ _ _ _ _ fun _ => rfl
      · rw [if_neg a, run_refused _ _ _ _ _ a]; simp only [PMF.pure_map]; exact PMF.pure_map ..
    · show _ = PMF.map _ (PMF.map _ (Option.elim _ _ _))
      cases e : batchAt t.1.1 n with
      | none => rw [run_part_none _ _ _ _ e]; simp only [Option.elim, PMF.pure_map]; exact PMF.pure_map ..
      | some b => rw [run_part _ _ _ _ e]; exact two _ _ _ _ _ _ _ fun _ => rfl
  exact ⟨⟨le_of_eq_underA st, fun _ _ _ _ e => e, fun _ => .refl _, fun t _ e x => e ▸ le_of_eq_underA ((q t).1 x), fun _ _ _ _ _ _ _ _ e => e, fun t _ e x _ => e ▸ le_of_eq_underA ((q t).2.1 x),
      fun _ _ _ _ _ _ _ _ _ e => e, fun t _ e n x => e ▸ le_of_eq_underA ((q t).2.2 n x), fun _ _ _ _ _ _ _ _ _ e => e⟩,
    ⟨le_of_eq_underA st.symm, fun _ _ _ _ e => e, fun _ => .refl _, fun _ t e x => e ▸ le_of_eq_underA ((q t).1 x).symm, fun _ _ _ _ _ _ _ _ e => e, fun _ t e x _ => e ▸ le_of_eq_underA ((q t).2.1 x).symm,
      fun _ _ _ _ _ _ _ _ _ e => e, fun _ t e n x => e ▸ le_of_eq_underA ((q t).2.2 n x).symm, fun _ _ _ _ _ _ _ _ _ e => e⟩⟩

variable {k s link budget} {k₀ : Steps I P G} {Inv : P → (G → ℝ≥0∞) → Prop} {ε : ℝ≥0∞}

/-- **Stop with links**: the link's step is the same in both worlds and hands Inv on; Inv is closed under sums. -/
theorem stops_links (h : Stops k k₀ Inv (fun _ => True) ε 0 0) (sum : ∀ (J : Type) p (w : J → G → ℝ≥0∞), (∀ j, Inv p (w j)) → Inv p fun g => ∑' j, w j g) (zero : ∀ p, Inv p fun _ => 0)
    (linked : ∀ p m n, 1 ≤ n → n ≤ budget.links → Inv p m → ∀ z, Inv z.2 fun g => m g * link g p n (some z)) (start : ∀ c u p, Inv p fun g => s (some (c, u, p, g)))
    (scheduler) {adversary : Commitment → I.Published → Adversary (I.withLinks LinkFile)} {q n : ℕ} (bounded : ∀ c u, (adversary c u).Bounded q n 0) (b : ℕ) :
    (((k.world s).withLinks (ghostLink k s link) budget).experiment scheduler adversary b).run none ≤ (((k₀.world s).withLinks (ghostLink k₀ s link) budget).experiment scheduler adversary b).run none + q * ε := by
  have im : ∀ {Z Z' : Type} {m k k₀ δ}, More Inv (Z := Z) m k k₀ δ → ∀ (f : Z × P → Z') (l : List Served),
      More (fun p : List Served × P => Inv p.2) m (fun g => (k g).map (Option.map fun y => (f y, l, y.2))) (fun g => (k₀ g).map (Option.map fun y => (f y, l, y.2))) δ := fun h f l =>
    More.image h _ fun q w a c b => sum _ _ _ fun z => by
      by_cases e : c z
      · simp only [if_pos e]; exact (congrArg Prod.snd (b z e) :) ▸ a z (b z e)
      · simp only [if_neg e]; exact zero _
  have still : ∀ {Z : Type} (z : Z) p m, Inv p m → More Inv m (fun _ => PMF.pure (some (z, p))) (fun _ => PMF.pure (some (z, p))) 0 := fun z p m i => More.same fun y => by
    by_cases e : y.2 = p
    · exact e ▸ h.scale p m _ i
    · have : (PMF.pure (some (z, p))) (some y) = 0 := by rw [PMF.pure_apply, if_neg fun q => e (by cases q; rfl)]
      simpa only [this, mul_zero] using zero _
  have S : Stops (linkSteps k link budget) (linkSteps k₀ link budget) (fun p => Inv p.2) (fun _ => True) ε 0 0 :=
    { scale := fun p => h.scale p.2
      query := fun p m x i => im (h.query p.2 m x i) _ _
      batch := fun p m ⟨move, members⟩ _ i => by
        by_cases a : budget.Allows p.1 move
        · cases move with
          | none => simp only [linkSteps, if_pos a]; exact im (More.same (linked p.2 m _ (link_range a).1 (link_range a).2 i)) _ _
          | some mode => simp only [linkSteps, if_pos a]; exact im (h.batch p.2 m _ trivial i) _ _
        · simp only [linkSteps, if_neg a]; exact im (still () p.2 m i) _ _
      part := fun p m n a i => by
        simp only [linkSteps]
        cases batchAt p.1 n with
        | none => exact im (still none p.2 m i) _ _
        | some b => exact im (h.part p.2 m b a i) _ _ }
  refine ((linkSteps_less k s link budget).2.experiment (fun _ _ _ => trivial) adversary b).trans ((S.experiment (fun _ _ _ => trivial) (fun c u p => ?_) bounded b).trans
    (add_le_add ((linkSteps_less k₀ s link budget).1.experiment (fun _ _ _ => trivial) adversary b) (by simp)))
  by_cases e : p.1 = []
  · have : ∀ g, ghostStart s (some (c, u, p, g)) = s (some (c, u, p.2, g)) := fun g => by
      rw [ghostStart, map_some]
      exact (tsum_eq_single ((c, u, p.2, g) : Commitment × I.Published × P × G) fun y ne => if_neg fun q => ne (by cases q; rfl)).trans (if_pos (by rw [← e]))
    exact (funext this : _ = _) ▸ start c u p.2
  · have : ∀ g, ghostStart s (some (c, u, p, g)) = 0 := fun g => by_contra fun nz => by obtain ⟨_, -, q⟩ := map_support nz; cases q; exact e rfl
    exact (funext this : _ = _) ▸ zero _

end FlashProve.Compiler.Twin2
