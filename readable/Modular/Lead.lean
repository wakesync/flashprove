-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- What a lead does for a late claim. -/
import Modular.Matrix
import Modular.Descent
set_option linter.unusedSectionVars false
noncomputable section
namespace Readable.Direct.Mod
variable [Setting]
/-- Riders that joined after so many sum-checks. -/
def aged (G : List F) (E : List (ℕ × Rider)) : Rider := fun θ => (E.map fun e => G[e.1]?.getD 1 * e.2 θ).sum
/-- The lead's constraints, its new numbers, what it leaves, and what cells and new numbers have to be. -/
structure Duty where
  (gaps : List Rider) (more : ℕ) (Post : Rest → Prop) (Owed : Rest → Tabs F → (ℕ → ℕ → ℕ → F) → (Number → Values) → Prop)
def LateClaim.V.Made (x : LateClaim.V) (x₀ : Readable.LateClaim.V) (more : ℕ) : Prop :=
  (LateClaim.V.out { x with phi := number 0 }).Made x₀ more ∧ x.q.raw = Setting.modulus
def Passes [Walk] (I I' : Order) (gaps : List Rider) : Prop :=
  (∀ δ ∈ gaps, Joins I I δ ∧ Joins I' I' δ) ∧ (I = I' ∨ ∃ δ ∈ gaps, Joins I I' δ)
variable (returns : List Number) (D : Duty)
/-- The claims on matrices and the riders E go into the sum. -/
def Takes [Walk] (take : Taking) (E : List (ℕ × Rider)) : Prop := ∀ I G lucky (x : LateClaim.V) (x₀ : Readable.LateClaim.V) back l d w r,
  Floor I lucky → Since I G → (∀ a ∈ x.named, a.Good) → (∀ t ∈ l, t.1.Good) →
  LateClaim.V.From { x with returned := back } { x₀ with returned := back } →
  x.returned = back ++ returns ∧ x₀.returned = back ++ returns ∧ x.carried = [] ∧ x.cells = [] ∧ x.unseen = 0 → StandsOn I d w r →
  Goes (take x l) d w fun y d' w' => d' = d ∧ StandsOn I d w' r ∧ y.Made x₀ D.more ∧ D.Post y.out.rest ∧
    ∀ θ z words, Limbs (weightsOf x₀.named) θ z → (∀ n ∈ returns, words n = kept θ n) → y.Carries θ words →
      D.Owed y.out.rest θ (z 0 [·, ·, ·, 0]) words → y.worth z words = x.worth z words + aged G (l.map (fun t => (t.2.2, (t.1.val · [] 0))) ++ E) θ
def Runs (lead : FV Taking) (held : List ℕ) : Prop := ∀ [Walk] R I J lucky lucky' (d : Descent.V) w first, held ⊆ R →
  Floor I lucky → Aging R J lucky' → (∀ G, Since (J G) G) → Passes I (J []) D.gaps → d.Aged R [] → d.matrices = [] → StandsOn I d w first →
  Goes lead d w fun take d' w' => (d'.sources = d.sources ∧ d'.vectors = d.vectors) ∧ ∃ G E, (∀ e ∈ E, e.1 ≤ G.length) ∧ d'.Aged R G ∧
    StandsOn (J G) d' w' (fun θ => d'.aged G first θ + aged G E θ) ∧ Takes returns D take E
variable [Walk] {I G lucky} {x : LateClaim.V} {x₀ d w r} {l : List (TermV × ℕ × ℕ)} in
theorem goes_addMatrices (Φ : Floor I lucky) (S : Since I G) (good : ∀ a ∈ x.named, a.Good) (h : ∀ t ∈ l, t.1.Good) (f : x.From x₀) (s : StandsOn I d w r) :
    Goes (l.foldlM LateClaim.addMatrix.V x) d w fun y d' w' => d' = d ∧ StandsOn I d w' r ∧ y.From x₀ ∧
      (y.left = x.left ∧ y.unseen = x.unseen ∧ y.cells = x.cells) ∧ ∀ θ z words, Limbs (weightsOf x₀.named) θ z → y.Carries θ words →
        x.Carries θ words ∧ y.worth z words = x.worth z words + aged G (l.map fun t => (t.2.2, (t.1.val · [] 0))) θ := by
  induction l generalizing x w with
  | nil => exact .pure ⟨rfl, s, f, ⟨rfl, rfl, rfl⟩, fun _ _ _ _ k => ⟨k, by simp [aged]⟩⟩
  | cons t l ih =>
    rw [List.forall_mem_cons] at h
    refine (goes_addMatrix Φ S good h.1 f s).then ?_
    rintro y _ w ⟨rfl, s, f', e, val⟩
    refine (ih ((show y.named = x.named from f'.1.named.trans f.1.named.symm) ▸ good) h.2 f' s).mono fun z _ _ ⟨a, b, c, u, v⟩ =>
      ⟨a, b, c, by simp [u, e], fun θ z words lim k => ?_⟩
    obtain ⟨k, v⟩ := v θ z words lim k; exact (val θ z words lim k).imp_right fun e => by simp [v, e, aged, add_assoc]
theorem runs_plain {first} (h : Leading first) : Runs [] ⟨[], 0, fun x => x.cells = [] ∧ x.unseen = 0, fun _ _ _ _ => True⟩ (Lead.plain.V first) [] := by
  intro _ R I J _ _ d w r _ _ _ _ pass old none s
  obtain rfl := pass.2.resolve_right nofun; obtain ⟨ways, keeps, e⟩ := h d s.1.ways
  refine .bind (Walk.mono (Q := fun p w' => p = ((), { d with ways }) ∧ w' = w) (e ▸ Walk.pure ⟨rfl, rfl⟩) ?_)
  rintro _ _ ⟨rfl, rfl⟩
  refine .pure ⟨⟨rfl, rfl⟩, [], [], nofun, { old with }, ⟨{ s.1 with ways := keeps }, trivial, same_rider s.2.2 fun _ => by
    simp [aged, Descent.V.aged, none, Descent.V.owed]⟩, fun I G _ x x₀ back l d w r Φ S good ok f ⟨a, b, _, c⟩ s => ?_⟩
  rw [List.append_nil] at a b; replace f : x.From x₀ := by convert f using 1 <;> [rw [← a]; rw [← b]]
  exact (goes_addMatrices Φ S good ok f s).mono fun y _ _ ⟨a, b, u, e, v⟩ => ⟨a, b, ⟨u.1.made, u.2⟩, by
    simp [LateClaim.V.rest, LateClaim.V.out, LateSum.V.out, e, c], fun θ z words lim _ k _ => by simpa using (v θ z words lim k).2⟩
theorem aged_gained [Walk] {G E c θ} (h : ∀ e ∈ E, e.1 ≤ G.length) : aged (gained G c) E θ = c * aged G E θ := by
  rw [aged, aged, ← List.sum_map_mul_left, List.map_congr_left fun e m => by rw [gained_at (h e m), Option.getD_some, mul_assoc]]
variable [Walk] {J J' : List F → Order} {E : List (ℕ × Rider)} {R G lucky}
/-- The order in which E rides along. -/
def riding (J : List F → Order) (E : List (ℕ × Rider)) (G : List F) : Order := fun K w r =>
  (∀ e ∈ E, e.1 ≤ G.length) ∧ J G K w fun θ => r θ + aged G E θ
theorem Aging.riding (A : Aging R J lucky) : Aging R (riding J E) lucky where
  floor G := have Φ := A.floor G; have swap {K w} {r x y : Rider} (h : J G K w fun θ => r θ + x θ + y θ) := same_rider h fun _ => add_right_comm ..
    ⟨fun m h => Walk.mono (Φ.quiet m h.2) fun _ _ q => ⟨q.1, h.1, q.2⟩, fun h => Walk.mono (Φ.known (swap h.2)) fun _ _ q => ⟨h.1, q⟩,
    fun h => Walk.mono (Φ.rows h.2) fun _ _ q => ⟨h.1, q⟩, fun a b h => Walk.mono (Φ.claim a b (swap h.2)) fun _ _ q => ⟨h.1, q⟩,
    .imp_right Φ.forget, fun a h => Walk.mono (Φ.defer a (swap h.2)) fun _ _ q => ⟨h.1, q⟩,
    fun h => Walk.mono (Φ.foretell h.2) fun _ _ q => ⟨⟨h.1, q.1⟩, q.2⟩, fun a h => Walk.mono (Φ.vector a h.2) fun _ _ q => ⟨⟨h.1, q.1⟩, q.2⟩⟩
  ages h := Walk.mono (A.ages h.2) fun _ _ q => ⟨q.1, h.1, q.2⟩
  move keys a plain reads h := Walk.mono (A.move keys a plain reads (same_rider h.2 fun _ => add_right_comm ..)) fun _ _ q => Walk.mono q
    fun _ _ ⟨D, l, s, c, j⟩ => ⟨D, l, s, c, fun e m => (h.1 e m).trans (by simp [gained]), same_rider j fun _ => by rw [aged_gained h.1]; ring⟩
theorem Joins.riding {δ} (h : Joins (J G) (J' G) δ) : Joins (riding J E G) (riding J' E G) δ := fun _ _ _ s =>
  Walk.mono (h _ _ s.2) fun _ _ q => ⟨s.1, same_rider q fun _ => add_right_comm ..⟩
theorem Turn.riding {rules n θ} (h : Turn R J J' lucky rules n θ) : Turn R (riding J E) (riding J' E) lucky rules n θ :=
  ⟨h.Φ.riding, h.Φ'.riding, h.good, fun G a m R z => let ⟨a, b, c⟩ := h.join G a m R z; ⟨a.riding, b.riding, (c · · |>.riding)⟩,
    h.fails, h.why.imp_right (congrArg (Mod.riding · E))⟩
end Readable.Direct.Mod
