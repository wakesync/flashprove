-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The identity that closes a late claim, for soundness. -/
import Floats.Vault
import Floats.SumMath
import Direct.Sheet
import Direct.FingerprintSteps
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical
namespace Readable.Direct
open KL hiding State
open Finset
variable [Setting]
local notation "c" => cardCount
variable {x : LateSum.V} {p : SecretV × SecretV} {μ : Meanings} {o : Oracles.V} {s : State}
structure Roomed (x : LateSum.V) (p : SecretV × SecretV) : Prop where
  small : LateSum.most.V x c + 257 * 2 ^ (LateSum.width.V x c - 1) < 2 ^ 127 ∧ (∀ y ∈ x.weights, y.1.bits ≤ 16) ∧ c ∣ 8
  (k : p.1.Picks ∧ Even p.1.key ∧ p.1.shape = [c, 8 / c, 1]) (carries : p.2.Picks ∧ Even p.2.key ∧ p.2.shape = [c, 80 / c, 1])
def _root_.Readable.LateSum.V.named (x : LateSum.V) : List Number := x.numbers.map (·.2) ++ x.returned
def _root_.Readable.LateSum.V.ids (x : LateSum.V) : List ℕ := (LateSum.claims.V x).map (·.1.id)
/-- What the spelled terms have to add. -/
def _root_.Readable.LateSum.V.due (x : LateSum.V) (u : LeafV × LeafV) : Load := fun θ μ => u.1 [0] * x.spelt (u.2 [1]) (x.read θ) (·.at μ)
theorem spec_room : Spec (LateSum.room.V x c) μ o s 0 0 fun p _ _ _ => Roomed x p := fun r h => by
  unfold LateSum.room.V
  refine wp_bind (wp_lift (wp_require fun a => wp_bind (spec_add.use r h fun k _ _ _ l f b e => wp_bind (wp_lift (wp_ghost
      (wp_bind
    (spec_add.use r f fun u _ _ _ l' f' d e' => wp_bind (wp_lift (wp_ghost (wp_pure ⟨_, later_trans l l', f', ⟨by simpa using a,
      ⟨b.2.2.1, b.2.2.2.1, b.2.2.2.2.2.2.1⟩, d.2.2.1, d.2.2.2.1, d.2.2.2.2.2.2.1⟩, fun g => e (e' g).1⟩))))))))))
/-- Word i, where each card holds a run of n. -/
def inRuns (n : ℕ) (y : Values) (i : ℕ) : F := y [i / n, i % n, 0]
theorem sum_runs {m} (h : c ∣ m) (g : ℕ → F) (y : Values) :
    ∑ card ∈ range c, ∑ i ∈ range (m / c), g (m / c * card + i) * y [card, i, 0] = ∑ i ∈ range m, g i * inRuns (m / c) y i := by
  conv_rhs => rw [show range m = range (c * (m / c)) by rw [Nat.mul_div_cancel' h], sum_digits]
  refine sum_congr rfl fun _ _ => sum_congr rfl fun i u => ?_
  have := mem_range.1 u
  rw [inRuns, Nat.mul_add_mod, Nat.mod_eq_of_lt this, Nat.mul_add_div (by omega), Nat.div_eq_of_lt this, add_zero]
theorem box_runs {m i} (h : c ∣ m) (lt : i < m) : InBox [i / (m / c), i % (m / c), 0] [c, m / c, 1] := by
  have := Nat.mul_div_cancel' h; generalize m / c = n at *; subst this
  exact .cons (Nat.div_lt_of_lt_mul (mul_comm c n ▸ lt)) (.cons (Nat.mod_lt _ (Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt
      lt))) (.cons one_pos .nil))
/-- The identity at X, with P for the spelled sum. -/
def slackAt (x : LateSum.V) (p : SecretV × SecretV) (X P : F) (μ : Meanings) : F :=
  slack X P x.modulus (inRuns (8 / c) (p.1.at μ)) (inRuns (80 / c) (p.2.at μ))
theorem wp_atPoint [Judge] (room : Roomed x p) (fine : s.Fine) {G : Polynomial F} (low : G.natDegree ≤ 80) (r : F) (Δ : F → F) :
    wp (LateSum.atPoint.V x c p.1 p.2) s fun u s' => let κ := u.1 [0]; let X := u.2 [1]
      Powers κ X u ∧ Gains s s' (κ * slackAt x p X 0 ·) ∧ (Strictly → (G.eval X = 0 → G = 0) ∧ (r + κ * Δ X = 0 → r = 0 ∧ Δ X
          = 0)) := by
  unfold LateSum.atPoint.V
  refine wp_bind (wp_drawPoint (P := 0) (Y := 0) (X := 80) (a := 0) (b := 0) ⟨by simp, by simp⟩ le_rfl (by decide)
      (by decide) (fun _ => G.coeff)
    fun z _ _ tells => wp_bind (wp_pure (wp_bind (wp_newWork (wp_bind (wp_luckyBatch (fun _ : Unit => r) (fun _ _ => Δ (z [1]))
    fun k _ _ one luck => wp_bind (wp_define fun A _ a => wp_bind (wp_define fun B _ b => wp_bind (wp_pure (wp_bind
        (wp_define fun q _ e =>
    wp_bind (wp_pure ?_))))))))))))
  replace a j (h : j < 81) : A [j] = k.val 0 * z [1] ^ j := a _ (.cons h .nil)
  replace b j (h : j < 81) : B [j] = z [1] ^ j := b _ (.cons h .nil)
  replace e : q [] = k.val 0 * spellAt 4 false (z [1]) x.modulus := by
    rw [e _ .nil, spellAt, mul_sum]; dsimp only [onNone_nil]
    refine sum_congr rfl fun d m => ?_
    have := mem_range.1 m; rw [a _ (by omega), mul_assoc]; simp [digitsBy, digitAt, KL.digitOf, digitBase, digitOff, clip_cons_le (Nat.le_of_lt_succ this)]
  have eight := room.small.2.2; have := room.k.1.linear; have := room.carries.1.linear
  refine wp_then (wp_claim (((fine.at _ _).at _ _).at _ _) (.neg (.sum fun _ _ => .sum fun _ _ => .left _ (.at _ ‹_›)) : Lin
      _)) fun _ _ g =>
    wp_then (wp_claim g.1.fine (.sum fun _ _ => .sum fun _ _ => .left _ (.at _ ‹_›) : Lin _)) fun _ _ g' => wp_pure ?_
  simp only [a 0 (by decide), b 1 (by decide), pow_zero, mul_one, pow_one]
  refine ⟨fun j h => ⟨a j h, b j h⟩, ((g.1.trans g'.1).congr fun μ => ?_).at.at.at, fun l => ⟨fun v => ?_, fun v => ?_⟩⟩
  · simp only [Pi.add_apply, add_assoc]
    rw [sum_runs eight fun i => q [] * B [9 * i], sum_runs (eight.trans (by decide)) fun i => A [1 + i] - _ * A [i], slackAt,
        slack,
      zero_sub, mul_sub, mul_neg, sub_eq_add_neg]
    simp only [mul_sum, ← sum_neg_distrib]
    refine congrArg₂ _ ?_ ?_ <;> refine sum_congr rfl fun i m => ?_ <;> have := mem_range.1 m
    · rw [e, b _ (by omega)]; ring
    · rw [a _ (by omega), a _ (by omega)]; push_cast; ring
  · rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le low)] at v
    have := tells l (by simpa [mul_comm] using v) 0 one_pos
    exact Polynomial.ext fun i => if h : i < 81 then by
      simpa [Bivariate.co] using this i h else Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  · simpa using luck l (fun _ => by simpa [CoinV.entry, one] using v) ()
theorem words_picks (y : Number) : (Number.words.V y c).Picks ∧ Even (Number.words.V y c).key :=
  ⟨⟨_, fun _ _ => rfl⟩, (even_two.mul_left _ : Even (y.key / 2 * 2))⟩
theorem part_at (y : Number) (μ card k) : (Secret.part.V (Number.words.V y c) 0 [8, 1]).at μ 1 [card, k, 0] = y.at μ [card,
    k] := by
  simp [Number.at, SecretV.at, Secret.part.V, Secret.view.V, Number.words.V, digits.V]
/-- An empty range gives way to that of the words. -/
theorem wp_wake [Judge] {y : Number} {Q} (h : ∀ (z : Bounded.V) l, o.bounded.Perm (z :: l) → z.numbers.shape = [c, 0] →
    Q () ({ o with bounded := l ++ [⟨z.sheet, Secret.part.V (Number.words.V y c) 0 [8, 1], 73, none⟩] }, s)) : wp
        (Number.wake.V y c) (o, s) Q := by
  unfold Number.wake.V; refine wp_bind (wp_get ?_); simp only [List.partition_eq_filter_filter]
  generalize hp : (fun z : Bounded.V => @decide _ (_)) = f
  have perm := List.filter_append_perm f o.bounded
  have each z (m : z ∈ o.bounded.filter f) : z.bits = none ∧ z.numbers.shape = [c, 0] := by
    have := (List.mem_filter.1 m).2; subst hp
    simp only [decide_eq_true_eq, Prod.mk.injEq, Option.isNone_iff_eq_none] at this; tauto
  rcases e : o.bounded.filter f with _ | ⟨z, _ | _⟩ <;> rw [e] at perm each
  exacts [wp_lift wp_fail, wp_modifyGet ((each z (.head _)).1 ▸ h z _ perm.symm (each z (.head _)).2), wp_lift wp_fail]
/-- Only ranges have come, and they give P. -/
def Ranges (μ : Meanings) (o : Oracles.V) (s : State) (P : Prop) (q : Oracles.V × State) : Prop :=
  q.2 = s ∧ o.Later μ s μ q.1 s ∧ q.1.Fine μ s ∧ ∀ r, q.1.Holds μ s r → o.Holds μ s r ∧ P
theorem Ranges.bound {P q sheet width} {y : SecretV} (h : Ranges μ o s P q) (a : y.Picks ∧ Even y.key) (fixed : s.Fixed y.key) :
    wp (bound.V sheet y width) q fun _ => Ranges μ o s (P ∧ Bounded.V.Holds μ ⟨sheet, y, width, none⟩) := by
  obtain ⟨o', _⟩ := q; obtain ⟨rfl, l, f, e⟩ := h
  refine exact_bound a.1.linear a.2 fixed.1 f fun _ l' f' u => ⟨rfl, later_trans l l', f', fun r g => ?_⟩
  rw [u] at g
  exact (e r ⟨g.1, g.2.1, g.2.2, fun z m => g.2.3 z (List.mem_append_left _ m)⟩).imp_right (⟨·, g.2.3 _ (by simp) fixed⟩)
theorem Ranges.wake {P q} {y : Number} (h : Ranges μ o s P q) (fixed : s.Fixed (Number.words.V y c).key) :
    wp (Number.wake.V y c) q fun _ => Ranges μ o s (P ∧ y.Ranged μ) := by
  obtain ⟨o', _⟩ := q; obtain ⟨rfl, l, f, e⟩ := h
  refine wp_wake fun z rest perm empty => ⟨rfl, { l with }, { f with bounded := List.forall_mem_append.2 ⟨fun a m =>
      f.bounded a (perm.symm.subset (.tail _ m)),
    List.forall_mem_singleton.2 ⟨((words_picks y).1.part ..).linear, (words_picks y).2, fixed.1,
        (by decide : 2 ^ 73 < prime), nofun⟩⟩ }, fun r g => ?_⟩
  refine (e r ⟨g.1, g.2.1, g.2.2, fun a m => ?_⟩).imp_right (⟨·, fun card u k v => ?_⟩)
  · obtain rfl | m := List.mem_cons.1 (perm.subset m); swap; · exact g.2.3 a (List.mem_append_left _ m)
    rw [Bounded.V.Holds, empty]; rintro - _ (_ | ⟨-, _ | ⟨⟨⟩⟩⟩)
  · obtain ⟨n, a, b, d⟩ := g.2.3 _ (List.mem_append_right _ (.head _)) fixed _ (.cons u (.cons v (.cons one_pos .nil)))
    exact ⟨n, a, by dsimp only at b; omega, (part_at ..).symm.trans d⟩
theorem Ranges.mono {P P' q} (h : Ranges μ o s P q) (g : P → P') : Ranges μ o s P' q :=
  h.imp_right (.imp_right (.imp_right fun a r b => (a r b).imp_right g))
theorem wp_fixAll [Judge] {l : List SecretV} (fine : s.Fine) : wp (forIn l PUnit.unit fun y _ =>
    (do StateT.lift (V.fixed y); pure (.yield .unit) : OV _)) (o, s) fun _ q => q.1 = o ∧ Gains s q.2 0 ∧ ∀ y ∈ l, q.2.Fixed
        y.key :=
  wp_for (fun (l : List SecretV) (q : Oracles.V × State) => q.1 = o ∧ Gains s q.2 0 ∧ ∀ y ∈ l, q.2.Fixed y.key) ⟨rfl, .refl
      fine, nofun⟩ fun _ _ _ ⟨_, _⟩ _ ⟨a, g, b⟩ =>
    wp_bind (wp_lift (wp_mono (wp_fixed g.fine) fun _ _ u => wp_pure ⟨rfl, a, (g.trans u.1).congr (by simp),
      List.forall_mem_append.2 ⟨fun y m => u.1.keeps _ (b y m), List.forall_mem_singleton.2 u.2⟩⟩))
/-- Small words as integers. -/
theorem whole_runs {sheet y w m} (h : Bounded.V.Holds μ ⟨sheet, y, w + 1, none⟩) (shape : y.shape = [c, m / c, 1]) (d : c ∣ m) :
    ∃ k : ℕ → ℤ, ∀ i < m, |k i| ≤ 2 ^ w ∧ inRuns (m / c) (y.at μ) i = k i := by
  have (i) (lt : i < m) := h _ (shape ▸ box_runs d lt); choose! k a using this
  exact ⟨k, fun i lt => ⟨abs_le.2 ⟨(a i lt).1,
      by have := (a i lt).2.1; simp only [pow_succ, Nat.add_sub_cancel] at this; omega⟩, (a i lt).2.2⟩⟩
omit [Setting] in
theorem slack_congr {X P : F} {q k k' u u'} (a : ∀ i < 8, k i = k' i) (b : ∀ i < 80, u i = u' i) : slack X P q k u = slack X
    P q k' u' := by
  rw [slack, slack, sum_congr rfl fun i m =>
      by rw [a i (mem_range.1 m)], sum_congr (s₂ := range 80) rfl fun i m => by rw [b i (mem_range.1 m)]]
open Polynomial in
/-- A polynomial whose roots are the bad points. -/
theorem exists_test (fine : x.Fine) (room : Roomed x p) (θ μ) : ∃ G : F[X], G.natDegree ≤ 80 ∧ ∀ a, (G.eval a = 0 → G = 0) →
    slackAt x p a (x.spelt a (x.read θ) (·.at μ)) μ = 0 → Bounded.V.Holds μ ⟨x.sheet, p.1, 73, none⟩ →
    Bounded.V.Holds μ ⟨x.sheet, p.2, LateSum.width.V x c, none⟩ → ∀ z w, x.Lifts θ μ z w → x.Congruent z w := by
  by_contra! all
  obtain ⟨-, -, -, hk, hu, z, w, lifts, no⟩ := all 0 (by simp)
  obtain ⟨small, bits, eight⟩ := room.small
  obtain ⟨k, hk⟩ := whole_runs hk room.k.2.2 eight; obtain ⟨u, hu⟩ := whole_runs hu room.carries.2.2 (eight.trans (by decide))
  have short := short_carried (q := x.modulus) (lifts.short fine bits) (fun i h => (hk i h).1) fun i h => (hu i h).1
  obtain ⟨a, root, zero, -⟩ := all (Polynomial.map (Int.castRingHom F) _) (natDegree_map_le.trans short.degree)
  have := short.zero_of (p := prime) ?_ (root ?_)
  · have e := eval_slack (P := x.poly z w) (k := k) (u := u) (RulesKit.oddPart_odd (x.q [0])).2
    rw [this, eval_zero, LateSum.V.spelt_total fine, eq_comm, sub_eq_zero] at e
    exact no (Int.modEq_iff_dvd.2 ⟨_, e⟩).symm
  · simp only [LateSum.width.V, Nat.add_sub_cancel] at small; zify at small; unfold prime; omega
  · rw [← zero, slackAt, slack_congr (fun i h => (hk i h).2) fun i h => (hu i h).2, ← lifts.value]
    simpa [← algebraMap_int_eq, eval_map_algebraMap] using map_slack (aeval (R := ℤ) a).toRingHom X _ _ (C <| k ·) (C <| u ·)
theorem slackAt_add (X P) : slackAt x p X P μ = P + slackAt x p X 0 μ := by simp only [slackAt, slack]; ring
theorem spec_identity (fine : x.Fine) (room : Roomed x p) (θ) : Spec (LateSum.identity.V x c p.1 p.2) μ o s 0 (x.due · θ)
    (fun u _ _ s' => Powers (u.1 [0]) (u.2 [1]) u ∧ ∀ y ∈ x.named, s'.Fixed (Number.words.V y c).key) fun _ => x.Closed θ :=
        fun r h => by
  unfold LateSum.identity.V; refine wp_bind (wp_get ?_); extract_lets rest
  suffices ∀ μ₁ o₁ s₁, o.Later μ s μ₁ o₁ s₁ → o₁.Fine μ₁ s₁ → (o₁.Holds μ₁ s₁ (r + 0) → o.Holds μ s (r + 0)) → wp (rest ())
      (o₁, s₁) _ from
    wp_ite (fun _ => wp_bind (wp_lift (wp_pure (wp_bind (spec_addPool.use r h fun _ _ _ _ l f _ e => this _ _ _ l f (e ·
        |>.1))))))
      fun _ => this _ _ _ later_refl h id
  refine fun μ₁ o₁ s₁ l₁ f₁ e₁ => wp_bind (spec_commit.use r f₁ fun _ μ₂ o₂ s₂ l₂ f₂ _ e₂ => wp_then (wp_fixAll f₂.state.1) ?_)
  rintro _ ⟨_, s₃⟩ ⟨rfl, g₃, fixed⟩
  obtain ⟨f₃, l₃⟩ := fine_gains f₂ g₃
  have named y (m : y ∈ x.named) := fixed _ (.tail _ (.tail _ (List.mem_map_of_mem m)))
  refine wp_then (wp_for (fun l => Ranges μ₂ _ s₃ (∀ y ∈ l, y.Ranged μ₂)) ⟨rfl, later_refl, f₃, fun _ => (⟨·, nofun⟩)⟩ fun _
      y _ _ e a =>
    wp_then (a.wake (named y (by simp [LateSum.V.named, e]))) fun _ _ a => wp_pure ⟨rfl, a.mono
        (by simp +contextual [or_imp])⟩) fun _ _ a =>
    wp_then (wp_for (fun _ => Ranges μ₂ _ s₃ _) a fun _ y _ _ e a => wp_ite (fun _ => wp_then (a.bound (words_picks y.2)
      (named y.2 (by simp [LateSum.V.named, e]))) fun _ _ a => wp_pure ⟨rfl, a.mono And.left⟩) fun _ => wp_pure ⟨rfl, a⟩) fun
          _ _ a =>
    wp_then (a.bound ⟨room.k.1, room.k.2.1⟩ (fixed _ (.head _))) fun _ _ a =>
    wp_then (a.bound ⟨room.carries.1, room.carries.2.1⟩ (fixed _ (.tail _ (.head _)))) ?_
  rintro _ ⟨o₄, s₃⟩ ⟨rfl, l₄, f₄, e₄⟩
  obtain ⟨G, low, test⟩ := exists_test fine room θ μ₂
  refine wp_lift (wp_mono (wp_atPoint room f₄.state.1 low (s₃.worth μ₂ + o₄.worth μ₂ + (r + 0)) fun a => slackAt x p a
      (x.spelt a (x.read θ) (·.at μ₂)) μ₂)
    fun u s₅ ⟨powers, g, luck⟩ => ⟨μ₂, later_trans l₁ (later_trans l₂ (later_trans l₃ (later_trans l₄ (fine_gains f₄ g).2))),
        (fine_gains f₄ g).1,
      ⟨powers, fun y m => g.keeps _ (named y m)⟩, fun a => ?_⟩)
  obtain ⟨a, owes⟩ := (holds_gains f₄ g).1 a
  obtain ⟨before, zero⟩ := (luck strictly).2 (by rw [slackAt_add]; simp only [LateSum.V.due] at a; linear_combination a)
  obtain ⟨b, ⟨ranged, hk⟩, hu⟩ := e₄ _ ⟨before, owes⟩
  exact ⟨e₁ (e₂ (by simpa using (holds_gains f₂ g₃).1 b)).1, ranged, test _ (luck strictly).1 zero hk hu⟩
end Readable.Direct
