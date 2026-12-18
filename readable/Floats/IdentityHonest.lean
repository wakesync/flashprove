-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The identity that closes a late claim, with the honest prover. -/
import Floats.Identity
import Direct.HonestBits
import Direct.HonestMasks
import Direct.HonestCommit
import Direct.HonestGround
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical
attribute [-instance] Readable.Direct.decoded
namespace Readable.Direct
open KL hiding State
open Finset
variable [Setting]
local notation "c" => cardCount
variable {A : Aim} {x : LateSum.V} {p : SecretV × SecretV} {o o' : Oracles.V} {s s' : State} {L L' : Ledger} {θ : Hid → Tabs F}
/-- The words are written, and short. -/
def Ledger.Wrote (L : Ledger) (y : Number) : Prop := ∃ v, L.Settled v ∧ L.Has (Number.words.V y c) v ∧
  ∀ h, L.path h → ∀ card < c, ∀ k < 8, ∃ n : ℤ, -2 ^ 72 ≤ n ∧ n < 2 ^ 72 ∧ v h [card, k] = n
theorem Ledger.Wrote.mono {y} (h : L.Wrote y) (le : L ≤ L') (a : ∀ g D μ, L'.Allows g D μ → L.Allows g D μ) : L'.Wrote y :=
  h.imp fun _ ⟨u, v, w⟩ => ⟨u.mono le, fun _ _ _ m => v _ _ _ (a _ _ _ m), fun g m => w g (a _ _ _ (L'.allows m)).path⟩
/-- The late claim is true. -/
def Ledger.Meets (L : Ledger) (x : LateSum.V) (θ : Hid → Tabs F) : Prop :=
  ∀ h D μ, L.Allows h D μ → L.valid h → ∃ z words, x.Lifts (θ h) μ z words ∧ x.Congruent z words
def Ledger.Brief (L : Ledger) (y : SecretV) (width : ℕ) : Prop := ∃ v, L.Has y v ∧ L.Settled v ∧
  ∀ h, L.path h → ∀ l, InBox l y.shape → ∃ n : ℤ, -2 ^ (width - 1) ≤ n ∧ n < 2 ^ width - 2 ^ (width - 1) ∧ v h l = n
theorem Ledger.Brief.after {y w} (h : L.Brief y w) (a : o.After s L o' s' L') : L'.Brief y w :=
  h.imp fun _ ⟨u, v, w⟩ => ⟨fun _ _ _ m => u _ _ _ (a.allows _ _ _ m).1, v.mono a.le, fun g m => w g (a.allows _ _ _
      (L'.allows m)).1.path⟩
theorem Ledger.Wrote.after {y} (h : L.Wrote y) (a : o.After s L o' s' L') : L'.Wrote y := h.mono a.le fun _ _ _ m =>
    (a.allows _ _ _ m).1
theorem Ledger.Wrote.brief {y} (h : L.Wrote y) : L.Brief (Secret.part.V (Number.words.V y c) 0 [8, 1]) 73 := by
  obtain ⟨v, a, b, d⟩ := h
  refine ⟨fun g l => v g (l.take 2), fun g D μ m => ?_, a.map fun u (l : List ℕ) => u (l.take 2), fun g m => ?_⟩ <;>
    rintro _ (_ | ⟨u, _ | ⟨w, _ | ⟨z, ⟨⟩⟩⟩⟩)
  · cases Nat.lt_one_iff.1 z; exact (part_at ..).trans (b g D μ m _ (.cons u (.cons w .nil)))
  · exact d g m _ u _ w
/-- k and the carries are written, short and right. -/
def Ledger.Carries (L : Ledger) (x : LateSum.V) (p : SecretV × SecretV) (θ : Hid → Tabs F) : Prop :=
  L.Brief p.1 73 ∧ L.Brief p.2 (LateSum.width.V x c) ∧ ∀ h D μ, L.Allows h D μ → L.valid h → ∀ a, slackAt x p a
    (x.spelt a (x.read (θ h)) (·.at μ)) μ = 0
theorem Ledger.Carries.after (h : L.Carries x p θ) (a : o.After s L o' s' L') : L'.Carries x p θ :=
  ⟨h.1.after a, h.2.1.after a, fun g D μ m v => h.2.2 g D μ (a.allows _ _ _ m).1 (a.le.good g ⟨m.path, v⟩).2⟩
def Ledger.poly (L : Ledger) (x : LateSum.V) (h : Hid) : Polynomial ℤ := x.poly (L.mind.whole x h) (L.mind.numbers h)
section
variable (wrote : ∀ y ∈ x.named, L.Wrote y)
include wrote
theorem poly_settled (tables : L.Settled L.tables) : L.Settled (L.poly x) := fun h h' e => by
  rw [Ledger.poly, show L.mind.whole x h = L.mind.whole x h' from congrArg (fun θ : Tabs F => (x.read θ · · |>.valMinAbs)) (tables h h' e)]
  refine LateSum.V.Agrees.spelt ⟨by simp, by simp, fun y m _ a _ b => ?_, by simp⟩ _
  obtain ⟨v, u, has, -⟩ := wrote y.2 (List.mem_append_left _ (List.mem_map_of_mem m))
  exact congrArg (Polynomial.C <| ZMod.valMinAbs ·) (has.settled u (.cons a (.cons b .nil)) h h' e)
theorem poly_eq {h D μ z w} (fine : x.Fine) (m : L.Allows h D μ) (lifts : x.Lifts (L.tables h) μ z w) (bits : ∀ y ∈ x.weights, y.1.bits ≤ 16) :
    L.poly x h = x.poly z w := by
  refine (LateSum.V.Agrees.map { lifts.least fine bits with numbers := fun y u _ a _ b => .trans ?_ ((lifts.least fine bits).numbers y
      u _ a _ b) } _).spelt _
  obtain ⟨v, -, has, -⟩ := wrote y.2 (List.mem_append_left _ (List.mem_map_of_mem u))
  have i : InBox _ (Number.words.V y.2 c).shape := .cons a (.cons b .nil)
  exact congrArg ZMod.valMinAbs ((has.of m.path i).trans (has _ _ _ m _ i).symm)
end
theorem runs_of {y : SecretV} {m} {f : Hid → ℕ → ℤ} (has : L.Has y fun h l => f h (m / c * l[0]! + l[1]!)) (shape : y.shape =
    [c, m / c, 1])
    (d : c ∣ m) {h D μ} (a : L.Allows h D μ) (i) (lt : i < m) : inRuns (m / c) (y.at μ) i = f h i :=
  (has _ _ _ a _ (shape ▸ box_runs d lt)).trans (by simp [Nat.div_add_mod])
theorem serves_room (fine : x.Fine) (tables : L.Settled L.tables) (wrote : ∀ y ∈ x.named, L.Wrote y) (meets : L.Meets x
    L.tables) :
    Serves A (LateSum.room.V x c) o s L 0 0 fun p o' s' L' => Roomed x p ∧ o.Light s L o' s' L' ∧ L'.Carries x p L.tables :=
        serves_of fun h => by
  let _ := A.judge; unfold LateSum.room.V
  refine hp_bind (hp_lift (hp_wp (wp_require fun small => ?_)))
  replace small : _ ∧ (∀ y ∈ x.weights, y.1.bits ≤ 16) ∧ _ := (of_decide_eq_true small).imp_right (.imp_left (by simp))
  have s₁ := (poly_settled wrote tables).map fun P (l : List ℕ) => (quotientOf x P (8 / c * l[0]! + l[1]!) : F)
  refine hp_add_fill h (fun _ => rfl) (fun l _ => (s₁.map (· l)).but) fun k o₁ w₁ g₁ _ a₁ b₁ _ _ d₁ has₁ => ?_
  generalize L.think _ = L₁ at *
  have same : L₁.tables = L.tables := by unfold Ledger.tables; rw [w₁.after.registers _ (by decide)]
  have wrote₁ y m := (wrote y m).after w₁.after
  have s₂ := (poly_settled wrote₁ (same ▸ tables.mono w₁.after.le)).map fun P (l : List ℕ) => (carryOf x P (80 / c * l[0]! +
      l[1]!) : F)
  refine hp_add_fill w₁.sure (fun _ => rfl) (fun l _ => (s₂.map (· l)).but) fun u o₂ w₂ g₂ _ a₂ b₂ _ _ d₂ has₂ => hp_pure
    ⟨w₁.trans w₂, ⟨small, ⟨a₁, b₁, d₁.1⟩, a₂, b₂, d₂.1⟩, (g₁.trans g₂).light, .after ⟨_, has₁, s₁.mono w₁.after.le, fun _ _ _ _ =>
      ⟨_, (wordOf_range ..).1, (wordOf_range ..).2, rfl⟩⟩ w₂.after, ⟨_, has₂, s₂.mono w₂.after.le, fun _ _ _ _ =>
      ⟨_, (wrapped_range ..).1, (wrapped_range ..).2, rfl⟩⟩, fun g D μ m v a => ?_⟩
  have m₁ := (w₂.after.allows _ _ _ m).1; have m₀ := (w₁.after.allows _ _ _ m₁).1
  obtain ⟨z, w, lifts, right⟩ := meets g D μ m₀ ((w₁.trans w₂).after.le.good g ⟨m.path, v⟩).2
  rw [slackAt, slack_congr (runs_of (f := fun h => quotientOf x (L.poly x h)) has₁ d₁.1 small.2.2 m₁)
    (runs_of (f := fun h => carryOf x (L₁.poly x h)) has₂ d₂.1 (small.2.2.trans (by decide)) m), poly_eq wrote fine m₀ lifts small.2.1,
    poly_eq wrote₁ fine m₁ (same ▸ lifts) small.2.1, ← lifts.value]
  have := congrArg (Polynomial.aeval (R := ℤ) a).toRingHom (slack_zero (q := x.modulus) (lifts.short fine small.2.1)
      (sub_add_cancel ..).le
    (by have := small.1; omega) (RulesKit.oddPart_odd _).2 (LateSum.V.spelt_total fine ▸ right.symm.dvd))
  rw [map_slack] at this; simpa [carryOf, quotientOf, LateSum.width.V] using this
/-- Steps that leave claim and masks. -/
def PassedLate (o : Oracles.V) (s : State) (L : Ledger) (s' : State) (L' : Ledger) (q : Oracles.V × State) (M : Ledger) : Prop :=
  q.2 = s' ∧ M = L' ∧ Went o s L q.1 s' L' 0 0 ∧ o.Light s L q.1 s' L'
variable {q : Oracles.V × State} {M : Ledger}
theorem PassedLate.bound {sheet width} {y : SecretV} (h : PassedLate o s L s' L' q M) (a : y.Picks ∧ Even y.key) (fixed : s'.Fixed y.key)
    (b : L'.Brief y width) : hp A (bound.V sheet y width) q M fun _ => PassedLate o s L s' L' := by
  obtain ⟨o', _⟩ := q; obtain ⟨rfl, rfl, w, l⟩ := h; obtain ⟨v, has, settled, small⟩ := b
  refine (serves_bound a.1.linear a.2 fixed.1 has settled small).use w.sure ?_
  rintro _ _ _ _ u ⟨rfl, rfl, e⟩; exact ⟨rfl, rfl, w.trans u, e ▸ l⟩
theorem PassedLate.wake {y : Number} (h : PassedLate o s L s' L' q M) (fixed : s'.Fixed (Number.words.V y c).key) (b : L'.Wrote y) :
    hp A (Number.wake.V y c) q M fun _ => PassedLate o s L s' L' := by
  let _ := A.judge; obtain ⟨o', _⟩ := q; obtain ⟨rfl, rfl, w, l⟩ := h; obtain ⟨v, has, settled, small⟩ := b.brief
  refine hp_wp (wp_wake fun z rest perm _ => ⟨rfl, rfl, w.trans ?_, l⟩)
  have count i : List.countP (·.sheet.number = i) (rest ++ [⟨z.sheet, Secret.part.V (Number.words.V y c) 0 [8, 1], 73,
      none⟩]) = o'.bounds i := by
    simp [Oracles.V.bounds, perm.countP_eq, List.countP_cons]
  have same : o'.sheets.modify z.sheet.number (fun y => { y with held := id y.held }) = o'.sheets := by
    ext1 <;> simp [Array.getElem_modify]
  simpa only [same] using went_held id w.sure (Array.getElem?_eq_getElem (w.sure.bounded z (perm.symm.subset (.head _))).1)
      (fun i _ => count i)
    (by rw [count]; rfl) (List.forall_mem_append.2 ⟨fun _ m => .inl (perm.symm.subset (.tail _ m)),
        List.forall_mem_singleton.2 (.inr
      ⟨⟨rfl, rfl, v, settled, has⟩, rfl, ⟨((words_picks y).1.part ..).linear, (words_picks y).2, fixed.1,
          (by decide : 2 ^ 73 < prime)⟩,
        fun g D μ m l u => has g D μ m l u ▸ small g m.path l u⟩)⟩)
theorem serves_identity (fine : x.Fine) (room : Roomed x p) (wrote : ∀ y ∈ x.named, L.Wrote y) (carries : L.Carries x p θ) :
    Serves A (LateSum.identity.V x c p.1 p.2) o s L 0 (fun u h => x.due u (θ h)) fun u o' s' L' =>
      Powers (u.1 [0]) (u.2 [1]) u ∧ o.Light s L o' s' L' := serves_of fun h => by
  let _ := A.judge; unfold LateSum.identity.V; refine hp_bind (hp_get ?_); extract_lets rest
  suffices ∀ o₁ s₁ L₁, Went o s L o₁ s₁ L₁ 0 0 → o.Light s L o₁ s₁ L₁ → hp A (rest ()) (o₁, s₁) L₁ _ from
    hp_ite (fun _ => hp_bind (hp_lift (hp_pure (hp_bind (serves_addPool.use h fun _ _ _ _ w g => this _ _ _ w g.2.light)))))
      fun _ => this _ _ _ (.refl h) fun _ => id
  refine fun o₁ s₁ L₁ w₁ l₁ => hp_bind (serves_commit.use w₁.sure fun _ o₂ s₂ L₂ w₂ l₂ => ?_)
  obtain ⟨_, _, f₂⟩ := w₂.sure.shape
  refine hp_bind (hp_of (wp_fixAll f₂.state.1) ?_)
  rintro _ ⟨_, s₃⟩ ⟨rfl, g₃, fixed⟩
  have w₃ := (w₁.trans w₂).trans (went_gains w₂.sure g₃); replace carries := carries.after w₃.after
  have named y (m : y ∈ x.named) := fixed _ (.tail _ (.tail _ (List.mem_map_of_mem m)))
  refine hp_then (hp_for (fun _ => PassedLate o s L s₃ L₂) ⟨rfl, rfl, w₃, light_trans (light_trans l₁ l₂.light) (sure_gains
      w₂.sure g₃).2.2.2⟩
    fun _ y _ _ _ e a => have m : y ∈ x.named := by simp [LateSum.V.named, e]
      hp_then (a.wake (named y m) ((wrote y m).after w₃.after)) fun _ _ _ a => hp_pure ⟨rfl, a⟩) fun _ _ _ a =>
    hp_then (hp_for (fun _ => PassedLate o s L s₃ L₂) a fun _ y _ _ _ e a => hp_ite (fun _ => hp_then (a.bound (words_picks y.2)
      (named y.2 (by simp [LateSum.V.named, e])) ⟨0, ?_, fun _ _ _ => rfl, ?_⟩) fun _ _ _ a => hp_pure ⟨rfl, a⟩) fun _ =>
          hp_pure ⟨rfl, a⟩) fun _ _ _ a =>
    hp_then (a.bound ⟨room.k.1, room.k.2.1⟩ (fixed _ (.head _)) carries.1) fun _ _ _ a =>
    hp_then (a.bound ⟨room.carries.1, room.carries.2.1⟩ (fixed _ (.tail _ (.head _))) carries.2.1) ?_
  · rintro _ _ _ _ _ (_ | ⟨-, _ | ⟨⟨⟩⟩⟩)
  · rintro _ _ _ (_ | ⟨-, _ | ⟨⟨⟩⟩⟩)
  rintro _ ⟨o₄, s₃⟩ L₂ ⟨rfl, rfl, w₄, l₄⟩
  refine hp_lift (hp_of (wp_atPoint room g₃.fine (G := 0) (by simp) 0 0) fun u s₅ ⟨powers, g, _⟩ => ?_)
  have w₅ := went_gains w₄.sure g
  refine ⟨w₄.trans ⟨w₅.sure, w₅.after, w₅.frame, fun a D μ m v r e => (holds_gains (w₄.sure.fine a D μ m).1 g).2 ?_⟩, powers,
      light_trans l₄ (sure_gains w₄.sure g).2.2.2⟩
  have := carries.2.2 a D μ m v (u.2 [1]); rw [slackAt_add] at this
  convert e using 1; simp only [LateSum.V.due, Pi.zero_apply]; linear_combination u.1 [0] * this
end Readable.Direct
