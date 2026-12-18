-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The steps of a format, against the bounds of the rules. -/
import Direct.ClassFacts
import Direct.MenuAxes
import KL.HybridRooms
noncomputable section
set_option linter.unusedSectionVars false
namespace Readable.Menu.Said
open Direct Direct.Once Finset Function Model KL.Spec
open KL (Var Env Ok)
open Format (limbsFor)
local notation "𝔽" => Direct.F
variable [Setting] {c : Scene} {a b : Tensor.V} {us zs us' zs' ls : List Label} {f g : KL.Spec.World → Env → ℤ} {A : Axes} {W : KL.Spec.World} {e : Env} {N : Knows} {q : Ask}
/-- Where its masks are 1, so are those of us, or it is 0. -/
def Tight (c : Scene) (a : Tensor.V) (us zs : List Label) : Prop := ∀ θ W, c.N θ W → ∀ η e, Match c.D η e → a.Lit η → c.Open W us e ∨ ¬c.Open W zs e
/-- The labels 999 are switches without an axis. -/
def same (u z : Label) : Bool := u = z ∨ 0 < u.2 ∧ u.2 = z.2
theorem opens (h : us.all fun u => c.has u → ls.any fun z => c.has z ∧ same u z) (o : c.Open W ls e) : c.Open W us e := fun u m k => by
  obtain ⟨z, i, j⟩ := List.any_eq_true.1 (of_decide_eq_true (List.all_eq_true.1 h u m) k); obtain ⟨x, y⟩ := of_decide_eq_true j
  obtain rfl | y := of_decide_eq_true y; exacts [o _ i k, c.valid.alike u z y.1 y.2 ▸ o z i x]
theorem tight (h : Sees c a us zs f) (cov : Covers A a) (z : ∀ u ∈ ls, c.has u → Bounds' A (c.lead u.1) (c.mask u))
    (k : us.all fun u => c.has u → (ls.filter (· ∈ us) ++ zs).any fun z => c.has z ∧ same u z) : Tight c a us zs := fun θ W n η e m l =>
  or_iff_not_imp_right.2 fun o => opens k (Gating.open_append.2 ⟨fun ⟨_, j⟩ i x => by
    obtain ⟨i, i'⟩ := List.mem_filter.1 i; obtain ⟨y, p, t, rfl⟩ := h.spans _ (of_decide_eq_true i')
    exact ((c.right θ W n).same p t j x η e m).1 (l _ _ (cov _ _ (z _ i x) ((h.axes _).2 ⟨p, t, y, (c.valid.lead p t j x).1⟩))), not_not.1 o⟩)
theorem covers_nil : Covers [] a := fun _ _ => nofun
theorem _root_.Readable.Direct.Once.Gating.Sizes.within {Γ : Gating} (h : Γ.Sizes A ls) : ∀ u ∈ ls, Γ.has u → Bounds' A (Γ.lead u.1) (Γ.mask u) :=
  fun u m k => h.iff.2 ⟨u, m, k, rfl, rfl⟩
theorem _root_.Readable.Direct.Once.Sees.big (h : Sees c a us zs f) (v m) (k : a.Bears v m) : 1 < v.size := by
  obtain ⟨⟨_, j⟩, y, z, rfl, rfl⟩ := h.bears v m k; obtain ⟨-, q, p, rfl⟩ := h.spans _ y; exact (c.valid.lead q p j z).2
theorem Tight.iff (t : Tight c a us zs) (h : Sees c a us zs f) {P : 𝔽 → Prop} (z : P 0) {θ} (n : c.N θ W) :
    (∀ η, InRange η → a.Lit η → P (a.val θ η)) ↔ ∀ e, Ok e → c.Open W us e → P (f W e) := c.valid.dict.forall_iff fun η e m =>
  ⟨fun k o => (h.val θ W n η e m).1 o ▸ k (h.lit n m o), fun k l => (t θ W n η e m l).elim (fun o => (h.val θ W n η e m).1 o ▸ k o) fun o => (h.val θ W n η e m).2 o ▸ z⟩
def factors : KL.Spec.Ex → List KL.Spec.Ex | .mul a b => factors a ++ factors b | .num 1 => [] | a => [a]
omit [Setting] in
theorem ajar_factors {l : List KL.Spec.Ex} : Ajar (l.flatMap factors) W e ↔ Ajar l W e := by
  have (a : KL.Spec.Ex) : Ajar (factors a) W e ↔ (a.val W e : 𝔽) ≠ 0 := by fun_induction factors a <;> simp_all [Ajar, or_imp, forall_and, KL.Spec.Ex.val]
  exact List.forall_mem_flatMap.trans (forall₂_congr fun a _ => this a)
/-- The bound q has the gates ls, and f is its number where these are open. -/
structure Answers (c : Scene) (us : List Label) (f : KL.Spec.World → Env → ℤ) (q : Ask) (ls : List Label) : Prop where
  (gates : q.gates.flatMap factors = ls.map c.ex) (has : ls.all c.has)
  val : ∀ θ W, c.N θ W → ∀ e, Ok e → (c.Open W us e → c.Open W ls e ∧ (f W e : 𝔽) = q.a.val W e ∨ ¬c.Open W ls e ∧ (f W e : 𝔽) = 0) ∧
    (c.Open W ls e → c.Open W us e ∨ (q.a.val W e : 𝔽) = 0)
theorem ajar_iff {l : List KL.Spec.Ex} (h : l.flatMap factors = ls.map c.ex) (has : ls.all c.has) {θ} (n : c.N θ W) (he : Ok e) : Ajar l W e ↔ c.Open W ls e := by
  rw [← ajar_factors, h, Ajar, List.forall_mem_map]
  exact forall₂_congr fun u m => by have k := List.all_eq_true.1 has u m; rcases (c.right θ W n).bit u e he k with z | z <;> simp [z, k]
omit [Setting] in
theorem spelled_zero {n} : Spelled n 0 := ⟨0, le_rfl, by have : (0 : ℤ) < 128 ^ n := by positivity
                                                         omega, by simp⟩
omit [Setting] in
theorem spelled_none {x} : Spelled 0 x ↔ x = 0 := ⟨fun ⟨n, a, b, e⟩ => by rw [e, show n = 0 by omega]; simp, (· ▸ spelled_zero)⟩
theorem Answers.iff (h : Answers c us f q ls) {θ} (n : c.N θ W) : (∀ e, Ok e → c.Open W us e → Spelled q.limbs (f W e)) ↔ q.Met W := forall₂_congr fun e he => by
  rw [ajar_iff h.gates h.has n he]; obtain ⟨x, y⟩ := h.val θ W n e he
  exact ⟨fun k o => (y o).elim (fun u => (x u).elim (·.2 ▸ k u) (absurd o ·.1)) (· ▸ spelled_zero), fun k u => (x u).elim (fun z => z.2 ▸ k z.1) (·.2 ▸ spelled_zero)⟩
/-- The usual case: the same masks. -/
theorem Answers.of (gates : q.gates.flatMap factors = ls.map c.ex) (k : (ls.all c.has ∧ (ls.all fun u => c.has u → us.any fun z => c.has z ∧ same u z) ∧
    us.all fun u => c.has u → ls.any fun z => c.has z ∧ same u z : Bool)) (val : ∀ θ W, c.N θ W → ∀ e, Ok e → c.Open W ls e → (f W e : 𝔽) = q.a.val W e) :
    Answers c us f q ls := let ⟨x, y, z⟩ := of_decide_eq_true k
  ⟨gates, x, fun θ W n e he => ⟨fun o => .inl ⟨opens y o, val θ W n e he (opens y o)⟩, fun o => .inl (opens z o)⟩⟩
/-- The text multiplies by the switch j, which is a gate of the rule. -/
theorem Answers.gated {j} (gates : q.gates.flatMap factors = ls.map c.ex) (k : (((999, j) :: ls).all c.has ∧
    (ls.all fun u => c.has u → ((999, j) :: us).any fun z => c.has z ∧ same u z) ∧ ((999, j) :: us).all fun u => c.has u → ls.any fun z => c.has z ∧ same u z : Bool))
    (val : ∀ θ W, c.N θ W → ∀ e, Ok e → c.Open W ls e → (f W e : 𝔽) = q.a.val W e) : Answers c us (fun W e => (c.ex (999, j)).val W e * f W e) q ls := by
  obtain ⟨x, y, z⟩ := of_decide_eq_true k; obtain ⟨w, x⟩ := Bool.and_eq_true_iff.1 x
  refine ⟨gates, x, fun θ W n e he => ⟨fun o => ?_, fun o => .inl fun u m => opens z o u (.tail _ m)⟩⟩
  rcases (c.right θ W n).bit _ e he w with t | t
  · exact .inr ⟨fun l => by simpa [t] using opens z l _ (.head _) w, by simp [t]⟩
  · have l := opens y (List.forall_mem_cons.2 ⟨fun _ => t, o⟩); exact .inl ⟨l, by simp [t, val θ W n e he l]⟩
/-- A rule as a bound without limbs. -/
def _root_.Readable.Direct.Once.Cutting.nought (P : Cutting) (K : Masks) (key : String) (a : KL.Spec.Ex) : Ask := ⟨P.gates K a.free, key, [], 0, P.read K a⟩
omit [Setting] in
theorem nil_iff {P : Cutting} {K a} (key) : P.Nil K a W ↔ (P.nought K key a).Met W := forall₃_congr fun _ _ _ => spelled_none.symm
/-- Bounds by their keys, in any order. -/
def pick (qs : List Ask) (key : String) : Ask := (qs.find? (·.key = key)).getD ⟨[], "", [], 0, 0⟩
omit [Setting] in
theorem met_keys {qs : List Ask} (keys : List String) (h : ((qs.map (·.key)).Nodup ∧ qs.map (·.key) ⊆ keys : Bool)) :
    (∀ q ∈ qs, q.Met W) ↔ ∀ k ∈ keys, (pick qs k).Met W := by
  obtain ⟨n, s⟩ := of_decide_eq_true h
  refine ⟨fun H k _ => ?_, fun H q m => ?_⟩
  · unfold pick; cases x : qs.find? _; exacts [fun _ _ _ => by simpa using spelled_zero, H _ (List.mem_of_find?_eq_some x)]
  have := H _ (s (List.mem_map_of_mem m)); unfold pick at this
  cases x : qs.find? (·.key = q.key); · simpa using List.find?_eq_none.1 x q m
  rw [x] at this; rwa [← List.inj_on_of_nodup_map n (List.mem_of_find?_eq_some x) m (by simpa using List.find?_some x)]

/-! ## Numbers without axes, and masks as numbers -/
/-- A public number. -/
def Lone (a : Tensor.V) (x : 𝔽) : Prop := a.axes = [] ∧ ∀ θ, Has a θ fun _ => x
theorem Lone.sees {x} (h : Lone a x) (k : ∀ θ W, c.N θ W → ∀ e, Ok e → x = f W e) : Sees c a [] [] f :=
  .plain [] nofun (h.2 0).1 (h.1 ▸ .rfl) fun θ W n η e m => ((h.2 θ).2 η m.range).trans (k θ W n e m.ok)
theorem _root_.Readable.Direct.Once.Sees.dark {z} (h : Sees c a us zs fun W => (c.ex z).val W) (k : us.all (!c.has ·)) : Sees c a us [z] fun W => (c.ex z).val W :=
  { h with val θ W n η e m := ⟨(h.val θ W n η e m).1, fun o => by
      rw [(h.val θ W n η e m).1 fun u i j => by simpa [j] using List.all_eq_true.1 k u i]
      simp only [Gating.Open, List.forall_mem_singleton, Classical.not_imp] at o
      simp [((c.right θ W n).bit z e m.ok o.1).resolve_right o.2]⟩ }
def liveAt (v : Axis) (i : ℕ) : 𝔽 := ind (∀ m ∈ v.masks, m.On i)
variable {v : Axis}
theorem makes_liveOn (s : Sized [v]) : Makes (liveOn.V v) fun a => ∃ y : Atom.V, a = y ∧ Shows y (bare [v]) fun η => liveAt v (η { v with masks := [] }) :=
  (makes_mask (v := { v with masks := [] }) (s.2 v (.head _)) (s.1 v (.head _))).bind fun y h => .pure ⟨y, rfl, (h.1 rfl).2⟩
theorem makes_entry (s : Sized [v]) {k} : Makes (liveOn.V v >>= fun a => pure (Tensor.fix.V a (bare [v]) k)) (Lone · (if k < v.size then liveAt v k else 0)) :=
  (makes_liveOn s).bind fun _ ⟨y, e, h⟩ => .pure (e ▸ ⟨List.eq_nil_iff_forall_not_mem.2 fun w m => by simpa [h.1] using (mem_fix h.proper.2.1).1 m,
    fun θ => ((h.2 θ).fix h.proper).congr fun η _ => by simp [bare, sumOn]⟩)
theorem makes_begun (s : Sized [v]) (p : 0 < v.size) : Makes (begun.V v) (Lone · (liveAt v 0)) := (makes_entry s).mono fun _ h => by simpa only [if_pos p] using h
def counted (A : Axes) : 𝔽 := (A.map fun v => ∑ i ∈ range v.size, liveAt v i).prod
theorem makes_entries (s : Sized A) : Makes (entries.V A) (Lone · (counted A)) := by
  have mul {a b x y} (h : Lone a x) (g : Lone b y) : Lone (a * b) (x * y) :=
    ⟨List.eq_nil_iff_forall_not_mem.2 fun w m => by simpa [h.1, g.1] using mem_mul.1 m, fun θ => (h.2 θ).mul (g.2 θ)⟩
  rw [entries.V, ← one_mul (counted A)]
  have one : Lone 1 1 := ⟨rfl, fun _ => Has.ofNat.congr (by simp)⟩
  generalize (1 : Tensor.V) = a, (1 : 𝔽) = x at *
  induction A generalizing a x with
  | nil => exact .pure (by simpa [counted])
  | cons v A ih =>
    rw [List.foldlM_cons, counted, List.map_cons, List.prod_cons, ← mul_assoc]
    refine Makes.bind ?_ fun y h => ih ⟨s.1.sub (List.subset_cons_self ..), fun w m => s.2 w (.tail _ m)⟩ _ _ h
    dsimp only; split
    · exact .pure (mul one ⟨rfl, fun _ => Has.natCast.congr (by simp [liveAt, *])⟩)
    refine (makes_liveOn ⟨s.1.sub (by simp), by simpa using s.2 v (.head _)⟩).bind ?_
    rintro _ ⟨y, rfl, h⟩
    refine .pure (mul one ?_); dsimp only; rw [summed_bare]
    exact ((⟨List.eq_nil_iff_forall_not_mem.2 fun w m => by simpa [h.1] using (mem_summed h.proper.2.1).1 m,
      fun θ => ((h.2 θ).summed h.proper.1 h.proper.2.1).congr fun η _ => by simp [bare, sumOn]⟩))
theorem Bound.sized {name mask n} (h : Bound mask n) : Sized [boundedOf name n mask] :=
  ⟨List.forall_mem_singleton.2 (List.forall_mem_singleton.2 h.fits), List.forall_mem_singleton.2 rfl⟩
theorem Bound.live {name mask n i} (h : Bound mask n) (lt : i < n) : liveAt (boundedOf name n mask) i = wordOf ("mask/" ++ mask) i :=
  (congrArg ind (propext List.forall_mem_singleton)).trans (h.word lt).symm
variable [Fact Sane]
theorem makes_isOn {name} : Makes (isOn.V name) (Lone · (wordOf ("mask/" ++ name) 0)) := makes_bounded.bind fun _ ⟨e, h⟩ => by
  subst e; exact (makes_entries h.sized).mono fun _ k => by simpa [counted, ← h.live (name := "all1") one_pos, boundedOf, axis] using k
/-- The switch of this name has the number j. -/
def Numbered (c : Scene) (name : String) (j : ℕ) : Prop := ∀ θ W, c.N θ W → ∀ e, Ok e → wordOf ("mask/" ++ name) 0 = (c.ex (999, j)).val W e
theorem Numbered.isOn {name j} (h : Numbered c name j) : Makes (isOn.V name) (Sees c · [] [(999, j)] fun W => (c.ex (999, j)).val W) :=
  makes_isOn.mono fun _ k => (k.sees h).dark rfl

/-! ## Steps -/
variable [Outline] [Stating]
namespace Adds
theorem spelled {most} (h : Sees c a us zs f) (t : Tight c a us zs) : Says c.N (StateT.lift (Format.notNegative.V a most))
    fun W => ∀ e, Ok e → c.Open W us e → Spelled (limbsFor most).size (f W e) :=
  ((notNegative' h.fair h.big fun θ θ' W n n' η r l => let ⟨e, m⟩ := c.valid.dict.env r
    (t θ W n η e m l).elim (fun o => ((h.val θ W n η e m).1 o).trans ((h.val θ' W n' η e m).1 o).symm)
      fun o => ((h.val θ W n η e m).2 o).trans ((h.val θ' W n' η e m).2 o).symm).mono fun _ _ => trivial).congr fun θ W n =>
    ⟨fun k => (t.iff h spelled_zero n).1 (k θ n), fun k ϑ n' => (t.iff h spelled_zero n').2 k⟩
theorem notNegative {most} (q ls) (h : Sees c a us zs f) (t : Tight c a us zs) (n : (limbsFor most).size = q.limbs) (k : Answers c us f q ls) :
    Says c.N (StateT.lift (Format.notNegative.V a most)) q.Met := (spelled h t).congr fun _ _ o => n ▸ k.iff o
theorem zero (h : Sees c a us zs f) (t : Tight c a us zs) : let C W := ∀ e, Ok e → c.Open W us e → (f W e : 𝔽) = 0
    Says c.N (holds.V a) C ∧ Says c.N (StateT.lift (Format.rule.V a)) C :=
  ⟨holds h.fair h.big fun _ _ => t.iff h (P := (· = 0)) rfl, rule h.fair h.big fun _ _ => t.iff h (P := (· = 0)) rfl⟩
theorem nought (q ls) (h : Sees c a us zs f) (t : Tight c a us zs) (n : q.limbs = 0) (k : Answers c us f q ls) :
    Says c.N (holds.V a) q.Met ∧ Says c.N (StateT.lift (Format.rule.V a)) q.Met :=
  have e θ W (o : c.N θ W) := by simpa only [n, spelled_none] using k.iff o
  ⟨(zero h t).1.congr e, (zero h t).2.congr e⟩
/-- The tensor has the masks os of A. -/
theorem confined {β} {k : Tensor.V → GV β} {R C} {os : List Label} (h : Sees c a us zs f) (z : ∀ u ∈ os, c.has u → Bounds' A (c.lead u.1) (c.mask u))
    (d : us.all fun u => c.has u → (os.filter (· ∈ us) ++ zs).any fun z => c.has z ∧ same u z) (g : Tight c a us zs → Adds N (k a) R C) :
    Adds N (StateT.lift (StateT.lift (confinedTo.V A a)) >>= k) R C := made (makes_confinedTo h.fair) fun _ ⟨e, v⟩ => e ▸ g (tight h v z d)
end Adds
/-- A switch with its number, and axes with these masks. -/
structure Sited (c : Scene) (switch : String) (j : ℕ) (A : Axes) (os : List Label) : Prop where
  (number : Numbered c switch j) (within : ∀ u ∈ os, c.has u → Bounds' A (c.lead u.1) (c.mask u))
theorem Sited.left {name j os E} (h : Sited c name j A os) : Sited (c.and E) name j A os := ⟨fun θ W n => h.1 θ W n.1, h.2⟩
omit [Setting] [Fact Sane] [Outline] [Stating] in
theorem limbs_pow {bits : ℕ} (p : 0 < bits) : (limbsFor (2 ^ bits - 1)).size = (bits + 6) / 7 := by
  have e : ((2 : ℤ) ^ bits - 1).toNat = 2 ^ bits - 1 := by
    have : (2 : ℤ) ^ bits = (2 ^ bits : ℕ) := by simp
    omega
  have := Nat.size_le.2 (show 2 ^ bits - 1 < 2 ^ bits by have := Nat.two_pow_pos bits; omega)
  have := Nat.lt_size.2 (show 2 ^ (bits - 1) ≤ 2 ^ bits - 1 by have := Nat.pow_lt_pow_right one_lt_two (show bits - 1 < bits by omega); omega)
  simp only [limbsFor, axis, ceilDiv, e]; omega
section
variable {name j} {os : List Label} (s : Sited c name j A os) (q ls)
include s
theorem Sited.atMost {bits} (h : Sees c (b - a) us zs f) (d : (0 < bits ∧ (bits + 6) / 7 = q.limbs ∧
      us.all fun u => c.has u → (os.filter (· ∈ us) ++ (999, j) :: zs).any fun z => c.has z ∧ same u z : Bool))
    (k : Answers c us (fun W e => (c.ex (999, j)).val W e * f W e) q ls) : Says c.N (atMost.V name A a b bits) q.Met := let ⟨p, n, d⟩ := of_decide_eq_true d
  .made s.number.isOn fun _ y => .confined (y.mul h) s.within d fun t => .notNegative q ls (y.mul h) t ((limbs_pow p).trans n) k
theorem Sited.holds {m : Scope.V} (e : m.switch = name ∧ m.bounds = A) (h : Sees c a us zs f) (d : (q.limbs = 0 ∧
      us.all fun u => c.has u → (os.filter (· ∈ us) ++ (999, j) :: zs).any fun z => c.has z ∧ same u z : Bool))
    (k : Answers c us (fun W e => (c.ex (999, j)).val W e * f W e) q ls) : Says c.N (Scope.holds.V m a) q.Met := by
  obtain ⟨n, d⟩ := of_decide_eq_true d; obtain ⟨rfl, rfl⟩ := e
  exact .made s.number.isOn fun _ y => .confined (y.mul h) s.within d fun t => (Adds.nought q ls (y.mul h) t n k).1
end
end Readable.Menu.Said
