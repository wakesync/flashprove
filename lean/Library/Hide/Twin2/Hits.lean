-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
Hide/Twin2/Hits.lean: a string meets a shut entry of a file's trees rarely. Salts and labels are drawn apart from all else. forest_hit: at a fixed string, on a sub-law that
unshown salts and labels leave stable (for Stop). Forest.Ok.guess: at a guess from all that is shown (for Ghost), leaves without salt included.
About definitions, not programs.
-/
import Hide.Twin2.Salts
import Hide.Twin2.Dark
set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace FlashProve.Compiler.Twin
open VerifiableInference HashCore.Hide.Twin2 HashCore.Hide.Twin2.Addr
variable {V T A View Out : Type}

/-- The tape's value, the salts by tree and place, the labels. -/
abbrev Drawn (V T A : Type) : Type := V × (T × ℕ → Bytes) × (A → Digest)

/-- Another salt, or another label. -/
def again : (T × ℕ) ⊕ A → Drawn V T A → PMF (Drawn V T A)
  | .inl κ, z => ((redraw (lawOf (drawBytes 32)) κ z.2.1).map (·, z.2.2)).map (z.1, ·)
  | .inr a, z => ((relabel a z.2.2).map (z.2.1, ·)).map (z.1, ·)

variable (addr : T → Loc → A) (pub : T → Option (TreeShape × Finset ℕ))

/-- What the trees' public data show: salts of opened leaves, and all labels but those of trees that nothing shown reads. -/
def shownBy : (T × ℕ) ⊕ A → Prop
  | .inl κ => ∀ s ∈ pub κ.1, κ.2 ∈ s.2 ∨ s.1.leaves ≤ κ.2 ∨ s.1.rule.saltLength = 0
  | .inr a => ¬ ∃ t, ∃ s ∈ pub t, ∃ l ∈ addrs s.1, a = addr t l ∧ ¬ Seen s.1 s.2 l

/-- The shut entries of the tree t over the contents c. -/
def shutOf (t : T) (s : TreeShape × Finset ℕ) (c : ℕ → Bytes) (z : Drawn V T A) : List (Entry Loc) := (tl fun l => z.2.2 (addr t l)).shut s.1 (fun p => (z.2.1 (t, p), c p)) s.2

/-- The input of a part of a leaf without salt. -/
def partIn : LeafRule → Bytes → Bytes
  | .parts _, part => if part.length = 128 then part else tagged 16 part
  | _, part => part

/-- x is the input of a part of a shut leaf without salt. -/
def Bare (s : TreeShape × Finset ℕ) (c : ℕ → Bytes) (p k : ℕ) (part : Bytes) : Prop :=
  p < s.1.leaves ∧ p ∉ s.2 ∧ (s.1.rule = .whole ∧ k = 0 ∧ part = c p ∨ ∃ count, s.1.rule = .parts count ∧ k < count ∧ part = ((c p).drop ((c p).length / count * k)).take ((c p).length / count))

variable {addr pub}

theorem event_map {X Y : Type} (p : PMF X) (f : X → Y) (E : Set Y) : eventProbability (p.map f) E = eventProbability p (f ⁻¹' E) := PMF.toOuterMeasure_map_apply ..

theorem digestBytes_two {a b a' b' : Digest} {r r' : Bytes} (e : bits (digestBytes a ++ digestBytes b ++ r) = bits (digestBytes a' ++ digestBytes b' ++ r')) : a = a' ∧ b = b' := by
  have l : ∀ d : Digest, (digestBytes d).length = 32 := fun d => by simp [digestBytes, littleEndian]
  have i : ∀ {d d' : Digest}, digestBytes d = digestBytes d' → d = d' := fun {d d'} e => by
    have := littleEndian_inj (by simpa using Nat.ofBits_lt_two_pow d) (by simpa using Nat.ofBits_lt_two_pow d') e
    funext j; rw [← Nat.testBit_ofBits_lt d j j.2, this, Nat.testBit_ofBits_lt d' j j.2]
  obtain ⟨x, -⟩ := List.append_inj (bits_inj e) (by simp [l])
  obtain ⟨y, z⟩ := List.append_inj x (by simp [l])
  exact ⟨i y, i z⟩

/-- **At a fixed string.** -/
theorem forest_hit (inj : ∀ t l l', addr t l = addr t l' → l = l') {m : Drawn V T A → ℝ≥0∞} (stable : ∀ κ, ¬ shownBy addr pub κ → Stable m (again κ)) (trees : Finset T) {N : ℕ}
    (few : ∑ t ∈ trees, ((pub t).elim 0 fun s => (addrs s.1).length) ≤ N)
    (form : ∀ t, ∀ s ∈ pub t, s.1.leaves ≤ 2 ^ 40 ∧ ∀ count, s.1.rule = .parts count → 2 ≤ count) (c : Drawn V T A → T → ℕ → Bytes)
    (long : ∀ z, m z ≠ 0 → ∀ t, ∀ s ∈ pub t, ∀ p < s.1.leaves, s.1.rule.saltLength ≠ 0 → (z.2.1 (t, p)).length = 32) (x : BitString) :
    ∑' z, m z * {z | ∃ t ∈ trees, ∃ s ∈ pub t, (∃ e ∈ shutOf addr t s (c z t) z, e.2.1 = x) ∧ ∀ p k part, Bare s (c z t) p k part → x ≠ bits (partIn s.1.rule part)}.indicator 1 z ≤
      (trees.card / 2 ^ 256 + N / 2 ^ 512) * ∑' z, m z := by
  let place : ℕ := ((salted x).map fun y => number y.2.1 + 2 ^ 32 * (number y.2.2 / 256)).getD 0
  let salt : Bytes := ((salted x).map (·.1)).getD []
  let dark (t : T) (s : TreeShape × Finset ℕ) (e : Loc) : Prop := (firstTwo s.1 e).1 ≠ (firstTwo s.1 e).2 ∧ ¬ Seen s.1 s.2 (firstTwo s.1 e).1 ∧ ¬ Seen s.1 s.2 (firstTwo s.1 e).2 ∧
    (firstTwo s.1 e).1 ∈ addrs s.1 ∧ (firstTwo s.1 e).2 ∈ addrs s.1
  let k₁ : Finset (T ⊕ (A × A)) := (trees.filter fun t => ¬ shownBy addr pub (.inl (t, place))).image .inl
  let k₂ : Finset (T ⊕ (A × A)) := trees.biUnion fun t => (pub t).elim ∅ fun s =>
    ((addrs s.1).toFinset.filter (dark t s)).image fun e => .inr (addr t (firstTwo s.1 e).1, addr t (firstTwo s.1 e).2)
  have two : ∀ κ ∈ k₂, ∃ a b, κ = .inr (a, b) ∧ a ≠ b ∧ ¬ shownBy addr pub (.inr a) ∧ ¬ shownBy addr pub (.inr b) := fun κ h => by
    obtain ⟨t, -, h⟩ := Finset.mem_biUnion.1 h
    cases q : pub t with
    | none => simp [q] at h
    | some s =>
      simp only [q, Option.elim_some, Finset.mem_image, Finset.mem_filter, List.mem_toFinset] at h
      obtain ⟨e, ⟨-, a, b, c, m, m'⟩, rfl⟩ := h
      exact ⟨_, _, rfl, fun z => a (inj _ _ _ z), not_not.2 ⟨t, s, q, _, m, rfl, b⟩, not_not.2 ⟨t, s, q, _, m', rfl, c⟩⟩
  refine (hit_le (k₁ ∪ k₂) (res := Sum.elim (fun t => again (.inl (t, place))) fun y z => (again (.inr y.1) z).bind (again (.inr y.2)))
    (At := Sum.elim (fun t => {z | z.2.1 (t, place) = salt}) fun y => {z | ∃ r, x = bits (digestBytes (z.2.2 y.1) ++ digestBytes (z.2.2 y.2) ++ r)})
    (δ := Sum.elim (fun _ => 1 / 2 ^ 256) fun _ => 1 / 2 ^ 512) (fun κ h => ?_) (fun z h nz => ?_) fun κ h z _ => ?_).trans (mul_le_mul' ?_ le_rfl)
  · rcases Finset.mem_union.1 h with h | h
    · obtain ⟨t, a, rfl⟩ := Finset.mem_image.1 h
      exact stable _ (Finset.mem_filter.1 a).2
    · obtain ⟨a, b, rfl, -, u, v⟩ := two κ h
      exact (stable _ u).then (stable _ v)
  · obtain ⟨t, ht, s, hs, ⟨e, he, rfl⟩, no⟩ := h
    rcases TL.shut_cases _ (form t s hs).2 he with d | ⟨p, lt, hp, ⟨tree, padded, r, q⟩ | ⟨r, q⟩ | ⟨count, k, hk, r, q⟩⟩
    · refine ⟨.inr (_, _), Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨t, ht, ?_⟩), by have := d.starts; simp only [tl_at] at this; exact this⟩
      rw [Option.mem_def.1 hs]
      exact Finset.mem_image.2 ⟨e.1, Finset.mem_filter.2 ⟨List.mem_toFinset.2 (log_addrs .. ▸ List.mem_map_of_mem (List.mem_filter.1 he).1), d.ne, d.fst, d.snd, d.mem⟩, rfl⟩
    · have sl : s.1.rule.saltLength ≠ 0 := by rw [r]; simp [LeafRule.saltLength]
      have y := salted_input tree padded p (long z nz t s hs p lt sl) (c z t p)
      rw [← q] at y
      have pe : place = p := by
        have b := lt.trans_le (form t s hs).1
        simp only [place, y, Option.map_some, Option.getD_some]
        exact place_back tree b
      exact ⟨.inl t, Finset.mem_union_left _ (Finset.mem_image.2 ⟨t, Finset.mem_filter.2 ⟨ht, fun w => by
        rcases w s hs with w | w | w
        exacts [hp (pe ▸ w), absurd lt (pe ▸ w.not_gt), sl w]⟩, rfl⟩), by simp [salt, y, pe]⟩
    · exact absurd (by rw [r]; exact q) (no p 0 _ ⟨lt, hp, .inl ⟨r, rfl, rfl⟩⟩)
    · exact absurd (by rw [r]; exact q) (no p k _ ⟨lt, hp, .inr ⟨count, r, hk, rfl⟩⟩)
  · rcases Finset.mem_union.1 h with h | h
    · obtain ⟨t, -, rfl⟩ := Finset.mem_image.1 h
      simp only [Sum.elim_inl, again, event_map]
      exact (redraw_le fun s s' _ _ a b => by simp only [Set.mem_preimage, Set.mem_setOf_eq, Function.update_self] at a b; rw [a, b]).trans_eq (by norm_num)
    · obtain ⟨a, b, rfl, ab, -⟩ := two κ h
      simp only [Sum.elim_inr, again, PMF.bind_map, Function.comp_def, PMF.map_comp, ← PMF.map_bind, event_map]
      by_cases w : ∃ (d : Digest × Digest) (r : Bytes), x = bits (digestBytes d.1 ++ digestBytes d.2 ++ r)
      · obtain ⟨d, r, rfl⟩ := w
        exact relabel_two ab d.1 d.2 fun ω ⟨_, e⟩ => ⟨(digestBytes_two e).1.symm, (digestBytes_two e).2.symm⟩
      · exact relabel_two ab default default fun ω ⟨r, e⟩ => absurd ⟨(_, _), r, e⟩ w
  · refine (le_self_add.trans_eq (Finset.sum_union_inter (s₁ := k₁) (s₂ := k₂))).trans (add_le_add ?_ ?_)
    · rw [Finset.sum_congr rfl (g := fun _ => 1 / 2 ^ 256) fun κ h => by obtain ⟨t, -, rfl⟩ := Finset.mem_image.1 h; rfl, Finset.sum_const, nsmul_eq_mul, mul_one_div]
      gcongr; exact Finset.card_image_le.trans (Finset.card_filter_le ..)
    · rw [Finset.sum_congr rfl (g := fun _ => 1 / 2 ^ 512) fun κ h => by obtain ⟨a, b, rfl, -⟩ := two κ h; rfl, Finset.sum_const, nsmul_eq_mul, mul_one_div]
      gcongr
      refine Finset.card_biUnion_le.trans (le_trans (Finset.sum_le_sum fun t _ => ?_) few)
      cases pub t
      exacts [le_rfl, Finset.card_image_le.trans ((Finset.card_filter_le ..).trans (List.toFinset_card_le _))]

theorem draws_mem {K X : Type} [Inhabited X] {q : PMF X} {κ : K} : ∀ {l : List K} {σ : K → X}, κ ∈ l → draws q l σ ≠ 0 → q (σ κ) ≠ 0
  | a :: l, σ, h, z => by
    obtain ⟨τ, u, v⟩ := (PMF.mem_support_bind_iff ..).1 (show σ ∈ (draws q (a :: l)).support from z)
    obtain ⟨x, w, rfl⟩ := (PMF.mem_support_map_iff ..).1 v
    by_cases e : κ = a
    · subst e; rwa [Function.update_self]
    · rw [Function.update_of_ne e]; exact draws_mem ((List.mem_cons.1 h).resolve_left e) u

theorem drawBytes_length {n : ℕ} {s : Bytes} (h : lawOf (drawBytes n) s ≠ 0) : s.length = n := by
  obtain ⟨v, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 (show s ∈ ((PMF.uniformOfFintype (Fin (256 ^ n - 1 + 1))).map fun v => littleEndian n v.val).support from h)
  simp [littleEndian]

theorem both_ne {X Y : Type} {p : PMF X} {q : PMF Y} {z : X × Y} (h : both p q z ≠ 0) : p z.1 ≠ 0 ∧ q z.2 ≠ 0 := by
  obtain ⟨a, u, v⟩ := (PMF.mem_support_bind_iff ..).1 (show z ∈ (both p q).support from h)
  obtain ⟨x, w, rfl⟩ := (PMF.mem_support_map_iff ..).1 v
  exact ⟨u, w⟩

/-- The value, the salts at the keys of l and the labels on S, drawn apart. -/
def drawn (p : PMF V) (l : List (T × ℕ)) (S : Finset A) : PMF (Drawn V T A) := both p (both (draws (lawOf (drawBytes 32)) l) (labLaw S))

theorem drawn_salt (p : PMF V) {l : List (T × ℕ)} (S : Finset A) {κ : T × ℕ} (h : κ ∈ l) : Stable (drawn p l S) (again (.inl κ)) :=
  Stable.snd p ((draws_stable _ h).fst _)

theorem again_cases {κ : (T × ℕ) ⊕ A} {z z' : Drawn V T A} (h : again κ z z' ≠ 0) :
    (∃ k s, κ = .inl k ∧ z' = (z.1, Function.update z.2.1 k s, z.2.2)) ∨ ∃ a d, κ = .inr a ∧ z' = (z.1, z.2.1, Function.update z.2.2 a d) := by
  cases κ with
  | inl κ =>
    obtain ⟨_, u, rfl⟩ := (PMF.mem_support_map_iff ..).1 (show z' ∈ (again (.inl κ) z).support from h)
    obtain ⟨_, u', rfl⟩ := (PMF.mem_support_map_iff ..).1 u
    obtain ⟨x, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 u'
    exact .inl ⟨κ, x, rfl, by beta_reduce; convert rfl⟩
  | inr κ =>
    obtain ⟨_, u, rfl⟩ := (PMF.mem_support_map_iff ..).1 (show z' ∈ (again (.inr κ) z).support from h)
    obtain ⟨_, u', rfl⟩ := (PMF.mem_support_map_iff ..).1 u
    obtain ⟨x, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 u'
    exact .inr ⟨κ, x, rfl, rfl⟩

/-- A file's trees: the view of its play, what the view tells of each tree, the contents, and all that is shown. -/
structure Forest (V T A View Out : Type) where
  addr : T → Loc → A
  view : V → (A → Digest) → View
  kept : V → (A → Digest) → Prop
  content : V → (A → Digest) → T → ℕ → Bytes
  pub : View → T → Option (TreeShape × Finset ℕ)
  out : Drawn V T A → Out

structure Forest.Ok (F : Forest V T A View Out) (p : PMF V) (l : List (T × ℕ)) (S : Finset A) (trees : Finset T) (pos : Finset (T × ℕ × ℕ)) (N : ℕ) (δ : ℝ≥0∞) : Prop where
  inj : ∀ t a b, F.addr t a = F.addr t b → a = b
  /-- The play doesn't read labels that aren't shown. -/
  apart : ∀ v ω a d, F.kept v ω → ¬ shownBy F.addr (F.pub (F.view v ω)) (.inr a) → F.kept v (Function.update ω a d) ∧ F.view v (Function.update ω a d) = F.view v ω
  salt : ∀ v σ ω κ s, F.kept v ω → ¬ shownBy F.addr (F.pub (F.view v ω)) (.inl κ) → F.out (v, Function.update σ κ s, ω) = F.out (v, σ, ω)
  label : ∀ v σ ω a d, F.kept v ω → ¬ shownBy F.addr (F.pub (F.view v ω)) (.inr a) → F.out (v, σ, Function.update ω a d) = F.out (v, σ, ω)
  reads : ∀ v v' σ ω, F.kept v ω → F.kept v' ω → F.view v ω = F.view v' ω → F.out (v, σ, ω) = F.out (v', σ, ω)
  few : ∀ v ω, p v ≠ 0 → F.kept v ω → ∑ t ∈ trees, ((F.pub (F.view v ω) t).elim 0 fun s => (addrs s.1).length) ≤ N
  form : ∀ v ω, p v ≠ 0 → F.kept v ω → ∀ t, ∀ s ∈ F.pub (F.view v ω) t, (s.1.leaves ≤ 2 ^ 40 ∧ ∀ count, s.1.rule = .parts count → 2 ≤ count) ∧
    (∀ q < s.1.leaves, s.1.rule.saltLength ≠ 0 → (t, q) ∈ l) ∧ (∀ a ∈ addrs s.1, F.addr t a ∈ S) ∧ ∀ q k part, Bare s (F.content v ω t) q k part → (t, q, k) ∈ pos
  shut : ∀ ω t q k (g : View → Bytes), eventProbability p {v | F.kept v ω ∧ ∃ s ∈ F.pub (F.view v ω) t, Bare s (F.content v ω t) q k (g (F.view v ω))} ≤ δ

theorem partIn_inj (r : LeafRule) : Function.Injective fun b => bits (partIn r b) := fun a b e => by
  have e := bits_inj e
  cases r with
  | parts n =>
    simp only [partIn] at e
    split_ifs at e with x y y
    exacts [e, absurd e.symm (tagged_even (by rw [x]; decide)), absurd e (tagged_even (by rw [y]; decide)), (tagged_use (by decide) (by decide) e).2]
  | _ => exact e

theorem event_le_add {X : Type} (p : PMF X) {E a b : Set X} (h : E ⊆ a ∪ b) : eventProbability p E ≤ eventProbability p a + eventProbability p b :=
  (MeasureTheory.measure_mono h).trans (MeasureTheory.measure_union_le ..)

/-- **At a guess from all that is shown.** -/
theorem Forest.Ok.guess' {F : Forest V T A View Out} {p : PMF V} {l S trees pos N δ} (h : F.Ok p l S trees pos N δ) {u : PMF (T × ℕ → Bytes)}
    (hu : ∀ κ ∈ l, Stable u (redraw (lawOf (drawBytes 32)) κ) ∧ ∀ σ, u σ ≠ 0 → (σ κ).length = 32) (guess : Out → BitString) :
    eventProbability (both p (both u (labLaw S))) {z | F.kept z.1 z.2.2 ∧ ∃ t ∈ trees, ∃ s ∈ F.pub (F.view z.1 z.2.2) t, ∃ e ∈ shutOf F.addr t s (F.content z.1 z.2.2 t) z, e.2.1 = guess (F.out z)} ≤
      trees.card / 2 ^ 256 + N / 2 ^ 512 + pos.card * δ := by
  let E (pub : T → Option (TreeShape × Finset ℕ)) (x : BitString) : Set (Drawn V T A) := {z | ∃ t ∈ trees, ∃ s ∈ pub t, (∃ e ∈ shutOf F.addr t s (F.content z.1 z.2.2 t) z, e.2.1 = x) ∧
    ∀ p k part, Bare s (F.content z.1 z.2.2 t) p k part → x ≠ bits (partIn s.1.rule part)}
  let B (y : T × ℕ × ℕ) : Set (Drawn V T A) := {z | F.kept z.1 z.2.2 ∧ ∃ s ∈ F.pub (F.view z.1 z.2.2) y.1, ∃ part, Bare s (F.content z.1 z.2.2 y.1) y.2.1 y.2.2 part ∧ guess (F.out z) = bits (partIn s.1.rule part)}
  refine (event_le_add _ (a := {z | F.kept z.1 z.2.2 ∧ z ∈ E (F.pub (F.view z.1 z.2.2)) (guess (F.out z))}) (b := ⋃ y, B y) ?_).trans (add_le_add ?_ ?_)
  · rintro z ⟨k, t, ht, s, hs, he⟩
    by_cases b : ∀ p k part, Bare s (F.content z.1 z.2.2 t) p k part → guess (F.out z) ≠ bits (partIn s.1.rule part)
    · exact .inl ⟨k, t, ht, s, hs, he, b⟩
    · push Not at b
      obtain ⟨q, j, part, b, c⟩ := b
      exact .inr (Set.mem_iUnion.2 ⟨(t, q, j), k, s, hs, part, b, c⟩)
  · let m (o : View × Out) (z : Drawn V T A) : ℝ≥0∞ := both p (both u (labLaw S)) z * if F.kept z.1 z.2.2 ∧ F.view z.1 z.2.2 = o.1 ∧ F.out z = o.2 then 1 else 0
    have nz : ∀ {o z}, m o z ≠ 0 → both p (both u (labLaw S)) z ≠ 0 ∧ F.kept z.1 z.2.2 ∧ F.view z.1 z.2.2 = o.1 ∧ F.out z = o.2 := fun z => by simpa [m, and_comm, and_assoc, and_left_comm] using z
    have one : ∀ f : View × Out → Drawn V T A → ℝ≥0∞, ∑' o, ∑' z, m o z * f o z = ∑' z, both p (both u (labLaw S)) z * if F.kept z.1 z.2.2 then f (F.view z.1 z.2.2, F.out z) z else 0 := fun f => by
      rw [ENNReal.tsum_comm]
      refine tsum_congr fun z => ?_
      rw [tsum_eq_single (F.view z.1 z.2.2, F.out z) fun o ho => by rw [not_not.1 (mt nz fun w => ho (Prod.ext w.2.2.1.symm w.2.2.2.symm)), zero_mul]]
      simp only [m]; split_ifs <;> simp_all
    calc _ = ∑' o, ∑' z, m o z * (E (F.pub o.1) (guess o.2)).indicator 1 z := by
          rw [event_eq, one]
          exact tsum_congr fun z => congrArg _ (by by_cases k : F.kept z.1 z.2.2 <;> simp [Set.indicator, k])
      _ ≤ ∑' o, (trees.card / 2 ^ 256 + N / 2 ^ 512) * ∑' z, m o z := ENNReal.tsum_le_tsum fun o => by
          by_cases w : ∃ z, m o z ≠ 0
          · obtain ⟨z₀, w⟩ := w
            obtain ⟨d, k, a, -⟩ := nz w
            have fm := h.form _ _ (both_ne d).1 k
            rw [a] at fm
            refine forest_hit h.inj (fun κ un => Stable.mul ?_ fun z z' q => ?_) trees (a ▸ h.few _ _ (both_ne d).1 k) (fun t s hs => (fm t s hs).1) _
              (fun z w t s hs q lt sl => (hu _ ((fm t s hs).2.1 q lt sl)).2 _ (both_ne (both_ne (nz w).1).2).1) _
            · cases κ with
              | inl κ =>
                simp only [shownBy, not_forall, not_or, not_le] at un
                obtain ⟨s, hs, -, lt, sl⟩ := un
                exact Stable.snd p ((hu _ ((fm _ s hs).2.1 _ lt sl)).1.fst _)
              | inr a =>
                obtain ⟨t, s, hs, b, hb, rfl, -⟩ := not_not.1 un
                exact Stable.snd p (Stable.snd _ (labLaw_stable ((fm t s hs).2.2.1 b hb)))
            · refine if_congr ?_ rfl rfl
              rcases again_cases q with ⟨κ, s, rfl, rfl⟩ | ⟨a, d, rfl, rfl⟩
              · exact and_congr_right fun k => and_congr_right fun e => by rw [h.salt _ _ _ _ _ k (e ▸ un)]
              · have go : ∀ ω d, F.kept z.1 ω ∧ F.view z.1 ω = o.1 ∧ F.out (z.1, z.2.1, ω) = o.2 → F.kept z.1 (Function.update ω a d) ∧
                    F.view z.1 (Function.update ω a d) = o.1 ∧ F.out (z.1, z.2.1, Function.update ω a d) = o.2 := fun ω d ⟨k, e, u⟩ =>
                  ⟨(h.apart _ _ a d k (e ▸ un)).1, (h.apart _ _ a d k (e ▸ un)).2.trans e, (h.label _ _ _ _ _ k (e ▸ un)).trans u⟩
                exact ⟨fun w => by simpa using go _ (z.2.2 a) w, go _ d⟩
          · simp [not_not.1 (not_exists.1 w _)]
      _ ≤ _ := by
          rw [ENNReal.tsum_mul_left]
          refine mul_le_of_le_one_right' ?_
          have := one fun _ _ => 1
          simp only [mul_one] at this
          rw [this, ← (both p (both u (labLaw S))).tsum_coe]
          exact ENNReal.tsum_le_tsum fun z => by split_ifs <;> simp
  · have each : ∀ y, eventProbability (both p (both u (labLaw S))) (B y) ≤ δ := fun y => by
      rw [event_eq, both, tsum_bind]
      simp only [tsum_map]
      rw [← tsum_swap, ← one_mul δ, ← (both u (labLaw S)).tsum_coe, ← ENNReal.tsum_mul_right]
      refine ENNReal.tsum_le_tsum fun w => mul_le_mul' le_rfl ?_
      let g (o : View) : Bytes := if e : ∃ v, F.kept v w.2 ∧ F.view v w.2 = o then
        Function.invFun (fun b => bits (partIn (((F.pub o y.1).map (·.1.rule)).getD .whole) b)) (guess (F.out (e.choose, w))) else []
      refine le_trans ?_ (h.shut w.2 y.1 y.2.1 y.2.2 g)
      rw [event_eq]
      refine ENNReal.tsum_le_tsum fun v => mul_le_mul' le_rfl ?_
      by_cases b : (v, w) ∈ B y
      · obtain ⟨k, s, hs, part, b, c⟩ := b
        have e : ∃ v', F.kept v' w.2 ∧ F.view v' w.2 = F.view v w.2 := ⟨v, k, rfl⟩
        have : g (F.view v w.2) = part := by
          simp only [g, dif_pos e, Option.mem_def.1 hs, Option.map_some, Option.getD_some]
          rw [h.reads _ _ w.1 w.2 e.choose_spec.1 k e.choose_spec.2]
          exact (congrArg _ c).trans (Function.leftInverse_invFun (partIn_inj _) part)
        exact (Set.indicator_apply_le' (fun _ => le_rfl) fun _ => zero_le).trans_eq (Set.indicator_of_mem (by exact ⟨k, s, hs, this ▸ b⟩) (1 : V → ℝ≥0∞)).symm
      · simp [b]
    calc _ ≤ eventProbability (both p (both u (labLaw S))) (⋃ y ∈ pos, B y) := by
          rw [event_eq, event_eq]
          refine ENNReal.tsum_le_tsum fun z => ?_
          by_cases d : both p (both u (labLaw S)) z = 0
          · simp [d]
          · refine mul_le_mul' le_rfl (Set.indicator_apply_le' (fun m => ?_) fun _ => zero_le)
            obtain ⟨y, k, s, hs, part, b, c⟩ := Set.mem_iUnion.1 m
            rw [Set.indicator_of_mem (Set.mem_iUnion₂.2 ⟨y, (h.form _ _ (both_ne d).1 k _ s hs).2.2.2 _ _ _ b, show z ∈ B y from ⟨k, s, hs, part, b, c⟩⟩)]
      _ ≤ ∑ y ∈ pos, eventProbability (both p (both u (labLaw S))) (B y) := MeasureTheory.measure_biUnion_finset_le ..
      _ ≤ _ := (Finset.sum_le_card_nsmul _ _ _ fun y _ => each y).trans_eq (nsmul_eq_mul ..)

theorem Forest.Ok.guess {F : Forest V T A View Out} {p : PMF V} {l S trees pos N δ} (h : F.Ok p l S trees pos N δ) (guess : Out → BitString) :
    eventProbability (drawn p l S) {z | F.kept z.1 z.2.2 ∧ ∃ t ∈ trees, ∃ s ∈ F.pub (F.view z.1 z.2.2) t, ∃ e ∈ shutOf F.addr t s (F.content z.1 z.2.2 t) z, e.2.1 = guess (F.out z)} ≤
      trees.card / 2 ^ 256 + N / 2 ^ 512 + pos.card * δ :=
  h.guess' (fun _ m => ⟨draws_stable _ m, fun _ z => drawBytes_length (draws_mem m z)⟩) guess

end FlashProve.Compiler.Twin
