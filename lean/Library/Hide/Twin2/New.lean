-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
Hide/Twin2/New.lean: the labelled inputs of a file are new and differ, but for a small share of the labels. Over letters: any law beside the labels, trees and
strings that the view (that law's value and the coins) prescribes.
- joints_new, joints_apart: a joint of a tree is one of M prescribed strings (M N / 2^512), two joints meet (N N / 2^512).
- labels_new, labels_apart: one of n numbered labels has a prescribed value (n / 2^256), two of them are equal (n n / 2^256).
- asked_owner, asked_meet: questions at states begin with a state's label, and two meet only if two states do.
About definitions, not programs.
-/
import Hide.Twin2.Joints
import Hide.Twin2.Dark
import Hide.Twin2.RenderStates

set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace HashCore.Hide.Twin2
open VerifiableInference FlashProve.Compiler Addr FlashProve.Compiler.Twin

variable {A G X : Type}

theorem event_cover (p : PMF X) (n : ℕ) (E : ℕ → Set X) {F : Set X} (h : ∀ x ∈ F, p x ≠ 0 → ∃ m < n, x ∈ E m) {δ : ℝ≥0∞} (each : ∀ m < n, eventProbability p (E m) ≤ δ) :
    eventProbability p F ≤ n * δ := by
  refine (event_support p (F := ⋃ m ∈ Finset.range n, E m) fun x k m => ?_).trans ((MeasureTheory.measure_biUnion_finset_le _ _).trans ?_)
  · obtain ⟨m, a, b⟩ := h x m k
    exact Set.mem_biUnion (Finset.mem_coe.2 (Finset.mem_range.2 a)) b
  · refine (Finset.sum_le_sum fun m a => each m (Finset.mem_range.1 a)).trans ?_
    simp

theorem event_or (p : PMF X) {E E' F : Set X} (h : ∀ x ∈ F, p x ≠ 0 → x ∈ E ∨ x ∈ E') : eventProbability p F ≤ eventProbability p E + eventProbability p E' :=
  (event_support p (F := E ∪ E') fun x k m => h x m k).trans (MeasureTheory.measure_union_le _ _)

theorem pair_of_dup {β γ : Type} {R : β → β → Prop} {f : β → γ} : ∀ {l : List β}, l.Pairwise R → ¬ (l.map f).Nodup → ∃ x ∈ l, ∃ y ∈ l, R x y ∧ f x = f y
  | [], _, h => (h .nil).elim
  | a :: l, p, h => by
    rw [List.map_cons, List.nodup_cons, not_and_or, not_not] at h
    rcases h with h | h
    · obtain ⟨y, m, e⟩ := List.mem_map.1 h
      exact ⟨a, List.mem_cons_self, y, List.mem_cons_of_mem _ m, (List.pairwise_cons.1 p).1 y m, e.symm⟩
    · obtain ⟨x, m, y, m', r⟩ := pair_of_dup (List.pairwise_cons.1 p).2 h
      exact ⟨x, List.mem_cons_of_mem _ m, y, List.mem_cons_of_mem _ m', r⟩

/-! ## The addresses of a joint's first two labels stand in the tree's log -/

theorem get_tl (f : Loc → Digest) (l : Loc) : (tl f).get l = f l := by cases l <;> rfl

theorem mem_addrs {s : TreeShape} {l : Loc} : l ∈ addrs s ↔ l ∈ (fixed s default).map (·.1) ∨ l ∈ (joints s).map Joint.loc := by
  rw [addrs, ((tree_split s (tl default) default).map _).mem_iff]
  simp [Function.comp_def]

theorem leaf_in_addrs {s : TreeShape} {p : ℕ} (h : p < s.leaves) : Loc.leaf p ∈ addrs s := by
  rw [mem_addrs]
  cases r : s.rule with
  | parts count => exact .inr (List.mem_map.2 ⟨.digests p, (mem_joints s).2 ⟨⟨_, r⟩, h⟩, rfl⟩)
  | _ => exact .inl (by simp [fixed, fixedAt, r, h])

theorem below_mem (s : TreeShape) : ∀ h j, h ≤ Nat.clog 2 (lowWidth s) → j < width (lowWidth s) h → below (lowLoc s) (lowWidth s) h j ∈ addrs s
  | 0, j, _, lt => by
    simp only [width, lowWidth] at lt
    simp only [below, lowLoc]
    split_ifs at lt ⊢ with f
    · exact mem_addrs.2 (.inr (List.mem_map.2 ⟨.four j, (mem_joints s).2 ⟨f, lt⟩, rfl⟩))
    · exact leaf_in_addrs lt
  | h + 1, j, le, lt => by
    rw [below]
    split_ifs with c
    · exact mem_addrs.2 (.inr (List.mem_map.2 ⟨.node h j, (mem_joints s).2 ⟨le, lt, c⟩, rfl⟩))
    · exact below_mem s h (2 * j) (by omega) (by rw [width] at lt; omega)

theorem two_mem {s : TreeShape} (parts : ∀ count, s.rule = .parts count → 2 ≤ count) {x : Joint} (m : x ∈ joints s) : ∀ l ∈ x.two s, l ∈ addrs s := by
  rw [mem_joints] at m
  intro l hl
  simp only [Joint.two, List.mem_cons, List.not_mem_nil, or_false] at hl
  cases x with
  | digests p =>
    obtain ⟨⟨count, r⟩, lt⟩ := m
    have := parts count r
    rcases hl with rfl | rfl <;> exact mem_addrs.2 (.inl (by simp [fixed, fixedAt, r, Joint.src, lt]; omega))
  | four j => rcases hl with rfl | rfl <;> exact leaf_in_addrs (by have := m.2; omega)
  | node h j => rcases hl with rfl | rfl <;> exact below_mem s _ _ m.1.le (by have := m.2.2; omega)

/-! ## Joints of several trees -/

/-- Trees with their addresses. -/
abbrev Wood (A : Type) : Type := List (TreeShape × (Loc → A))

def Wood.joints (W : Wood A) : List ((TreeShape × (Loc → A)) × Joint) := W.flatMap fun t => (Twin2.joints t.1).map (t, ·)

def jointSrc (x : (TreeShape × (Loc → A)) × Joint) : Src A := .two (x.1.2 (x.2.src x.1.1).1) (x.1.2 (x.2.src x.1.1).2)

def jointIn (ω : A → Digest) (x : (TreeShape × (Loc → A)) × Joint) : BitString := x.2.input x.1.1 (tl fun l => ω (x.1.2 l))

/-- Addresses are apart and listed, the first two labels of a joint are no coins; a leaf in parts has two at least; at most N joints. -/
structure Wood.Ok (W : Wood A) (S : Finset A) (C : Set A) (N : ℕ) : Prop where
  inj : ∀ t ∈ W, Function.Injective t.2
  apart : W.Pairwise fun t t' => ∀ l l', t.2 l ≠ t'.2 l'
  parts : ∀ t ∈ W, ∀ count, t.1.rule = .parts count → 2 ≤ count
  inside : ∀ t ∈ W, ∀ l ∈ addrs t.1, t.2 l ∈ S
  off : ∀ t ∈ W, ∀ x ∈ Twin2.joints t.1, ∀ l ∈ x.two t.1, t.2 l ∉ C
  few : W.joints.length ≤ N

variable {W : Wood A} {S : Finset A} {C : Set A} {N : ℕ}

theorem Wood.mem_joints {x} : x ∈ W.joints ↔ x.1 ∈ W ∧ x.2 ∈ Twin2.joints x.1.1 := by
  simp only [Wood.joints, List.mem_flatMap, List.mem_map]
  exact ⟨fun ⟨t, a, y, b, e⟩ => e ▸ ⟨a, b⟩, fun h => ⟨x.1, h.1, x.2, h.2, rfl⟩⟩

theorem Wood.Ok.src (ok : W.Ok S C N) {x} (m : x ∈ W.joints) : (jointSrc x).Ok S C := by
  obtain ⟨a, b⟩ := Wood.mem_joints.1 m
  refine ⟨by simpa [jointSrc, Src.addresses] using fun e => src_ne _ b (ok.inj _ a e), fun y hy => ?_⟩
  simp only [jointSrc, Src.addresses, List.mem_cons, List.not_mem_nil, or_false] at hy
  rcases hy with rfl | rfl <;> exact ⟨ok.inside _ a _ (two_mem (ok.parts _ a) b _ (by simp [Joint.two])), ok.off _ a _ b _ (by simp [Joint.two])⟩

theorem Wood.Ok.pairwise (ok : W.Ok S C N) : W.joints.Pairwise fun x y => ∀ a ∈ (jointSrc x).addresses, a ∉ (jointSrc y).addresses := by
  refine List.pairwise_flatMap.2 ⟨fun t a => List.pairwise_map.2 ((joints_nodup t.1).pairwise_of_forall_ne fun x b y c ne z hz hz' => ?_), ok.apart.imp fun {t t'} h x b y c z hz hz' => ?_⟩
  · have d := src_disjoint t.1 b c ne
    simp only [jointSrc, Src.addresses, List.mem_cons, List.not_mem_nil, or_false] at hz hz'
    have m1 : ∀ u : Joint, (u.src t.1).1 ∈ u.two t.1 := fun u => by simp [Joint.two]
    have m2 : ∀ u : Joint, (u.src t.1).2 ∈ u.two t.1 := fun u => by simp [Joint.two]
    rcases hz with rfl | rfl <;> rcases hz' with e | e
    exacts [d _ (m1 x) (ok.inj t a e ▸ m1 y), d _ (m1 x) (ok.inj t a e ▸ m2 y), d _ (m2 x) (ok.inj t a e ▸ m1 y), d _ (m2 x) (ok.inj t a e ▸ m2 y)]
  · obtain ⟨u, -, rfl⟩ := List.mem_map.1 b
    obtain ⟨v, -, rfl⟩ := List.mem_map.1 c
    simp only [jointSrc, Src.addresses, List.mem_cons, List.not_mem_nil, or_false] at hz hz'
    rcases hz with rfl | rfl <;> rcases hz' with e | e <;> exact h _ _ e

theorem Wood.Ok.at_eq (ok : W.Ok S C N) {x y} (m : x ∈ W.joints) (m' : y ∈ W.joints) {ω ω' : A → Digest} (e : jointIn ω x = jointIn ω' y) :
    (jointSrc x).at_ ω = (jointSrc y).at_ ω' := by
  obtain ⟨a, b⟩ := Wood.mem_joints.1 m
  obtain ⟨a', b'⟩ := Wood.mem_joints.1 m'
  have := first_two (labels_two _ _ (ok.parts _ a) b) (labels_two _ _ (ok.parts _ a') b') e
  simp only [get_tl] at this
  simp only [jointSrc, Src.at_, this.1, this.2]

theorem srcs_card (ok : W.Ok S C N) : (W.joints.map jointSrc).toFinset.card ≤ N := (List.toFinset_card_le _).trans (by simpa using ok.few)

theorem src_weight {s : Src A} (m : s ∈ (W.joints.map jointSrc).toFinset) : s.weight = 1 / 2 ^ 512 := by
  obtain ⟨x, -, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 m); rfl

variable {μ : PMF G}

/-- **A joint is rarely one of the strings that the view prescribes.** -/
theorem joints_new (W : G → (C → Digest) → Wood A) (strings : G → (C → Digest) → List BitString) {M : ℕ} {E : Set (G × (A → Digest))}
    (cover : ∀ z ∈ E, both μ (labLaw S) z ≠ 0 → (W z.1 (coinsIn C z.2)).Ok S C N ∧ (strings z.1 (coinsIn C z.2)).length ≤ M ∧
      ∃ x ∈ (W z.1 (coinsIn C z.2)).joints, jointIn z.2 x ∈ strings z.1 (coinsIn C z.2)) :
    eventProbability (both μ (labLaw S)) E ≤ M * (N / 2 ^ 512) := by
  refine event_cover _ M (fun m => {z | (W z.1 (coinsIn C z.2)).Ok S C N ∧ ∃ x ∈ (W z.1 (coinsIn C z.2)).joints, (strings z.1 (coinsIn C z.2))[m]? = some (jointIn z.2 x)})
    (fun z a b => ?_) fun m _ => ?_
  · obtain ⟨ok, le, x, c, d⟩ := cover z a b
    obtain ⟨m, lt, e⟩ := List.mem_iff_getElem.1 d
    exact ⟨m, by omega, ok, x, c, by rw [List.getElem?_eq_getElem lt, e]⟩
  · refine meet_le (fun g c => if (W g c).Ok S C N then ((W g c).joints.map jointSrc).toFinset else ∅) (fun g c s h => ?_)
      (fun g c s => if h : ∃ ω, ∃ x ∈ (W g c).joints, jointSrc x = s ∧ (strings g c)[m]? = some (jointIn ω x) then s.at_ h.choose else default) (fun z h _ => ?_) fun g c => ?_
    · split_ifs at h with ok
      · obtain ⟨x, a, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 h); exact ok.src a
      · cases h
    · obtain ⟨ok, x, a, e⟩ := h
      have ex : ∃ ω, ∃ y ∈ (W z.1 (coinsIn C z.2)).joints, jointSrc y = jointSrc x ∧ (strings z.1 (coinsIn C z.2))[m]? = some (jointIn ω y) := ⟨z.2, x, a, rfl, e⟩
      refine ⟨jointSrc x, by rw [if_pos ok]; exact List.mem_toFinset.2 (List.mem_map_of_mem a), ?_⟩
      rw [dif_pos ex]
      obtain ⟨y, b, s, f⟩ := ex.choose_spec
      rw [ok.at_eq a b (Option.some.inj (e.symm.trans f)), s]
    · split_ifs with ok
      · rw [Finset.sum_congr rfl fun s => src_weight, Finset.sum_const, nsmul_eq_mul, mul_one_div]
        exact ENNReal.div_le_div_right (Nat.cast_le.2 (srcs_card ok)) _
      · simp

/-- **Two joints rarely meet.** -/
theorem joints_apart (W : G → (C → Digest) → Wood A) {E : Set (G × (A → Digest))}
    (cover : ∀ z ∈ E, both μ (labLaw S) z ≠ 0 → (W z.1 (coinsIn C z.2)).Ok S C N ∧ ¬ ((W z.1 (coinsIn C z.2)).joints.map (jointIn z.2)).Nodup) :
    eventProbability (both μ (labLaw S)) E ≤ N * (N / 2 ^ 512) := by
  refine pair_le (fun g c => if (W g c).Ok S C N then
      (((W g c).joints.map jointSrc).toFinset ×ˢ ((W g c).joints.map jointSrc).toFinset).filter fun s => ∀ a ∈ s.1.addresses, a ∉ s.2.addresses else ∅)
    (fun g c s h => ?_) (fun z h k => ?_) fun g c => ?_
  · split_ifs at h with ok
    · obtain ⟨m, d⟩ := Finset.mem_filter.1 h
      obtain ⟨x, a, e⟩ := List.mem_map.1 (List.mem_toFinset.1 (Finset.mem_product.1 m).2)
      exact ⟨e ▸ ok.src a, d⟩
    · cases h
  · obtain ⟨ok, dup⟩ := cover z h k
    obtain ⟨x, a, y, b, r, e⟩ := pair_of_dup ok.pairwise dup
    refine ⟨(jointSrc x, jointSrc y), ?_, ok.at_eq a b e⟩
    rw [if_pos ok]
    exact Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨List.mem_toFinset.2 (List.mem_map_of_mem a), List.mem_toFinset.2 (List.mem_map_of_mem b)⟩, r⟩
  · split_ifs with ok
    · refine (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)).trans ?_
      rw [Finset.sum_congr rfl fun s m => src_weight (Finset.mem_product.1 m).2, Finset.sum_const, nsmul_eq_mul, Finset.card_product, Nat.cast_mul, mul_assoc, mul_one_div]
      exact mul_le_mul' (Nat.cast_le.2 (srcs_card ok)) (ENNReal.div_le_div_right (Nat.cast_le.2 (srcs_card ok)) _)
    · simp

/-! ## Single labels -/

/-- **One of n numbered labels rarely has the value that the view prescribes.** -/
theorem labels_new (a : G → (C → Digest) → ℕ → A) (n : ℕ) (value : G → (C → Digest) → Option Bytes) {E : Set (G × (A → Digest))}
    (cover : ∀ z ∈ E, both μ (labLaw S) z ≠ 0 → ∃ k < n, a z.1 (coinsIn C z.2) k ∈ S ∧ a z.1 (coinsIn C z.2) k ∉ C ∧
      value z.1 (coinsIn C z.2) = some (digestBytes (z.2 (a z.1 (coinsIn C z.2) k)))) : eventProbability (both μ (labLaw S)) E ≤ n / 2 ^ 256 := by
  refine meet_le (fun g c => (((Finset.range n).filter fun k => a g c k ∈ S ∧ a g c k ∉ C).image fun k => Src.one (a g c k))) (fun g c s h => ?_)
    (fun g c _ => (if h : ∃ d, value g c = some (digestBytes d) then h.choose else default, none)) (fun z h k => ?_) fun g c => ?_
  · obtain ⟨k, m, rfl⟩ := Finset.mem_image.1 h
    exact ⟨by simp [Src.addresses], by simpa [Src.addresses] using (Finset.mem_filter.1 m).2⟩
  · obtain ⟨k, lt, s, c, e⟩ := cover z h k
    refine ⟨_, Finset.mem_image.2 ⟨k, Finset.mem_filter.2 ⟨Finset.mem_range.2 lt, s, c⟩, rfl⟩, Prod.ext ?_ rfl⟩
    have ex : ∃ d, value z.1 (coinsIn C z.2) = some (digestBytes d) := ⟨_, e⟩
    have v : ex.choose = z.2 (a z.1 (coinsIn C z.2) k) := digest_inj (Option.some_injective _ (ex.choose_spec.symm.trans e))
    simp only [Src.at_, dif_pos ex, v]
  · rw [Finset.sum_congr rfl (g := fun _ => 1 / 2 ^ 256) fun s m => by obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 m; rfl, Finset.sum_const, nsmul_eq_mul, mul_one_div]
    exact ENNReal.div_le_div_right (Nat.cast_le.2 (Finset.card_image_le.trans ((Finset.card_filter_le _ _).trans (by simp)))) _

/-- **Two labels at different addresses are rarely equal.** -/
theorem labels_apart (a : G → (C → Digest) → ℕ → A) (n : ℕ) {E : Set (G × (A → Digest))}
    (cover : ∀ z ∈ E, both μ (labLaw S) z ≠ 0 → ∃ k < n, ∃ k' < n, a z.1 (coinsIn C z.2) k ≠ a z.1 (coinsIn C z.2) k' ∧ a z.1 (coinsIn C z.2) k' ∈ S ∧
      a z.1 (coinsIn C z.2) k' ∉ C ∧ z.2 (a z.1 (coinsIn C z.2) k) = z.2 (a z.1 (coinsIn C z.2) k')) : eventProbability (both μ (labLaw S)) E ≤ n * (n / 2 ^ 256) := by
  refine pair_le (fun g c => (((Finset.range n ×ˢ Finset.range n).filter fun k => a g c k.1 ≠ a g c k.2 ∧ a g c k.2 ∈ S ∧ a g c k.2 ∉ C).image
    fun k => (Src.one (a g c k.1), Src.one (a g c k.2)))) (fun g c s h => ?_) (fun z h k => ?_) fun g c => ?_
  · obtain ⟨k, m, rfl⟩ := Finset.mem_image.1 h
    have q := (Finset.mem_filter.1 m).2
    exact ⟨⟨by simp [Src.addresses], by simpa [Src.addresses] using q.2⟩, by simpa [Src.addresses] using q.1⟩
  · obtain ⟨k, lt, k', lt', ne, s, c, e⟩ := cover z h k
    exact ⟨_, Finset.mem_image.2 ⟨(k, k'), Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨Finset.mem_range.2 lt, Finset.mem_range.2 lt'⟩, ne, s, c⟩, rfl⟩, Prod.ext e rfl⟩
  · rw [Finset.sum_congr rfl (g := fun _ => 1 / 2 ^ 256) fun s m => by obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 m; rfl, Finset.sum_const, nsmul_eq_mul, mul_one_div, ← mul_div_assoc,
      ← Nat.cast_mul]
    exact ENNReal.div_le_div_right (Nat.cast_le.2 (Finset.card_image_le.trans ((Finset.card_filter_le _ _).trans (by simp)))) _

/-! ## Questions at states -/

variable {ω : A → Digest} {i : Ad → A}

theorem AtState.owner (x : AtState) : owner (AtState.entry ω i x).2.1 = some (stateAt ω i x.2.1) := x.2.2.owner_input (length_littleEndian _ _)

/-- **Two questions at states meet only if two states do.** -/
theorem asked_meet {l : List AtState} (once : (l.map (·.2)).Nodup) (addresses : (l.map (·.1)).Nodup) (fits : ∀ x ∈ l, x.2.2.Fits ∧ (x.2.2.IsNext → x.1 = .state (x.2.1 + 1)))
    (dup : ¬ (l.map fun x => (AtState.entry ω i x).2.1).Nodup) : ∃ x ∈ l, ∃ y ∈ l, x.2.1 ≠ y.2.1 ∧ ω (i (.state x.2.1)) = ω (i (.state y.2.1)) := by
  obtain ⟨x, a, y, b, r, e⟩ := pair_of_dup ((List.pairwise_map.1 once).and (List.pairwise_map.1 addresses)) dup
  obtain ⟨s, q⟩ := StateAsk.input_inj (length_littleEndian _ _) (length_littleEndian _ _) (fits x a).1 (fits y b).1 (bits_inj e)
  refine ⟨x, a, y, b, fun k => ?_, digest_inj s⟩
  rcases q with q | q
  · exact r.1 (Prod.ext k q)
  · exact r.2 (by rw [(fits x a).2 q.1, (fits y b).2 q.2, k])

theorem jointIn_owner (x : (TreeShape × (Loc → A)) × Joint) : owner (jointIn ω x) = none := by
  obtain ⟨b, ev, e | e⟩ := x.2.input_form x.1.1 (tl fun l => ω (x.1.2 l)) <;> rw [jointIn, e]
  exacts [owner_even ev, owner_other (by norm_num) (by simp [stateUses]) _]

end HashCore.Hide.Twin2
