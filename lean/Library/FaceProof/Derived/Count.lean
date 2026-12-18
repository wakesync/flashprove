-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
Not claimed. FaceProof/Derived/Count.lean: the chance that an input of a node is met twice, at given questions and steps.
-/
import FaceProof.Derived.Core

set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical

namespace VerifiableInference.Derived
open Prob HashCore.ZK
variable {C L β : Type}

def kept (ns : List (SeedStep L)) : ℕ := ns.countP (·.isRoot) + ns.countP (·.isInner)

theorem one_le {τ : Type} [Fintype τ] [Nonempty τ] {f : τ → β} (inj : f.Injective) {n : ℕ} (card : Fintype.card τ = 2 ^ n) (s : β) : pr ((unif τ).map fun t => [f t]) {l | s ∈ l} ≤ 1 / 2 ^ n := by
  rw [pr_map]
  refine (pr_unif_le_of_cnt_le (P := fun t => s ∈ [f t]) (k := 1) (cnt_le_one fun a b x y => inj ((List.mem_singleton.1 x).symm.trans (List.mem_singleton.1 y)))).trans_eq ?_
  rw [card]; push_cast; rfl

theorem list_le (p : PMF β) {γ : Type} (Q : γ → β → Prop) {w : ℝ≥0∞} (h : ∀ s, pr p {b | Q s b} ≤ w) : ∀ W : List γ, pr p {b | ∃ s ∈ W, Q s b} ≤ W.length * w
  | [] => (pr_eq_zero_of_forall_not_mem _ fun _ _ h => by obtain ⟨_, m, _⟩ := h; cases m).trans_le zero_le
  | s :: W => by
    refine (pr_le_add _ fun b i => ?_).trans ((add_le_add (list_le p Q h W) (h s)).trans_eq (by rw [List.length_cons]; push_cast; ring))
    obtain ⟨t, m, q⟩ := i
    rcases List.mem_cons.1 m with rfl | m
    exacts [.inr q, .inl ⟨t, m, q⟩]

theorem bits_inj (n : ℕ) : Function.Injective fun r : Fin (2 ^ n - 1 + 1) => bitsOf n r.val := fun a b e => by
  have p : 2 ^ n - 1 + 1 = 2 ^ n := Nat.sub_add_cancel Nat.one_le_two_pow
  refine Fin.ext (Nat.eq_of_testBit_eq fun i => ?_)
  by_cases h : i < n
  · exact List.map_inj_left.1 e i (List.mem_range.2 h)
  · have le := Nat.pow_le_pow_right (show 0 < 2 by decide) (Nat.not_lt.1 h)
    rw [Nat.testBit_lt_two_pow ((a.2.trans_eq p).trans_le le), Nat.testBit_lt_two_pow ((b.2.trans_eq p).trans_le le)]

variable (D : Derivation C)

def new : SeedStep D.Label → PMF (List BitString)
  | .root => (unif (Fin (2 ^ D.rootBits - 1 + 1))).map fun r : Fin _ => [bitsOf D.rootBits r.val]
  | .inner _ => (unif Digest).map fun d => [List.ofFn d]
  | .leaf _ => PMF.pure []

def weight (ns : List (SeedStep D.Label)) : ℝ≥0∞ := (ns.countP (·.isRoot) : ℕ) / 2 ^ D.rootBits + (ns.countP (·.isInner) : ℕ) / 2 ^ 256

theorem law_cons (n ns) : law D (n :: ns) = (law D ns).bind fun z => (new D n).map fun l => (z.1 ++ l, (n.node.map (D.inputAt z.1)).toList ++ z.2) := by
  cases n <;> simp only [law, new, PMF.map_comp, PMF.pure_map, List.append_nil] <;> rfl

theorem kept_cons (n : SeedStep L) (ns) : kept (n :: ns) = kept ns + kept [n] := by
  simp only [kept, List.countP_cons, List.countP_nil]; omega
theorem weight_cons (n ns) : weight D (n :: ns) = weight D ns + weight D [n] := by
  simp only [weight, List.countP_cons, List.countP_nil, Nat.zero_add, Nat.cast_add, ENNReal.add_div]; ring

theorem new_facts (n) : (∀ l ∈ (new D n).support, l.length = kept [n] ∧ l.Nodup ∧ ∀ v ∈ l, v.length ∈ [D.rootBits, 256]) ∧ (∀ s, pr (new D n) {l | s ∈ l} ≤ weight D [n]) ∧ weight D [n] ≤ 1 / 2 ^ min D.rootBits 256 := by
  have le {a : ℕ} (h : min D.rootBits 256 ≤ a) : (1 : ℝ≥0∞) / 2 ^ a ≤ 1 / 2 ^ min D.rootBits 256 := ENNReal.div_le_div_left (pow_le_pow_right₀ (by norm_num) h) _
  cases n with
  | root =>
    have w : weight D [.root] = 1 / 2 ^ D.rootBits := by simp [weight, SeedStep.isRoot, SeedStep.isInner]
    refine ⟨fun l m => ?_, fun s => w ▸ one_le (bits_inj _) (by rw [Fintype.card_fin, Nat.sub_add_cancel Nat.one_le_two_pow]) s, w ▸ le (min_le_left ..)⟩
    obtain ⟨r, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 m
    exact ⟨rfl, List.nodup_singleton _, by simp [bitsOf]⟩
  | inner u =>
    have w : weight D [.inner u] = 1 / 2 ^ 256 := by simp [weight, SeedStep.isRoot, SeedStep.isInner]
    refine ⟨fun l m => ?_, fun s => w ▸ one_le List.ofFn_injective (by simp) s, w ▸ le (min_le_right ..)⟩
    obtain ⟨r, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 m
    exact ⟨rfl, List.nodup_singleton _, fun v m => by rw [List.mem_singleton.1 m, List.length_ofFn]; simp⟩
  | leaf u =>
    have w : weight D [.leaf u] = 0 := by simp [weight, SeedStep.isRoot, SeedStep.isInner]
    refine ⟨fun l m => ?_, fun s => ((pr_pure ..).trans (if_neg List.not_mem_nil)).trans_le zero_le, w ▸ zero_le⟩
    obtain rfl := (PMF.mem_support_pure_iff ..).1 m
    exact ⟨rfl, List.nodup_nil, nofun⟩

theorem mem_cons {n ns z} (m : z ∈ (law D (n :: ns)).support) : ∃ y ∈ (law D ns).support, ∃ l ∈ (new D n).support, z = (y.1 ++ l, (n.node.map (D.inputAt y.1)).toList ++ y.2) := by
  rw [law_cons] at m
  obtain ⟨y, a, m⟩ := (PMF.mem_support_bind_iff ..).1 m
  obtain ⟨l, b, rfl⟩ := (PMF.mem_support_map_iff ..).1 m
  exact ⟨y, a, l, b, rfl⟩

theorem sizes : ∀ ns, ∀ z ∈ (law D ns).support, z.1.length = kept ns ∧ ∀ v ∈ z.1, v.length ∈ [D.rootBits, 256]
  | [], z, m => by obtain rfl := (PMF.mem_support_pure_iff ..).1 m; exact ⟨rfl, nofun⟩
  | n :: ns, z, m => by
    obtain ⟨y, a, l, b, rfl⟩ := mem_cons D m
    have c := (new_facts D n).1 l b
    have d := sizes ns y a
    exact ⟨by rw [List.length_append, kept_cons, c.1, d.1], fun v i => (List.mem_append.1 i).elim (d.2 v) (c.2.2 v)⟩

/-- The input of a node holds its parent's value. -/
def Holds (W : List BitString) (y : BitString) (u : SeedNode D.Label) : Prop := ∃ s x, W[u.parent]? = some s ∧ y = D.input s u.label x

theorem points : ∀ ns, ParentsFirst ns → ∀ z ∈ (law D ns).support, List.Forall₂ (Holds D z.1) z.2 (ns.filterMap (·.node))
  | [], _, z, m => by obtain rfl := (PMF.mem_support_pure_iff ..).1 m; exact .nil
  | n :: ns, f, z, m => by
    obtain ⟨y, a, l, b, rfl⟩ := mem_cons D m
    have old : List.Forall₂ (Holds D (y.1 ++ l)) y.2 _ := (points ns f.2 y a).imp fun _ u ⟨s, x, e, i⟩ =>
      ⟨s, x, (List.getElem?_append_left (List.getElem?_eq_some_iff.1 e).1).trans e, i⟩
    rw [List.filterMap_cons]
    cases e : n.node with
    | none => exact old
    | some u =>
      have lt : u.parent < y.1.length := (f.1 u e).trans_eq (sizes D ns y a).1.symm
      exact .cons ⟨_, _, (List.getElem?_append_left lt).trans (by rw [List.getD_eq_getElem _ _ lt, List.getElem?_eq_getElem lt]), rfl⟩ old

theorem place_le (i : ℕ) (s : BitString) : ∀ ns, pr (law D ns) {z | z.1[i]? = some s} ≤ 1 / 2 ^ min D.rootBits 256
  | [] => ((pr_pure ..).trans (if_neg nofun)).trans_le zero_le
  | n :: ns => by
    rw [law_cons]
    by_cases h : i < kept ns
    · refine (pr_bind_le_add _ _ _ {z | z.1[i]? = some s} (ε := 0) fun y a o => ?_).trans ((add_zero _).trans_le (place_le i s ns))
      rw [pr_map]
      exact (pr_eq_zero_of_forall_not_mem _ fun l _ e => o ((List.getElem?_append_left (h.trans_eq (sizes D ns y a).1.symm)).symm.trans e)).le
    · refine pr_bind_le_of_forall _ _ _ fun y a => ?_
      rw [pr_map]
      refine (pr_mono _ fun l e => ?_).trans (((new_facts D n).2.1 s).trans (new_facts D n).2.2)
      exact List.mem_of_getElem? ((List.getElem?_append_right ((sizes D ns y a).1.trans_le (Nat.not_lt.1 h))).symm.trans e)

theorem member_le (s : BitString) : ∀ ns, pr (law D ns) {z | s ∈ z.1} ≤ weight D ns
  | [] => ((pr_pure ..).trans (if_neg nofun)).trans_le zero_le
  | n :: ns => by
    rw [law_cons, weight_cons]
    refine (pr_bind_le_add _ _ _ {z | s ∈ z.1} fun y _ o => ?_).trans (add_le_add (member_le s ns) le_rfl)
    rw [pr_map]
    exact (pr_mono _ fun l e => (List.mem_append.1 e).resolve_left o).trans ((new_facts D n).2.1 s)

theorem twice_le : ∀ ns, pr (law D ns) {z | ¬ z.1.Nodup} ≤ kept ns * weight D ns
  | [] => ((pr_pure ..).trans (if_neg (not_not.2 List.nodup_nil))).trans_le zero_le
  | n :: ns => by
    rw [law_cons, weight_cons]
    refine (pr_bind_le_add _ _ _ {z | ¬ z.1.Nodup} (ε := kept ns * weight D [n]) fun y a o => ?_).trans ((add_le_add (twice_le ns) le_rfl).trans ?_)
    · rw [pr_map, ← (sizes D ns y a).1]
      refine (pr_mono_support _ fun l b e => ?_).trans (list_le _ (fun s l => s ∈ l) (new_facts D n).2.1 y.1)
      by_contra none
      exact e (List.nodup_append.2 ⟨not_not.1 o, ((new_facts D n).1 l b).2.1, fun s i t j is => none ⟨s, i, is ▸ j⟩⟩)
    · rw [← mul_add, kept_cons n ns]
      exact mul_le_mul_left (Nat.cast_le.2 (Nat.le_add_right ..)) _

theorem forall₂_left {γ : Type} {R : β → γ → Prop} {S N} (h : List.Forall₂ R S N) : ∀ y ∈ S, ∃ u ∈ N, R y u := by
  induction h with
  | nil => nofun
  | cons r _ ih => exact List.forall_mem_cons.2 ⟨⟨_, List.mem_cons_self, r⟩, fun y m => (ih y m).imp fun _ h => ⟨List.mem_cons_of_mem _ h.1, h.2⟩⟩

theorem nodup_left {γ δ : Type} {R : β → γ → Prop} {f : γ → δ} (same : ∀ y u u', R y u → R y u' → f u = f u') {S N} (h : List.Forall₂ R S N) (n : (N.map f).Nodup) : S.Nodup := by
  induction h with
  | nil => exact .nil
  | cons r t ih =>
    refine List.nodup_cons.2 ⟨fun m => ?_, ih n.of_cons⟩
    obtain ⟨u, i, r'⟩ := forall₂_left t _ m
    exact (List.nodup_cons.1 n).1 (List.mem_map.2 ⟨u, i, same _ _ _ r' r⟩)

theorem Holds.tells {D : Derivation C} {W W' y u u'} (fit : ∀ v ∈ W, v.length ∈ [D.rootBits, 256]) (fit' : ∀ v ∈ W', v.length ∈ [D.rootBits, 256]) (a : Holds D W y u) (b : Holds D W' y u') :
    u.label = u'.label ∧ ∃ s, W[u.parent]? = some s ∧ W'[u'.parent]? = some s := by
  obtain ⟨s, x, e, rfl⟩ := a
  obtain ⟨s', x', e', is⟩ := b
  obtain ⟨rfl, l⟩ := D.tells _ _ _ _ _ _ (fit _ (List.mem_of_getElem? e)) (fit' _ (List.mem_of_getElem? e')) is
  exact ⟨l, s, e, e'⟩

/-- A question names one value and one label at most. -/
theorem hit_le {ns} (f : ParentsFirst ns) {w : ℝ≥0∞} (h : ∀ u ∈ ns.filterMap (·.node), ∀ s, pr (law D ns) {z | ∃ u' ∈ ns.filterMap (·.node), u'.label = u.label ∧ z.1[u'.parent]? = some s} ≤ w) (x : BitString) :
    pr (law D ns) {z | x ∈ z.2} ≤ w := by
  by_cases some : ∃ z ∈ (law D ns).support, x ∈ z.2
  · obtain ⟨y, a, m⟩ := some
    obtain ⟨u, i, s, r, e, is⟩ := forall₂_left (points D ns f y a) x m
    refine (pr_mono_support _ fun z b m' => ?_).trans (h u i s)
    obtain ⟨u', i', r'⟩ := forall₂_left (points D ns f z b) x m'
    obtain ⟨l, t, c, d⟩ := r'.tells (sizes D ns z b).2 (sizes D ns y a).2 ⟨s, r, e, is⟩
    exact ⟨u', i', l, c.trans (d.symm.trans e)⟩
  · exact (pr_eq_zero_of_forall_not_mem _ fun z b m => some ⟨z, b, m⟩).trans_le zero_le

theorem apart_le {ns xs} {q : ℕ} (f : ParentsFirst ns) (a : LabelsApart ns) (few : xs.length ≤ q) : pr (law D ns) {z | ¬ Clean z.2 xs} ≤ apartError D.rootBits q := by
  have h := list_le (law D ns) (fun x z => x ∈ z.2) (hit_le D f fun u i s => (pr_mono _ fun z k => by
    obtain ⟨u', i', l, e⟩ := k
    exact List.inj_on_of_nodup_map a i' i l ▸ e).trans (place_le D u.parent s ns)) xs
  refine (pr_mono_support _ fun z b n => ?_).trans (h.trans ((mul_le_mul_left (Nat.cast_le.2 few) _).trans_eq (mul_one_div ..)))
  by_contra none
  exact n ⟨nodup_left (fun y u u' r r' => (r.tells (sizes D ns z b).2 (sizes D ns z b).2 r').1) (points D ns f z b) a, fun x m i => none ⟨x, m, i⟩⟩

theorem shared_le {ns xs} {q roots inner : ℕ} (f : ParentsFirst ns) (a : SiblingsApart roots inner ns) (few : xs.length ≤ q) : pr (law D ns) {z | ¬ Clean z.2 xs} ≤ sharedError D.rootBits q roots inner := by
  have h := list_le (law D ns) (fun x z => x ∈ z.2) (hit_le D f fun u i s => (pr_mono _ fun z k => by obtain ⟨u', i', l, e⟩ := k; exact List.mem_of_getElem? e).trans (member_le D s ns)) xs
  refine (pr_mono_support _ fun z b n => ?_).trans ((pr_union_le ..).trans ((add_le_add h (twice_le D ns)).trans ?_))
  · by_contra none
    have nd : z.1.Nodup := not_not.1 fun k => none (.inr k)
    refine n ⟨nodup_left (fun y u u' r r' => ?_) (points D ns f z b) a.1, fun x m i => none (.inl ⟨x, m, i⟩)⟩
    obtain ⟨l, s, c, d⟩ := r.tells (sizes D ns z b).2 (sizes D ns z b).2 r'
    exact Prod.ext ((List.getElem?_inj (List.getElem?_eq_some_iff.1 c).1 nd).1 (c.trans d.symm)) l
  · rw [← add_mul, ← Nat.cast_add]
    have := a.2.1
    have := a.2.2
    exact mul_le_mul' (Nat.cast_le.2 (by unfold kept; omega)) (add_le_add (ENNReal.div_le_div_right (Nat.cast_le.2 a.2.1) _) (ENNReal.div_le_div_right (Nat.cast_le.2 a.2.2) _))

end VerifiableInference.Derived
