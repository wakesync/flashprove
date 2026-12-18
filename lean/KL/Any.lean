-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/Any.lean: any function of finitely many entries and coins is a list of terms, and any such predicate a claim. None of them is ever computed. -/
import KL.Steps
import KL.Plan
import KL.Bytes
import Mathlib.FieldTheory.Finite.Basic
set_option linter.unusedSectionVars false
noncomputable section
namespace KL
open Finset Function FlashProve FlashProve.Compiler
open scoped Classical
variable {p : ℕ} [Big p] {σ σ' : Leaves (ZMod p)} {ρ ρ' : Coins (ZMod p)} {e e' : Env} {now : ℕ}
namespace AnyKit
abbrev Fn (p : ℕ) := Leaves (ZMod p) → Coins (ZMod p) → Env → ZMod p
def valOf (σ : Leaves (ZMod p)) (ρ : Coins (ZMod p)) (e : Env) (f : Factor) : ZMod p := f.1.val σ ρ (f.2.map (Aff.val e))
def Poly (fs : List Factor) (g : Fn p) : Prop := ∃ ts : List Term, (∀ t ∈ ts, t.bound = [] ∧ t.fs ⊆ fs) ∧ ∀ σ ρ e, sumT σ e ts ρ = g σ ρ e
variable {fs : List Factor} {g g' : Fn p}
theorem Poly.const (c : ZMod p) : Poly fs fun _ _ _ => c := ⟨[⟨c.val, [], []⟩], by simp, fun _ _ _ => by simp [sumT, Term.val]⟩
theorem Poly.factor {f} (m : f ∈ fs) : Poly (p := p) fs (valOf · · · f) := ⟨[one f], by simpa [one] using m, fun _ _ _ => by simp [sumT, Term.val, one, valOf]⟩
theorem Poly.add (a : Poly fs g) (b : Poly fs g') : Poly fs fun σ ρ e => g σ ρ e + g' σ ρ e :=
  let ⟨s, x, y⟩ := a; let ⟨t, u, v⟩ := b; ⟨s ++ t, List.forall_mem_append.2 ⟨x, u⟩, fun _ _ _ => by beta_reduce; rw [← y, ← v]; simp [sumT]⟩
theorem Poly.mul (a : Poly fs g) (b : Poly fs g') : Poly fs fun σ ρ e => g σ ρ e * g' σ ρ e := by
  obtain ⟨s, x, y⟩ := a; obtain ⟨t, u, v⟩ := b
  refine ⟨s.flatMap fun a => t.map a.inside, List.forall_mem_flatMap.2 fun a ha => List.forall_mem_map.2 fun b hb =>
    ⟨by simp [Term.inside, (x a ha).1, (u b hb).1], List.append_subset.2 ⟨(x a ha).2, (u b hb).2⟩⟩, fun σ ρ e => ?_⟩
  beta_reduce; rw [← y, ← v]; clear y v
  induction s with
  | nil => simp [sumT]
  | cons a s ih =>
    have := ih fun b hb => x b (.tail _ hb)
    simp only [sumT, List.flatMap_cons, List.map_append, List.sum_append, List.map_cons, List.sum_cons, add_mul, List.map_map] at this ⊢
    rw [this]; congr 1; rw [← List.sum_map_mul_left]
    refine congrArg _ (List.map_congr_left fun b hb => ?_)
    simp [Term.val, Term.inside, (x a (.head _)).1, (u b hb).1]; ring
theorem Poly.pow (a : Poly fs g) : ∀ n, Poly fs fun σ ρ e => g σ ρ e ^ n
  | 0 => by simpa using Poly.const 1
  | n + 1 => by simpa only [pow_succ] using (a.pow n).mul a
theorem Poly.sum {ι : Type} (s : Finset ι) {g : ι → Fn p} (h : ∀ i, Poly fs (g i)) : Poly fs fun σ ρ e => ∑ i ∈ s, g i σ ρ e := by
  induction s using Finset.induction_on with
  | empty => simpa using Poly.const 0
  | insert i s m ih => simpa only [sum_insert m] using (h i).add ih
theorem Poly.all : ∀ l ⊆ fs, ∀ f : List (ZMod p) → ZMod p, Poly fs fun σ ρ e => f (l.map (valOf σ ρ e))
  | [], _, f => Poly.const (f [])
  | x :: l, sub, f => by
    have := Poly.sum univ fun a : ZMod p => ((Poly.const 1).add ((Poly.const (-1)).mul (((Poly.factor (sub (.head _))).add (.const (-a))).pow (Fintype.card (ZMod p) - 1)))).mul
      (Poly.all l (fun _ m => sub (.tail _ m)) fun r => f (a :: r))
    convert this using 4 with σ ρ e
    rw [sum_eq_single (valOf σ ρ e x) (fun b _ ne => by rw [FiniteField.pow_card_sub_one_eq_one _ (by simpa [add_neg_eq_zero] using ne.symm)]; simp) (by simp), add_neg_cancel, zero_pow (Nat.sub_ne_zero_of_lt Fintype.one_lt_card)]
    simp
theorem exists_terms (fs : List Factor) (g : Fn p) (only : ∀ σ ρ e σ' ρ' e', Ok e → Ok e' → (∀ f ∈ fs, valOf σ ρ e f = valOf σ' ρ' e' f) → g σ ρ e = g σ' ρ' e') :
    ∃ ts : List Term, (∀ t ∈ ts, t.bound = [] ∧ t.fs ⊆ fs) ∧ (∀ f ∈ fs, ∃ t ∈ ts, f ∈ t.fs) ∧ ∀ σ ρ e, Ok e → sumT σ e ts ρ = g σ ρ e := by
  obtain ⟨ts, a, b⟩ := Poly.all fs (fun _ m => m) fun v => if h : ∃ x : Leaves (ZMod p) × Coins (ZMod p) × Env, Ok x.2.2 ∧ fs.map (valOf x.1 x.2.1 x.2.2) = v then g h.choose.1 h.choose.2.1 h.choose.2.2 else 0
  refine ⟨⟨0, [], fs⟩ :: ts, List.forall_mem_cons.2 ⟨⟨rfl, fun _ m => m⟩, a⟩, fun f m => ⟨_, .head _, m⟩, fun σ ρ e he => ?_⟩
  have h : ∃ x : Leaves (ZMod p) × Coins (ZMod p) × Env, Ok x.2.2 ∧ fs.map (valOf x.1 x.2.1 x.2.2) = fs.map (valOf σ ρ e) := ⟨(σ, ρ, e), he, rfl⟩
  rw [sumT_cons, b]; beta_reduce; rw [dif_pos h, only _ _ _ _ _ _ h.choose_spec.1 he (List.map_inj_left.1 h.choose_spec.2)]
  simp [Term.val]
end AnyKit
open AnyKit

/-- What is read: leaves inside a shape, and so many coins of a vector. -/
structure Ken where
  leaves : List (ℕ × List ℕ) := []
  coins : List (Name × ℕ) := []
def anyEntry (i : ℕ) (l : List ℕ) : Factor := (.leaf i, l.map num)
namespace Ken
variable (R : Ken)
def ids : List ℕ := R.leaves.map (·.1)
def names : List Name := R.coins.map (·.1)
def cut (σ : Leaves (ZMod p)) : Leaves (ZMod p) := fun i l => if ∃ s, (i, s) ∈ R.leaves ∧ In l s then σ i l else 0
def cutCoins (ρ : Coins (ZMod p)) : Coins (ZMod p) := fun k j => if ∃ n, (k, n) ∈ R.coins ∧ j < n then ρ k j else 0
def Agree (σ : Leaves (ZMod p)) (ρ : Coins (ZMod p)) (σ' : Leaves (ZMod p)) (ρ' : Coins (ZMod p)) : Prop :=
  (∀ q ∈ R.leaves, ∀ l, In l q.2 → σ q.1 l = σ' q.1 l) ∧ ∀ q ∈ R.coins, ∀ j < q.2, ρ q.1 j = ρ' q.1 j
/-- F reads no more. -/
def Only {α : Type} (F : Leaves (ZMod p) → Coins (ZMod p) → α) : Prop := ∀ σ ρ σ' ρ', R.Agree σ ρ σ' ρ' → F σ ρ = F σ' ρ'
def factors (ps : List Var) : List Factor := (R.leaves.flatMap fun q => (box q.2).map (anyEntry q.1)) ++ ((R.coins.flatMap fun q => (List.range q.2).map fun j => (.vec q.1, [num j])) ++
  (List.range (volume (tops ps))).map fun n => (.tie 0, [radix ps, num n]))
variable {R} {ps : List Var}
theorem agree_cut : R.Agree (R.cut σ) (R.cutCoins ρ) σ ρ := ⟨fun q m _ h => if_pos ⟨_, m, h⟩, fun q m _ h => if_pos ⟨_, m, h⟩⟩
theorem Agree.cut (h : R.Agree σ ρ σ' ρ') : R.cut σ = R.cut σ' ∧ R.cutCoins ρ = R.cutCoins ρ' :=
  ⟨funext₂ fun _ _ => ite_congr rfl (fun ⟨_, m, k⟩ => h.1 _ m _ k) fun _ => rfl, funext₂ fun _ _ => ite_congr rfl (fun ⟨_, m, k⟩ => h.2 _ m _ k) fun _ => rfl⟩
theorem Only.cut {α : Type} {F : Leaves (ZMod p) → Coins (ZMod p) → α} (h : R.Only F) : F (R.cut σ) (R.cutCoins ρ) = F σ ρ := h _ _ _ _ agree_cut
theorem only_cut {α : Type} (F : Leaves (ZMod p) → Coins (ZMod p) → α) : R.Only fun σ ρ => F (R.cut σ) (R.cutCoins ρ) := fun _ _ _ _ h => by beta_reduce; rw [h.cut.1, h.cut.2]
theorem cut_in {i s l} (m : (i, s) ∈ R.leaves) (h : In l s) : R.cut σ i l = σ i l := if_pos ⟨_, m, h⟩
theorem clip_cut {i s} (m : (i, s) ∈ R.leaves) : clip s (R.cut σ i) = clip s (σ i) := clip_congr fun _ => cut_in m
/-- A leaf that is 0 outside its shape is read whole. -/
theorem cut_whole {i s} (m : (i, s) ∈ R.leaves) (h : clip s (σ i) = σ i) : R.cut σ i = σ i := funext fun l => by
  unfold cut; split; · rfl
  rename_i no; rw [← h, clip, if_neg fun k => no ⟨_, m, k⟩]
theorem cutCoins_in {k n j} (m : (k, n) ∈ R.coins) (h : j < n) : R.cutCoins ρ k j = ρ k j := if_pos ⟨_, m, h⟩
theorem mem_factors {f} : f ∈ R.factors ps ↔ (∃ q ∈ R.leaves, ∃ l, In l q.2 ∧ anyEntry q.1 l = f) ∨ (∃ q ∈ R.coins, ∃ j < q.2, (.vec q.1, [num j]) = f) ∨ ∃ n < volume (tops ps), (.tie 0, [radix ps, num n]) = f := by
  simp only [factors, List.mem_append, List.mem_flatMap, List.mem_map, mem_box, List.mem_range]
theorem exists_any (R : Ken) (ps) (F : Leaves (ZMod p) → Coins (ZMod p) → List ℕ → ZMod p) : ∃ ts : List Term, (∀ t ∈ ts, t.bound = [] ∧ t.fs ⊆ R.factors ps) ∧ (∀ f ∈ R.factors ps, ∃ t ∈ ts, f ∈ t.fs) ∧
    ∀ σ ρ e, Ok e → sumT σ e ts ρ = F (R.cut σ) (R.cutCoins ρ) (ps.map e) := exists_terms _ _ fun σ ρ e σ' ρ' e' he he' h => by
  have a : R.Agree σ ρ σ' ρ' := ⟨fun q m l k => by simpa [valOf, anyEntry, comp_def] using h _ (mem_factors.2 (.inl ⟨q, m, l, k, rfl⟩)),
    fun q m j k => by simpa [valOf] using h _ (mem_factors.2 (.inr (.inl ⟨q, m, j, k, rfl⟩)))⟩
  have := h _ (mem_factors.2 (.inr (.inr ⟨_, radix_lt he ps, rfl⟩)))
  have same : (radix ps).val e' = (radix ps).val e := by by_contra n; simp [valOf, n] at this
  rw [a.cut.1, a.cut.2, List.map_congr_left (radix_inj he he' same.symm)]
end Ken

/-! ## Terms -/
/-- The entry at the index ps is F of what is read. -/
def anyTerms (R : Ken) (ps : List Var) (F : Leaves (ZMod p) → Coins (ZMod p) → List ℕ → ZMod p) : List Term := (R.exists_any ps F).choose
section
variable {R : Ken} {ps : List Var} {F : Leaves (ZMod p) → Coins (ZMod p) → List ℕ → ZMod p}
theorem anyTerms_form : ∀ t ∈ anyTerms R ps F, t.bound = [] ∧ t.fs ⊆ R.factors ps := (R.exists_any ps F).choose_spec.1
theorem anyTerms_cut (he : Ok e) : sumT σ e (anyTerms R ps F) ρ = F (R.cut σ) (R.cutCoins ρ) (ps.map e) := (R.exists_any ps F).choose_spec.2.2 _ _ _ he
theorem anyTerms_val (h : R.Only F) (he : Ok e) : sumT σ e (anyTerms R ps F) ρ = F σ ρ (ps.map e) := h.cut ▸ anyTerms_cut he
theorem anyTerms_ids {i} : i ∈ ids (anyTerms R ps F) ↔ i ∈ R.ids := by
  refine mem_ids.trans ⟨fun ⟨t, a, f, b, c⟩ => ?_, fun m => ?_⟩
  · rcases Ken.mem_factors.1 ((anyTerms_form t a).2 b) with ⟨q, m, l, -, rfl⟩ | ⟨q, -, j, -, rfl⟩ | ⟨n, -, rfl⟩
    exacts [List.mem_singleton.1 c ▸ List.mem_map_of_mem m, (nomatch c), (nomatch c)]
  · obtain ⟨q, m', rfl⟩ := List.mem_map.1 m
    obtain ⟨t, a, b⟩ := (R.exists_any ps F).choose_spec.2.1 _ (Ken.mem_factors.2 (.inl ⟨q, m', q.2, List.forall₂_same.2 fun _ _ => le_rfl, rfl⟩))
    exact ⟨t, a, _, b, .head _⟩
attribute [irreducible] anyTerms
theorem anyTerms_names : names (anyTerms R ps F) ⊆ R.names := fun k m => by
  obtain ⟨t, a, f, b, c⟩ := mem_names.1 m
  rcases Ken.mem_factors.1 ((anyTerms_form t a).2 b) with ⟨q, -, l, -, rfl⟩ | ⟨q, m, j, -, rfl⟩ | ⟨n, -, rfl⟩
  exacts [(nomatch c), List.mem_singleton.1 c ▸ List.mem_map_of_mem m, (nomatch c)]
theorem anyTerms_nameless (h : R.coins = []) : names (anyTerms R ps F) = [] := List.eq_nil_of_subset_nil (by simpa [Ken.names, h] using anyTerms_names (R := R) (ps := ps) (F := F))
theorem anyTerms_free : ∀ t ∈ anyTerms R ps F, t.free ⊆ ps := fun t a v m => by
  obtain ⟨f, b, x, c, d⟩ := mem_varsOf.1 (List.mem_of_mem_filter m)
  rcases Ken.mem_factors.1 ((anyTerms_form t a).2 b) with ⟨q, -, l, -, rfl⟩ | ⟨q, -, j, -, rfl⟩ | ⟨n, -, rfl⟩
  · obtain ⟨_, -, rfl⟩ := List.mem_map.1 c; cases d
  · cases List.mem_singleton.1 c; cases d
  · rcases List.mem_pair.1 c with rfl | rfl; exacts [by simpa using d, (nomatch d)]
theorem anyTerms_closed (past : ∀ k ∈ R.names, k.1 < now) : closedIn now ps [] (anyTerms R ps F) := ⟨fun k m => .inl (past k (anyTerms_names m)), anyTerms_free⟩
/-- No power is read, and a leaf inside the shapes that R names. -/
theorem anyTerms_inside {g shape} (h : ∀ s, (g, s) ∈ R.leaves → In s shape) : ∀ t ∈ anyTerms R ps F, ∀ f ∈ t.fs, (f.1 = .leaf g → inShape f.2 shape) ∧ f.1 ≠ .power g := fun t a f b => by
  rcases Ken.mem_factors.1 ((anyTerms_form t a).2 b) with ⟨q, m, l, k, rfl⟩ | ⟨q, -, j, -, rfl⟩ | ⟨n, -, rfl⟩ <;> refine ⟨?_, nofun⟩
  rotate_left; exact nofun; exact nofun
  rintro ⟨⟩
  have := h _ m
  simp only [inShape, anyEntry, List.map_map, comp_def, most_num, List.map_id']
  generalize q.2 = s at k this; clear * - k this
  induction k generalizing shape with
  | nil => exact this
  | cons x _ ih => cases this with | cons y z => exact .cons (x.trans y) (ih z)
theorem bodyVal_any_cut (apart : ps.Nodup) : bodyVal σ ρ ps [] (anyTerms R ps F) = clip (tops ps) (F (R.cut σ) (R.cutCoins ρ)) := by
  refine (clip_clip _ _).symm.trans (clip_congr fun l hl => ?_)
  obtain ⟨e, he, rfl, -⟩ := hl.exists_env apart ok_zero
  exact (bodyVal_env anyTerms_free he).trans (anyTerms_cut he)
theorem bodyVal_any (h : R.Only F) (apart : ps.Nodup) : bodyVal σ ρ ps [] (anyTerms R ps F) = clip (tops ps) (F σ ρ) := h.cut ▸ bodyVal_any_cut apart
/-- Variables for a shape. -/
def anyAxes (shape : List ℕ) : List Var := shape.zipIdx.map fun q => ⟨q.1, q.2⟩
theorem tops_anyAxes (shape) : tops (anyAxes shape) = shape := by simp [tops, anyAxes, comp_def]
theorem anyAxes_nodup (shape) : (anyAxes shape).Nodup := .of_map (·.name) (by simpa [anyAxes, comp_def] using List.nodup_range' (s := 0) (n := shape.length))

/-! ## Moves and recipes -/
/-- A definition runs; it's hidden if a leaf that it reads is. -/
theorem step_any {cfg z id} (new : id ∉ State.ids z) (clean : z.clean cfg R.ids) (past : ∀ k ∈ R.names, k.1 < z.now) (apart : ps.Nodup) (hidden : ¬R.ids ⊆ z.shown) :
    step cfg z (.define id ps (anyTerms R ps F)) = some { z with fixed := (id, tops ps) :: z.fixed, known := z.known.add ⟨[equal (leaf id ps) (anyTerms R ps F)], []⟩ } := by
  have : ¬ids (anyTerms R ps F) ⊆ z.shown := fun h => hidden fun _ m => h (anyTerms_ids.2 m)
  simp only [step, State.fix, if_neg new, this, decide_false, Bool.false_eq_true, if_false, Option.map_some]
  exact if_pos ⟨fun i m => clean i (anyTerms_ids.1 m), anyTerms_closed past, apart⟩
theorem act_any {G : Ground p} {id} (h : R.Only F) (apart : ps.Nodup) : act G σ ρ (.define id ps (anyTerms R ps F)) = update σ id (clip (tops ps) (F σ ρ)) := congrArg (update σ id) (bodyVal_any h apart)
theorem How.any_ok {slots size} (past : ∀ k ∈ R.names, k.1 < now) (apart : ps.Nodup) : (How.body ps [] (anyTerms R ps F)).ok now slots size := decide_eq_true ⟨anyTerms_closed past, apart, .nil⟩
theorem How.any_val {ω rand} (h : R.Only F) (apart : ps.Nodup) : (How.body ps [] (anyTerms R ps F)).val ω rand σ ρ = clip (tops ps) (F σ ρ) := bodyVal_any h apart
theorem most_under {α : Type} {f : α → Option ℕ} {d} : ∀ {l : List α}, (∀ x ∈ l, ∃ u ≤ d, f x = some u) → ∃ u ≤ d, (l.mapM f).map most = some u
  | [], _ => ⟨0, d.zero_le, rfl⟩
  | x :: l, h => by
    obtain ⟨u, a, b⟩ := h x (.head _); obtain ⟨v, c, k⟩ := most_under fun y m => h y (.tail _ m)
    obtain ⟨w, k', rfl⟩ := Option.map_eq_some_iff.1 k
    exact ⟨max u (most w), max_le a c, by simp [b, k', most]⟩
/-- The leaf reads slots under d: all of it, or the entries up to j of a row of random numbers. -/
def Look.Under (h : Look) (d : ℕ) (q : ℕ × List ℕ) : Prop := ((∀ slot top, h.made q.1 ≠ some (.scalars slot top)) ∧ ∃ u ≤ d, h.dep q.1 = some u) ∨ ∃ slot top j, h.made q.1 = some (.scalars slot top) ∧ q.2 = [j] ∧ slot + j + 1 ≤ d
theorem Look.bound_any {h : Look} {d} (under : ∀ q ∈ R.leaves, h.Under d q) : ∃ u ≤ d, h.bound (anyTerms R ps F) = some u := most_under fun f m => by
  obtain ⟨t, a, b⟩ := List.mem_flatMap.1 m
  rcases Ken.mem_factors.1 ((anyTerms_form t a).2 b) with ⟨q, m', l, k, rfl⟩ | ⟨q, -, j, -, rfl⟩ | ⟨n, -, rfl⟩
  · rcases under q m' with ⟨x, u, y, w⟩ | ⟨slot, top, j, x, y, w⟩
    · refine ⟨u, y, ?_⟩
      unfold Look.reach; split
      · exact absurd ‹_› (x _ _)
      · simp [Look.deps, anyEntry, Head.ids, w, most]
    · rw [y] at k; obtain _ | ⟨le, _ | _⟩ := k
      exact ⟨_, le_trans (Nat.succ_le_succ (Nat.add_le_add_left le slot)) w, by simp [Look.reach, anyEntry, Head.ids, x]⟩
  all_goals exact ⟨0, d.zero_le, rfl⟩
/-- A leaf of words as a copy of one whose entries are under 2^64. Elements of E and G are such leaves (store, storeG); residues are plain entries. -/
def How.narrow (x : ℕ) (ps : List Var) : How := .low ps [one (leaf (8 * x + 1) ps)]
theorem How.narrow_ok {x slots size} : (How.narrow x ps).ok now slots size := decide_eq_true ⟨⟨nofun, List.forall_mem_singleton.2 fun v m => by
  simpa [Term.free, Term.vars, varsOf, one, leaf] using m⟩, by simp [one, leaf, Head.low, Nat.mul_add_mod]⟩
theorem How.narrow_reads {x} : (How.narrow x ps).reads = [x] := by simp [narrow, reads, under, ids, one, leaf, Head.ids, Nat.mul_add_mod, Nat.mul_add_div]
theorem How.narrow_val {ω rand x} (apart : ps.Nodup) (small : ∀ l, In l (tops ps) → (σ x l).val < 2 ^ 64) : (How.narrow x ps).val ω rand σ ρ = clip (tops ps) (σ x) := clip_congr fun l hl => by
  have lt := small l hl
  obtain ⟨e, he, rfl, -⟩ := hl.exists_env apart ok_zero
  rw [bodyVal_env (of_decide_eq_true (How.narrow_ok (now := 0) (slots := 0) (size := 0))).1.2 he]
  have : cube [] (sumT (Bin.view σ) e [one (leaf (8 * x + 1) ps)]) 0 = Bin.word (σ x (ps.map e)).val := by
    simp [cube, sumT, Term.val, one, leaf, Bin.view, Nat.mul_add_mod, Nat.mul_add_div]
  rw [this]
  have (n : ℕ) (h : n < 2 ^ 64) : (Bin.word n).c0.toNat = n := by simp [Bin.word, HashCore.Bf.ofNat, HashCore.Bf.toNat, Ef.ofB]; omega
  rw [this _ lt, ZMod.natCast_zmod_val]
end

/-! ## Claims and laws -/
def anyClaim (R : Ken) (P : Leaves (ZMod p) → Coins (ZMod p) → Prop) : Claim := ⟨[], anyTerms R [] fun σ ρ _ => if P σ ρ then 0 else 1⟩
section
variable {R : Ken} {P : Leaves (ZMod p) → Coins (ZMod p) → Prop} {G : Ground p}
theorem anyClaim_terms : (anyClaim R P).terms = anyTerms R [] fun σ ρ _ => if P σ ρ then 0 else 1 := rfl
theorem anyClaim_names : names (anyClaim R P).terms ⊆ R.names := by rw [anyClaim_terms]; exact anyTerms_names
theorem anyClaim_cut (past : ∀ k ∈ R.names, k.1 < now) : (anyClaim R P).Holds σ ρ now ↔ P (R.cut σ) (R.cutCoins ρ) := by
  rw [Claim.holds_closed fun k m => .inl (past k (anyClaim_names m)), anyClaim_terms]
  exact ⟨fun h => by simpa using (anyTerms_cut ok_zero).symm.trans (h _ ok_zero), fun h e he => (anyTerms_cut he).trans (if_pos h)⟩
theorem anyClaim_iff (h : R.Only P) (past : ∀ k ∈ R.names, k.1 < now) : (anyClaim R P).Holds σ ρ now ↔ P σ ρ := h.cut ▸ anyClaim_cut past
theorem anyClaim_ids {i} : i ∈ ids (anyClaim R P).terms ↔ i ∈ R.ids := by rw [anyClaim_terms]; exact anyTerms_ids
/-- A rule or promise: a predicate on leaves alone. -/
def anyProps (reads : List (ℕ × List ℕ)) (P : Leaves (ZMod p) → Prop) : Props := ⟨[anyClaim ⟨reads, []⟩ fun σ _ => P σ], []⟩
variable {reads : List (ℕ × List ℕ)} {Q : Leaves (ZMod p) → Prop}
theorem anyProps_cut : (anyProps reads Q).Holds G σ ρ now ↔ Q (Ken.cut ⟨reads, []⟩ σ) := by
  simp only [anyProps, Props.Holds, List.forall_mem_singleton, List.not_mem_nil, false_imp_iff, implies_true, and_true]; exact anyClaim_cut nofun
theorem anyProps_iff (h : ∀ σ σ', (∀ q ∈ reads, ∀ l, In l q.2 → σ q.1 l = σ' q.1 l) → Q σ → Q σ') : (anyProps reads Q).Holds G σ ρ now ↔ Q σ :=
  have a := (Ken.agree_cut (R := ⟨reads, []⟩) (σ := σ) (ρ := ρ)).1
  anyProps_cut.trans ⟨h _ _ a, h _ _ fun q m l k => (a q m l k).symm⟩
theorem anyProps_ids {i} : i ∈ (anyProps reads Q).ids ↔ i ∈ reads.map (·.1) := by simpa [anyProps, Props.ids, Ken.ids] using anyClaim_ids (R := ⟨reads, []⟩) (P := fun σ _ => Q σ) (i := i)
theorem anyProps_names : (anyProps reads Q).names = [] := by simp [anyProps, Props.names, anyClaim, anyTerms_nameless]
theorem anyProps_inside {g shape} (h : ∀ s, (g, s) ∈ reads → In s shape) : ∀ c ∈ (anyProps reads Q).claims, ∀ t ∈ c.terms, ∀ f ∈ t.fs, (f.1 = .leaf g → inShape f.2 shape) ∧ f.1 ≠ .power g :=
  List.forall_mem_singleton.2 (by rw [anyClaim_terms]; exact anyTerms_inside h)
/-- The law that public data meet Q, and the law that the format gives Q. -/
def anyLaw (reads : List (ℕ × List ℕ)) (Q : Leaves (ZMod p) → Prop) : Law := ⟨{}, anyProps reads Q⟩
def formatLaw (reads : List (ℕ × List ℕ)) (Q : Leaves (ZMod p) → Prop) : Law := ⟨⟨[], [.format]⟩, anyProps reads Q⟩
variable {book : Book} {data : Leaves (ZMod p)}
theorem anyLaw_gives (one : book.OneSetting G data) (m : anyLaw reads Q ∈ book.laws) (based : ∀ i ∈ book.base, σ i = data i) : Q (Ken.cut ⟨reads, []⟩ σ) :=
  anyProps_cut.1 ((one σ based).2 _ m ⟨nofun, nofun⟩)
theorem formatLaw_gives (one : book.OneSetting G data) (m : formatLaw reads Q ∈ book.laws) (based : ∀ i ∈ book.base, σ i = data i) (f : G.Format (σ wts)) : Q (Ken.cut ⟨reads, []⟩ σ) :=
  anyProps_cut.1 ((one σ based).2 _ m ⟨nofun, List.forall_mem_singleton.2 f⟩)
/-- A book of such laws is true if their predicates are. -/
theorem oneSetting_any (none : book.tables = []) (h : ∀ L ∈ book.laws, ∀ σ, (∀ i ∈ book.base, σ i = data i) →
    (∃ reads Q, L = anyLaw (p := p) reads Q ∧ Q (Ken.cut ⟨reads, []⟩ σ)) ∨ ∃ reads Q, L = formatLaw (p := p) reads Q ∧ (G.Format (σ wts) → Q (Ken.cut ⟨reads, []⟩ σ))) : book.OneSetting G data := fun σ k =>
  ⟨by simp [none], fun L m n => (h L m σ k).elim (fun ⟨_, _, e, q⟩ => e ▸ anyProps_cut.2 q) fun ⟨_, _, e, q⟩ => by subst e; exact anyProps_cut.2 (q (n.2 _ (.head _)))⟩
/-- The data are D inside their shapes. -/
def pinLaw (reads : List (ℕ × List ℕ)) (D : Leaves (ZMod p)) : Law := anyLaw reads fun σ => ∀ q ∈ reads, ∀ l, In l q.2 → σ q.1 l = D q.1 l
theorem pinLaw_gives {D} (one : book.OneSetting G data) (m : pinLaw reads D ∈ book.laws) (based : ∀ i ∈ book.base, σ i = data i) : ∀ q ∈ reads, ∀ l, In l q.2 → σ q.1 l = D q.1 l :=
  fun q a l k => (Ken.cut_in (R := ⟨reads, []⟩) a k).symm.trans (anyLaw_gives one m based q a l k)
end

/-! ## Argued -/
section
variable {G : Ground p} {cfg : Config} {data : Leaves (ZMod p)} {clients : List (Leaves (ZMod p))}
variable (G cfg data clients) in
/-- Argued up to an end that owes K. -/
def ArguedTo (K : State → Leaves (ZMod p) → Coins (ZMod p) → Prop) : List Move → State → Leaves (ZMod p) → Coins (ZMod p) → Prop
  | [], z, σ, ρ => K z σ ρ
  | m :: ms, z, σ, ρ => ∀ z' ∈ step cfg z m, Standing G cfg z data σ ρ → match m with
    | .draw _ counts made watch => Pr counts (fun raw => ¬ ArguedTo K ms z' (make G raw made σ) (drawAt ρ z.now (coinsOf p raw))) ≤ up (charged watch)
    | .send id shape => ∀ bytes, ArguedTo K ms z' (update σ id (readAt (width id) shape bytes)) ρ
    | .commit id n rows => ∀ word, ArguedTo K ms z' (update σ id (oracleAt (width id) n rows word)) ρ
    | .trust d P => (∀ mine ∈ clients, ∀ s ∈ z.sides[d]?, P.Holds G (withOwn cfg σ mine) ρ z.now → s.todo.Holds G (withOwn cfg σ mine) ρ z.now) ∧ ArguedTo K ms z' σ ρ
    | .ghost f => ∃ σ', Picks G σ ρ f σ' ∧ ArguedTo K ms z' σ' ρ
    | m => ArguedTo K ms z' (act G σ ρ m) ρ
variable {K K' : State → Leaves (ZMod p) → Coins (ZMod p) → Prop} {ms ns : List Move} {z : State}
theorem arguedTo_append : ArguedTo G cfg data clients K (ms ++ ns) = ArguedTo G cfg data clients (ArguedTo G cfg data clients K ns) ms := by
  induction ms with
  | nil => rfl
  | cons m ms ih => funext z σ ρ; cases m <;> simp only [List.cons_append, ArguedTo, ih]
theorem argued_eq : Argued G cfg data clients ms = ArguedTo G cfg data clients (fun _ _ _ => True) ms := by
  induction ms with
  | nil => rfl
  | cons m ms ih => funext z σ ρ; cases m <;> simp only [Argued, ArguedTo, ih]
theorem argued_append : Argued G cfg data clients (ms ++ ns) = ArguedTo G cfg data clients (Argued G cfg data clients ns) ms := by rw [argued_eq, argued_eq, arguedTo_append]
/-- Only the state in which the run ends counts. -/
theorem ArguedTo.mono (h : ArguedTo G cfg data clients K ms z σ ρ) (imp : ∀ y ∈ run cfg ms z, ∀ σ ρ, K y σ ρ → K' y σ ρ) : ArguedTo G cfg data clients K' ms z σ ρ := by
  induction ms generalizing z σ ρ with
  | nil => exact imp _ rfl _ _ h
  | cons m ms ih =>
    intro z' s t
    have go {σ ρ} (h : ArguedTo G cfg data clients K ms z' σ ρ) := ih h fun y r => imp y (by simpa [run, show step cfg z m = _ from s] using r)
    replace h := h z' s t
    cases m
    case draw => exact (Pr_mono fun _ => mt go).trans h
    case trust => exact h.imp_right go
    case ghost => exact h.imp fun _ => .imp_right go
    case send | commit => exact fun x => go (h x)
    all_goals exact go h
theorem ArguedTo.draw {work counts made watch} {E : Raw → Prop} (rare : Standing G cfg z data σ ρ → Pr counts (¬ E ·) ≤ up (charged watch))
    (h : ∀ z' ∈ step cfg z (.draw work counts made watch), ∀ raw, E raw → ArguedTo G cfg data clients K ms z' (make G raw made σ) (drawAt ρ z.now (coinsOf p raw))) :
    ArguedTo G cfg data clients K (.draw work counts made watch :: ms) z σ ρ := fun z' s t => (Pr_mono fun raw => mt (h z' s raw)).trans (rare t)
theorem ArguedTo.send {id shape} (h : ∀ z' ∈ step cfg z (.send id shape), ∀ x, ArguedTo G cfg data clients K ms z' (update σ id (clip shape x)) ρ) : ArguedTo G cfg data clients K (.send id shape :: ms) z σ ρ :=
  fun z' s _ _ => h z' s _
theorem ArguedTo.commit {id n rows} (h : ∀ z' ∈ step cfg z (.commit id n rows), ∀ x, ArguedTo G cfg data clients K ms z' (update σ id (clip [n - 1, rows - 1] x)) ρ) :
    ArguedTo G cfg data clients K (.commit id n rows :: ms) z σ ρ := fun z' s _ _ => h z' s _
theorem charged_one (a b : ℕ) : charged [.charge a b] = a / b := by simp [charged, Fact.cost]
theorem charged_append (a b) : charged (a ++ b) = charged a + charged b := by simp [charged]
/-- **The end of a text's schedule**: at each holder the checks give the goals. -/
theorem argued_end {goals checks : Props} {g} (one : z.sides = [⟨{}, g⟩])
    (h : Standing G cfg z data σ ρ → ∀ mine ∈ clients, checks.Holds G (withOwn cfg σ mine) ρ z.now → goals.Holds G (withOwn cfg σ mine) ρ z.now) :
    Argued G cfg data clients [.assert 0 goals true, .trust 0 checks] z σ ρ := fun z' s t => by
  cases step_cases s with
  | assert hs _ =>
    rw [one] at hs; cases hs
    exact fun _ _ _ => ⟨fun mine m u a c => by rw [one] at a; cases a; exact Props.holds_add.2 ⟨h t mine m c, nofun, nofun⟩, trivial⟩
theorem run_end {goals checks : Props} {g} (one : z.sides = [⟨{}, g⟩]) (a : goals.ids ⊆ z.ids) (b : checks.ids ⊆ z.ids) :
    run cfg [.assert 0 goals true, .trust 0 checks] z = some { z with sides := [⟨checks, g.map goals.add⟩] } := by
  have : (goals.add {}).ids ⊆ z.ids := fun i m => (Props.ids_add.1 m).elim (a ·) nofun
  simp only [State.ids] at this b
  simp [run, step, State.onSide, one, State.ids, this, b]
end
end KL
