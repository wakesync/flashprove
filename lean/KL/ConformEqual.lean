-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Where all definitions hold, each array equals its representative. -/
import KL.ConformCheck
import KL.ExactUnder
import KL.ThirdKit
namespace Readable.Conform
open KL KL.Bin KL.RulesKit Std Function HashCore.F128

abbrev Sides := Bool → Leaves Z
def Sides.all (s : Sides) : Leaves Z := fun x => s (x % 2 = 1) (x / 2)
@[simp] theorem all_joint (s : Sides) (b i) : s.all (joint b i) = s b i := by
  cases b <;> simp [Sides.all, joint, Nat.mul_add_div]
noncomputable def Entry.val (s : Sides) (ρ : Coins Z) : Entry → List ℕ → Z
  | .define b _ ps ts => bodyVal (s b) ρ ps [] ts | .ghost b _ g => g.val (s b)
structure Walk.Holds (W : Walk) (s : Sides) (ρ : Coins Z) : Prop where
  entries : ∀ e ∈ W.left ++ W.right, s.all e.id = e.val s ρ ∧ e.closed W.now ∧ ∀ x ∈ e.id :: e.reads, x ∈ W.kept
  links : ∀ q ∈ W.links, s false q.1 = s true q.2 ∧ joint false q.1 ∈ W.kept ∧ joint true q.2 ∈ W.kept
/-- A property in the world of a field. -/
def Field.At (P : ∀ (F : Type) [CommRing F], Leaves F → Coins F → Prop) (w : Leaves Z) (ρ : Coins Z) : Field → Prop
  | .prime => P _ w ρ
  | .binary => P _ (view w) (coinsAt (view w))
  | .residue q => P _ (residues w (oddPart (w q [0]))) (coinsAt (residues w (oddPart (w q [0]))))
  | .exact => P _ (ints w (2⁻¹ : ℚ)) (coinsAt (ints w 2⁻¹))
  | .third => P _ (viewG w) (coinsAt (viewG w))
  | .exponents => P _ (viewL w) (coinsAt (viewL w))
def Rule.Met (r : Rule) (w : Leaves Z) (ρ : Coins Z) : Prop := r.field.At (fun _ _ σ κ => r.Holds σ κ) w ρ

variable {s : Sides} {ρ : Coins Z} {H : Hints} {W : Walk} {now : ℕ}
/-- View i reads array i / 8 in the way i % 8. -/
def IsView {F : Type} (V : Leaves Z → Leaves F) : Prop :=
  ∀ σ τ i j, i % 8 = j % 8 → (j % 8 ∉ [5, 6] → σ (i / 8) = τ (j / 8)) → V σ i = V τ j
theorem views {F : Type} [CommRing F] (half : F) : IsView (ints · half) ∧ IsView view ∧ IsView viewG ∧ IsView viewL := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> refine fun σ τ i j e h => funext fun l => ?_
  all_goals obtain c | c | c : j % 8 = 5 ∨ j % 8 = 6 ∨ σ (i / 8) = τ (j / 8) := by simpa [or_iff_not_imp_left] using h
  all_goals simp only [ints, view, viewG, viewL, e, c]
theorem viewed_val {F : Type} [CommRing F] {V : Leaves Z → Leaves F} (is : IsView V) {w σ r} {ts : List KL.Term}
    (h : ∀ i ∈ under (ids ts ++ (names ts).map (·.2)), w (r i) = σ i) (ps) :
    bodyVal (V w) (coinsAt (V w)) ps [] (ts.map (viewedTerm r)) = bodyVal (V σ) (coinsAt (V σ)) ps [] ts := by
  refine congrArg (clip _) (funext fun l => ?_); generalize envAt ps l = e; rw [cube, cube]
  have one (i) (m : i ∈ ids ts ++ (names ts).map (·.2)) : V w (viewed r i) = V σ i :=
    is _ _ _ _ (by unfold viewed; split <;> omega) fun c => by
    rw [viewed, if_neg c, (view_at _ (Nat.mod_lt i (by decide))).1]
    exact h _ (List.mem_map_of_mem (List.mem_filter.2 ⟨m, decide_eq_true c⟩))
  rw [← sumT_congr (σ := V w ∘ viewed r) (ρ := coinsAt (V w ∘ viewed r)) (e := e) ts (fun i a => one i (List.mem_append_left _ a))
    (fun k a => by unfold coinsAt; rw [← one k.2 (List.mem_append_right _ (List.mem_map_of_mem a))]; rfl) fun _ _ _ _ => rfl]
  refine sumT_map _ _ fun t _ => congrArg (_ * sumOver _ · e) (funext fun e => ?_)
  simp only [viewedTerm, prodF, List.map_map]
  exact congrArg _ (List.map_congr_left fun ⟨f, _⟩ _ => by cases f <;> rfl)
/-- An entry's value, from its rule. -/
noncomputable def Entry.from (w : Leaves Z) (ρ : Coins Z) (rep : ℕ → ℕ) (e : Entry) : List ℕ → Z :=
  let r := e.rule rep; match e with
  | .define .. => bodyVal w ρ r.params [] r.body
  | .ghost _ _ (.sum ..) => Ghost.val w (.sum r.params r.body)
  | .ghost b _ (.residue q ..) => Ghost.val w (.residue (rep (joint b q)) r.params r.body)
  | .ghost _ _ (.digits _ _ a b c d) => Ghost.val w (.digits r.params r.body a b c d)
  | .ghost _ _ (.sumG ..) => Ghost.val w (.sumG r.params r.body)
  | .ghost _ _ (.exp ..) => Ghost.val w (.exp r.params r.body)
  | .ghost b _ g => g.val (w <| rep <| joint b ·)
theorem val_from {e : Entry} {rep} (k : ∀ y ∈ e.reads, s.all (rep y) = s.all y) : e.from s.all ρ rep = e.val s ρ := by
  have k {b l} (h : e.reads = l.map (joint b)) (i) (m : i ∈ l) : s.all (rep (joint b i)) = s b i :=
    (k _ (h ▸ List.mem_map_of_mem m)).trans (all_joint ..)
  unfold Entry.from; split
  · exact congrArg (clip _) (funext fun _ => (sumT_reid ..).trans (sumT_congr _ (k rfl) (fun _ _ => rfl) fun _ _ _ _ => rfl))
  · exact congrArg (store _) (viewed_val (views (0 : ℤ)).2.1 (k rfl) _)
  · simp only [Entry.val, Ghost.val, Entry.rule, residues]
    rw [k rfl _ (.head _), viewed_val (views _).1 fun i m => k rfl i (.tail _ m)]; rfl
  · simp only [Entry.val, Ghost.val, Entry.rule]; rw [viewed_val (views _).1 (k rfl)]; rfl
  · exact congrArg (storeG _) (viewed_val (views (0 : ℤ)).2.2.1 (k rfl) _)
  · simp only [Entry.val, Ghost.val, Entry.rule]; rw [viewed_val (views (0 : ℤ)).2.2.2 (k rfl)]; rfl
  · exact Ghost.congr _ (k rfl)
def Rule.Closed (r : Rule) : Prop := (∀ t ∈ r.body, t.free ⊆ r.params) ∧ r.params.Nodup
theorem rule_closed {e : Entry} {rep} (c : e.closed now) : (e.rule rep).Closed := by
  have free {g : Head → Head} (t : KL.Term) : Term.free ⟨t.coef, t.bound, t.fs.map fun f => (g f.1, f.2)⟩ = t.free := by
    simp [Term.free, Term.vars, varsOf, List.flatMap_map]
  unfold Entry.rule; split
  · exact ⟨List.forall_mem_map.2 fun t m => free t ▸ (of_decide_eq_true c).1.2 t m, (of_decide_eq_true c).2⟩
  iterate 5 exact ⟨List.forall_mem_map.2 fun t m v a => (of_decide_eq_true c).1 t m
    (free (g := fun h => (h.reid _).recoin _) t ▸ a), (of_decide_eq_true c).2⟩
  exact ⟨nofun, .nil⟩
theorem rule_met {e : Entry} {rep} (h : s.all e.id = e.val s ρ) (c : e.closed now) (k : ∀ y ∈ e.reads, s.all (rep y) = s.all y) :
    (e.rule rep).Met s.all ρ := by
  have c := (rule_closed (rep := rep) c).1; rw [← val_from k] at h
  unfold Entry.rule at c ⊢; split <;> intro n e o
  · exact (congrFun h _).trans (bodyVal_env c o)
  · exact (view_ext ..).trans ((congrArg (ext · _) h).trans ((ext_store (In.env o _) _).trans (bodyVal_env c o)))
  · exact (residue_back ((congrFun h _).trans (if_pos (In.env o _)))).trans (bodyVal_env c o)
  any_goals cases n
  exact (viewG_pair ..).trans ((congrArg (pairOf · _) h).trans ((pair_store (In.env o _) _).trans (bodyVal_env c o)))

section
variable {F : Type} [CommRing F] {σ : Leaves F} {κ : Coins F} {S : Scope}
theorem vanishes_ok {ts more} (h : H.vanishes S ts more) (m : S.Holds σ κ) (e) (o : Ok e) : sumT σ e ts κ = 0 := by
  rw [← (H.left S ts more).2.2 F σ κ m e o, List.isEmpty_iff.1 h, sumT_nil]
theorem sums_ok {rules i} {x y : Rule} (h : H.sums rules i x y) (m : Scope.Holds ⟨rules, i, x.field⟩ σ κ)
    (a : x.Closed) (b : y.Closed) :
    bodyVal σ κ x.params [] x.body = bodyVal σ κ y.params [] y.body := by
  simp only [Hints.sums, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨-, t⟩, ⟨u, v⟩ | ⟨⟨u, v⟩, h⟩⟩ := h; · rw [u, v]
  funext l; by_cases i : In l (tops x.params); swap; · exact (if_neg i).trans (if_neg (t ▸ i)).symm
  obtain ⟨e, o, rfl, -⟩ := In.exists_env a.2 i ok_zero
  have z := vanishes_ok h m e o
  rw [Hints.difference, sumT_append, sumT_neg, add_neg_eq_zero, sumT_inst _ fun r c p d q f => ?_] at z
  · rw [bodyVal_env a.1 o, cube, ← z, bodyVal, clip, if_pos (t ▸ i), cube, ← map_val_var,
      ← congrArg (List.map (Aff.val e)) u, List.map_map]
    exact sumT_congr _ (fun _ _ => rfl) (fun _ _ => rfl) fun r c p d => (envAt_map (Aff.val e ∘ subBy _) (b.1 r c d)).symm
  · obtain ⟨g, k, n⟩ := List.mem_map.1 (u ▸ List.mem_map_of_mem (b.1 r c d))
    rw [← n] at f; exact v q (List.mem_singleton.1 f ▸ k)
theorem follows_ok {us ts} (h : H.follows S us ts) (m : S.Holds σ κ) (z : ∀ e, Ok e → sumT σ e us κ = 0) (e) (o : Ok e) :
    sumT σ e ts κ = 0 := by
  simp only [Hints.follows, List.any_eq_true, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  obtain ⟨ps, -, ⟨a, b⟩, h⟩ := h
  have u := (sumT_inst _ b).trans (z _ (subBy_ok a o))
  rcases h with h | h <;> have := vanishes_ok h m e o
  · rwa [sumT_append, sumT_neg, u, neg_zero, add_zero] at this
  · rwa [sumT_append, u, add_zero] at this
end

theorem scope_holds {rules : Array Rule} {n} {w : Leaves Z} (h : ∀ i < n, ∀ r ∈ rules[i]?, r.Met w ρ) (f : Field) :
    f.At (fun _ _ σ κ => Scope.Holds ⟨rules, n, f⟩ σ κ) w ρ := by
  cases f <;> refine ⟨?_, fun i a r b c => by have := h i a r b; rwa [Rule.Met, c] at this⟩
  · exact ⟨by rw [show Field.modulus .prime = p128 from p128_eq.symm]; exact ZMod.natCast_self _, nofun, nofun⟩
  · exact ⟨Ef.two_eq_zero, nofun, nofun⟩
  · exact ⟨Nat.cast_zero, fun _ _ => rfl, fun _ _ => (mul_comm ..).trans (half_two (oddPart_odd _).1)⟩
  · exact ⟨Nat.cast_zero, fun _ _ => rfl, fun _ _ => by simp [ints]⟩
  · exact ⟨CharTwo.two_eq_zero, nofun, nofun⟩
  · exact ⟨ZMod.natCast_self ell, fun _ _ => rfl, nofun⟩
theorem agree_ok {entries : Array Entry} {i j} (h : H.agree entries (entries.map (·.rule H.of)) i j) (lt : i < entries.size)
    (all : ∀ e ∈ entries, s.all e.id = e.val s ρ ∧ e.closed now)
    (k : ∀ n ≤ i, ∀ y ∈ entries[n]!.reads, s.all (H.of y) = s.all y) :
    s.all entries[i]!.id = s.all entries[j]!.id := by
  simp only [Hints.agree, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨ji, h⟩ := h
  have at' (n) (le : n ≤ i) := all entries[n]! (by rw [getElem!_pos entries n (by omega)]; exact Array.getElem_mem _)
  have rule (n) (le : n ≤ i) : (entries.map (·.rule H.of))[n]! = entries[n]!.rule H.of := by simp [show n < entries.size by omega]
  have scope := scope_holds (rules := entries.map (·.rule H.of)) (n := i) fun n a r b => by
    have := rule_met (at' n a.le).1 (at' n a.le).2 (k n a.le); rw [← rule n a.le, getElem!_def, b] at this; exact this
  have c := rule_closed (rep := H.of) (at' i le_rfl).2; have d := rule_closed (rep := H.of) (at' j ji.le).2
  rw [rule i le_rfl, rule j ji.le] at h
  rw [(at' i le_rfl).1, (at' j ji.le).1, ← val_from (k i le_rfl), ← val_from (k j ji.le)]
  have like {x y} (h : H.sums (entries.map (·.rule H.of)) i x y) := of_decide_eq_true (Bool.and_eq_true_iff.1 h).1
  generalize entries[i]! = x at *; generalize entries[j]! = y at *
  split at h <;> simp only [Entry.from, Ghost.val, Ghost.shape]
  · exact sums_ok h (scope .prime) c d
  · rw [sums_ok h (scope .binary) c d, (like h).2]
  · rw [← Field.residue.inj (like h).1, sums_ok h (scope (.residue _)) c d, (like h).2]
  · rw [sums_ok h (scope .third) c d, (like h).2]
  · rw [sums_ok h (scope .exponents) c d, (like h).2]
  · obtain ⟨u, h⟩ := Bool.and_eq_true_iff.1 h; obtain ⟨rfl, rfl, rfl, rfl⟩ := of_decide_eq_true u
    rw [sums_ok h (scope .exact) c d, (like h).2]
  · simp [Entry.reads, Ghost.ids] at h; rw [h.1, h.2]
  · cases h
theorem everywhere_ok {n ok} (h : everywhere n ok) (i) (lt : i < n) : ok i := by
  simp only [everywhere, _root_.id, List.all_map, List.all_eq_true, List.mem_range, comp, Task.spawn, Bool.or_eq_true,
    decide_eq_true_eq] at h
  have := h (i % 4096) (by omega) (i / 4096) (by omega)
  rw [Nat.div_add_mod] at this; exact this.resolve_left (by omega)
theorem of_ok (m : W.Holds s ρ) {entries} (e : entries = W.left ++ W.right)
    (a : ∀ i < entries.size, ∀ y ∈ entries[i]!.reads, H.rank y ≤ i)
    (b : ∀ q ∈ H.rep.toList, H.grounded W entries (entries.map (·.rule H.of)) q.1 q.2) (x) : s.all (H.of x) = s.all x := by
  induction h : H.rank x using Nat.strong_induction_on generalizing x with | _ n ih => ?_
  rw [Hints.of, HashMap.getD_eq_getD_getElem?]
  cases c : H.rep[x]? with | none => rfl | some y => ?_
  have g := b (x, y) (HashMap.mem_toList_iff_getElem?_eq_some.2 c)
  simp only [Hints.grounded] at g; split at g
  · rename_i i j u v
    simp only [Bool.and_eq_true, decide_eq_true_eq] at g
    obtain ⟨⟨lt, rfl, rfl⟩, g⟩ := g
    refine (agree_ok g lt (fun z k => ⟨(m.entries z (e ▸ k)).1, (m.entries z (e ▸ k)).2.1⟩) fun k le y r => ih _ ?_ y rfl).symm
    have := a k (by omega) y r; simp only [Hints.rank, u, Option.elim] at h; omega
  · obtain ⟨u, g⟩ := of_decide_eq_true g
    split at g <;> rename_i v
    · simpa [Sides.all, u, v] using (m.links _ g).1
    · obtain ⟨q, -, f, g⟩ := g; simpa [Sides.all, u, v] using (m.links _ g).1.trans (m.links _ f).1.symm
end Readable.Conform
