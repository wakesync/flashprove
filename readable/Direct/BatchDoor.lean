-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The rule of a batch: a picked list names readers' arrays, and one filling serves them all. -/
import KL.Any
import KL.GuardProver
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical
namespace Readable.Roll
open KL Function
variable {p : ℕ} [Big p] {σ τ mine : Leaves (ZMod p)}
abbrev Shapes := List (ℕ × List ℕ)
def Inside (R : Shapes) (σ τ : Leaves (ZMod p)) : Prop := ∀ q ∈ R, ∀ l, In l q.2 → σ q.1 l = τ q.1 l
theorem Inside.symm {R} (h : Inside R σ τ) : Inside R τ σ := fun q m l k => (h q m l k).symm
theorem Inside.trans {R υ} (h : Inside R σ τ) (g : Inside R τ υ) : Inside R σ υ := fun q m l k => (h q m l k).trans (g q m l k)
/-- The list's leaf, on (reader, array, entry). -/
abbrev roll : ℕ := 14
def rollShape (n : ℕ) (own : Shapes) : List ℕ := [n, own.length, (own.map (volume ·.2)).sum]
variable {n : ℕ} {own shared : Shapes} {x y : List ℕ → ZMod p} {J : Leaves (ZMod p) → (Leaves (ZMod p) → Prop) → Prop}
def Listed (n : ℕ) (own : Shapes) (x : List ℕ → ZMod p) (mine : Leaves (ZMod p)) : Prop :=
  ∃ j ≤ n, ∀ k, ∀ q ∈ own[k]?, ∀ l, In l q.2 → x [j, k, flat q.2 l] = mine q.1 l
theorem Listed.congr (h : Listed n own x σ) (a : ∀ l, In l (rollShape n own) → x l = y l) (b : Inside own σ τ) : Listed n own y τ :=
  h.imp fun j g => ⟨g.1, fun k q m l i => have e := List.mem_of_getElem? m
    (a _ (.cons g.1 (.cons (List.getElem?_eq_some_iff.1 m).1.le (.cons ((flat_lt i).le.trans
      (List.single_le_sum (by simp) _ (List.mem_map_of_mem (f := (volume ·.2)) e))) .nil)))).symm.trans ((g.2 k q m l i).trans (b q e l i))⟩
/-- The list of these readers. -/
def rollOf (own : Shapes) (all : List (Leaves (ZMod p))) (l : List ℕ) : ZMod p := let q := own.getD (l.getD 1 0) default
  all.getD (l.getD 0 0) (all.headD 0) q.1 ((box q.2).getD (l.getD 2 0) [])
theorem listed_rollOf {all} (few : all.length ≤ n) (some : all ≠ []) :
    Listed n own (clip (rollShape n own) (rollOf own all)) σ ↔ ∃ mine ∈ all, Inside own mine σ := by
  have e (j k : ℕ) (q : ℕ × List ℕ) (l) (m : q ∈ own[k]?) (i : In l q.2) : rollOf own all [j, k, flat q.2 l] = all.getD j (all.headD 0) q.1 l := by
    simp [rollOf, Option.mem_def.1 m, box_flat i]
  refine ⟨fun h => ?_, fun ⟨mine, m, h⟩ => Listed.congr (x := rollOf own all) ?_ (fun l i => (clip_in _ i).symm) h⟩
  · obtain ⟨j, -, h⟩ := h.congr (fun l i => clip_in _ i) fun _ _ _ _ => rfl
    refine ⟨all.getD j (all.headD 0), ?_, fun q m l i => let ⟨k, m⟩ := List.getElem?_of_mem m; (e j k q l m i).symm.trans (h k q m l i)⟩
    obtain _ | ⟨a, all⟩ := all; · exact absurd rfl some
    rw [List.getD_eq_getElem?_getD]; cases g : (a :: all)[j]?; exacts [.head _, List.mem_of_getElem? g]
  · obtain ⟨j, m⟩ := List.getElem?_of_mem m
    exact ⟨j, (List.getElem?_eq_some_iff.1 m).1.le.trans few, fun k q a l i => by rw [e j k q l a i, List.getD_eq_getElem?_getD, m]; rfl⟩
/-- J reads the shared leaves, and holds of fewer readers. -/
def Reads (shared : Shapes) (J : Leaves (ZMod p) → (Leaves (ZMod p) → Prop) → Prop) : Prop :=
  ∀ σ τ M M', Inside shared σ τ → (∀ a, M' a → M a) → J σ M → J τ M'
/-- **The rule.** -/
def rollRule (n : ℕ) (own shared : Shapes) (J : Leaves (ZMod p) → (Leaves (ZMod p) → Prop) → Prop) : Props :=
  anyProps ((roll, rollShape n own) :: own ++ shared) fun σ => Listed n own (σ roll) σ ∧ J σ (Listed n own (σ roll))
variable {G : Ground p} {ρ : Coins (ZMod p)}
theorem rollRule_iff (r : Reads shared J) {now} : (rollRule n own shared J).Holds G σ ρ now ↔ Listed n own (σ roll) σ ∧ J σ (Listed n own (σ roll)) :=
  anyProps_iff fun _ _ h k => ⟨k.1.congr (h _ (.head _)) fun q m => h q (by simp [m]),
    r _ _ _ _ (fun q m => h q (by simp [m])) (fun _ a => a.congr (fun l i => (h _ (.head _) l i).symm) fun _ _ _ _ => rfl) k.2⟩
variable {cfg : Config}
structure Apart (cfg : Config) (own shared : Shapes) : Prop where
  (roll : roll ∉ cfg.own) (own : ∀ q ∈ own, q.1 ∈ cfg.own) (shared : ∀ q ∈ shared, q.1 ∉ cfg.own ∧ q.1 ≠ Roll.roll)
theorem rollRule_holds (r : Reads shared J) (a : Apart cfg own shared) {all now} (few : all.length ≤ n) (m : mine ∈ all)
    (e : τ roll = clip (rollShape n own) (rollOf own all)) (s : Inside shared σ τ) (h : J σ (∃ mine ∈ all, Inside own mine ·)) :
    (rollRule n own shared J).Holds G (withOwn cfg τ mine) ρ now := by
  have k {υ} := listed_rollOf (own := own) (σ := υ) few (List.ne_nil_of_mem m)
  rw [rollRule_iff r, withOwn, if_neg a.roll, e]
  exact ⟨k.2 ⟨mine, m, fun q u l _ => by simp [withOwn, a.own q u]⟩,
    r _ _ _ _ (fun q u l i => by simp [withOwn, (a.shared q u).1, s q u l i]) (fun _ => k.1) h⟩
theorem check_congr {c : Claim} (h : ∀ i ∈ ids c.terms, σ i = τ i) : c.check σ ρ = c.check τ ρ := by
  simp only [Claim.check, sumT_congr (σ := σ) (σ' := τ) (ρ := ρ) (ρ' := ρ) c.terms h (fun _ _ => rfl) fun _ _ _ _ => rfl]
/-- **The end of the schedule**: the list has the readers who accept. -/
theorem pick_roll (r : Reads shared J) (a : Apart cfg own shared) {clients : List _} {more : Props} {checks : List Claim} (few : clients.length ≤ n)
    (new : roll ∉ more.ids ∧ ∀ c ∈ checks, roll ∉ ids c.terms)
    (h : let passes mine := ∀ c ∈ checks, c.check (withOwn cfg σ mine) ρ; ∀ mine ∈ clients, passes mine →
      more.Holds G (withOwn cfg σ mine) 0 0 ∧ J σ (∃ mine ∈ clients, passes mine ∧ Inside own mine ·)) :
    ∃ x, let τ := update σ roll (clip (rollShape n own) x); ∀ mine ∈ clients, (∀ c ∈ checks, c.check (withOwn cfg τ mine) ρ) →
      (more.add (rollRule n own shared J)).Holds G (withOwn cfg τ mine) 0 0 := by
  let all := clients.filter fun mine => ∀ c ∈ checks, c.check (withOwn cfg σ mine) ρ
  refine ⟨rollOf own all, fun mine m c => ?_⟩
  have same {l : List ℕ} (k : roll ∉ l) (x) : ∀ i ∈ l, withOwn cfg (update σ roll x) mine i = withOwn cfg σ mine i := fun i b => by
    simp [withOwn, update_of_ne (show i ≠ roll by rintro rfl; exact k b)]
  replace c y u := (check_congr (same (new.2 y u) _)).symm.trans (c y u)
  exact Props.holds_add.2 ⟨(more.congr (same new.1 _)).2 (h mine m c).1, rollRule_holds r a ((List.length_filter_le ..).trans few)
    (List.mem_filter.2 ⟨m, decide_eq_true c⟩) (update_self ..) (fun q k l _ => by rw [update_of_ne (a.shared q k).2])
    (by simpa only [all, List.mem_filter, decide_eq_true_eq, and_assoc] using (h mine m c).2)⟩
end Readable.Roll
