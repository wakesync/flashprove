-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
Not claimed. FaceProof/Derived/Core.lean: programs with roots, inner nodes and leaves; hashed nodes act as fresh ones until an input of a node is met twice.
-/
import Face.DerivedSeeds
import HashCoreProof.ZK.Lazy

set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical

namespace VerifiableInference.Derived
open Prob HashCore.ZK
variable {C L α : Type}

inductive Pg (L α : Type) : Type
  | done (a : α)
  | query (x : BitString) (k : Digest → Pg L α)
  | sample (b : ℕ) (k : Fin (b + 1) → Pg L α)
  | root (k : Pg L α)
  | inner (u : SeedNode L) (k : Pg L α)
  | leaf (u : SeedNode L) (k : Digest → Pg L α)

def bitsOf (n r : ℕ) : BitString := (List.range n).map r.testBit

def Pg.ideal : Pg L α → ROA α
  | .done a => .done a
  | .query x k => .query x fun d => (k d).ideal
  | .sample b k => .sample b fun d => (k d).ideal
  | .root k | .inner _ k => k.ideal
  | .leaf _ k => draw Digest fun d => (k d).ideal

/-- A property of the questions and steps at every end. -/
def Pg.Ends (P : List BitString → List (SeedStep L) → Prop) : Pg L α → List BitString → List (SeedStep L) → Prop
  | .done _, xs, ns => P xs ns
  | .query x k, xs, ns => ∀ d, (k d).Ends P (x :: xs) ns
  | .sample _ k, xs, ns => ∀ d, (k d).Ends P xs ns
  | .root k, xs, ns => k.Ends P xs (.root :: ns)
  | .inner u k, xs, ns => k.Ends P xs (.inner u :: ns)
  | .leaf u k, xs, ns => ∀ d, (k d).Ends P xs (.leaf u :: ns)

def Clean (S xs : List BitString) : Prop := S.Nodup ∧ ∀ x ∈ xs, x ∉ S

variable (D : Derivation C)

def Pg.real : Pg D.Label α → List BitString → ROA α
  | .done a, _ => .done a
  | .query x k, W => .query x fun d => (k d).real W
  | .sample b k, W => .sample b fun d => (k d).real W
  | .root k, W => .sample (2 ^ D.rootBits - 1) fun r => k.real (W ++ [bitsOf D.rootBits r])
  | .inner u k, W => .query (D.inputAt W u) fun d => k.real (W ++ [List.ofFn d])
  | .leaf u k, W => .query (D.inputAt W u) fun d => (k d).real W

/-- Nodes are drawn; their inputs are listed, and the end says whether none was met twice. -/
def Pg.flag : Pg D.Label α → List BitString → List BitString → List BitString → ROA (α × Prop)
  | .done a, _, S, xs => .done (a, Clean S xs)
  | .query x k, W, S, xs => .query x fun d => (k d).flag W S (x :: xs)
  | .sample b k, W, S, xs => .sample b fun d => (k d).flag W S xs
  | .root k, W, S, xs => .sample (2 ^ D.rootBits - 1) fun r => k.flag (W ++ [bitsOf D.rootBits r]) S xs
  | .inner u k, W, S, xs => draw Digest fun d => k.flag (W ++ [List.ofFn d]) (D.inputAt W u :: S) xs
  | .leaf u k, W, S, xs => draw Digest fun d => (k d).flag W (D.inputAt W u :: S) xs

/-- The law of kept values and inputs after given steps. -/
def law : List (SeedStep D.Label) → PMF (List BitString × List BitString)
  | [] => PMF.pure ([], [])
  | .root :: ns => (law ns).bind fun z => (unif (Fin (2 ^ D.rootBits - 1 + 1))).map fun r : Fin _ => (z.1 ++ [bitsOf D.rootBits r.val], z.2)
  | .inner u :: ns => (law ns).bind fun z => (unif Digest).map fun d => (z.1 ++ [List.ofFn d], D.inputAt z.1 u :: z.2)
  | .leaf u :: ns => (law ns).map fun z => (z.1, D.inputAt z.1 u :: z.2)

theorem dirty_more {S xs : List BitString} (n : ¬ Clean S xs) (y : BitString) : ¬ Clean (y :: S) xs ∧ ¬ Clean S (y :: xs) :=
  ⟨fun c => n ⟨c.1.of_cons, fun x m i => c.2 x m (List.mem_cons_of_mem _ i)⟩, fun c => n ⟨c.1, fun x m => c.2 x (List.mem_cons_of_mem _ m)⟩⟩

theorem zero_bind {β γ : Type} (p : PMF β) {g : β → PMF γ} {E} (h : ∀ b, pr (g b) E = 0) : pr (p.bind g) E = 0 := by
  rw [pr_bind]; simp only [h, expect_zero]

theorem dirty (E : Set α) : ∀ (P : Pg D.Label α) W S xs T, ¬ Clean S xs → pr (lrun (P.flag D W S xs) T) {z | z.1 ∈ E ∧ z.2} = 0
  | .done _, _, _, _, _, n => (pr_pure ..).trans (if_neg fun h => n h.2)
  | .query x k, _, _, _, _, n => zero_bind _ fun _ => dirty E (k _) _ _ _ _ (dirty_more n x).2
  | .sample _ k, _, _, _, _, n => zero_bind _ fun _ => dirty E (k _) _ _ _ _ n
  | .root k, _, _, _, _, n => zero_bind _ fun _ => dirty E k _ _ _ _ n
  | .inner _ k, _, _, _, _, n => by rw [Pg.flag, lrun_draw]; exact zero_bind _ fun _ => dirty E k _ _ _ _ (dirty_more n _).1
  | .leaf _ k, _, _, _, _, n => by rw [Pg.flag, lrun_draw]; exact zero_bind _ fun _ => dirty E (k _) _ _ _ _ (dirty_more n _).1

theorem le_bind {β γ δ : Type} (p : PMF β) {g : β → PMF γ} {g' : β → PMF δ} {E E'} (h : ∀ b, pr (g b) E ≤ pr (g' b) E') : pr (p.bind g) E ≤ pr (p.bind g') E' := by
  rw [pr_bind, pr_bind]; exact expect_mono _ h

theorem lrun_miss {T : Ans} {x} (h : T x = none) (k : Digest → ROA α) : lrun (.query x k) T = (unif Digest).bind fun d => lrun (k d) (Function.update T x (some d)) := by
  rw [lrun, askL, h]; exact PMF.bind_map ..
theorem lrun_hit {T : Ans} {x d} (h : T x = some d) (k : Digest → ROA α) : lrun (.query x k) T = lrun (k d) T := by
  rw [lrun, askL, h]; exact PMF.pure_bind ..

/-- The tables agree off the nodes' inputs, and the first holds asked inputs alone. -/
def Agree (T T' : Ans) (S xs : List BitString) : Prop := (∀ x ∉ S, T' x = T x) ∧ ∀ x ∉ xs, T x = none

theorem Agree.node {T T' S xs y} (a : Agree T T' S xs) (c : Clean (y :: S) xs) : T' y = none ∧ ∀ d, Agree T (Function.update T' y d) (y :: S) xs :=
  ⟨(a.1 y (List.nodup_cons.1 c.1).1).trans (a.2 y fun m => c.2 y m List.mem_cons_self),
    fun _ => ⟨fun x n => (Function.update_of_ne (fun e => n (List.mem_cons.2 (.inl e))) _ _).trans (a.1 x fun m => n (List.mem_cons_of_mem _ m)), a.2⟩⟩

theorem untilMet (E : Set α) : ∀ (P : Pg D.Label α) W S xs T T', Agree T T' S xs → pr (lrun (P.flag D W S xs) T) {z | z.1 ∈ E ∧ z.2} ≤ pr (lrun (P.real D W) T') E
  | .done a, _, _, _, _, _, _ => by
    rw [Pg.flag, Pg.real, lrun, lrun, pr_pure, pr_pure]
    split_ifs with h h'
    exacts [le_rfl, (h' h.1).elim, zero_le, le_rfl]
  | .sample _ k, _, _, _, _, _, a => le_bind _ fun _ => untilMet E (k _) _ _ _ _ _ a
  | .root k, _, _, _, _, _, a => le_bind _ fun _ => untilMet E k _ _ _ _ _ a
  | .query x k, W, S, xs, T, T', a => by
    by_cases m : x ∈ S
    · exact (zero_bind _ fun _ => dirty D E (k _) _ _ _ _ fun c => c.2 x List.mem_cons_self m).trans_le zero_le
    rw [Pg.flag, Pg.real]
    cases h : T x with
    | none =>
      rw [lrun_miss h, lrun_miss ((a.1 x m).trans h)]
      refine le_bind _ fun d => untilMet E (k d) _ _ _ _ _ ⟨fun y n => ?_, fun y n => ?_⟩
      · by_cases e : y = x
        · rw [e, Function.update_self, Function.update_self]
        · rw [Function.update_of_ne e, Function.update_of_ne e, a.1 y n]
      · rw [Function.update_of_ne fun e => n (List.mem_cons.2 (.inl e)), a.2 y fun i => n (List.mem_cons_of_mem _ i)]
    | some d =>
      rw [lrun_hit h, lrun_hit ((a.1 x m).trans h)]
      exact untilMet E (k d) _ _ _ _ _ ⟨a.1, fun y n => a.2 y fun i => n (List.mem_cons_of_mem _ i)⟩
  | .inner u k, W, S, xs, T, T', a => by
    rw [Pg.flag, Pg.real, lrun_draw]
    by_cases c : Clean (D.inputAt W u :: S) xs
    · rw [lrun_miss (a.node c).1]
      exact le_bind _ fun d => untilMet E k _ _ _ _ _ ((a.node c).2 _)
    · exact (zero_bind _ fun _ => dirty D E k _ _ _ _ c).trans_le zero_le
  | .leaf u k, W, S, xs, T, T', a => by
    rw [Pg.flag, Pg.real, lrun_draw]
    by_cases c : Clean (D.inputAt W u :: S) xs
    · rw [lrun_miss (a.node c).1]
      exact le_bind _ fun d => untilMet E (k d) _ _ _ _ _ ((a.node c).2 _)
    · exact (zero_bind _ fun _ => dirty D E (k _) _ _ _ _ c).trans_le zero_le

theorem flag_fst : ∀ (P : Pg D.Label α) W S xs T, (lrun (P.flag D W S xs) T).map Prod.fst = lrun P.ideal T
  | .done _, _, _, _, _ => PMF.pure_map ..
  | .query _ k, _, _, _, _ => (PMF.map_bind ..).trans (congrArg _ (funext fun _ => flag_fst (k _) _ _ _ _))
  | .sample _ k, _, _, _, _ => (PMF.map_bind ..).trans (congrArg _ (funext fun _ => flag_fst (k _) _ _ _ _))
  | .root k, _, _, _, _ => (PMF.map_bind ..).trans ((congrArg _ (funext fun _ => flag_fst k _ _ _ _)).trans (PMF.bind_const ..))
  | .inner _ k, _, _, _, _ => by
    rw [Pg.flag, lrun_draw]
    exact (PMF.map_bind ..).trans ((congrArg _ (funext fun _ => flag_fst k _ _ _ _)).trans (PMF.bind_const ..))
  | .leaf _ k, _, _, _, _ => by
    rw [Pg.flag, Pg.ideal, lrun_draw, lrun_draw]
    exact (PMF.map_bind ..).trans (congrArg _ (funext fun _ => flag_fst (k _) _ _ _ _))

theorem met_le {ε : ℝ≥0∞} : ∀ (P : Pg D.Label α) xs ns T, P.Ends (fun xs ns => pr (law D ns) {z | ¬ Clean z.2 xs} ≤ ε) xs ns →
    pr ((law D ns).bind fun z => lrun (P.flag D z.1 z.2 xs) T) {z | ¬ z.2} ≤ ε
  | .done a, xs, ns, _, e => (pr_map (law D ns) (fun z => (a, Clean z.2 xs)) _).trans_le e
  | .query _ k, _, _, _, e => by
    simp only [Pg.flag, lrun]
    rw [PMF.bind_comm]
    exact pr_bind_le_of_forall _ _ _ fun _ _ => met_le (k _) _ _ _ (e _)
  | .sample _ k, _, _, _, e => by
    simp only [Pg.flag, lrun]
    rw [PMF.bind_comm]
    exact pr_bind_le_of_forall _ _ _ fun _ _ => met_le (k _) _ _ _ (e _)
  | .root k, _, _, T, e => by
    have h := met_le k _ _ T e
    simp only [law, PMF.bind_bind, PMF.bind_map, Function.comp_def] at h
    exact h
  | .inner _ k, _, _, T, e => by
    have h := met_le k _ _ T e
    simp only [law, PMF.bind_bind, PMF.bind_map, Function.comp_def] at h
    simp only [Pg.flag, lrun_draw]
    exact h
  | .leaf _ k, _, _, T, e => by
    simp only [Pg.flag, lrun_draw]
    rw [PMF.bind_comm]
    refine pr_bind_le_of_forall _ _ _ fun d _ => ?_
    have h := met_le (k d) _ _ T (e d)
    simp only [law, PMF.bind_map, Function.comp_def] at h
    exact h

/-- **Hashed nodes against drawn ones.** -/
theorem ideal_le {ε : ℝ≥0∞} (P : Pg D.Label α) (e : P.Ends (fun xs ns => pr (law D ns) {z | ¬ Clean z.2 xs} ≤ ε) [] []) (E : Set α) :
    pr (lrun P.ideal fun _ => none) E ≤ pr (lrun (P.real D []) fun _ => none) E + ε := by
  have h := met_le D P [] [] (fun _ => none) e
  rw [law, PMF.pure_bind] at h
  rw [← flag_fst D P [] [] [], pr_map]
  refine (pr_le_add _ fun z m => ?_).trans (add_le_add (untilMet D E P [] [] [] _ _ ⟨fun _ _ => rfl, fun _ _ => rfl⟩) h)
  by_cases c : z.2
  exacts [.inl ⟨m, c⟩, .inr c]

theorem distance_le {p q : PMF α} {ε : ℝ≥0∞} (h : ∀ E, pr p E ≤ pr q E + ε) : statisticalDistance (pr q) (pr p) ≤ ε := by
  refine iSup_le fun E => max_le (tsub_le_iff_left.2 ?_) (tsub_le_iff_left.2 (h E))
  refine (ENNReal.add_le_add_iff_right (pr_ne_top q Eᶜ)).1 ?_
  rw [pr_add_compl, ← pr_add_compl p E, add_assoc, add_comm ε]
  exact add_le_add le_rfl (h _)

end VerifiableInference.Derived
