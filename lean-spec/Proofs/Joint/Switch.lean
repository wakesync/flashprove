-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Earlier.Together
import Proofs.Joint.Turns

/-! Services of the implementation that pass each turn to one of several, against the page's Service.together. -/

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Proofs.Joint
open Statements Proofs.Prover
open FlashProve.Compiler.Joint (ownFace Who who)
open VerifiableInference (RandomizedOracleAlgorithm)

section
variable {ι : Type} [DecidableEq ι] {Mode' B : Type} {M F : ι → Type}

/-- S passes the turns put i m to N i, and their bit checks. -/
structure Switch (S : Src Mode' B) (N : ∀ i, Src (M i) (F i)) (put : ∀ i, M i → Mode')
    (Inv : S.State → (∀ i, (N i).State) → List ι → Prop) : Prop where
  batch : ∀ s σ log, Inv s σ log → ∀ i, ∃ next : (N i).State → S.State, (∀ t, Inv (next t) (Function.update σ i t) (log ++ [i])) ∧
    ∀ m l h, (S.batch s (put i m) l).run h = (((N i).batch (σ i) m l).run h).map fun y => (y.1, y.2.1, next y.2.2)
  part : ∀ s σ before i after e, Inv s σ (before ++ i :: after) → (N i).part (σ i) (before.count i) () = .done (e, σ i) →
    S.part s before.length () = .done (e, s)

omit [DecidableEq ι] in
theorem at_length (before : List ι) (i after) : (before ++ i :: after)[before.length]? = some i := by simp

variable {P : ι → HolographicProtocol} {S : Src Mode' B} {N : ∀ i, Src (M i) (F i)} {put : ∀ i, M i → Mode'} {Inv}

theorem Switch.comap (k : Switch S N put Inv) {κ : Type} [DecidableEq κ] {f : κ → ι} (inj : f.Injective) :
    Switch S (fun i => N (f i)) (fun i => put (f i)) fun s σ log => ∃ all, Inv s all (log.map f) ∧ (fun i => all (f i)) = σ where
  batch := by
    rintro s _ log ⟨σ, inv, rfl⟩ i
    obtain ⟨next, kept, e⟩ := k.batch _ _ _ inv (f i)
    exact ⟨next, fun t => ⟨_, by simpa using kept t, Function.update_comp_eq_of_injective' σ inj i t⟩, e⟩
  part := by
    rintro s _ before i after y ⟨σ, inv, rfl⟩ v
    rw [List.map_append] at inv
    simpa using k.part _ _ _ _ _ y inv (by rwa [List.count_map_of_injective _ _ inj])

def Turns.all (τ : ∀ i, Turns (Option (P i).BatchLayout) (M i)) (put : ∀ i, M i → Mode') : Turns (jointInterface P).Mode Mode' :=
  ⟨fun m => put m.1 ((τ m.1).mode m.2), fun m => (τ m.1).slots m.2⟩

def Now.all (ν : ∀ i, Now (Option (P i).BatchLayout) (M i)) (put : ∀ i, M i → Mode') : Now (jointInterface P).Mode Mode' :=
  ⟨fun m => (ν m.1).setup m.2, fun m => put m.1 ((ν m.1).mode m.2), fun m => (ν m.1).file m.2⟩

/-- The turns of one service. -/
def turnsOf {X : ι → Type} {Y : Type} (i : ι) (log : List ((Σ i, X i) × Y)) : List (X i × Y) :=
  log.filterMap fun m => if h : m.1.1 = i then some (h ▸ m.1.2, m.2) else none

variable {X : ι → Type} {Y : Type}
theorem turnsOf_append (i) (a b : List ((Σ i, X i) × Y)) : turnsOf i (a ++ b) = turnsOf i a ++ turnsOf i b := List.filterMap_append ..
theorem turnsOf_self (i m y) (b : List ((Σ i, X i) × Y)) : turnsOf i ((⟨i, m⟩, y) :: b) = (m, y) :: turnsOf i b := by simp [turnsOf]
theorem turnsOf_other {i j} (ne : j ≠ i) (m y) (b : List ((Σ i, X i) × Y)) : turnsOf i ((⟨j, m⟩, y) :: b) = turnsOf i b := by simp [turnsOf, ne]
theorem turnsOf_length (i) : ∀ log : List ((Σ i, X i) × Y), (turnsOf i log).length = (log.map (·.1.1)).count i
  | [] => rfl
  | (⟨j, m⟩, y) :: log => by
    by_cases e : j = i
    · subst e; simp [turnsOf_self, turnsOf_length j log]
    · simp [turnsOf_other e, turnsOf_length i log, e]

theorem Switch.sims (k : Switch S N put Inv) {A : Type} {Z : ∀ i, Service (P i).interface.withRenewals} {first}
    {start : RandomizedAlgorithm (Commitment × A × (Service.together Z first).State)}
    {slots : ∀ i, Option (P i).BatchLayout → Option ℕ} {score : ι → ClientRequest → Option ℕ} {admits : (jointInterface P).Mode → _} {h}
    {ν : ∀ i, Now (Option (P i).BatchLayout) (M i)} {a σ s}
    (each : ∀ i, Sims (fun _ => score i) (A := ProofStrings) (Z i) (N i) (fun m => admits ⟨i, m⟩) h (slots i) (ν i) (a i) (σ i)) (inv : Inv s σ []) :
    Sims (fun m => score m.1) (A := A) ⟨_, start, (Service.together Z first).batch, (Service.together Z first).ask⟩ S admits h
      (fun m => slots m.1 m.2) (.all ν put) (a, []) s := by
  choose R sim begun using each
  refine ⟨fun log a s => a.2 = log.map (·.1.1) ∧ ∃ σ, Inv s σ a.2 ∧ ∀ i, R i (turnsOf i log) (a.1 i) (σ i), ⟨?_, ?_⟩, rfl, σ, inv, begun⟩
  · rintro log ⟨a, _⟩ s ⟨i, m⟩ l ⟨⟨⟩, σ, inv, rel⟩ admitted
    obtain ⟨next, kept, e⟩ := k.batch _ _ _ inv i
    erw [e, RandomizedAlgorithm.run_bind]
    refine ((sim i).batch _ _ _ m l (rel i) admitted).bind fun y _ y' _ ⟨file, packages, r⟩ =>
      Coupled.pure ⟨file, packages, by simp, _, kept y'.2.2, fun j => ?_⟩
    rw [turnsOf_append]
    by_cases e : j = i
    · subst e; dsimp only; erw [Function.update_self, Function.update_self, turnsOf_self]; exact r
    · dsimp only; erw [Function.update_of_ne e, Function.update_of_ne e, turnsOf_other (Ne.symm e), List.append_nil]; exact rel j
  · rintro before ⟨i, m⟩ z after ⟨a, _⟩ s ⟨⟨⟩, σ, inv, rel⟩
    have r := rel i
    rw [turnsOf_append, turnsOf_self] at r
    obtain ⟨e, u, v⟩ := (sim i).bitCheck _ _ _ _ _ _ r
    rw [turnsOf_length] at u v
    simp only [List.map_append, List.map_cons] at inv ⊢
    rw [← List.length_map (f := (·.1.1)) («as» := before)]
    refine ⟨e, ?_, k.part _ _ _ _ _ _ inv v⟩
    simp only [Service.together, at_length, List.take_left']
    dsimp only at u
    erw [u]
    exact congrArg (fun x => RandomizedAlgorithm.done (_, x, _)) (Function.update_eq_self ..)
end

section
variable {ι : Type} [DecidableEq ι] {n : ℕ} {M : Fin n → Type} {F B : Type}

theorem update_comp {X : Fin n → Type} {e : ι → Fin n} (inj : e.Injective) (σ : ∀ k, X k) (i t) :
    (fun j => Function.update σ (e i) t (e j)) = Function.update (fun j => σ (e j)) i t := Function.update_comp_eq_of_injective' σ inj i t

/-- The implementation's Service.all, with any start. -/
theorem switch_all (N : ∀ k, Src (M k) F) {e : ι → Fin n} (inj : e.Injective) (start) :
    let S := VerifiableInference.Service.all (I := ownFace Unit F ℕ) N
    Switch (B := B) (Mode' := Σ k, M k) ⟨S.State, start, S.batch, S.part⟩ (fun i => N (e i)) (fun i m => ⟨e i, m⟩)
      fun s σ log => (fun i => s.1 (e i)) = σ ∧ s.2 = log.map e where
  batch := by
    rintro ⟨s, _⟩ _ log ⟨rfl, ⟨⟩⟩ i
    exact ⟨fun t => (Function.update s (e i) t, log.map e ++ [e i]), fun t => ⟨update_comp inj .., by simp⟩, fun m l h => run_bind' ..⟩
  part := by
    rintro ⟨s, _⟩ _ before i after y ⟨rfl, ⟨⟩⟩ v
    simp only [VerifiableInference.Service.all, List.map_append, List.map_cons]
    rw [← List.length_map (f := e) («as» := before), at_length, List.take_left' rfl]
    dsimp only [Option.elim] at v ⊢
    erw [List.count_map_of_injective _ _ inj, v]
    exact congrArg (fun x => RandomizedOracleAlgorithm.done (_, x, _)) (Function.update_eq_self ..)

variable {Mode' : Type} {X G : ι → Type} {S : Src Mode' B} {N : ∀ i, Src (X i) (G i)} {put Inv} (O : ∀ j, Src (Option (M j)) (List SrcFiles))

def seatOf : ι ⊕ Fin n → Fin (n + 2) := Sum.elim (fun _ => 0) fun j => j.succ.succ

theorem count_first : ∀ l : List (ι ⊕ Fin n), (l.map seatOf).count 0 = (l.filterMap Sum.getLeft?).length
  | [] => rfl
  | .inl _ :: l => by simp [← count_first l, seatOf]
  | .inr _ :: l => by simp [List.filterMap_cons, ← count_first l, seatOf, Fin.succ_ne_zero]

theorem count_left [BEq (ι ⊕ Fin n)] [LawfulBEq (ι ⊕ Fin n)] (i) : ∀ l : List (ι ⊕ Fin n), l.count (.inl i) = (l.filterMap Sum.getLeft?).count i
  | [] => rfl
  | .inl _ :: l | .inr _ :: l => by simp [List.filterMap_cons, List.count_cons, count_left i l]

theorem count_other [BEq (ι ⊕ Fin n)] [LawfulBEq (ι ⊕ Fin n)] (j) : ∀ l : List (ι ⊕ Fin n), (l.map seatOf).count j.succ.succ = l.count (.inr j)
  | [] => rfl
  | .inl _ :: l | .inr _ :: l => by simp [List.count_cons, ← count_other j l, seatOf, (Fin.succ_ne_zero _).symm]

variable (X M) in
abbrev sumMode : ι ⊕ Fin n → Type | .inl i => X i | .inr j => Option (M j)
variable (G) in
abbrev sumFiles : ι ⊕ Fin n → Type | .inl i => G i | .inr _ => List SrcFiles
variable (N) in
abbrev sumService : ∀ i, Src (sumMode M X i) (sumFiles G i) | .inl i => N i | .inr j => O j
variable (put : ∀ i, X i → Mode') in
abbrev courtPut (Note : Type) : ∀ i, sumMode M X i → Σ k : Fin (n + 2), (who k).Turn Mode' Note M
  | .inl i, m => ⟨0, put i m⟩
  | .inr j, m => ⟨j.succ.succ, m⟩

/-- The implementation's court. -/
theorem Switch.court (k : Switch S N put Inv) (Note : Type) {r} (K : Fin r → FlashProve.Compiler.Star.Stock) (lines) :
    Switch (FlashProve.Compiler.Joint.court Note K (FlashProve.Compiler.Joint.member (Other := M) Note S O) lines) (sumService N O) (courtPut put Note)
      fun s σ log => Inv (s.1 0) (fun i => σ (.inl i)) (log.filterMap Sum.getLeft?) ∧ (∀ j : Fin n, s.1 j.succ.succ = σ (.inr j)) ∧ s.2 = log.map seatOf where
  batch := by
    rintro ⟨s, _⟩ σ log ⟨inv, others, ⟨⟩⟩ (i | j)
    · obtain ⟨next, kept, e⟩ := k.batch _ _ _ inv i
      refine ⟨fun t => (Function.update s 0 (next t), log.map seatOf ++ [0]), fun t => ⟨?_, fun j => ?_, by simp [seatOf]⟩, fun m l h => ?_⟩
      · dsimp only
        erw [Function.update_self, Function.update_comp_eq_of_injective' σ Sum.inl_injective, List.filterMap_append]
        exact kept t
      · dsimp only
        erw [Function.update_of_ne (Fin.succ_ne_zero _), Function.update_of_ne Sum.inr_ne_inl]
        exact others j
      · refine (run_bind' ..).trans ?_
        erw [e, PMF.bind_map]; rfl
    · refine ⟨fun t => (Function.update s j.succ.succ t, log.map seatOf ++ [j.succ.succ]), fun t => ⟨?_, fun j' => ?_, by simp [seatOf]⟩, fun m l h => ?_⟩
      · dsimp only
        erw [Function.update_of_ne (Fin.succ_ne_zero _).symm, List.filterMap_append, List.append_nil]
        simp only [Function.update_of_ne Sum.inl_ne_inr]
        exact inv
      · dsimp only
        by_cases e : j' = j
        · subst e; erw [Function.update_self, Function.update_self]
        · erw [Function.update_of_ne (by simpa using e), Function.update_of_ne (by simpa using e)]; exact others j'
      · rw [← others j]; exact run_bind' ..
  part := by
    rintro ⟨s, _⟩ σ before i after y ⟨inv, others, ⟨⟩⟩ v
    simp only [FlashProve.Compiler.Joint.court, VerifiableInference.Service.also, VerifiableInference.Service.all, List.map_append, List.map_cons]
    rw [← List.length_map (f := seatOf) («as» := before), at_length, List.take_left' rfl]
    suffices e : (FlashProve.Compiler.Joint.member (Other := M) Note S O (who (seatOf i))).part (s (seatOf i)) ((before.map seatOf).count (seatOf i)) () = .done (y, s (seatOf i)) by
      dsimp only [Option.elim]
      erw [e]
      exact congrArg (fun x => RandomizedOracleAlgorithm.done (_, x, _)) (Function.update_eq_self ..)
    obtain i | j := i
    · rw [List.filterMap_append] at inv
      rw [@count_left _ _ _ instBEqOfDecidableEq] at v
      erw [count_first]
      exact k.part _ _ _ _ _ _ inv v
    · rw [← @count_other _ _ _ instBEqOfDecidableEq, ← others j] at v
      exact v
end
end Proofs.Joint
