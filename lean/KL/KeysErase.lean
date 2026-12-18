-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/KeysErase.lean: a prover without the openings of one given tree. -/
import KL.Keys
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.ambiguousOpen false
noncomputable section
open scoped ENNReal Classical
namespace FlashProve.Compiler.Keys
open VerifiableInference Ride Counted Star Kits
attribute [-simp] evaluate_hash
variable {α : Type} (g : ℕ)
def eraseMove : Move ℕ → Move ℕ
  | .answer names places marked found => .answer (names.filter (· ≠ g)) places marked (((names.zip found).filter (·.1 ≠ g)).map (·.2))
  | m => m
/-- Both lists hold g, and agree at all other names. -/
def Alike {β : Type} (a b : List (ℕ × β)) : Prop := ((a.lookup g).isSome ∧ (b.lookup g).isSome) ∧ ∀ n ≠ g, a.lookup n = b.lookup n
variable {g}
theorem Alike.cons {β : Type} {a b : List (ℕ × β)} (k : Alike g a b) (x) : Alike g (x :: a) (x :: b) := by
  obtain ⟨y, x⟩ := x
  refine ⟨?_, fun n ne => by simp only [List.lookup_cons, k.2 n ne]⟩
  simp only [List.lookup_cons]; cases g == y; exacts [k.1, ⟨rfl, rfl⟩]
theorem Alike.fresh {β : Type} {a b : List (ℕ × β)} (k : Alike g a b) {n} (new : a.lookup n = none) : n ≠ g ∧ b.lookup n = none :=
  have ne : n ≠ g := fun e => by have := k.1.1; rw [← e, new] at this; cases this
  ⟨ne, (k.2 n ne).symm.trans new⟩
theorem Alike.shapes {a b : Oracles ℕ} (k : Alike g a b) : Alike g (a.map fun o => (o.1, o.2.1)) (b.map fun o => (o.1, o.2.1)) := by
  simp only [Alike, lookup_shape, Option.isSome_map]; exact ⟨k.1, fun n ne => by rw [k.2 n ne]⟩
theorem erase_dropped (s : Strategy ℕ (α × Bool)) : (erase g s).dropped = s.dropped := by
  induction s <;> simp only [erase, Strategy.dropped, *]
theorem erase_sends (s : Strategy ℕ α) : ∀ shapes, (erase g s).Sends shapes ↔ s.Sends shapes := by
  induction s <;> intro σ <;> simp only [erase, Strategy.Sends, *]
theorem erase_aside (s : Strategy ℕ α) : Aside (erase g s) ↔ Aside s := by
  induction s <;> simp only [erase, Aside, *]
theorem erase_regular (s : Strategy ℕ α) : ∀ a b taken, Alike g a b → s.Regular a taken → (erase g s).Regular b taken := by
  induction s with
  | done => exact fun _ _ _ _ _ => trivial
  | message _ _ ih => exact fun _ _ _ => ih _ _ _
  | oracle _ _ _ _ ih => exact fun _ _ _ k r => ⟨(k.fresh r.1).2, r.2.1, ih _ _ _ (k.cons _) r.2.2⟩
  | coins _ _ ih => exact fun _ _ _ k r => ⟨r.1, fun v c => ih v _ _ _ k (r.2 v c)⟩
  | draw _ _ ih => exact fun _ _ _ k r => ⟨r.1, r.2.1, fun v c => ih v _ _ _ k (r.2.2 v c)⟩
  | answer _ _ _ _ ih => exact fun _ _ _ k r => ⟨fun n m => let ⟨m, ne⟩ := List.mem_filter.1 m; k.2 n (of_decide_eq_true ne) ▸ r.1 n m, ih _ _ _ k r.2⟩
  | work _ _ ih => exact fun _ _ _ k r => ⟨r.1, ih _ _ _ _ k r.2⟩
theorem erase_few (s : Strategy ℕ α) : ∀ t trees file trees' file' q, Few (s.run t trees file) q Any → Few ((erase g s).run t trees' file') q Any := by
  induction s with
  | done => exact fun _ _ _ _ _ _ _ => done trivial
  | message _ _ ih => exact fun _ _ _ _ _ _ => ih _ _ _ _ _ _
  | oracle _ _ _ _ ih => exact fun _ _ _ _ _ => few_other (fun _ => few_other (fun _ => ih _ _ _ _ _) _) _
  | coins _ _ ih => exact fun _ _ _ _ _ => few_other (fun _ => few_other (fun _ => ih _ _ _ _ _ _) _) _
  | draw _ _ ih | work _ _ ih => exact fun _ _ _ _ _ => few_other (fun _ => few_other (fun _ => few_other (fun _ => ih _ _ _ _ _ _) _) _) _
  | answer _ _ _ _ ih => exact fun _ _ _ _ _ => few_other (fun _ => ih _ _ _ _ _) _
theorem erase_states : ∀ (l : List (Move ℕ)) p, states (l.map (eraseMove g)) p = states l p
  | [], _ => rfl
  | m :: l, p => by rcases m with _ | _ | _ | _ | ⟨_, _, _ | _, _⟩ | _ <;> simp only [List.map_cons, eraseMove, states, erase_states l]
theorem erase_opened {n} (ne : n ≠ g) (l : List (Move ℕ)) : opened (l.map (eraseMove g)) n = opened l n := by
  unfold opened; rw [List.flatMap_map]; congr 2; funext m; cases m <;> simp [eraseMove, ne]
theorem filter_found {β γ : Type} {a b : ℕ → Option β} (f : β → γ) (same : ∀ n ≠ g, a n = b n) : ∀ names : List ℕ, (∀ n ∈ names, (a n).isSome) →
    ((names.filter (· ≠ g)).filterMap b).map f = ((names.zip ((names.filterMap a).map f)).filter (·.1 ≠ g)).map (·.2)
  | [], _ => rfl
  | n :: names, all => by
    obtain ⟨o, e⟩ := Option.isSome_iff_exists.1 (all n (.head _))
    have ih := filter_found f same names fun n m => all n (.tail _ m)
    by_cases c : n = g
    · subst c; simpa [e] using ih
    · simpa [e, c, ← same n c] using ih
theorem erase_play (τ) {given given' : Oracles ℕ} (k : Alike g given given') (s : Strategy ℕ α) : ∀ moves sent taken, s.Regular ((sent.reverse ++ given).map fun o => (o.1, o.2.1)) taken → (∀ o ∈ sent, o.1 ≠ g) →
    let play := s.play τ given moves sent
    (erase g s).play τ given' (moves.map (eraseMove g)) sent = ⟨play.moves.map (eraseMove g), play.result, play.sent⟩ ∧ ∀ o ∈ play.sent, o.1 ≠ g := by
  have values moves c : Strategy.play.values τ (List.map (eraseMove g) moves) c = Strategy.play.values τ moves c := by
    unfold Strategy.play.values; rw [List.countP_map]; exact congrArg (fun n => (List.range c).map fun i => digestBytes (τ n i)) (List.countP_congr fun m _ => by cases m <;> exact .rfl)
  have coins (moves : List (Move ℕ)) c : Coins c (Strategy.play.values τ moves c) := ⟨by simp [Strategy.play.values], List.forall_mem_map.2 fun _ _ => length_digestBytes _⟩
  induction s with
  | done => exact fun _ _ _ _ o => ⟨rfl, o⟩
  | message m _ ih => intro moves sent _ r o; have := ih (moves ++ [.message m]) sent _ r o; rwa [List.map_append] at this
  | work m _ ih => intro moves sent _ r o; have := ih true (moves ++ [.work m]) sent _ r.2 o; rwa [List.map_append] at this
  | coins m _ ih => intro moves sent _ r o; have := ih _ (moves ++ [.coins m]) sent _ (r.2 _ (coins moves m)) o; rw [List.map_append] at this; simp only [erase, Strategy.play, values]; exact this
  | draw m _ ih => intro moves sent _ r o; have := ih _ (moves ++ [.draw m]) sent _ (r.2.2 _ (coins moves m.length)) o; rw [List.map_append] at this; simp only [erase, Strategy.play, values]; exact this
  | oracle n shape leaves _ ih =>
    intro moves sent _ r o
    have ne : n ≠ g := fun e => by
      have := r.1; rw [e, lookup_shape, List.lookup_append, Option.map_eq_none_iff, Option.or_eq_none_iff] at this
      have z := k.1.1; rw [this.2] at z; cases z
    have := ih (moves ++ [.oracle n shape]) (sent ++ [(n, shape, leaves)]) 0 (by simpa using r.2.2) (List.forall_mem_append.2 ⟨o, List.forall_mem_singleton.2 ne⟩)
    rwa [List.map_append] at this
  | answer names places marked _ ih =>
    intro moves sent _ r o
    have := ih (moves ++ [.answer names places marked ((names.filterMap ((sent.reverse ++ given).lookup ·)).map fun oracle => places.map fun place => (oracle.2 place).2)]) sent _ r.2 o
    rw [List.map_append] at this
    simp only [erase, Strategy.play]
    rw [filter_found (a := ((sent.reverse ++ given).lookup ·)) _ (fun n ne => by simp only [List.lookup_append, k.2 n ne]) names fun n m => ?_]; · exact this
    obtain ⟨_, e, -⟩ := r.1 n m
    rw [lookup_shape] at e; exact Option.isSome_map.symm.trans (congrArg Option.isSome e)
theorem erase_small {attempts : Attempts ℕ α} {given given' sizes} (k : Alike g given given') (small : attempts.Small given sizes) :
    Attempts.Small (fun second => ((attempts second).1, erase g (attempts second).2)) given' sizes :=
  ⟨small.1, erase_regular _ _ _ _ k.shapes small.2.1, fun τ => by
    have := (erase_play τ k (attempts false).2 [] [] 0 small.2.1 nofun).1
    dsimp only; erw [this]; simpa only [List.length_map, erase_states] using small.2.2 τ⟩
end FlashProve.Compiler.Keys
