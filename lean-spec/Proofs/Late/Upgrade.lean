-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Late.Bridge

/-! Marks of batches, for late corruptions. -/

set_option exponentiation.threshold 400
noncomputable section
open scoped ENNReal Classical
namespace Proofs.Late
open Statements Proofs.Wrapper
open FlashProve (Posting.Tree)
open FlashProve.Compiler (Ride.assoc)
open FlashProve.Compiler.Later (asking opens package look part_some batch_eq)
variable {I : Interface} [Inhabited I.Package] {M A B C Out : Type}

def only (b : Batch M) (i : ℕ) : Batch M := ⟨b.mode, b.members.mapIdx fun j m => (m.1, j = i)⟩
def srcB (b : Batch M) : VerifiableInference.Batch M := ⟨b.mode, b.members.map fun m => (srcRequest m.1, m.2)⟩
def marks (b : Batch M) := b.members.zipIdx.filter (·.1.2)

theorem corrupted_marks (b : Batch M) : b.corrupted = (marks b).map (·.1.1) := by
  conv_lhs => rw [Batch.corrupted, ← List.zipIdx_map_fst 0 b.members, List.filter_map, List.map_map]
  rfl

theorem only_requests (b : Batch M) (i) : (only b i).members.map (·.1) = b.members.map (·.1) :=
  List.ext_getElem (by simp [only]) (by simp [only])

theorem marks_at {b b' : Batch M} (e : b'.members.map (·.1) = b.members.map (·.1)) {m} (u : m ∈ marks b') :
    ∃ flag, b.members[m.2]? = some (m.1.1, flag) := by
  have := congrArg (·[m.2]?) e
  simp only [List.getElem?_map, List.mem_zipIdx_iff_getElem?.1 (List.mem_filter.1 u).1, Option.map_some] at this
  simpa using this.symm

theorem marks_only {b : Batch M} {i m} (u : m ∈ marks (only b i)) : m.2 = i := by
  obtain ⟨a, c⟩ := List.mem_filter.1 u
  have := List.mem_zipIdx_iff_getElem?.1 a
  simp only [only, List.getElem?_mapIdx, Option.map_eq_some_iff] at this
  obtain ⟨_, -, e⟩ := this
  simpa [← e] using c

theorem marks_le (b : Batch M) : ((marks b).map (·.2)).length ≤ (b.members.map (·.1)).length := by
  rw [List.length_map, List.length_map]; exact (List.length_filter_le ..).trans List.length_zipIdx.le

theorem srcB_requests (b : Batch M) : ((srcB b).members.map (·.1)).map pageRequest = b.members.map (·.1) := by simp [srcB]

theorem asking_ok {P log k l q p s} (lt : k < s) : ∀ (x) (f : _ → Posting.Tree (srcI I).later Out), (∀ y, Ok P log (f y) l q p s) →
    Ok P log (asking k x f) l q (p + x.length) s
  | [], _, u => u _
  | _ :: x, _, u => ⟨Nat.succ_pos _, lt, fun _ => asking_ok lt x _ fun _ => u _⟩

def heldOf (x : Batch I.Mode × (ℕ → I.Package)) : List (VerifiableInference.ClientRequest × I.Package) :=
  ((srcB x.1).members.map (·.1)).zipIdx.map fun r => (r.1, x.2 r.2)

theorem asking_real (T : VerifiableInference.Service (srcI I)) {l : List (Batch I.Mode × (ℕ → I.Package))} {j x} (e : l[j]? = some x) {b : Batch I.Mode}
    (same : b.members.map (·.1) = x.1.members.map (·.1)) (n σ) (f : _ → Posting.Tree (srcI I).later Out) :
    (asking j ((marks b).map (·.2)) f).out T.later.world n (σ, l.map heldOf) = (f ((marks b).map fun m => x.2 m.2)).out T.later.world n (σ, l.map heldOf) := by
  have all := fun m => marks_at (m := m) same
  generalize marks b = y at all
  induction y generalizing f with
  | nil => rfl
  | cons m y ih =>
    obtain ⟨_, u⟩ := all m (.head _)
    have : package (I := srcI I) ((look (I := srcI I) (l.map heldOf) (j, m.2)).map .inr) = x.2 m.2 := by simp [look, package, e, heldOf, srcB, u]
    rw [List.map_cons, List.map_cons, ← this]
    exact ih _ fun _ a => all _ (.tail _ a)

omit [Inhabited I.Package] in
/-- The leak tells something of each corrupted request with its position, and a bit check's part doesn't depend on who is corrupted. -/
def Splits (leak : Batch M → PMF (A × B)) (admits : M → List ClientRequest → Prop) (tell : M → List (C × ℕ) → A) (dec : A → List (C × ℕ)) : Prop :=
  ∃ (own : M → List ClientRequest → ClientRequest → C) (aud : M → List ClientRequest → B), ∀ b : Batch M, admits b.mode (b.members.map (·.1)) →
    let L := (marks b).map fun m => (own b.mode (b.members.map (·.1)) m.1.1, m.2)
    b.members.length ≤ 2 ^ 32 ∧ leak b = PMF.pure (tell b.mode L, aud b.mode (b.members.map (·.1))) ∧ dec (tell b.mode L) = L

omit [Inhabited I.Package] in
theorem _root_.Statements.LateZeroKnowledgeBy.mono {S : LateSimulator I A B} {Z leak limits ε ε'} (h : LateZeroKnowledgeBy S Z leak limits ε) (le : ε ≤ ε') :
    LateZeroKnowledgeBy S Z leak limits ε' := fun k a turns run few => (h k a turns run few).imp_left (·.trans le)

end Proofs.Late
