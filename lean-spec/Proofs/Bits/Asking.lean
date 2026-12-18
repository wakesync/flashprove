-- Copyright 2026 Anthropic PBC. Cf. VCV-io (Copyright (c) 2026 Quang Dao; Apache-2.0) for a part.
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Bits.Defs

/-! A tree that asks for the slots of the corrupted requests that are taken. -/

noncomputable section
open scoped ENNReal Classical
namespace Proofs.Bits
open Statements Proofs.Late Proofs.Wrapper
open FlashProve (Posting.Tree)
open FlashProve.Compiler.Later (part_some)

section
variable {J : VerifiableInference.Interface} {Out A B C σ : Type} (inj : ℕ → J.Ask) (prj : Option J.Part → Option Bytes)

def slots (k : ℕ) : List (Option ℕ) → (List (Option Bytes) → Posting.Tree J Out) → Posting.Tree J Out
  | [], f => f []
  | none :: l, f => slots k l fun y => f (none :: y)
  | some i :: l, f => .askPart k (inj i) fun p => slots k l fun y => f (prj p :: y)

def reveal (part : σ → ℕ → C → PMF (Option J.Part × σ)) : List (Option ℕ × C) → σ → PMF (List (Option Bytes) × σ)
  | [], s => PMF.pure ([], s)
  | (none, _) :: l, s => (reveal part l s).map fun y => (none :: y.1, y.2)
  | (some i, c) :: l, s => (part s i c).bind fun x => (reveal part l x.2).map fun y => (prj x.1 :: y.1, y.2)

variable {inj prj}
theorem slots_ok {P log k l q p s} (lt : k < s) : ∀ (x) (f : _ → Posting.Tree J Out), (∀ y, Ok P log (f y) l q p s) →
    Ok P log (slots inj prj k x f) l q (p + x.length) s
  | [], _, u => u _
  | none :: x, _, u => (slots_ok lt x _ fun _ => u _).mono (Nat.le_succ _)
  | some _ :: x, _, u => ⟨Nat.succ_pos _, lt, fun _ => slots_ok lt x _ fun _ => u _⟩

theorem slots_real {T : VerifiableInference.Service J} {s k n} {u : ℕ → Option J.Part} (still : ∀ i, T.part s k (inj i) = .done (u i, s)) :
    ∀ (x) (f : _ → Posting.Tree J Out), (slots inj prj k x f).out T.world n s = (f (x.map (·.bind fun i => prj (u i)))).out T.world n s
  | [], _ => rfl
  | none :: x, _ => slots_real still x _
  | some i :: x, _ => (congrArg (VerifiableInference.RandomizedOracleAlgorithm.bind · _) (still i)).trans (slots_real still x _)

theorem slots_ideal {X : VerifiableInference.ServiceSimulator J A B} {leak c k n t} {kept : List B} (e : kept[k]? = some t) {part : X.State → ℕ → C → PMF (Option J.Part × X.State)} :
    ∀ (x : List (Option ℕ × C)) (f : _ → Posting.Tree J Out) (s), (∀ i d, (some i, d) ∈ x → ∀ s, X.part s k (inj i) t = part s i d) →
      (slots inj prj k (x.map (·.1)) f).out (X.world leak c) n (s, kept) = (reveal prj part x s).bind fun y => (f y.1).out (X.world leak c) n (y.2, kept)
  | [], _, _, _ => Eq.symm (PMF.pure_bind ..)
  | (none, _) :: x, f, s, u => (slots_ideal e x (fun y => f (none :: y)) s fun i d m => u i d (.tail _ m)).trans (Eq.symm (PMF.bind_map ..))
  | (some i, d) :: x, f, s, u => by
    erw [List.map_cons, slots, FlashProve.Posting.Tree.out, part_some e, u i d (.head _), reveal]
    exact (PMF.bind_map ..).trans (Eq.symm ((PMF.bind_bind ..).trans (congrArg _ (funext fun z => (PMF.bind_map ..).trans
      (slots_ideal e x (fun y => f (prj z.1 :: y)) z.2 fun i d m => u i d (.tail _ m)).symm))))
end

variable {M : Type} (Taken : M → ClientRequest → Prop)

def wants (b : Batch M) : List (Option ℕ) := (marks b).map fun m => if Taken b.mode m.1.1 then some m.2 else none
def ownBits (b : Batch M) (bits : List ℕ) : List (Option ℕ) := (marks b).map fun m => if Taken b.mode m.1.1 then bits[m.2]? else none
def wanted (mode : M) (requests : List ClientRequest) (pos : List ℕ) (own : List (Option ℕ)) : List (Option ℕ × Option ℕ) :=
  ((requests.zip pos).map fun u => if Taken mode u.1 then some u.2 else none).zip own

theorem wanted_eq (b : Batch M) (bits) : wanted Taken b.mode b.corrupted ((marks b).map (·.2)) (ownBits Taken b bits) =
    (marks b).map fun m => (if Taken b.mode m.1.1 then some m.2 else none, if Taken b.mode m.1.1 then bits[m.2]? else none) := by
  simp only [wanted, corrupted_marks, ownBits, List.zip_map', List.map_map]; rfl

theorem wanted_fst (b : Batch M) (bits) : (wanted Taken b.mode b.corrupted ((marks b).map (·.2)) (ownBits Taken b bits)).map (·.1) = wants Taken b := by
  rw [wanted_eq, List.map_map]; rfl

theorem wanted_bits {b : Batch M} {bits i d} (m : (some i, d) ∈ wanted Taken b.mode b.corrupted ((marks b).map (·.2)) (ownBits Taken b bits)) : bits[i]? = d := by
  rw [wanted_eq] at m
  obtain ⟨x, -, e⟩ := List.mem_map.1 m
  split at e <;> cases e; rfl

theorem wants_le (b : Batch M) : (wants Taken b).length ≤ (b.members.map (·.1)).length := by
  simpa only [wants, List.length_map] using marks_le b

theorem leakBySlot_eq {A : Type} (leak : Batch M → PMF (A × List ℕ)) (b) :
    leakBySlot Taken leak b = (leak b).map fun t => ((t.1, ownBits Taken b t.2), fun slot => t.2[slot]?) := rfl

/-- The opening that the service hands out at a position. -/
def handed (b : Batch M) (openings : List Bytes) (i : ℕ) : Option Bytes :=
  @ite _ (∃ r ∈ (b.members.map (·.1))[i]?, Taken b.mode r) (@Option.decidableExistsMem _ (Taken b.mode) (fun _ => Classical.propDecidable _) _) openings[i]? none

theorem wants_handed {b x : Batch M} (mode : b.mode = x.mode) (same : b.members.map (·.1) = x.members.map (·.1)) (openings : List Bytes) :
    (wants Taken b).map (·.bind (openings[·]?)) = (marks b).map fun m => handed Taken x openings m.2 := by
  rw [wants, List.map_map]
  refine List.map_congr_left fun m u => ?_
  obtain ⟨_, e⟩ := marks_at same u
  by_cases c : Taken x.mode m.1.1 <;> simp [handed, e, mode, c]

omit Taken in
theorem page_srcB (b : Batch M) : pageBatch (srcB b) = b := by simp [pageBatch, srcB, Function.comp_def]
omit Taken in
theorem srcB_corrupted (b : Batch M) : (srcB b).corrupted = b.corrupted.map srcRequest := by
  simp [srcB, Batch.corrupted, VerifiableInference.Batch.corrupted, List.filter_map, Function.comp_def]

variable {I : Interface}
/-- The implementation's service that opens slots at an ask and hands out nothing. -/
abbrev unseated (Z : Service I) (what : I.Ask) (listed : I.Answer → List Bytes) : VerifiableInference.Service (srcI I.withBits) :=
  (srcService Z).withBits what (fun a s => (listed a)[s]?) fun _ => none

omit Taken in
theorem opened_eq {α : Type} (listed : α → List Bytes) (a : Option α) : (fun s : ℕ => a.bind fun x => (listed x)[s]?) = fun s => (a.elim [] listed)[s]? := by cases a <;> rfl

end Proofs.Bits
