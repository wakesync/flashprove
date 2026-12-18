-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import FaceProof.WorkEnd
import Proofs.Base.Algorithms
import Proofs.Earlier.Honest

/-! Counts the queries of the compiled prover under the work rule. The rule spends more than one
query only on the last number of a search. That at most triples the search, and asks no new input. -/

noncomputable section
open scoped Classical
open Statements
namespace Proofs.Keys
variable {α β : Type}

/-- `P` holds of the inputs asked and the result, whatever the answers and draws. -/
def Paths : RandomizedAlgorithm α → (List BitString → α → Prop) → Prop
  | .done x, P => P [] x
  | .query i k, P => ∀ d, Paths (k d) fun l => P (i :: l)
  | .sample _ k, P => ∀ d, Paths (k d) P

theorem Paths.mono {P Q : List BitString → α → Prop} {a : RandomizedAlgorithm α} (h : Paths a P) (imp : ∀ l x, P l x → Q l x) : Paths a Q := by
  induction a generalizing P Q with
  | done x => exact imp _ x h
  | query _ _ ih | sample _ _ ih => exact fun d => ih d (h d) fun _ => imp _

theorem Paths.bind {P R} {a : RandomizedAlgorithm α} {f : α → RandomizedAlgorithm β}
    (h : Paths a P) (k : ∀ l x, P l x → Paths (f x) fun m => R (l ++ m)) : Paths (a >>= f) R := by
  induction a generalizing P R with
  | done x => exact k _ x h
  | query _ _ ih | sample _ _ ih => exact fun d => ih d (h d) fun _ x p => k _ x p

theorem Paths.some {P} {a : RandomizedAlgorithm α} (h : Paths a P) : ∃ l x, P l x := by
  induction a generalizing P with
  | done x => exact ⟨_, x, h⟩
  | query _ _ ih | sample _ _ ih => obtain ⟨_, _, p⟩ := ih default (h _); exact ⟨_, _, p⟩

theorem bound_iff {a : RandomizedAlgorithm α} {n} : a.QueryBound n ↔ Paths a fun l _ => l.length ≤ n := by
  induction a generalizing n with
  | done x => cases n <;> exact iff_of_true trivial (Nat.zero_le _)
  | sample _ _ ih => cases n <;> exact forall_congr' fun d => ih d
  | query _ _ ih =>
    cases n
    · exact iff_of_false id fun h => by obtain ⟨_, _, p⟩ := (h default).some; cases p
    · exact forall_congr' fun d => (ih d).trans (by simp only [List.length_cons, Nat.add_le_add_iff_right])

theorem bound_mono {a : RandomizedAlgorithm α} {m n} (h : a.QueryBound m) (le : m ≤ n) : a.QueryBound n :=
  bound_iff.2 ((bound_iff.1 h).mono fun _ _ k => k.trans le)

theorem bound_pure (x : α) (n) : (pure x : RandomizedAlgorithm α).QueryBound n := bound_iff.2 (Nat.zero_le _)

theorem bound_bind {a : RandomizedAlgorithm α} {f : α → RandomizedAlgorithm β} {m n} (h : a.QueryBound m) (k : ∀ x, (f x).QueryBound n) :
    (a >>= f).QueryBound (m + n) :=
  bound_iff.2 ((bound_iff.1 h).bind fun _ x _ => (bound_iff.1 (k x)).mono fun _ _ _ => by rw [List.length_append]; omega)

theorem bound_after {a : RandomizedAlgorithm α} {f : α → RandomizedAlgorithm β} {n} (h : a.QueryBound 0) (k : ∀ x, (f x).QueryBound n) :
    (a >>= f).QueryBound n := bound_mono (bound_bind h k) (by omega)

theorem bound_before {a : RandomizedAlgorithm α} {f : α → RandomizedAlgorithm β} {n} (h : a.QueryBound n) (k : ∀ x, (f x).QueryBound 0) :
    (a >>= f).QueryBound n := bound_bind h k

theorem bound_salts (first) : (drawSalts first).QueryBound 0 := by
  have {α β : Type} (f : α → β → RandomizedAlgorithm β) (h : ∀ x y, (f x y).QueryBound 0) (y) (l : List α) : (l.foldrM f y).QueryBound 0 := by
    induction l with
    | nil => exact bound_pure ..
    | cons x l ih => rw [List.foldrM_cons]; exact bound_after ih (h x)
  unfold drawSalts
  refine this _ ?_ _ _
  exact fun _ _ _ => trivial

/-- At most `3 * n` queries, at no more than `n` different inputs, and then a result with `Q`. -/
structure Few (a : RandomizedAlgorithm α) (n : ℕ) (Q : α → Prop := fun _ => True) : Prop where
  out : Paths a fun l x => l.length ≤ 3 * n ∧ l.toFinset.card ≤ n ∧ Q x

theorem Few.mono {Q R : α → Prop} {a : RandomizedAlgorithm α} {m n} (h : Few a m Q) (le : m ≤ n) (imp : ∀ x, Q x → R x) : Few a n R :=
  ⟨h.1.mono fun _ x ⟨_, _, q⟩ => ⟨by omega, by omega, imp x q⟩⟩

theorem Few.pure {Q : α → Prop} {x : α} {n} (h : Q x) : Few (pure x) n Q := ⟨⟨Nat.zero_le _, Nat.zero_le _, h⟩⟩

theorem Few.bind {Q : α → Prop} {R : β → Prop} {a : RandomizedAlgorithm α} {f : α → RandomizedAlgorithm β} {m n}
    (h : Few a m Q) (k : ∀ x, Q x → Few (f x) n R) : Few (a >>= f) (m + n) R :=
  ⟨h.1.bind fun _ x ⟨_, c, q⟩ => (k x q).1.mono fun _ _ ⟨_, d, r⟩ =>
    ⟨by rw [List.length_append]; omega, by rw [List.toFinset_append]; exact (Finset.card_union_le _ _).trans (Nat.add_le_add c d), r⟩⟩

theorem Few.of_bound {a : RandomizedAlgorithm α} {n} (h : a.QueryBound n) : Few a n :=
  ⟨(bound_iff.1 h).mono fun l _ k => ⟨by omega, l.toFinset_card_le.trans k, trivial⟩⟩

theorem Few.after {R : β → Prop} {a : RandomizedAlgorithm α} {f : α → RandomizedAlgorithm β} {n}
    (h : a.QueryBound 0) (k : ∀ x, Few (f x) n R) : Few (a >>= f) n R :=
  ((Few.of_bound h).bind fun x _ => k x).mono (by omega) fun _ => id

theorem Few.bound {a : RandomizedAlgorithm α} {n Q} (h : Few a n Q) : a.QueryBound (3 * n) := bound_iff.2 (h.1.mono fun _ _ k => k.1)

/-- The same for a deterministic step under the work rule. -/
structure Costs (a : DeterministicAlgorithm α) (n : ℕ) (Q : α → Prop := fun _ => True) : Prop where
  out : Few (withWorkFallback a) n Q

theorem Costs.bound {a : DeterministicAlgorithm α} {n Q} (h : Costs a n Q) : (withWorkFallback a).QueryBound (3 * n) := h.1.bound

theorem ruled_bind (a : DeterministicAlgorithm α) (f : α → DeterministicAlgorithm β) : withWorkFallback (a >>= f) = withWorkFallback a >>= fun x => withWorkFallback (f x) := by
  have r {α β : Type} (a : DeterministicAlgorithm α) (f : α → DeterministicAlgorithm β) :
      (a.bind f).toRandomized = a.toRandomized >>= fun x => (f x).toRandomized := by
    induction a with
    | done => rfl
    | query i _ ih => exact congrArg (RandomizedAlgorithm.query i) (funext ih)
  induction a with
  | done => rfl
  | query i k ih =>
    refine (r ..).trans (Eq.trans ?_ (congrArg (· >>= _) (r ..)).symm)
    rw [bind_assoc]; exact congrArg _ (funext ih)

theorem Costs.mono {Q : α → Prop} {a : DeterministicAlgorithm α} {m n} (h : Costs a m Q) (le : m ≤ n) : Costs a n Q := ⟨h.1.mono le fun _ => id⟩
theorem Costs.any {Q : α → Prop} {a : DeterministicAlgorithm α} {m n} (h : Costs a m Q) (le : m ≤ n) : Costs a n := ⟨h.1.mono le fun _ _ => trivial⟩
theorem Costs.pure {Q : α → Prop} {x : α} {n} (h : Q x) : Costs (pure x) n Q := ⟨.pure h⟩
theorem Costs.step {Q : α → Prop} {R : β → Prop} {a : DeterministicAlgorithm α} {f : α → DeterministicAlgorithm β} {m n}
    (h : Costs a m Q) (le : m ≤ n) (k : ∀ x, Q x → ∀ r, n = m + r → Costs (f x) r R) : Costs (a >>= f) n R := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le le
  exact ⟨by rw [ruled_bind]; exact h.1.bind fun x q => (k x q r rfl).1⟩

local macro "pay " t:term " with " x:ident h:ident : tactic =>
  `(tactic| refine Costs.step $t (by omega) fun $x $h _ _ => ?_)
local macro "pay " t:term : tactic => `(tactic| refine Costs.step $t (by omega) fun _ _ _ _ => ?_)

theorem Costs.mapM {f : α → DeterministicAlgorithm β} {n Q} (h : ∀ x, Costs (f x) n Q) (l : List α) :
    Costs (l.mapM f) (n * l.length) fun r => r.length = l.length ∧ ∀ y ∈ r, Q y := by
  induction l with
  | nil => exact .pure ⟨rfl, nofun⟩
  | cons x l ih =>
    rw [List.mapM_cons, List.length_cons, Nat.mul_succ]
    pay h x with y a; pay ih with r b
    exact .pure ⟨congrArg (· + 1) b.1, List.forall_mem_cons.2 ⟨a, b.2⟩⟩

theorem Costs.range {f : ℕ → DeterministicAlgorithm β} (n) {Q} (h : ∀ x, Costs (f x) n Q) (m) :
    Costs ((List.range m).mapM f) (n * m) fun r => r.length = m ∧ ∀ y ∈ r, Q y := by
  simpa only [List.length_range] using Costs.mapM h (List.range m)

theorem length_le (k n) : (littleEndian k n).length = k := by simp [littleEndian]

/-- Bytes of even length are never the input of a test of work. -/
def EvenBytes (x : Bytes) : Prop := x.length % 2 = 0

theorem EvenBytes.append {x y : Bytes} (a : EvenBytes x) (b : EvenBytes y) : EvenBytes (x ++ y) := by
  unfold EvenBytes at *; rw [List.length_append]; omega

theorem EvenBytes.flatten {l : List Bytes} (h : ∀ x ∈ l, EvenBytes x) : EvenBytes l.flatten := by
  induction l with
  | nil => rfl
  | cons x l ih => exact (h x List.mem_cons_self).append (ih fun y m => h y (.tail _ m))

def testInput (s : Bytes) (j : ℕ) : BitString := FlashProve.Compiler.bitsOf (tagged 44 (s ++ littleEndian 8 j))

/-- At most `n` inputs, all tests of work for the state `s` with numbers below `N`. -/
def Tests (s : Bytes) (N n : ℕ) (l : List BitString) : Prop := l.length ≤ n ∧ ∀ y ∈ l, ∃ j < N, testInput s j = y

theorem Tests.nil {s N n} : Tests s N n [] := ⟨Nat.zero_le _, nofun⟩
theorem Tests.cons {s N n l j} (h : Tests s N n l) (lt : j < N) : Tests s N (n + 1) (testInput s j :: l) :=
  ⟨Nat.succ_le_succ h.1, List.forall_mem_cons.2 ⟨⟨j, lt, rfl⟩, h.2⟩⟩
theorem Tests.mono {s N n N' n' l} (h : Tests s N n l) (a : N ≤ N') (b : n ≤ n') : Tests s N' n' l :=
  ⟨h.1.trans b, fun y m => (h.2 y m).imp fun _ => And.imp_left (·.trans_le a)⟩

theorem paths_digestOf (x : Bytes) : Paths (withWorkFallback (digestOf x)) fun l _ => l = [FlashProve.Compiler.bitsOf x] ∨
    ∃ b ≤ 32, ∃ s : Bytes, s.length = 32 ∧ x = s ++ littleEndian 8 (2 ^ (b + 9) - 1) ++ [44] ∧ Tests s (2 ^ (b + 9)) (2 ^ (b + 9)) l := by
  have any (b s N) (f : Option ℕ → DeterministicAlgorithm Digest) (h : ∀ o, Paths (f o).toRandomized fun l _ => Tests s N 1 l) (t) :
      ∀ first, first + t ≤ N → Paths (searchFrom b s t first >>= f).toRandomized fun l _ => Tests s N (t + 1) l := by
    induction t with
    | zero => exact fun _ _ => h _
    | succ t ih =>
      have ask (y : Bytes) (P : List BitString → Digest → Prop) (g : Bytes → DeterministicAlgorithm Digest)
          (h : ∀ d, Paths (g d).toRandomized fun l => P (FlashProve.Compiler.bitsOf y :: l)) :
          Paths (Statements.hash y >>= g).toRandomized P := fun _ => h _
      have test (j) (lt : j < N) (g : Bytes → DeterministicAlgorithm Digest) (h : ∀ d, Paths (g d).toRandomized fun l _ => Tests s N (t + 1) l) :
          Paths (Statements.hash (tagged 44 (s ++ littleEndian 8 j)) >>= g).toRandomized fun l _ => Tests s N (t + 1 + 1) l :=
        ask _ (fun l _ => Tests s N (t + 1 + 1) l) g fun d => (h d).mono fun _ _ k => k.cons lt
      intro first le
      rw [search_succ, bind_assoc]
      with_reducible refine test first (by omega) _ fun d => ?_
      split
      exacts [(h _).mono fun _ _ k => k.mono le_rfl (by omega), ih _ (by omega)]
  rw [show withWorkFallback (digestOf x) = (workFallback (FlashProve.Compiler.bitsOf x)).toRandomized from
    congrArg DeterministicAlgorithm.toRandomized (bind_pure (workFallback (FlashProve.Compiler.bitsOf x)))]
  unfold workFallback; dsimp only
  generalize state : List.map _ (List.range 32) = s
  have len : s.length = 32 := by simp [← state]
  split
  · exact fun _ => .inl rfl
  next b found =>
  have e : FlashProve.Compiler.bitsOf x = testInput s (2 ^ (b + 9) - 1) := of_decide_eq_true (List.find?_some found :)
  have m := List.mem_range'_1.1 (List.mem_of_find?_eq_some found)
  have is : x = _ := HashCore.bitsOfBytes_injective e
  rw [tagged, if_pos (by simp [length_le, len])] at is
  have := Nat.two_pow_pos (b + 9)
  rw [search_from]
  refine (any _ _ (2 ^ (b + 9)) _ (fun o => ?_) _ _ (by omega)).mono fun l _ k => .inr ⟨b, by omega, s, len, is, k.mono le_rfl (by omega)⟩
  split
  exacts [Tests.nil, fun _ => e ▸ Tests.nil.cons (by omega)]

theorem costs_digestOf {x : Bytes}
    (h : ∀ b ≤ 32, ∀ s : Bytes, s.length = 32 → x ≠ s ++ littleEndian 8 (2 ^ (b + 9) - 1) ++ [44]) : Costs (digestOf x) 1 := by
  refine ⟨⟨(paths_digestOf x).mono ?_⟩⟩
  rintro l _ (rfl | ⟨b, le, s, len, e, -⟩)
  exacts [by simp, (h b le s len e).elim]

theorem Costs.hash {x n} (h : Costs (digestOf x) n) : Costs (Statements.hash x) n EvenBytes := by
  pay h; exact .pure (by simp [EvenBytes, digestBytes, length_le])

theorem costs_even {x : Bytes} (h : EvenBytes x) : Costs (Statements.hash x) 1 EvenBytes :=
  .hash (costs_digestOf fun _ _ s l e => by simp [e, EvenBytes, l, length_le] at h)

theorem costs_digest (use) {x : Bytes} (h : use.toUInt8 ≠ 44 ∧ (use + 128).toUInt8 ≠ 44 := by decide) : Costs (digestOf (tagged use x)) 1 :=
  costs_digestOf fun _ _ s l e => by
    have := congrArg List.getLast? e
    rw [List.getLast?_concat, tagged] at this
    split at this
    · exact absurd (Option.some.inj ((List.getLast?_concat ..).symm.trans this)) h.1
    · rw [List.append_cons, List.getLast?_concat] at this; exact absurd (Option.some.inj this) h.2

theorem costs_tagged (use : ℕ) {x : Bytes} (h : use.toUInt8 ≠ 44 ∧ (use + 128).toUInt8 ≠ 44 := by decide) :
    Costs (Statements.hash (tagged use x)) 1 EvenBytes := (costs_digest use h).hash

theorem costs_search (w s) (small : 2 ^ (w + 9) ≤ 2 ^ 64) : Costs (search w s (2 ^ (w + 9))) (2 ^ (w + 9)) := by
  rw [search_from]
  generalize w + 9 = e at *
  let extra (n : ℕ) : ℕ := ∑ b ∈ Finset.range (e + 1), if n = 2 ^ b - 1 then 2 ^ b else 0
  have one (n) (lt : n < 2 ^ e) :
      Paths (withWorkFallback (Statements.hash (tagged 44 (s ++ littleEndian 8 n)))) fun l _ => Tests s (2 ^ e) (extra n + 1) l := by
    rw [Statements.hash, ruled_bind]
    refine (paths_digestOf _).bind fun l _ h => show Tests _ _ _ (l ++ []) from ?_
    rw [List.append_nil]
    obtain rfl | ⟨b, le, s', _, h, tests⟩ := h
    · exact Tests.nil.cons lt
    rw [tagged] at h
    split at h
    swap; · rw [List.append_cons] at h; exact absurd (List.append_inj' h rfl).2 (by decide)
    obtain ⟨rfl, same⟩ := List.append_inj' (List.append_inj' h rfl).1 (by rw [length_le, length_le])
    replace same := (HashCore.ofLE_le 8 _).symm.trans ((congrArg number same).trans (HashCore.ofLE_le 8 _))
    have : 2 ^ (b + 9) ≤ 2 ^ 41 := Nat.pow_le_pow_right two_pos (by omega)
    have is : n = 2 ^ (b + 9) - 1 := by omega
    have : b + 9 ≤ e := (Nat.pow_le_pow_iff_right one_lt_two).1 (by omega)
    exact tests.mono (by omega) <| Nat.le_succ_of_le <| le_trans (if_pos is).ge (Finset.single_le_sum
      (f := fun b => if n = 2 ^ b - 1 then 2 ^ b else 0) (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 (by omega : b + 9 < e + 1)))
  have all (t) : ∀ first, first + t = 2 ^ e →
      Paths (withWorkFallback (searchFrom w s t first)) fun l _ => Tests s (2 ^ e) (∑ n ∈ Finset.Ico first (2 ^ e), extra n + t) l := by
    induction t with
    | zero => exact fun _ _ => Tests.nil
    | succ t ih =>
      intro first h
      rw [Finset.sum_eq_sum_Ico_succ_bot (by omega), search_succ, ruled_bind]
      refine (one first (by omega)).bind fun l _ ⟨_, a⟩ =>
        Paths.mono (P := fun l _ => Tests s (2 ^ e) (∑ n ∈ Finset.Ico (first + 1) (2 ^ e), extra n + t) l) ?_
          fun m _ ⟨_, b⟩ => ⟨by rw [List.length_append]; omega, List.forall_mem_append.2 ⟨a, b⟩⟩
      split
      exacts [Tests.nil, ih _ (by omega)]
  refine ⟨⟨(all _ 0 (zero_add _)).mono fun l _ ⟨len, mem⟩ => ⟨?_, ?_, trivial⟩⟩⟩
  · have : ∑ n ∈ Finset.Ico 0 (2 ^ e), extra n ≤ ∑ b ∈ Finset.range (e + 1), 2 ^ b := by
      rw [Finset.sum_comm]; refine Finset.sum_le_sum fun b _ => ?_
      rw [Finset.sum_ite_eq']; split <;> simp
    rw [Nat.geomSum_eq le_rfl] at this; omega
  · refine (Finset.card_le_card (t := (Finset.range (2 ^ e)).image (testInput s)) fun y m => ?_).trans (Finset.card_image_le.trans (by simp))
    simpa using mem y (List.mem_toFinset.1 m)

theorem costs_chain {s l d} : Costs (chain s l d) 1 (·.pending = []) := by
  pay costs_tagged 2; exact .pure rfl

theorem costs_flush {t : Transcript} : Costs t.flush 1 (·.pending = []) := by
  unfold Transcript.flush; split; exacts [.pure ‹_›, costs_chain]

theorem costs_absorb {t : Transcript} {l d} : Costs (t.absorb l d) 2 := by
  pay costs_flush; exact costs_chain.any (by omega)

theorem costs_flushed {t : Transcript} (h : t.pending = []) {l d} : Costs (t.absorb l d) 1 := by
  rw [Transcript.absorb, Transcript.flush, if_pos h, pure_bind]; exact costs_chain.any le_rfl

def Level (n : ℕ) (l : List Bytes) : Prop := l.length ≤ n ∧ ∀ x ∈ l, EvenBytes x

theorem costs_above : ∀ {l : List Bytes} {n}, Level n l → Costs (levelAbove l) (n / 2) (Level (n - n / 2))
  | [], _, h => .pure ⟨Nat.zero_le _, h.2⟩
  | [_], n, h => .pure ⟨by have : 1 ≤ n := h.1; change 1 ≤ _; omega, h.2⟩
  | a :: b :: l, n, ⟨le, h⟩ => by
    simp only [List.forall_mem_cons, List.length_cons] at h le
    rw [levelAbove]
    pay costs_even (h.1.append h.2.1) with x u; pay costs_above (n := l.length) ⟨le_rfl, h.2.2⟩ with r v
    exact .pure ⟨by have := v.1; rw [List.length_cons]; omega, List.forall_mem_cons.2 ⟨u, v.2⟩⟩

theorem costs_fours : ∀ {l : List Bytes} {n}, Level n l → Costs (levelOfFours l) n (Level n)
  | [], _, _ | [_], _, _ | [_, _], _, _ | [_, _, _], _, _ => .pure ⟨Nat.zero_le _, nofun⟩
  | a :: b :: c :: d :: l, n, ⟨le, h⟩ => by
    simp only [List.forall_mem_cons, List.length_cons] at h le
    rw [levelOfFours]
    pay costs_even (((h.1.append h.2.1).append h.2.2.1).append h.2.2.2.1) with x u
    pay costs_fours (n := l.length) ⟨le_rfl, h.2.2.2.2⟩ with r v
    exact .pure ⟨by have := v.1; rw [List.length_cons]; omega, List.forall_mem_cons.2 ⟨u, v.2⟩⟩

theorem costs_over {l : List Bytes} {n} (h : Level n l) : Costs (Statements.Tree.over l) n := by
  have all (r : List ℕ) : ∀ n (below : List (List Bytes)), Level n (below.getLastD []) → Costs (r.foldlM
      (fun below _ => do Pure.pure (below ++ [← levelAbove (below.getLastD [])])) below) n := by
    induction r with
    | nil => exact fun _ _ _ => .pure trivial
    | cons _ r ih =>
      intro n below h
      rw [List.foldlM_cons, bind_assoc]
      pay costs_above h with x u
      exact (ih (n - n / 2) _ (by rwa [List.getLastD_concat])).mono (by omega)
  exact (all _ n [l] h).step le_rfl fun _ _ _ _ => .pure trivial

def FewParts : LeafRule → Prop
  | .parts n => n ≤ 8
  | _ => True

theorem costs_leaf {rule : LeafRule} (few : FewParts rule) {content} (even : (∃ t, rule = .salted t) ∨ EvenBytes content) {place salt} :
    Costs (rule.hash place salt content) 9 EvenBytes := by
  cases rule with
  | salted t => exact (costs_tagged 1).mono (by omega)
  | whole => exact (costs_even (even.resolve_left nofun)).mono (by omega)
  | parts n =>
    replace few : n ≤ 8 := few
    have part (x : Bytes) : Costs (Statements.hash (if x.length = 128 then x else tagged 16 x)) 1 EvenBytes := by
      split
      exacts [costs_even (by unfold EvenBytes; omega), costs_tagged 16]
    pay Costs.range 1 (fun _ => part _) n with r h
    split
    exacts [(costs_even (.flatten h.2)).mono (by omega), (costs_tagged 18).mono (by omega)]

theorem costs_build (f : OracleFormat) (few : FewParts f.rule) {symbol : ℕ → Bytes}
    (even : (∃ t, f.rule = .salted t) ∨ ∀ i, EvenBytes (symbol i)) {salt} : Costs (f.build salt symbol) (11 * f.symbols) := by
  pay Costs.range 9 (fun i => costs_leaf few (even.imp_right (· i))) f.symbols with r h
  dsimp only
  split_ifs
  · pay costs_fours (n := f.symbols) ⟨h.1.le, h.2⟩ with r h
    pay costs_over h; exact .pure trivial
  · pay costs_over (n := f.symbols) ⟨h.1.le, h.2⟩; exact .pure trivial

/-- The implementation's `KL.effort`, for a verifier. -/
def Effort : Verifier α → ℕ → Prop
  | .accept _, _ | .reject, _ => True
  | .message _ k, n => ∀ x, Effort (k x) n
  | .oracle _ f k, n => FewParts f.rule ∧ ∃ m, 41 * f.symbols + 2 + m ≤ n ∧ Effort k m
  | .toss w c k, n => ∃ m, 2 ^ (w + 9) + c + 4 + m ≤ n ∧ ∀ x, Effort (k x) m
  | .query _ _ k, n => ∃ m, 1 + m ≤ n ∧ ∀ x, Effort (k x) m

def EvenSymbols : Strategy → Prop
  | .done _ => True
  | .message _ k => EvenSymbols k
  | .oracle symbol k => (∀ i, EvenBytes (symbol i)) ∧ EvenSymbols k
  | .toss k => ∀ x, EvenSymbols (k x)

theorem costs_write {v : Verifier α} {n s} (h : Effort v n) (small : n ≤ 2 ^ 64) (even : EvenSymbols s) {salts i t sent file} :
    Costs (v.write salts s i t sent file) n := by
  induction v generalizing n s i t sent file with
  | accept | reject => cases s <;> exact .pure trivial
  | message _ k ih =>
    cases s with
    | message _ s => exact ih _ (s := s) (h _) small even
    | _ => exact .pure trivial
  | oracle _ f k ih =>
    obtain ⟨few, m, le, h⟩ := h
    cases s with
    | oracle =>
      rw [Verifier.write]
      pay costs_build f few (.inr even.1); pay costs_absorb
      exact (ih h (by omega) even.2).mono (by omega)
    | _ => exact .pure trivial
  | toss w c k ih =>
    obtain ⟨m, le, h⟩ := h
    have := costs_search w
    cases s with
    | toss =>
      rw [Verifier.write]
      generalize 2 ^ (w + 9) = N at *
      pay costs_flush with t flushed
      refine Costs.step (m := N + 1) (Q := fun _ => True) ?_ (by omega) fun _ _ _ _ => ?_
      · split; exact .pure trivial
        pay this _ (by omega); pay costs_flushed flushed; exact .pure trivial
      pay Costs.range 1 (fun _ => costs_tagged 8) c; pay costs_absorb
      exact (ih _ (h _) (by omega) (even _)).mono (by omega)
    | _ => exact .pure trivial
  | query _ _ k ih =>
    obtain ⟨m, le, h⟩ := h
    rw [Verifier.write]
    split; exact .pure trivial
    pay costs_flush
    exact (ih _ (h _) (by omega) even).mono (by omega)

theorem costs_two {f : Bool → DeterministicAlgorithm (Option (Bytes × α × Bool))} (e : Bool → ℕ) (h : ∀ b, Costs (f b) (e b + 1)) :
    Costs (twoAttempts f) (e false + e true + 2) := by
  pay h false
  split; exact .pure trivial
  pay h true; exact .pure trivial

variable {Secret : Type} {S : Encoding Secret}

def Salted (S : Encoding Secret) : Prop := (∃ t, S.word.rule = .salted t) ∧ ∃ t, S.copy.rule = .salted t

theorem costs_salted (f : OracleFormat) (salted : ∃ t, f.rule = .salted t) {symbol salt} :
    Costs (f.build salt symbol) (11 * f.symbols) :=
  costs_build f (by obtain ⟨t, e⟩ := salted; rw [e]; trivial) (.inl salted)

theorem costs_seal {symbol salt} : Costs (S.saltedCommitment.build salt symbol) 11 := costs_salted S.saltedCommitment ⟨0, rfl⟩

theorem costs_point {g root} : Costs (S.point g root) 2 := by
  pay costs_chain; exact (costs_tagged 3).any (by omega)

theorem costs_commit (salted : Salted S) {g string secret r} :
    Costs (S.commit g string secret r) (11 * S.word.symbols + 14) := by
  pay costs_salted S.word salted.1; pay costs_point; pay costs_seal
  exact (costs_digest 7).mono (by omega)

/-- An index of at most `2 ^ 35` symbols, each of even length. -/
def Light (I : PublicIndex) : Prop := I.format.symbols ≤ 2 ^ 35 ∧ FewParts I.format.rule ∧ ∀ string i, EvenBytes (I.word string i)

theorem costs_index {I : PublicIndex} (h : Light I) (string) : Costs (I.commit string) (2 ^ 39) := by
  have := h.1
  pay costs_build I.format h.2.1 (.inr (h.2.2 string))
  refine Costs.step (m := 2) (Q := fun _ => True) ?_ (by omega) fun _ _ _ _ => Costs.step (m := 2) (Q := fun _ => True) ?_ (by omega) fun _ _ _ _ => .pure trivial
  · pay costs_chain; exact (costs_tagged 3).any (by omega)
  · pay costs_tagged 9; exact (costs_tagged 7).any (by omega)

/-- Beside its index, a release's work is at most `n`, as the implementation's `proverSizes.start` counts it. -/
def Releases (S : Encoding Secret) (linking : Bool) (c : Committer S) (n : ℕ) : Prop :=
  Salted S ∧ (∀ I ∈ S.index, Light I) ∧ (∀ second string point x, EvenSymbols (c.prover second string point x)) ∧ ∃ e : Bool → ℕ,
    41 * (S.word.symbols + S.copy.symbols) + e false + e true + 64 ≤ n ∧
    ∀ second string point answer x, Effort ((if linking then S.link else S.offline) second string point answer x) (e second + 1)

theorem costs_release {linking c n} (h : Releases S linking c n) (small : n ≤ 2 ^ 63) {g string secret salts fresh} :
    Costs (S.commitOutput g linking string secret c salts fresh) (n + 2 ^ 39) := by
  obtain ⟨salted, light, even, e, le, effort⟩ := h
  have index : Costs S.indexer (2 ^ 39) := by
    unfold Encoding.indexer; cases k : S.index; exacts [.pure trivial, costs_index (light _ k) _]
  pay index
  pay costs_salted S.word salted.1; pay costs_salted S.copy salted.2
  pay costs_point; pay costs_seal; pay costs_digest 7; pay costs_tagged 21
  refine Costs.step (costs_two (e · + 1) fun b => ?_) (by omega) fun _ _ _ _ => ?_
  · pay costs_chain
    refine (costs_write (n := e b + 1) ?_ (by cases b <;> omega) (even ..)).mono (by omega)
    cases linking <;> exact effort ..
  pay costs_tagged 9; pay costs_tagged 9; exact .pure trivial

variable {P : HolographicProtocol}

theorem costs_string (P : HolographicProtocol) : Costs P.drawString P.randomString.length :=
  (Costs.mapM (fun _ => costs_tagged 11) _).any (by omega)

theorem costs_releases {H : HonestProvers P} {secrets ρ ρ' m n}
    (a : Releases P.weights (Option.isSome ρ') (H.committers secrets ρ ρ').1 m)
    (b : Releases P.safeguard ρ'.isSome (H.committers secrets ρ ρ').2 n) (small : m + n ≤ 2 ^ 62) {salts fresh} :
    Costs (H.commitOutputs secrets ρ ρ' salts fresh) (m + n + P.randomString.length + 2 ^ 40) := by
  pay costs_string P; pay costs_release a (by omega); pay costs_release b (by omega); exact .pure trivial

/-- At most `m` queries, of which at most `d` different ones lie outside `L`. -/
def Mostly (L : Finset BitString) (a : RandomizedAlgorithm α) (m d : ℕ) : Prop := Paths a fun l _ => l.length ≤ m ∧ (l.toFinset \ L).card ≤ d

theorem Mostly.bind {L} {a : RandomizedAlgorithm α} {f : α → RandomizedAlgorithm β} {m d m' d'} (h : Mostly L a m d) (k : ∀ x, Mostly L (f x) m' d') :
    Mostly L (a >>= f) (m + m') (d + d') :=
  Paths.bind h fun l x u => (k x).mono fun l' _ v => ⟨by rw [List.length_append]; omega, by
    rw [List.toFinset_append, Finset.union_sdiff_distrib]; exact (Finset.card_union_le ..).trans (add_le_add u.2 v.2)⟩

theorem Costs.mostly {L Q} {a : DeterministicAlgorithm α} {n} (h : Costs a n Q) : Mostly L (withWorkFallback a) (3 * n) n :=
  h.1.1.mono fun _ _ u => ⟨u.1, (Finset.card_le_card Finset.sdiff_subset).trans u.2.1⟩

theorem Mostly.mapM {L} {f : α → DeterministicAlgorithm β} {m d} : ∀ l : List α, (∀ x ∈ l, Mostly L (withWorkFallback (f x)) m d) → Mostly L (withWorkFallback (l.mapM f)) (l.length * m) (l.length * d)
  | [], _ => ⟨Nat.zero_le _, by simp⟩
  | x :: l, h => by
    rw [List.mapM_cons, ruled_bind, List.length_cons, Nat.succ_mul, Nat.succ_mul, add_comm _ m, add_comm _ d]
    refine (h x (.head _)).bind fun _ => ?_
    rw [ruled_bind]
    exact (Mostly.mapM l fun y u => h y (.tail _ u)).bind (m' := 0) (d' := 0) fun _ => ⟨le_rfl, by simp⟩

theorem mostly_string (P : HolographicProtocol) :
    Mostly (P.randomString.map fun x => FlashProve.Compiler.bitsOf (tagged 11 x)).toFinset (withWorkFallback P.drawString) P.randomString.length 0 := by
  have := Mostly.mapM (L := (P.randomString.map fun x => FlashProve.Compiler.bitsOf (tagged 11 x)).toFinset) (f := fun name => Statements.hash (tagged 11 name)) (m := 1) (d := 0) P.randomString fun x u => by
    rw [Statements.hash, bind_pure_comp, map_eq_pure_bind, ruled_bind]
    refine Mostly.bind (m := 1) (d := 0) (m' := 0) (d' := 0) ((paths_digestOf _).mono ?_) fun _ => ⟨le_rfl, by simp⟩
    rintro l _ (rfl | ⟨b, le, s, len, e, -⟩)
    · exact ⟨le_rfl, by simpa using ⟨x, u, rfl⟩⟩
    have := congrArg List.getLast? e
    rw [List.getLast?_concat, tagged] at this
    split at this
    · exact absurd (Option.some.inj ((List.getLast?_concat ..).symm.trans this)) (by decide)
    · rw [List.append_cons, List.getLast?_concat] at this; exact absurd (Option.some.inj this) (by decide)
  simpa [HolographicProtocol.drawString] using this

/-- The indexer draws the same string for each index. -/
theorem few_indexer (string : P.randomString.length ≤ 2 ^ 48) (few : P.indices.length ≤ 32) (light : ∀ I ∈ P.indices, Light I) : Few (withWorkFallback P.indexer) (2 ^ 52) := by
  have := Mostly.mapM (f := fun I : PublicIndex => do I.commit (← P.drawString)) P.indices fun I u => by
    rw [ruled_bind]; exact (mostly_string P).bind fun s => (costs_index (light I u) s).mostly
  rw [HolographicProtocol.indexer, ruled_bind]
  refine ⟨Paths.mono (this.bind (m' := 0) (d' := 0) fun _ => by exact ⟨le_rfl, by simp⟩) fun l _ u => ⟨u.1.trans (by grw [string, few]; norm_num), ?_, trivial⟩⟩
  refine (Finset.card_le_card_sdiff_add_card (t := (P.randomString.map fun x => FlashProve.Compiler.bitsOf (tagged 11 x)).toFinset)).trans ?_
  grw [u.2, List.toFinset_card_le, List.length_map, string, few]; norm_num

theorem costs_batch {p} {online : OnlineProver} (e : Bool → ℕ) {n}
    (effort : ∀ second string a b c, Effort (P.onlineBatch p second string a b c) (e second))
    (even : ∀ second string a b c, EvenSymbols (online.prover second string a b c))
    (le : 37 * P.maxBatchSize p + e false + e true + P.randomString.length + 9 ≤ n) (small : n ≤ 2 ^ 64) {index releases texts salts} :
    Costs (P.proveBatch p index releases texts online salts) n := by
  refine Costs.step (Costs.range 4 (Q := fun _ => True) (fun _ => ?_) (P.maxBatchSize p)) (by omega) fun seals ⟨h, _⟩ _ _ => ?_
  · pay costs_tagged 23; pay costs_tagged 6; pay costs_tagged 26; pay costs_tagged 24; exact .pure trivial
  pay Costs.mapM (fun _ => costs_tagged 22) seals with r k
  pay costs_over (n := P.maxBatchSize p) ⟨(k.1.trans h).le, k.2⟩
  pay costs_string P
  refine Costs.step (costs_two e fun b => ?_) (by omega) fun _ _ _ _ => .pure trivial
  pay costs_chain
  exact (costs_write (effort b _ _ _ _) (by cases b <;> omega) (even ..)).mono (by omega)

end Proofs.Keys
