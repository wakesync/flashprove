-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Protocols whose verifiers differ only in the names of oracles and the form of results compile to the same checks. -/
import Statements.KeyedArgument
import Statements.Slots
import Proofs.Base.Algorithms
noncomputable section
open scoped ENNReal Classical
namespace Readable.Top
open Statements
variable {α β γ : Type}

inductive Same (R : α → β → Prop) : List (ℕ × ℕ) → Verifier α → Verifier β → Prop
  | accept {N a b} : R a b → Same R N (.accept a) (.accept b)
  | reject {N} : Same R N .reject .reject
  | message {N n u v} : (∀ x, Same R N (u x) (v x)) → Same R N (.message n u) (.message n v)
  | oracle {N a b s u v} : Same R ((a, b) :: N) u v → Same R N (.oracle a s u) (.oracle b s v)
  | toss {N w n u v} : (∀ x, Same R N (u x) (v x)) → Same R N (.toss w n u) (.toss w n v)
  | query {N a b places u v} : (N.map (·.1)).idxOf a = (N.map (·.2)).idxOf b → (∀ x, Same R N (u x) (v x)) →
      Same R N (.query a places u) (.query b places v)

theorem lookup_zip (a : ℕ) : ∀ (N : List ℕ) (L : List γ), (N.zip L).lookup a = (L.take N.length)[N.idxOf a]?
  | [], _ => by simp
  | _ :: _, [] => by simp
  | n :: N, x :: L => by
    by_cases h : a = n
    · simp [h]
    · simp [List.lookup_cons, beq_false_of_ne h, List.idxOf_cons_ne _ (Ne.symm h), lookup_zip a N L]
theorem Same.run {R N} {u : Verifier α} {v : Verifier β} (h : Same R N u v) {f : _ → Reading γ} {g} (e : ∀ a b t, R a b → g (b, t) = f (a, t)) :
    ∀ t L, v.run t ((N.map (·.2)).zip L) >>= g = u.run t ((N.map (·.1)).zip L) >>= f := by
  induction h with
  | accept r => intro t L; simp [Verifier.run, e _ _ _ r]
  | reject => intro t L; rfl
  | message _ ih | toss _ ih => intro t L; simp only [Verifier.run, bind_assoc, ih]
  | oracle _ ih => intro t L; simp only [Verifier.run, bind_assoc]; exact bind_congr fun r => bind_congr fun t => ih t (_ :: L)
  | query same _ ih =>
    intro t L; simp only [Verifier.run, lookup_zip, same, List.length_map]
    split; exacts [rfl, by simp only [bind_assoc, ih]]
theorem Same.run' {R} {L : List (ℕ × _)} {u : Verifier α} {v : Verifier β} (h : Same R (L.map fun q => (q.1, q.1)) u v) {f : _ → Reading γ} {g}
    (e : ∀ a b t, R a b → g (b, t) = f (a, t)) (t) : v.run t L >>= g = u.run t L >>= f := by
  simpa [List.zip_map', Function.comp_def] using h.run e t (L.map (·.2))
def named (indexed : Bool) : List (ℕ × ℕ) := if indexed then [(indexOracle, indexOracle)] else []

structure Proofs (S : Encoding α) where
  (offline link : Bool → List Bytes → (point answer sample : Bytes) → Verifier Bytes)
  first : ∀ b s x y z, Same Eq ((1, 1) :: named S.index.isSome) (S.offline b s x y z) (offline b s x y z)
  later : ∀ b s x y z, Same Eq [(1, 1)] (S.link b s x y z) (link b s x y z)
abbrev Proofs.put {S : Encoding α} (x : Proofs S) : Encoding α := { S with offline := x.offline, link := x.link }
def Proofs.labelled {S : Encoding α} (x : Proofs S) (a b f) : Proofs { S with label := a, proofLabel := b, index := S.index.map f } :=
  ⟨x.offline, x.link, by simpa using x.first, x.later⟩
theorem Proofs.string {S : Encoding α} (x : Proofs S) : x.put.checkString = S.checkString := by
  funext g l s k c π
  unfold Encoding.checkString Encoding.readProof
  simp only [bind_assoc]
  refine congrArg _ ?_
  iterate 10 refine bind_congr fun _ => ?_
  refine Same.run' (R := Eq) ?_ (by rintro _ _ _ rfl; rfl) _
  cases l; swap; · exact x.later ..
  have := x.first; revert this; cases S.index <;> exact fun h => h ..
theorem Proofs.verify {S : Encoding α} (x : Proofs S) : x.put.verify = S.verify := by
  funext; simp only [Encoding.verify, x.string]
theorem Proofs.keyed {S : Encoding α} (x : Proofs S) (g d) : x.put.keyedScheme g d = S.keyedScheme g d :=
  congrArg (CommitmentScheme.mk _ _) (funext fun k => congrArg (· g false d k.key) (x.labelled ..).verify)

structure Twin (P : HolographicProtocol) where
  weights : Proofs P.weights
  safeguard : Proofs P.safeguard
  Result : Type
  online : P.BatchLayout → Bool → List Bytes → (a b c : Bytes) → Verifier Result
  accepts : P.BatchLayout → Bool → Result → ℕ → Bytes → List Token → List Token → Prop
  reads : P.BatchLayout → Bool → Result → ℕ → Bytes → Option ℕ
  same : ∀ p b s x y z, Same (fun u v => accepts p b v = P.acceptsSlot p b u ∧ reads p b v = P.readBits p b u)
    ([(1, 1), (8, 8)] ++ named (P.index p).isSome) (P.onlineBatch p b s x y z) (online p b s x y z)
abbrev Twin.put {P} (x : Twin P) : HolographicProtocol :=
  { P with nextToken _ _ := none, ValidOutput _ _ _ := False, bits _ _ _ _ _ := 0, bitsAt _ _ _ _ _ := 0
           weights := x.weights.put, safeguard := x.safeguard.put, BatchResult := x.Result, onlineBatch := x.online
           acceptsSlot := x.accepts, readBits := x.reads }
def Twin.under {P} (x : Twin P) (y) : Twin (P.under y) :=
  ⟨x.weights.labelled .., x.safeguard.labelled .., _, x.online, x.accepts, x.reads, by simpa [HolographicProtocol.index] using x.same⟩
theorem whole_bind (s) (r : Reading α) (f : α → Check β) :
    Reading.whole s r >>= f = (r >>= fun a rest => guard (rest = []) >>= fun _ => (·, []) <$> f a : Reading β).run s >>= fun q => pure q.1 := by
  simp only [Reading.whole, StateT.run_bind, bind_assoc]
  refine bind_congr fun q => ?_
  show _ = (guard (q.2 = []) >>= fun _ => (·, []) <$> f q.1) >>= _
  simp
theorem Twin.behind {P} (x : Twin P) (p k s a b c a' b' c' π) {f : _ → Check Unit} {g}
    (same : ∀ r b u v t, x.accepts p b v = P.acceptsSlot p b u → x.reads p b v = P.readBits p b u → g (r, b, v, t) = f (r, b, u, t)) :
    x.put.checkBatchString p k s a b c a' b' c' π >>= g = P.checkBatchString p k s a b c a' b' c' π >>= f := by
  unfold HolographicProtocol.checkBatchString
  simp only [whole_bind, bind_assoc]
  refine congrArg (fun r : Reading Unit => r.run π >>= fun q => pure q.1) ?_
  iterate 4 refine bind_congr fun _ => ?_
  refine Same.run' (by have := x.same p; revert this; change _ → Same _ (List.map _ (_ ++ List.map _ (P.index p).toList)) _ _; cases P.index p <;> exact fun h => h ..) ?_ _
  rintro u v t ⟨e, e'⟩
  simp only [pure_bind, same _ _ _ _ _ e e']
theorem Twin.batch {P} (x : Twin P) (p k s a b c a' b' c' π r client o) :
    (x.put.checkBatchString p k s a b c a' b' c' π >>= fun q => x.put.checkSlot p q.1 q.2.1 q.2.2.1 r client o) =
      P.checkBatchString p k s a b c a' b' c' π >>= fun q => P.checkSlot p q.1 q.2.1 q.2.2.1 r client o :=
  x.behind _ _ _ _ _ _ _ _ _ _ fun _ _ _ _ _ e e' => by
    simp only [HolographicProtocol.checkSlot, HolographicProtocol.checkSlotString, HolographicProtocol.readOpening, e, e']
theorem Twin.slots {P} (x : Twin P) : x.put.checkWithoutMessages = P.checkWithoutMessages := by
  funext C C' r ⟨p, k, π⟩
  simp only [HolographicProtocol.checkWithoutMessages, HolographicProtocol.checkBatch, Encoding.checkStrings, Proofs.string, bind_assoc]
  iterate 8 refine bind_congr fun _ => ?_
  exact x.behind _ _ _ _ _ _ _ _ _ _ fun _ _ _ _ _ e e' => by simp only [HolographicProtocol.readOpening, e']
theorem Twin.all {P} (x : Twin P) : x.put.checkAll = P.checkAll := by
  funext C C' r ⟨p, k, π⟩ o
  simp only [HolographicProtocol.checkAll, HolographicProtocol.checkBatch, Encoding.checkStrings, Proofs.string, bind_assoc]
  iterate 3 refine bind_congr fun _ => ?_
  simp only [x.batch]; rfl
theorem Twin.request {P} (x : Twin P) : x.put.verifyRequest = P.verifyRequest := by
  funext p k C C' r π
  simp only [HolographicProtocol.verifyRequest]
  refine congrArg _ ?_
  iterate 3 refine bind_congr fun _ => ?_
  exact x.batch ..

end Readable.Top
