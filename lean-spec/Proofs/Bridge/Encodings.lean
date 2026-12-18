-- Copyright 2026 Anthropic PBC. Cf. VCV-io (Copyright (c) 2024 Devon Tuma; Apache-2.0) for a part.
-- SPDX-License-Identifier: Apache-2.0
import Statements.Surface.Code.SlimEncoding
import Proofs.Base.Algorithms
/-! The checks on encodings with roles are those that the proofs use. -/
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace Statements.Bridge
variable {α β Secret : Type} {S : Encoding Secret} {r : Surface.Role}
/-- All results have a property. -/
def Ens : DeterministicAlgorithm α → (α → Prop) → Prop
  | .done a, Q => Q a
  | .query _ n, Q => ∀ x, Ens (n x) Q
theorem Ens.bind {a : DeterministicAlgorithm α} {f : α → DeterministicAlgorithm β} {Q} (k : ∀ x, Ens (f x) Q) : Ens (a >>= f) Q := by
  induction a with
  | done x => exact k x
  | query i n ih => exact ih
theorem Ens.congr {a : DeterministicAlgorithm α} {f g : α → DeterministicAlgorithm β} {Q} (k : Ens a Q) (e : ∀ x, Q x → f x = g x) : a >>= f = a >>= g := by
  induction a with
  | done x => exact e x k
  | query i n ih => exact congrArg (DeterministicAlgorithm.query i) (funext fun x => ih x (k x))
theorem Ens.then {a : DeterministicAlgorithm α} {f : α → DeterministicAlgorithm β} {P Q} (h : Ens a P) (k : ∀ x, P x → Ens (f x) Q) : Ens (a >>= f) Q := by
  induction a with
  | done x => exact k x h
  | query i n ih => exact fun x => ih x (h x)
def EnsC (c : Check α) (Q : α → Prop) := Ens c.run fun o => ∀ x ∈ o, Q x
theorem EnsC.then {a : Check α} {f : α → Check β} {P Q} (h : EnsC a P) (k : ∀ x, P x → EnsC (f x) Q) : EnsC (a >>= f) Q :=
  Ens.then h fun | none, _ => nofun | some x, p => k x (p x rfl)
theorem EnsC.bind {a : Check α} {f : α → Check β} {Q} (k : ∀ x, EnsC (f x) Q) : EnsC (a >>= f) Q :=
  Ens.bind fun | none => nofun | some x => k x
theorem EnsC.congr {a : Check α} {f g : α → Check β} {Q} (k : EnsC a Q) (e : ∀ x, Q x → f x = g x) : a >>= f = a >>= g :=
  Ens.congr k fun | none, _ => rfl | some x, p => e x (p x rfl)
theorem EnsC.read {n s} {f : Bytes → Reading β} {Q} (k : n ≤ s.length → EnsC (f (s.take n) (s.drop n)) Q) : EnsC ((Statements.read n >>= f) s) Q := by
  show EnsC (Statements.read n s >>= _) Q
  unfold Statements.read; dsimp only; split; exacts [k ‹_›, nofun]
theorem EnsC.step {a : Reading α} {s} {f : α → Reading β} {Q} (k : ∀ x s, EnsC (f x s) Q) : EnsC ((a >>= f) s) Q := EnsC.bind fun x => k x.1 x.2

theorem point_as : (S.as r).point = S.point r.flag := by cases r <;> rfl
theorem commit_as : (S.as r).commit = S.commit r.flag := by cases r <;> rfl
theorem checkKey_as : (S.as r).checkKey = S.checkKey := by
  funext k; unfold Surface.Encoding.checkKey Encoding.checkKey; dsimp only; cases S.index <;> rfl
theorem commitOutput_as (l s w) (c : Committer S) : (S.as r).commitOutput l s w (c.as r) = S.commitOutput r.flag l s w c := by cases r <;> cases l <;> rfl
theorem checkProof_as (l s key C head π) : (S.as r).checkProof l s key (C, head) π =
    (do let (read, _) ← S.checkString r.flag l s key C (head ++ π); guard (read = head)) := by
  have last (x y a b rest : Bytes) : (StateT.run (guard (x = y ∧ a = b) : Reading Unit) rest >>= fun z => do guard (z.2 = []); pure z.1) =
      (StateT.run (guard (x = y) : Reading Unit) rest >>= fun z => do guard (z.2 = []); guard (a = b)) := by
    by_cases x = y <;> by_cases a = b <;> by_cases rest = [] <;> simp [*, guard] <;> rfl
  unfold Surface.Encoding.checkProof Encoding.checkString Encoding.readProof Reading.whole
  simp only [StateT.run_bind, bind_assoc, point_as, pure_bind, StateT.run_pure]
  cases r <;> cases l <;> (iterate 11 refine bind_congr fun _ => ?_) <;> exact last ..
theorem checkString_head (o l s key C x) : EnsC (S.checkString o l s key C x) fun y => y = (x.take (98 + S.answerLength), ((x.take (98 + S.answerLength)).drop 34).take 32, (x.take (98 + S.answerLength)).drop 66) := by
  unfold Encoding.checkString Encoding.readProof Reading.whole
  refine EnsC.then (P := fun y => y.1 = _) ?_ fun y e => EnsC.bind fun _ => by rintro _ ⟨⟩; exact e
  simp only [bind_assoc]
  refine EnsC.read fun a => EnsC.read fun b => EnsC.read fun c => EnsC.read fun d => ?_
  iterate 7 refine EnsC.step fun _ _ => ?_
  rw [pure_bind]
  refine EnsC.step fun _ _ => ?_
  rintro _ ⟨⟩
  simp only [List.length_drop, List.drop_drop] at *
  have e : List.take 2 x ++ List.take 32 (List.drop 2 x) ++ List.take 32 (List.drop (2 + 32) x) ++ List.take (32 + S.answerLength) (List.drop (2 + 32 + 32) x) = x.take (98 + S.answerLength) := by
    rw [← List.take_add, ← List.take_add, ← List.take_add]; congr 1; omega
  refine Prod.ext e (Prod.ext ?_ ?_)
  · simp only [List.drop_take, List.take_take]; congr 1; omega
  · simp only [List.drop_take]; congr 1; omega
theorem checkStrings_as (s C own) : S.checkStrings r.flag s C own = (S.as r).checkCommitment s C own >>= fun cm => Surface.checkCopy cm own.copy := by
  have one (l x) {γ} (k : _ → Check γ) : (do (S.as r).checkProof l s own.key ((S.as r).split C x).1 ((S.as r).split C x).2; k ((S.as r).split C x).1) =
      S.checkString r.flag l s own.key C x >>= fun y => k (C, y.1) := by
    show (S.as r).checkProof l s own.key (C, x.take _) (x.drop _) >>= (fun _ => k (C, x.take _)) = _
    rw [checkProof_as, List.take_append_drop, bind_assoc]
    refine (checkString_head ..).congr fun y e => ?_
    subst e; simp [guard]
  unfold Encoding.checkStrings Surface.Encoding.checkCommitment
  simp only [bind_assoc, checkKey_as, pure_bind]
  refine bind_congr fun _ => ?_
  cases own.link with
  | none =>
    simp only [Option.elim, pure_bind]; rw [one false own.commitString fun cm => Surface.checkCopy cm own.copy]
    exact (checkString_head ..).congr fun y e => by subst e; rfl
  | some x =>
    simp only [Option.elim, bind_assoc, pure_bind]
    rw [one true x fun cm => Surface.checkCopy cm own.copy]
    refine .trans ?_ (one false own.commitString fun _ => _).symm
    exact bind_congr fun _ => (checkString_head ..).congr fun y e => by subst e; rfl
end Statements.Bridge
