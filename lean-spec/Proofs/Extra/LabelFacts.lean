-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Statements.Code.LabelsApart
import Proofs.Core.Labels

/-! What two checks of labels give if their queries don't collide. The lemmas on indices follow KL/AnyTie and KL/OnceAnyTie. -/

set_option maxRecDepth 20000
noncomputable section
open scoped Classical Proofs.Conditions
namespace Proofs.Extra.Labels
open Statements Proofs.Front Proofs.Core Proofs.Core.Honest
open KL.Bridge KL.Klv KL.Final
open FlashProve.Compiler (asks Logged)

theorem asked_mem {α} {h : Hash} {y} : ∀ {A : DeterministicAlgorithm α}, y ∈ asks h A.toSrc → HashCore.bitsOfBytes y ∈ A.asked h
  | .done _, m => nomatch m
  | .query x k, m => by
    obtain m | m := List.mem_append.1 m
    · split at m
      · cases List.mem_singleton.1 m; exact .inl ‹_›
      · cases m
    · exact .inr (asked_mem m)

abbrev Inj (H : HashCore.Game.Log) : Prop := ∀ x y d, (x, d) ∈ H → (y, d) ∈ H → x = y

theorem log_of {h : Hash} {A B : DeterministicAlgorithm Bool} (inj : Set.InjOn h (A.asked h ∪ B.asked h)) :
    ∃ H, Inj H ∧ Logged h H (asks h A.toSrc) ∧ Logged h H (asks h B.toSrc) := by
  refine ⟨(asks h A.toSrc ++ asks h B.toSrc).map fun x => (x, HashCore.Game.fn h x), fun x y d u v => ?_,
    fun x u => List.mem_map_of_mem (List.mem_append_left _ u), fun x u => List.mem_map_of_mem (List.mem_append_right _ u)⟩
  obtain ⟨_, s, ⟨⟩⟩ := List.mem_map.1 u; obtain ⟨_, t, e⟩ := List.mem_map.1 v; obtain ⟨rfl, z⟩ := Prod.mk.inj e
  exact HashCore.bitsOfBytes_injective (inj ((List.mem_append.1 s).imp asked_mem asked_mem) ((List.mem_append.1 t).imp asked_mem asked_mem)
    (Function.LeftInverse.injective HashCore.digestOfDig_digOfDigest z.symm))

section
open Tie
variable {H : HashCore.Game.Log} (inj : Inj H) {T T' : Papers} {x x' : Half}
include inj

theorem deep_only (u : Deep T H) (v : Deep T' H) (e : T.indexFrame = T'.indexFrame) : indexBytes T = indexBytes T' ∧ dataOf T = dataOf T' := by
  rw [Deep, e] at u; rw [Deep] at v
  split_ifs at u v with x y
  · exact ⟨indexBytes_none x y, by simp only [dataOf, readsOf, frontOf, x, y, ne_eq, not_true, and_false, if_false]; rfl⟩
  · obtain ⟨_, v, -⟩ := v; cases u.symm.trans v
  · obtain ⟨_, u, -⟩ := u; cases v.symm.trans u
  obtain ⟨_, p, _, a, u⟩ := u; obtain ⟨_, q, _, b, v⟩ := v; cases p.symm.trans q
  obtain ⟨k, d⟩ := head_eq (u.only inj v); cases (List.map_injective_iff.2 fun _ _ => bytes_inj') d
  have z : dataOf T = dataOf T' := List.map_injective_iff.2 (fun _ _ => Quick.Run.L_inj) (Relator.LeftUnique.forall₂ (R := fun x d => (x, d) ∈ H) (fun _ _ _ a b => inj _ _ _ a b) a b)
  exact ⟨show indexText T _ = indexText T' _ by rw [indexText, indexText, k, z], z⟩

theorem sees_only (u : Sees x H) (v : Sees x' H) (has : x.part.near.isSome ∧ x'.part.near.isSome) (e : x.indexFrame = x'.indexFrame) : onceBytes x = onceBytes x' ∧ onceData x = onceData x' := by
  obtain ⟨_, p, _, a, u⟩ := u has.1; obtain ⟨_, q, _, b, v⟩ := v has.2; cases p.symm.trans (e ▸ q)
  have k := code_inj (u.only inj v); simp only [Prod.mk.injEq] at k
  cases (List.map_injective_iff.2 fun _ _ => bytes_inj') k.2.2.2
  have z : onceData x = onceData x' := List.map_injective_iff.2 (fun _ _ => Quick.Run.L_inj) (Relator.LeftUnique.forall₂ (R := fun x d => (x, d) ∈ H) (fun _ _ _ a b => inj _ _ _ a b) a b)
  exact ⟨by simp only [onceBytes, k.1, k.2.1, k.2.2.1, z], z⟩

theorem sees_apart (u : Sees x H) (has : x.part.near.isSome) (v : Deep T H) : x.indexFrame ≠ T.indexFrame := fun e => by
  obtain ⟨_, p, _, -, u⟩ := u has; rw [Deep, ← e, p] at v; split at v; · cases v
  obtain ⟨_, q, _, -, v⟩ := v; cases q
  have k := code_inj (u.only inj v); simp only [Prod.mk.injEq, onceHead, indexHead] at k
  have b := k.1.2.2; rw [kindsOf, ← k.1.2.1] at b; cases b

theorem text_only {a b : String} {u} (p : Names H (FlashProve.Compiler.tagged 9 a.toUTF8.toList) u) (q : Names H (FlashProve.Compiler.tagged 9 b.toUTF8.toList) u) : a = b := by
  have := FlashProve.Compiler.tagged_inj (by omega) (p.only inj q)
  rw [Proofs.Surface.toList_eq, Proofs.Surface.toList_eq] at this
  exact String.toByteArray_inj.1 (Quick.Run.L_inj this)
end

/-- What a log holds of a length variant whose labels pass. -/
structure Holds (x : Picked) (H : HashCore.Game.Log) : Prop where
  known : ∀ k, Tie.Known x.texts x.files.schedules x.files.layout k H
  part : ∀ t ∈ x.part, Tie.Names H (FlashProve.Compiler.tagged 9 t.toUTF8.toList) (Tie.statedIn x.safeguardFrame)
  model : ∀ t ∈ x.modelPart, Tie.Names H (FlashProve.Compiler.tagged 9 t.toUTF8.toList) (Tie.statedIn x.frame)
  whole : ∀ t ∈ x.statement, Tie.Names H (FlashProve.Compiler.tagged 9 t.toUTF8.toList) x.states
  deep : Tie.Deep x.files.schedules H
  sees : ∀ g, Tie.Sees (Tie.halfAt x.files.schedules g) H

open FlashProve.Compiler in
theorem holds {x : Picked} {h H} (logged : Logged h H (asks h (Once.tie x))) (yes : (Once.tie x).evaluate h = true) : Holds x H := by
  have o := Tie.onceOpens logged yes; have d := Tie.deepOpens o.1.1 o.1.2
  refine ⟨d.1.1, d.1.2.2.1, d.1.2.2.2, fun t m => ?_, d.2, o.2⟩
  obtain ⟨⟨logged, yes⟩, -⟩ := o
  rw [show x.statement = some t from m] at logged yes
  simp only [Tie.tie, evaluate_bind, evaluate_pure, evaluate_mapM, decide_eq_true_eq, List.map_map, Function.comp_def, evaluate_hash', asks_bind, asks_mapM, asks_hash, asks_pure, logged_append] at logged yes
  exact ⟨_, logged.2.2.2.2.1 _ (.head _), yes.1.2.1.trans (List.append_nil _)⟩

variable {V : ParsedVerifierDescription} {version data} {raw : Fin (V.last + 1) → RawVerifierDescription} (read : ∀ i, (raw i).ReadAs (V.variant i)) (x : DomainSeparators)

theorem check_src (c : Chosen ⟨version, V.last, raw, data⟩ V) (i : ℕ) : checkSeparators ⟨version, V.last, raw, data⟩ x i = pure false ∨
    ∃ j : Fin (V.last + 1), j = i ∧ (checkSeparators ⟨version, V.last, raw, data⟩ x i).toSrc = Once.tie (pickedOf read x j) := by
  unfold checkSeparators; rw [KL.Final.shut_cond]
  rw [show Statements.chosen _ = some V from c]
  dsimp only
  split; swap; · exact .inl rfl
  next a =>
  obtain ⟨j, rfl⟩ : ∃ j : Fin (V.last + 1), j = i := ⟨⟨i, Nat.lt_succ_of_le a.1⟩, rfl⟩
  refine .inr ⟨j, rfl, ?_⟩
  simp only [Fin.ofNat_val_eq_self]
  exact hashes_toSrc read x j

structure Variant where
  verifierDescription : ParsedVerifierDescription
  i : Fin (verifierDescription.last + 1)
  raw : RawVerifierDescription
  read : raw.ReadAs (verifierDescription.variant i)
  spec : String
  hasSpec : raw.statement = some spec
abbrev Variant.setup (c : Variant) : KL.Final.Setup := c.verifierDescription.rooms.setup c.i
theorem Variant.reads (c : Variant) : c.setup.Read c.raw.pin c.raw.texts (some c.spec) c.raw.tokens := c.hasSpec ▸ c.read.1

/-- Public parameters, read at a length variant. -/
structure At (pp : SeparatedParameters flashProveChecker flashProveTranslator) (i : ℕ) where
  c : Variant
  is : c.i = i
  chosen : Chosen pp.description c.verifierDescription
  tells : Says pp.onTensors pp.shapes c.verifierDescription
  ties : ∃ key, KL.Dsl.Inputs.Ties ⟨pp.spec.toSpec, pp.parameters.value, key, pp.description.data, none⟩ c.setup.schedules c.setup.layout c.spec

def At.picked {pp i} (a : At pp i) : Picked := let x := pp.separators
  ⟨Variant.setup a.c, a.c.raw.texts, some a.c.spec, ⟨_, _, Variant.reads a.c⟩, x.label, x.label', x.proofLabel, x.proofLabel', x.batchLabel i, x.specDigest i, x.indexLabel i, x.commitIndexLabels⟩

theorem at_or (pp : SeparatedParameters flashProveChecker flashProveTranslator) (i : ℕ) : checkSeparators pp.description pp.separators i = pure false ∨
    ∃ a : At pp i, (checkSeparators pp.description pp.separators i).toSrc = Once.tie a.picked := by
  obtain ⟨V, c, tells⟩ := reads pp
  obtain ⟨-, -, ⟨-, yes, -⟩, -⟩ := check_gives pp.passes
  replace yes := (of_decide_eq_true yes).2.2
  obtain ⟨⟨spec, par, ⟨version, last, raw, data⟩, passes⟩, labels⟩ := pp
  obtain rfl : V.last = last := c.is.1
  have read := Is.read c.is
  refine (check_src read labels c i).imp_right ?_
  rintro ⟨j, rfl, e⟩
  obtain ⟨key, -, k⟩ := List.any_eq_true.1 (List.all_eq_true.1 yes j (List.mem_finRange j))
  obtain ⟨text, has, k⟩ := (Option.any_eq_true ..).1 (of_decide_eq_true k).2
  replace k := ((KL.Door.or_iff.1 k).resolve_left fun y => nomatch y.1).2; rw [KL.Final.shut_cond] at k
  let t : Variant := ⟨V, j, raw j, read j, text, has⟩
  have tie : KL.Dsl.Inputs.Ties ⟨spec.toSpec, par.value, key, data, none⟩ t.setup.schedules t.setup.layout text := by
    obtain no | ⟨-, T, p, q⟩ := KL.Main.pinned_eq false (fun T laid => KL.Dsl.Inputs.ties ⟨spec.toSpec, par.value, key, data, none⟩ T (laidBy laid) text) (raw j).pin (raw j).texts
    · cases no.symm.trans k
    obtain rfl : T = t.setup.schedules := (Prod.mk.inj (Except.ok.inj (p.symm.trans t.reads.read.1))).1
    exact t.reads.read.2 ▸ KL.Dsl.Inputs.ties_sound _ (q.symm.trans k)
  refine ⟨⟨t, rfl, c, tells, key, tie⟩, e.trans (congrArg Once.tie ?_)⟩
  replace has : (raw j).statement = some text := has
  unfold pickedOf At.picked
  congr 1

theorem few (pp : SeparatedParameters flashProveChecker flashProveTranslator) (i : ℕ) : (checkSeparators pp.description pp.separators i).toRandomized.QueryBound 138 := by
  obtain e | ⟨a, e⟩ := at_or pp i
  · rw [e]; exact trivial
  rw [← RandomizedAlgorithm.queryBound_toSrc, DeterministicAlgorithm.toSrc_toRandomized, e]
  exact FlashProve.Compiler.FewAlg.queryBound (Once.Brought.tie_few _)

theorem both {pp pp' : SeparatedParameters flashProveChecker flashProveTranslator} {i i' h} (pass : PassWithoutCollision h pp pp' i i') :
    ∃ (a : At pp i) (b : At pp' i') (H : _), Inj H ∧ Holds a.picked H ∧ Holds b.picked H := by
  obtain ⟨u, v, inj⟩ := pass
  obtain ⟨H, inj, p, q⟩ := log_of inj
  dsimp only at u v p q
  obtain e | ⟨a, e⟩ := at_or pp i; · exact absurd u (by erw [e]; nofun)
  obtain e' | ⟨b, e'⟩ := at_or pp' i'; · exact absurd v (by erw [e']; nofun)
  rw [← DeterministicAlgorithm.evaluate_toSrc] at u v
  erw [e] at u p; erw [e'] at v q
  exact ⟨a, b, H, inj, holds p u, holds q v⟩

end Proofs.Extra.Labels
