-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalWholeValid.lean: a claim that holds is valid for the whole spec, with the flag that klv policy computes. -/
import KL.FinalWholeSpec
import KL.ReadBits
namespace KL.Eval
open Dsl
theorem bit_named (last : Bool) (x) : ∀ l : List (String × Bool), (Says.number (l.map (·.2) ++ [last])).testBit ((l.map (·.1)).idxOf x) = (l.lookup x).getD last
  | [] => by cases last <;> simp [Says.number]
  | (y, b) :: l => by
    by_cases e : y = x; · subst e; cases b <;> simp [Says.number]
    rw [List.map_cons, List.map_cons, List.idxOf_cons_ne _ e, Nat.testBit_succ, List.lookup_cons, beq_false_of_ne (Ne.symm e), ← bit_named last x l]
    congr 1; have := b.toNat_le; simp only [Says.number, List.cons_append, List.foldr]; omega
theorem lookup_once {l : List (String × Bool)} {x b} (m : (x, b) ∈ l) (one : (l.map (·.1)).count x ≤ 1) : l.lookup x = some b := by
  induction l with
  | nil => cases m
  | cons y l ih =>
    obtain ⟨y, c⟩ := y; rw [List.map_cons, List.count_cons] at one; rw [List.lookup_cons]; by_cases e : y = x
    · subst e; rw [beq_self_eq_true]; obtain m | m := List.mem_cons.1 m; · cases m; rfl
      have := List.count_pos_iff.2 (List.mem_map_of_mem (f := (·.1)) m); simp only [beq_self_eq_true, if_true] at one this; omega
    rw [beq_false_of_ne (Ne.symm e)]; exact ih ((List.mem_cons.1 m).resolve_left fun k => e (Prod.mk.inj k).1.symm) (by omega)
variable {E X ex tokens} {spec : Spec} (sits : sits E X ex tokens spec) (g R r)
include sits
/-- The number has each bit that is revealed once at the place of its name. -/
theorem wire_named : let all := (spec.blocksIn g).flatMap (·.revealed R r); all.map (·.1) = spec.blocks.flatMap (·.shown) ∧
    ∀ x, (all.map (·.1)).count x = 1 → (wire (spec.blocksIn g) R r).testBit ((spec.blocks.flatMap Entry.wiredIn).idxOf x) = decide (all.lookup x = some true) := by
  have kind t (m : t ∈ spec.blocks) (x s) {p : Constraint → Bool} (h : ∀ c, p c = decide (c.name = s)) : ((spec.shelf.block (valuesIn spec.shelf.pitch g) (spec.guards.place spec.vocab) t).items.lookup x).any p = (t.items.lookup x).any (·.isNode s) := by
    rw [funext h]; dsimp only [Shelf.block]; rw [lookup_map (fun n v => spec.shelf.item _ (spec.guards.place spec.vocab n) v)]; cases e : t.items.lookup x; · rfl
    exact (item_name (of_decide_eq_true ((of_decide_eq_true ((of_decide_eq_true sits).2.2.1 t m)).1 _ (mem_of_lookup e))).1 ..).symm
  have names t (m : t ∈ spec.blocks) : ((spec.shelf.block (valuesIn spec.shelf.pitch g) (spec.guards.place spec.vocab) t).revealed R r).map (·.1) = t.shown := by
    rw [ConstraintSet.revealed, List.map_map]; exact (List.map_id' _).trans (List.filter_congr fun x _ => congrArg (!·) (kind t m x _ fun c => by cases c <;> rfl))
  let laid (B : ConstraintSet) := let l := B.revealed R r; l.filter (fun y => y.1 ≠ "flag" ∧ !(B.items.lookup y.1).any (· matches .piece)) ++ l.filter (·.1 = "flag")
  intro all; refine ⟨by unfold all; rw [Spec.blocksIn, List.flatMap_map, List.map_flatMap]; exact List.flatMap_congr names, fun x one => ?_⟩
  have e : spec.blocks.flatMap Entry.wiredIn = ((spec.blocksIn g).flatMap laid).map (·.1) := by
    rw [Spec.blocksIn, List.flatMap_map, List.map_flatMap]; refine List.flatMap_congr fun t m => ?_
    rw [Entry.wiredIn, ← names t m]; simp only [laid, List.map_append, List.filter_map, Function.comp_def]
    refine congrArg (List.map _ · ++ _) (List.filter_congr fun y _ => ?_); rw [kind t m y.1 "Piece" fun c => by cases c <;> rfl]
  rw [e, show wire _ R r = Says.number (((spec.blocksIn g).flatMap laid).map (·.2) ++ [_]) by rw [List.map_flatMap]; rfl, bit_named]
  obtain ⟨⟨z, b⟩, m, rfl⟩ := List.mem_map.1 (List.count_pos_iff.1 (one.ge.trans_lt' one_pos)); rw [lookup_once m one.le]
  cases k : ((spec.blocksIn g).flatMap laid).lookup z
  · obtain ⟨B, i, m⟩ := List.mem_flatMap.1 m; have no := List.lookup_eq_none_iff.1 k
    have flag := fun z => no _ (List.mem_flatMap.2 ⟨B, i, List.mem_append_right _ (List.mem_filter.2 ⟨m, z⟩)⟩); have rest := fun z => no _ (List.mem_flatMap.2 ⟨B, i, List.mem_append_left _ (List.mem_filter.2 ⟨m, z⟩)⟩)
    obtain ⟨y, -, k⟩ := List.mem_map.1 m; obtain ⟨rfl, rfl⟩ := Prod.mk.inj k; simp only [bne_self_eq_false, Bool.false_eq_true, imp_false, decide_eq_true_eq, not_and, Bool.not_eq_true', Bool.not_eq_false] at flag rest
    replace rest := rest flag; rw [if_neg flag, ConstraintSet.bitOfName]; revert rest; rcases B.items.lookup y with _ | c; · exact nofun
    cases c <;> simp [ConstraintSet.bit]
  obtain ⟨B, i, j⟩ := List.mem_flatMap.1 (mem_of_lookup k)
  have := lookup_once (List.mem_flatMap.2 ⟨B, i, (List.mem_append.1 j).elim List.mem_of_mem_filter List.mem_of_mem_filter⟩ : _ ∈ all) one.le
  rw [lookup_once m one.le] at this; cases this; simp
/-- **klv policy computes the outer flag**, if each bit that the flag reads is revealed once. -/
theorem policy_eq {whole : Spec} (fine : ∀ rule ∈ whole.outerFlag, ∀ x ∈ rule.reads, (whole.inner.blocks.flatMap (·.shown) ++ whole.outerBits).count x = 1) (a : spec.blocks.flatMap (·.shown) = whole.inner.blocks.flatMap (·.shown)) (b : spec.blocks.flatMap Entry.wiredIn = whole.inner.blocks.flatMap Entry.wiredIn) {others : String → Bool} {f} :
    let l := (spec.blocksIn g).flatMap (·.revealed R r) ++ whole.outerBits.map fun name => (name, others name)
    withOuterFlag whole f l = l ++ (Entry.policy whole (wire (spec.blocksIn g) R r) others).toList.map ("flag", ·) := by
  dsimp only; rw [withOuterFlag, Entry.policy, Option.toList_map, List.map_map]
  refine congrArg _ (List.map_congr_left fun rule k => congrArg _ (Rule.holds_congr fun x i => ?_))
  have one := fine rule (Option.mem_toList.1 k) x i; obtain ⟨names, wired⟩ := wire_named sits g R r
  rw [List.count_append, ← a, ← names] at one; rw [Entry.bitNamed]; split <;> rename_i o
  · have := List.count_pos_iff.2 o
    rw [lookup_once (b := others x) (List.mem_append_right _ (List.mem_map_of_mem (f := fun name => (name, others name)) o)) (by rw [List.map_append, List.map_map, List.count_append]; exact (congrArg (_ + List.count x ·) (List.map_id' _)).trans_le one.le)]; rfl
  rw [List.count_eq_zero.2 o] at one; rw [← b, wired x one, List.lookup_append]
  obtain ⟨⟨_, b⟩, u, rfl⟩ := List.mem_map.1 (List.count_pos_iff.1 (one.ge.trans_lt' one_pos)); rw [lookup_once u one.le]; cases b <;> rfl
end KL.Eval
namespace KL.Final.OnRequests.Claim
open KL.Dsl
/-- Valid for the whole spec with its files put in: model, constraints and judges are read from the secrets and are members, the number on the wire and the judges' bits are the revealed ones, and Entry.policy gives the flag (no tie to klv's run here). -/
def Valid (claim : Claim) (served : KL.Spec.Tensors × KL.Spec.Tensors) (secret : String → Option (KL.Spec.Tensors × Eval.JudgeModelValues)) : Prop :=
    let spec := claim.spec.resolved claim.served.contents; let request := Eval.Request.ofWire claim.asked
    ∃ model ∈ spec.inner.opened served.1, ∃ set block, (spec.inner.blocksIn served.2 = [set] ∧ spec.inner.blocks = [block]) ∧ ∃ outer : Eval.JudgeModels, (claim.spec.Reads claim.named secret outer ∧ claim.spec.Names claim.named) ∧
      (Eval.IsMember spec model ∧ set.IsMember spec.inner block ∧ outer.IsMember spec claim.named) ∧
      ∃ inner, claim.request.bits = Eval.wire [set] (Eval.eval spec model) request ∧ inner = set.revealed (Eval.eval spec model) request ∧
        Eval.IsValidWithJudgeModels spec claim.named model set outer request (Eval.inOrder spec (inner ++ spec.outerBits.map (fun name => (name, claim.others name)) ++ (Entry.policy claim.spec claim.request.bits claim.others).toList.map ("flag", ·)))
/-- **A claim that is shown and holds is valid for the whole spec.** -/
theorem Holds.valid {judges} {claim : Claim} {told : _ × ToldAhead judges} {accepted served secret} (holds : claim.Holds served secret) (shown : claim.Shown told accepted) : claim.Valid served secret := by
  obtain ⟨weights, numbers⟩ := served
  obtain ⟨⟨-, M, m, B, t, ⟨one', block⟩, ⟨member, members⟩, ⟨_, valid⟩, bits⟩, names, X, given, outer, others⟩ := holds; obtain ⟨⟨own, _, -, _, -, tie⟩, -⟩ := shown; have fine : claim.spec.outerFaults = [] := own ▸ tie.checked.2.1; replace own : claim.served.own = claim.spec.inner := congrArg Spec.inner own; obtain ⟨_, _, _, sits⟩ := tie.sits
  unfold Valid; intro spec request
  have inner : spec.inner = claim.served.read := by rw [Inputs.read, own]; simp only [spec, Spec.inner, Spec.resolved, Spec.filled, List.map_map]; rfl
  have same : spec.judges = claim.spec.judges ∧ spec.outerFlag = claim.spec.outerFlag ∧ spec.start = claim.spec.start := by
    refine ⟨?_, ?_, ?_⟩
    · simp only [spec, Spec.judges, Spec.resolved, Spec.filled, List.flatMap_map]; rfl
    · simp only [spec, Spec.outerFlag, Spec.resolved, Spec.filled, List.findSome?_map]; rfl
    simp only [spec, Spec.start, Spec.resolved, Spec.filled, List.head?_map, Option.bind_map]; rfl
  have run M : Eval.eval spec M = Eval.eval claim.served.read M := by rw [← inner]; rfl
  have named : spec.outerBits = claim.spec.outerBits := by rw [Spec.outerBits, same.1]; rfl
  have texts {β} (f : Constraints → List β) (h : ∀ b t, f { b with tokenizer := t } = f b) : claim.served.read.blocks.flatMap f = claim.spec.inner.blocks.flatMap f := by
    rw [Inputs.read, own]; simp only [Spec.resolved, Spec.filled, List.flatMap_map, h]
  rw [inner, named]; simp only [run]
  refine ⟨M, m, B, t, ⟨one', block⟩, X, ⟨given, names⟩, ⟨by rw [← inner] at member; exact member, members, by rwa [Eval.JudgeModels.IsMember, same.1]⟩, _, bits, rfl, _, by rw [inner]; exact valid, ?_⟩
  have policy := Eval.policy_eq sits numbers (Eval.eval claim.served.read M) request (Spec.outerFlag_reads fine) (texts _ fun _ _ => rfl) (texts _ fun _ _ => rfl) (others := claim.others) (f := B.bitOfName (Eval.eval spec M) request)
  rw [show claim.served.read.blocksIn numbers = [B] from one', List.flatMap_singleton] at policy
  refine congrArg _ ?_; rw [show X.bits spec _ _ = _ from .trans (by rw [Eval.JudgeModels.bits, same.1, same.2.2]; rfl) others, bits, Eval.withOuterFlag, same.2.1, valid.2.2.1]; exact policy.symm
end KL.Final.OnRequests.Claim
