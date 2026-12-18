-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Extra.DeployTop
import Proofs.Extra.ShowServices
import Proofs.Extra.SlotsFront
import Proofs.Goals.ExtraSlotsTogether
import Proofs.Iop.Requests

/-! Deployments may show requests or bits later. -/

open Statements in
theorem Proofs.Extra.lookup_bits [BEq (ℕ × (ProofRequest ⊕ ℕ))] [LawfulBEq (ℕ × (ProofRequest ⊕ ℕ))] {R : ℕ × ProofRequest → Bytes × Bytes → Prop} {l l'} (k : List.Forall₂ R l l') {slot bits}
    (m : (slot, Sum.inr bits) ∈ l.flatMap fun (slot, r) => [(slot, Sum.inl r), (slot, .inr r.bits)]) : ∃ r c o, R (slot, r) (c, o) ∧ r.bits = bits ∧
    ((l.flatMap fun (slot, r) => [(slot, Sum.inl r), (slot, .inr r.bits)]).zip (l'.flatMap fun (c, o) => [(c, o), ([], o)])).lookup (slot, Sum.inr bits) = some ([], o) := by
  induction k with
  | nil => cases m
  | @cons a b _ _ h _ ih =>
    by_cases e : (slot, Sum.inr bits) = (a.1, (.inr a.2.bits : ProofRequest ⊕ ℕ))
    · cases e; exact ⟨a.2, b.1, b.2, h, rfl, by simp [List.lookup_cons, beq_eq_false_iff_ne.2]⟩
    · obtain ⟨r, c, o, x, y, z⟩ := ih (by simpa [e] using m)
      exact ⟨r, c, o, x, y, by simpa [List.lookup_cons, beq_eq_false_iff_ne.2, beq_eq_false_iff_ne.2 e] using z⟩

open Statements in
theorem Proofs.Extra.bits_pass {P : HolographicProtocol} {h C C' r p key c o} {s : ProofStrings} (ok : (decides (P.checkAll C C' r (p, key, { s with slotString := c }) o)).evaluate h = true) :
    (decides (P.checkWithoutMessages C C' ⟨slotNumber c, r.bits, o⟩ (p, key, s))).evaluate h = true := ((Proved.requestInTwoChecks P h C C' r p key { s with slotString := c } o s.slotString).1 ok).2.2.2

open Statements Proofs.Extra.Deploy Proofs.Extra.Lift.Deployed in
theorem Proved.systemsOpenSlots : delta% Statements.Goal.systemsOpenSlots := by
  refine ⟨fun z s F H a hash keys made t n k session view seen => ?_, (wrapped_hide both_wraps Proofs.Extra.Deploy.read).imp fun S => .imp_right fun k ι z H s F a N J t b => ?_⟩
  · intro turns m slot bits answer call
    obtain ⟨_, made', serves⟩ := (Proved.systemsAreCompleteAndHide.1 z s F H a).2.2.2 hash
    cases Option.mem_unique made made'
    obtain ⟨early, -, all, ran, -, same, each⟩ := (Proved.batchProversDiscloseLater.1 _ _ _ t).2 hash keys n k session view seen
    obtain ⟨x, ⟨C, strings, own⟩, at', item, got⟩ := each _ _ _ call
    obtain ⟨pub, -, -, servers, -⟩ := serves _ _ early all ran
    obtain _ | ⟨i, _ | ⟨p, shown⟩⟩ | _ := x
    any_goals cases item
    have mem := List.mem_of_getElem? at'
    obtain ⟨-, front, -, -, -, shows⟩ := servers i
    obtain ⟨-, named, pass⟩ := shows (some (p, shown)) strings own (List.mem_filterMap.2 ⟨_, mem, by simp [KeyedSystem.Step.at]⟩)
    obtain ⟨r, c, o, ⟨rfl, ok⟩, rfl, found⟩ := @Proofs.Extra.lookup_bits (@instBEqOfDecidableEq _ fun _ _ => Classical.propDecidable _) inferInstance _ _ _ pass _ _ item
    obtain rfl : C = (pub i).1 := front _ _ mem
    refine ⟨i, p, _, strings, o, ?_, got.trans (congrArg Option.toList found), by rw [named]; exact Proofs.Extra.bits_pass ok⟩
    have e := congrArg (List.map fun y => (y.1, y.2.1)) same
    rw [List.map_filterMap, List.map_map] at e
    rw [show turns = _ from (List.filterMap_congr fun | (.inl _, _), _ => rfl | (.inr _, _), _ => rfl).trans e, List.getElem?_map, at']; rfl
  intro Hides
  have all ε (k : ∀ calls, StatefulProver.ZeroKnowledge (fun a => (z a).translated.index) (fun a => ((z a).translated.prover (H a) (s a) (F a)).disclosingBitsLater readTurn splitAnswer t) (S <| z ·) calls
      fun n _ => if n ≤ 2 ^ 64 then ε else 1) : Hides ε := fun calls =>
    Eq.mp (congrArg (StatefulProver.ZeroKnowledge _ · _ _ _) (funext fun a => congrArg (StatefulProver.disclosingBitsLater _ · _ _) (funext fun y => by cases y <;> rfl))) (k calls)
  exact (k ι z H s F a N J t b).imp (fun k => all _ (k · fun _ _ => trivial)) fun k c => all _ (k c · fun _ _ => trivial)
