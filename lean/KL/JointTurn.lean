-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/JointTurn.lean: commitments, batches, roots and bonds follow a permutation of IDs. After KL/StarOnly. -/
import KL.JointTurned
import KL.KitsTroupe
set_option autoImplicit false
set_option linter.ambiguousOpen false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
noncomputable section
open scoped ENNReal Classical
namespace FlashProve.Compiler.Joint
open VerifiableInference Ride Star Kits
open HashCore (bitsOfBytes bitsOfBytes_injective)
open RandomizedOracleAlgorithm (each)
attribute [-simp] evaluate_hash
local notation "DA" => DeterministicOracleAlgorithm
variable {α N X W G V Report : Type} {σ : Digest → Digest} {h h' : Hash}
def movedRelease (σ : Digest → Digest) (a : Release N) : Release N := { a with commitment := σ a.commitment, statement n := do pure (digestBytes (σ a.commitment) ++ (← a.statement n).drop 32) }
/-- No proof of the commitment begins as a batch. -/
def Other (P : Committed N X) : Prop := ∀ l ∈ [P.label, P.sampleLabel], l ∈ ["link", "link2", "weights", "safeguard", "sample", "sample2"]
def Twin (σ : Digest → Digest) (s s' : Side) : Prop := ∃ c v, List.length v = 64 ∧ s.statement = digestBytes c ++ v ∧ s' = { s with statement := digestBytes (σ c) ++ v }
namespace Turned
local notation "Same" => Only h fun y => h' y = h y
theorem eq : ∀ {x : DA α}, Same x → x.evaluate h' = x.evaluate h
  | .done _, _ => rfl
  | .query y f, o => (congrArg (fun d => (f d).evaluate h') (o y (.head _))).trans (eq fun z m => o z (.tail _ m))
variable (t : Turned σ h h')
include t
theorem tag (u : ℕ) (x : Bytes) (m : u < 128 ∧ u ≠ 7 ∧ u ≠ 2 := by decide) : Same (hash (tagged u x)) := only_hash (t.rest _
  (fun _ e => m.2.1 (HashCore.Hide.Twin2.tagged_use m.1 (by decide) (bitsOfBytes_injective e)).1) fun _ e => m.2.2 (HashCore.Hide.Twin2.tagged_use m.1 (by decide) (bitsOfBytes_injective e)).1)
theorem even {b : Bytes} (e : Even b.length) : Same (hash b) := only_hash (t.rest _ (fun _ u => HashCore.Hide.Twin2.tagged_even e (bitsOfBytes_injective u).symm) fun _ u => HashCore.Hide.Twin2.tagged_even e (bitsOfBytes_injective u).symm)
theorem link {s label d} (l : List.length s = 32) (m : label ∈ innerLabels ++ ["link", "link2", "weights", "safeguard", "sample", "sample2"]) : Same (chain s label d) ∧ ((chain s label d).evaluate h).state.length = 32 :=
  have fit : ∀ a ∈ "batch" :: (innerLabels ++ ["link", "link2", "weights", "safeguard", "sample", "sample2"]), Ride.Fit a := by simp [Ride.Fit, innerLabels]; decide
  only_chain (t.rest _ (fun _ e => absurd (HashCore.Hide.Twin2.tagged_use (by decide) (by decide) (bitsOfBytes_injective e)).1 (by decide)) fun _ e => by
    obtain rfl := (chainInput_inj l length_zeros (fit _ (.tail _ m)) (fit _ (.head _)) e).2.1; simp [innerLabels] at m)
theorem levelAbove : ∀ l : List Bytes, (∀ d ∈ l, d.length = 32) → Same (levelAbove l)
  | [], _ | [_], _ => only_pure _
  | a :: b :: l, all => (t.even (by rw [List.length_append, all a (by simp), all b (by simp)]; decide)).bind ((levelAbove l fun d m => all d (by simp [m])).bind (only_pure _))
theorem levelsAbove : ∀ (k : ℕ) (l : List Bytes), (∀ d ∈ l, d.length = 32) → Same (levelsAbove k l)
  | 0, _, _ => only_pure _
  | j + 1, l, all => (t.levelAbove l all).bind ((levelsAbove j _ ((levelAbove_facts h l).2.1 all)).bind (only_pure _))
theorem fours : ∀ l : List Bytes, (∀ d ∈ l, d.length = 32) → Same (levelOfFours l)
  | [], _ | [_], _ | [_, _], _ | [_, _, _], _ => only_pure _
  | a :: b :: c :: d :: l, all => (t.even (by simp only [List.length_append, all a (by simp), all b (by simp), all c (by simp), all d (by simp)]; decide)).bind ((fours l fun d m => all d (by simp [m])).bind (only_pure _))
theorem build {shape : TreeShape} {leaves : Leaves} (even : shape.EvenAt leaves) : Same (shape.build leaves) := by
  have leaf (rule : LeafRule) place salt content (even : rule = .whole → Even (List.length content)) : Same (rule.hash place salt content) := by
    cases rule with
    | salted tree padded => exact t.tag 1 _
    | whole => exact t.even (even rfl)
    | parts count =>
      refine (only_mapM fun i _ => ?_).bind ?_ <;> dsimp only <;> split
      exacts [t.even (by rw [‹List.length _ = _›]; decide), t.tag 16 _, t.even (Ride.even_flatten (by simp)), t.tag 18 _]
  refine (only_mapM fun place m => leaf _ _ _ _ fun e => even e place (List.mem_range.1 m)).bind ?_
  have long : ∀ d ∈ ((List.range shape.leaves).mapM fun place => shape.rule.hash place (leaves place).1 (leaves place).2).evaluate h, d.length = 32 := by simp [length_leafHash]
  dsimp only
  split
  · exact (t.fours _ long).bind ((t.levelsAbove _ _ (levelOfFours_facts h _).2.1).bind (only_pure _))
  · exact (t.levelsAbove _ _ long).bind (only_pure _)
theorem flush {u : Transcript} (l : u.state.length = 32) : Same u.flush ∧ (u.flush.evaluate h).state.length = 32 := by
  unfold Transcript.flush
  split
  exacts [⟨only_pure _, l⟩, t.link l (by decide)]
theorem absorb {u : Transcript} (l : u.state.length = 32) (label data) (inner : label ∈ innerLabels := by decide) : Same (u.absorb label data) ∧ ((u.absorb label data).evaluate h).state.length = 32 :=
  have b := t.link (d := data) (t.flush l).2 (List.mem_append_left _ inner)
  ⟨(t.flush l).1.bind b.1, by rw [Transcript.absorb, evaluate_bind]; exact b.2⟩
theorem value (state : Bytes) : ∀ cell : Cell, Same (cell.value state) | .coin _ => t.tag 3 _ | .place _ => t.tag 8 _ | .bits _ _ => t.tag 12 _
theorem search (bits : ℕ) (state : Bytes) : ∀ tries first, Same (search bits state tries first)
  | 0, _ => only_pure _
  | tries + 1, first => (t.tag 44 _).bind (by
    split
    exacts [only_pure _, search bits state tries _])
theorem string (l) : (drawString l).evaluate h' = (drawString l).evaluate h := eq (only_mapM fun _ _ => t.tag 11 _)
theorem statement (n c a b) : ∃ v, List.length v = 64 ∧ (statementOf n c a b).evaluate h = digestBytes c ++ v ∧ (statementOf n (σ c) a b).evaluate h' = digestBytes (σ c) ++ v := by
  simp only [statementOf, evaluate_bind, evaluate_pure, eq (t.tag 9 _), List.append_assoc]
  exact ⟨_, by simp, rfl, rfl⟩
variable [DecidableEq N]
theorem run (s : Strategy N α) : s.EvenLeaves → ∀ (u : Transcript) trees file, u.state.length = 32 → Same (s.run u trees file) := by
  induction s with
  | done => exact fun _ _ _ _ l => only_pure _
  | message _ _ ih => exact fun e _ _ _ l => ih e _ _ _ l
  | oracle _ _ _ _ ih => exact fun e _ _ _ l => (t.build e.1).bind ((t.absorb l _ _).1.bind (ih e.2 _ _ _ (t.absorb l _ _).2))
  | coins _ _ ih => exact fun e _ _ _ l => (t.flush l).1.bind ((only_mapM fun _ _ => t.value _ _).bind (ih _ (e _) _ _ _ (t.flush l).2))
  | draw _ _ ih => exact fun e _ _ _ l => have a := t.absorb (t.flush l).2 "drawn" []
      (t.flush l).1.bind ((only_mapM fun _ _ => t.value _ _).bind (a.1.bind (ih _ (e _) _ _ _ a.2)))
  | answer _ _ marked _ ih =>
    intro e _ _ _ l
    cases marked
    exacts [(t.flush l).1.bind (ih e _ _ _ (t.flush l).2), (t.absorb l "open" []).1.bind (ih e _ _ _ (t.absorb l "open" []).2)]
  | work _ _ ih => exact fun e _ _ _ l => have a d := t.absorb (t.flush l).2 "c" d
      (t.flush l).1.bind ((t.search _ _ _ _).bind ((a _).1.bind (ih _ (e _) _ _ _ (a _).2)))
theorem write {a : Attempts N α} (even : ∀ c, (a c).2.EvenLeaves) {label} {u u' : Bytes → Bytes} (first : ∀ c, (chain zeros label (u' (a c).1)).evaluate h' = (chain zeros label (u (a c).1)).evaluate h) (retry trees) :
    (a.write retry label u' trees).evaluate h' = (a.write retry label u trees).evaluate h := by
  have one c := eq (t.run _ (even c) ((chain zeros label (u (a c).1)).evaluate h) trees [] (length_digestBytes _))
  simp only [Attempts.write, evaluate_bind, evaluate_pure, first, one, apply_ite (DeterministicOracleAlgorithm.evaluate _)]
theorem batch {a : Attempts N α} (even : ∀ c, (a c).2.EvenLeaves ∧ (a c).1.length = 2) (x c v y c' v') (l : List.length v = 64 ∧ List.length y = 64 ∧ List.length v' = 64) (retry trees) :
    (a.write retry "batch" (x ++ (digestBytes (σ c) ++ v) ++ · ++ (y ++ (digestBytes (σ c') ++ v'))) trees).evaluate h' = (a.write retry "batch" (x ++ (digestBytes c ++ v) ++ · ++ (y ++ (digestBytes c' ++ v'))) trees).evaluate h :=
  t.write (fun c => (even c).1) (fun k => congrArg (fun d => ({ state := digestBytes d } : Transcript)) (by
    have := t.named x c (v ++ (a k).1 ++ y) c' v' (by simp [l, even]) l.2.2
    simp only [chainInput, List.append_assoc] at this ⊢; exact this)) ..
variable {P : Committed N X} (plain : Plain P) (other : Other P)
include plain other
theorem release (s) {q : P.Prover} (even : ∀ a b c, (q.attempts s a b c).2.EvenLeaves) : (P.release s q).evaluate h' = movedRelease σ ((P.release s q).evaluate h) := by
  have first {l} d (m : l ∈ [P.label, P.sampleLabel]) := eq (t.link (d := d) length_zeros (List.mem_append_right _ (other l m))).1
  have made r : (digestOf (tagged 7 r)).evaluate h' = σ ((digestOf (tagged 7 r)).evaluate h) := t.made r
  simp only [Committed.release, Committed.point, Committed.commitment, Committed.fileHashes, plain.2.2, List.range_one, List.mapM_cons, List.mapM_nil, levels_one, evaluate_bind, evaluate_pure, eq (t.build (even_salted plain.1 _)), eq (t.build (even_salted plain.2.1 _)),
    eq (t.tag 21 _), first _ (.tail _ (.head _)), eq (t.value _ _), eq (t.build (shape := P.sealShape) (even_salted (by simp [Committed.sealShape, LeafRule.saltLength]) _)), made, t.write (even _ _) fun _ => first _ (.head _), movedRelease, bind_assoc, pure_bind,
    List.append_assoc, List.drop_left' (length_digestBytes _)]
theorem commit (l x r) : (P.commit l x r).evaluate h' = σ ((P.commit l x r).evaluate h) := by
  have := congrArg (·.commitment) (t.release plain other ((drawString l).evaluate h) (q := ⟨x, r, fun _ _ _ => ([], []), fun _ _ _ _ => ([], .done (([], fun _ => []), true))⟩) fun _ _ _ => trivial)
  simp only [movedRelease, Committed.release_commitment] at this; rw [← t.string, Committed.release_commitment] at this; exact this
theorem side (s) {q : P.Prover} (even : ∀ a b c, (q.attempts s a b c).2.EvenLeaves) : Twin σ ((sideOf ((P.release s q).evaluate h)).evaluate h) ((sideOf ((P.release s q).evaluate h')).evaluate h') := by
  simp only [sideOf, evaluate_bind, evaluate_pure, (release_one _ _ plain.2.2.2 ..).1]
  rw [t.release plain other s even]
  obtain ⟨v, a, b, c⟩ := t.statement P.indexLength ((P.release s q).evaluate h).commitment ((P.release s q).evaluate h).weightsFile (((P.release s q).evaluate h).namesFile 1)
  exact ⟨_, v, a, b, congrArg (Side.mk · _ _) c⟩
omit plain other [DecidableEq N]
variable {p : Protocol W G V} {q : p.Prover} (label : p.label = "batch") (form : q.free.length = 32 ∧ ∀ s a b c, (q.attempts s a b c).2.EvenLeaves ∧ (q.attempts s a b c).1.length = 2)
include label form
theorem writeOn (l both s seals retry) : (writeOn p l (Prod.map (movedRelease σ) (movedRelease σ) both) s q seals retry).evaluate h' = Prod.map (movedFiles σ) id ((writeOn p l both s q seals retry).evaluate h) := by
  obtain ⟨u, a, b, c⟩ := t.statement l.1 both.1.commitment both.1.weightsFile (both.1.namesFile q.copy)
  obtain ⟨v, a', b', c'⟩ := t.statement l.2 both.2.commitment both.2.weightsFile (both.2.namesFile q.copy)
  have e := eq (only_mapM (l := seals) fun x _ => t.tag 22 x)
  have long : ∀ d ∈ (seals.mapM fun x => hash (tagged 22 x)).evaluate h, d.length = 32 := by simp
  simp only [Kits.writeOn, movedRelease, Prod.map, evaluate_bind, evaluate_pure, e, show (levels _).evaluate h' = (levels _).evaluate h from eq (t.levelsAbove _ _ long), b, c, b', c', label]
  rw [t.batch (form.2 _ _ _) _ _ _ _ _ _ ⟨a, by rw [List.length_append, length_top h long, form.1], a'⟩]; rfl
theorem proveOn (l both s) : (proveOn p l (Prod.map (movedRelease σ) (movedRelease σ) both) s q).evaluate h' = Prod.map (movedFiles σ) id ∘ (proveOn p l both s q).evaluate h := by
  have e := eq (only_mapM (l := List.range p.slots) (f := fun slot => p.seals (q.seat slot) zeros) fun _ _ => (t.tag 23 _).bind ((t.tag 6 _).bind ((t.tag 26 _).bind (only_bind.2 ⟨by split; exacts [t.tag 24 _, only_pure _], nofun⟩))))
  simp only [Kits.proveOn, evaluate_bind, evaluate_pure, e, t.writeOn label form]; rfl
omit label form
theorem bond {B : Bond} (label : B.label = "batch") {D o s} {side side' : Bool → Side} (form : ∀ a b c, (B.attempts D (Prod.fst o) s a b c).2.EvenLeaves ∧ (B.attempts D o.1 s a b c).1.length = 2) (k : ∀ c, Twin σ (side c) (side' c)) :
    (B.make D o s side').evaluate h' = (B.make D o s side).evaluate h := by
  obtain ⟨c, u, a, b, e⟩ := k false; obtain ⟨c', v, a', b', e'⟩ := k true
  have one : Same (sealing B.head B.text (B.seat D o)) := (t.tag 23 _).bind ((t.tag 6 _).bind ((t.tag 26 _).bind ((t.tag 24 _).bind ((t.tag 22 _).bind (only_pure _)))))
  have form' (side : Bool → Side) slot : B.stated side slot = (B.configuration ++ (side false).statement ++ · ++ (slot ++ zeros ++ (side true).statement)) := funext fun _ => by simp only [Bond.stated, List.append_assoc]
  simp only [Bond.make, Bond.tries, evaluate_bind, evaluate_pure, eq one, form', e, e', b, b', label]
  rw [t.batch (a := Attempts.salted _ _) (fun c => ⟨(form _ _ c).1.salted _, (form _ _ c).2⟩) _ _ _ _ _ _ ⟨a, by simp [sealing, length_zeros], a'⟩]
end Turned
end FlashProve.Compiler.Joint
