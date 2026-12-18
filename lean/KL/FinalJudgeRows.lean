-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalJudgeRows.lean: the spec alone fixes a judge's bit. -/
import KL.FinalWholeSpec
namespace KL.Final.Judge
open KL.Klv KL.Bridge
open Dsl (Inputs)
variable {judge other : Judge} {x y : Inputs} {name : String} {own : Dsl.Judge}
/-- **A judge's key gives the bit of the spec.** The weights hold a member, and the numbers a prompt and a question. On each text of two tokens or more the files give the bit of these at the written capacity, which reads neither parameters, key nor plans. -/
theorem theSpecsBit (tie : x.Judges judge.schedules judge.layout judge.statement) (judging : x.spec.judging = some (name, own)) (weights : judge.Weights) (safeguard : judge.Safeguard) :
    ∃ model ∈ x.read.opened (judge.tensors weights), let values := x.spec.judgeIn (judge.layout.at .guard weights.1 safeguard.1)
      (Eval.IsMember x.read model ∧ values.IsMember own x.read) ∧
        ∀ start (r : Eval.Request), 2 ≤ r.text.length → (Bit weights safeguard start r.text ↔ values.bit own (Eval.eval x.read model) start r) := by
  obtain ⟨_, found, e, -⟩ := tie.judging; cases e.symm.trans judging; obtain ⟨M, m, o⟩ := judge.opens weights tie
  exact ⟨M, m, asks_eq weights safeguard tie ▸ ⟨⟨o.member, asks_isMember weights safeguard tie found⟩, fun _ _ => bit_iff weights safeguard tie found o⟩⟩
theorem Proof.hexOf_inj : ∀ {a b : List UInt8}, Dsl.hexOf a = Dsl.hexOf b → a = b := by
  have digit : ∀ m < 16, ∀ n < 16, Nat.digitChar m = Nat.digitChar n → m = n := by decide
  intro a b h; replace h := String.ofList_injective h
  induction a generalizing b with
  | nil => cases b; exacts [rfl, nomatch h]
  | cons u a ih =>
    obtain _ | ⟨v, b⟩ := b; · cases h
    simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.cons.injEq] at h; have := u.toNat_lt; have := v.toNat_lt
    have p := digit _ (by omega) _ (by omega) h.1; have q := digit _ (by omega) _ (by omega) h.2.1
    rw [ih h.2.2, UInt8.toNat_inj.1 (show u.toNat = v.toNat by omega)]
/-- Two model blocks with one digest. -/
def ModelsCollide (x y : Inputs) : Prop := ∃ a b, x.spec.modelAlone.text = .ok a ∧ y.spec.modelAlone.text = .ok b ∧ Dsl.Collide a b
theorem Proof.named_one {digest} (a : x.spec.modelDigest.toOption.map Dsl.hexOf = some digest ∧ x.spec.proves = none ∧ x.filed) (b : y.spec.modelDigest.toOption.map Dsl.hexOf = some digest ∧ y.spec.proves = none ∧ y.filed)
    (apart : ¬ModelsCollide x y ∧ ¬FilesCollide x y) : x.read.modelAlone = y.read.modelAlone := by
  have text (z : Inputs) (h : z.spec.modelDigest.toOption.map Dsl.hexOf = some digest) : ∃ t, z.spec.modelAlone.text = .ok t ∧ Dsl.hexOf (Dsl.digestOf t) = digest := by
    unfold Dsl.Spec.modelDigest at h; cases e : z.spec.modelAlone.text <;> rw [e] at h; exacts [(nomatch h), ⟨_, rfl, Option.some.inj h⟩]
  obtain ⟨s, p, u⟩ := text x a.1; obtain ⟨t, q, v⟩ := text y b.1
  obtain rfl := (Dsl.same_or_collide (Proof.hexOf_inj (u.trans v.symm))).resolve_right fun k => apart.1 ⟨_, _, p, q, k⟩
  have one := Except.ok.inj ((Dsl.Spec.read_text p).symm.trans (Dsl.Spec.read_text q))
  have alone (z : Inputs) : z.read.modelAlone = Dsl.Spec.resolved { z.spec.modelAlone with proves := z.spec.proves } z.contents := rfl
  have sub (z : Inputs) {d} (m : d ∈ Dsl.Spec.files { z.spec.modelAlone with proves := z.spec.proves }) : d ∈ z.own.files :=
    List.mem_eraseDups.2 (List.mem_append_left _ (by simpa [Dsl.Spec.files, Dsl.Spec.modelAlone, Inputs.own, Dsl.Spec.inner] using m))
  have w {d} := @sub y d; rw [alone, alone]; rw [← one, b.2.1.trans a.2.1.symm] at w ⊢; unfold Dsl.Spec.resolved
  rw [Final.Proof.filled_alike (fun d m => a.2.2 d (sub _ m)) (fun d m => b.2.2 d (w m)) apart.2]
/-- **One Judge, one bit.** Take two keys of one item, whatever their lengths and parameters. On the same tensors, prompt and question they give each text of two tokens or more the same bit, short of a collision. -/
theorem oneJudgeOneBit (tie : x.Judges judge.schedules judge.layout judge.statement) (tie' : y.Judges other.schedules other.layout other.statement)
    (one : x.spec.judging = some (name, own) ∧ y.spec.judging = some (name, own)) (apart : ¬ModelsCollide x y ∧ ¬FilesCollide x y) {weights safeguard weights' safeguard'}
    (same : judge.tensors weights = other.tensors weights' ∧ judge.asks weights safeguard = other.asks weights' safeguard') (start) (r : Eval.Request) (two : 2 ≤ r.text.length) :
    Bit weights safeguard start r.text ↔ Bit weights' safeguard' start r.text := by
  obtain ⟨M, m, -, a⟩ := theSpecsBit tie one.1 weights safeguard; obtain ⟨N, n, -, b⟩ := theSpecsBit tie' one.2 weights' safeguard'
  obtain ⟨_, -, c, p, d⟩ := tie.judging; obtain ⟨_, -, c', p', d'⟩ := tie'.judging; cases c.symm.trans one.1; cases c'.symm.trans one.2
  have e := Proof.named_one ⟨d, p, tie.filed⟩ ⟨d', p', tie'.filed⟩ apart
  rw [Dsl.Spec.opened_congr e, same.1] at m; cases Option.mem_unique m n
  have k (s : Dsl.Spec) : Eval.eval s M = Eval.eval s.modelAlone M := by cases M <;> rfl
  rw [a start r two, b start r two, ← asks_eq _ _ tie, ← asks_eq _ _ tie', same.2, k, e, ← k]
/-- **The digest in a Judge fixes its model.** Two texts of a model with this digest and their files read alike, short of a collision of these texts or files. -/
theorem namesFixTheModel {x y : Inputs} {own : Dsl.Judge} (a : x.spec.modelDigest.toOption.map Dsl.hexOf = some own.model ∧ x.spec.proves = none ∧ x.filed)
    (b : y.spec.modelDigest.toOption.map Dsl.hexOf = some own.model ∧ y.spec.proves = none ∧ y.filed) (apart : ¬ModelsCollide x y ∧ ¬FilesCollide x y) : x.read.modelAlone = y.read.modelAlone := Proof.named_one a b apart
end KL.Final.Judge
