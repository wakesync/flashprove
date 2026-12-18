-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- Parts are from Alessandro Chiesa, Giacomo Fenzi and Guy Weissenberg (CREDITS.md).
import KL.FinalRequestKits

/-! Both checks of proofs for setups with many told commitments to safeguards, at about the error of one. After the implementation's proof for requests. -/

noncomputable section
namespace Proofs.Among
open KL KL.Final KL.Klv KL.Bridge KL.Ends FlashProve FlashProve.Compiler VerifiableInference HashCore.F128
open Final.Keyed.Proof (Seat Brought toldAt)
open Final.Once.Proof
open scoped ENNReal NNRat Classical
variable {J A : Type} (f : J → Final.Setup) (guard : A → J → Commitment)

def plainTold : BitCheck A := let own : Brought f ⊕ Empty → Brought f := Sum.elim id Empty.elim
  ⟨Brought f ⊕ Empty, Brought f, List Bytes, J × Option (Option ℕ), own, fun π => number (((own π).2.2.2.1.client.drop 1).take 4),
    fun c p o π => do pure (← ((f _).outer.check false c.1 p o (own π).2).run).isSome,
    fun c π y => do let r ← ((f _).outer.readSome (c.1, guard c.2 π.1) π.2 y).run
                    pure fun slot => some (π.1, if π.2.2.2.1.safeguardCommitment = guard c.2 π.1 then some (r.bind (·.lookup slot)) else none)⟩

variable {f}
attribute [local irreducible] PublicFiles.outer in
theorem toldBoth (kin : Kin f) {variants : List Token → List (List Token)} (few : ∀ prompt, (variants prompt).length ≤ 42) {further} (told : A → List Commitment) (count : ∀ a, (told a).length ≤ further + 1)
    (among : ∀ a j, guard a j ∈ told a) : VerdictsSoundAdaptiveAtEach ((plainTold f guard).underRule endRule) variants (fun c log => some fun j => (f j).extractor c log) (fun a log => some fun j => (f j).safeguardExtractor (guard a j) log)
      (fun w g p o (r : J × Option (Option ℕ)) => ∀ b, r.2 = some (some b) → ∃ x ∈ w r.1, ∃ y ∈ g r.1, (f r.1).ValidOutput x p o ∧ (f r.1).IsVerdict x y p o b) (errorForKits further) := by
  have count' j := (Final.Proof.checked (f j).accepted).1.count.1
  obtain ⟨wide, k⟩ := kin.alike; obtain ⟨fronts, K⟩ := kin.seats
  let front := ⨆ j, (f j).schedules.describe.length
  have eq j : front = (f j).schedules.describe.length := by have : Nonempty J := ⟨j⟩; exact (iSup_congr (kin.front · j)).trans ciSup_const
  have c (m : Seat f) := (Final.Proof.checked (f m.1).accepted).1.within (count' _)
  have long (m : Seat f) : front ≤ ((f m.1).kernel.describe m.2).length := by rw [eq m.1, (Final.Proof.at_seats _ m.2).1]; simp
  have R := Guarded.underAll_roster (S := fun m : Seat f => (f m.1).kernel) (m := (·.2)) (bitCheckTypes Unit Unit Unit Unit) (fun _ => CodeToy.Argument.noFiles) c (fun m => kin.formed m.1) K long k kin.one (fun m => toldAt _ m.2) (by rw [← NNRat.cast_le (K := ℚ)]; norm_num)
  obtain ⟨a, -, d, o, -⟩ := Guarded.all_parts (S := fun m : Seat f => (f m.1).kernel) (m := (·.2)) c (fun m => kin.formed m.1) K long k kin.one
  let B := plainTold f guard
  have all := R.besideSome (J := Empty) (fun j => j.elim) (Guarded.sealedOnce_leafy a o fun q t x => (d.formed q t x).1) Final.Proof.rare few (fun q _ _ _ => (brief kin q).few ..) (fields := 1) (fun _ => le_rfl) (fun _ => pure true) (tests := 0)
    (fun _ => Counted.done trivial) (fun _ _ _ _ _ _ => trivial) (t := further - 6) told (fun x => (count x).trans (by omega)) (fun c (π : Brought f) => (c.1, guard c.2 π.1)) (fun c π => ⟨.head _, .tail _ (among ..)⟩)
    (X := Empty) (fun _ x => x.elim) (seat f) (·.2.2.2) (fun π r => (π.1, r)) (fun x => x.elim) (shared := B.shared) (slot := B.slot) (check := B.check) (read := B.read)
    (e := fun c log => some fun j => (f j).extractor c log) (e' := fun a log => some fun j => (f j).safeguardExtractor (guard a j) log)
    (IsRight := fun w g p o (r : J × Option (Option ℕ)) => ∀ b, r.2 = some (some b) → ∃ x ∈ w r.1, ∃ y ∈ g r.1, (f r.1).ValidOutput x p o ∧ (f r.1).IsVerdict x y p o b) (fun _ => rfl)
    (fun h c p o π => ?_) (fun h c π y slot => ?_) (fun _ _ x => x.elim)
    (fun c log π p o r w a b d => ⟨_, rfl, _, rfl, fun v z => by
      obtain ⟨s, g, i, j⟩ := d _ z; exact ⟨w, a, g, i, (Final.Proof.relation_iff _ w π.2.1.1 _ _).1 b.2, (Final.Proof.right_iff ..).1 (j _ rfl)⟩⟩) fun _ x => x.elim
  · refine fun a b n St x y p q => (Final.Proof.offRule (A := B.underRule endRule) (check := B.check) (read := B.read) all
      (fun h z => ⟨fun _ _ _ _ => (evaluate_underRule ..).trans (by rw [z]), fun _ _ _ => (evaluate_underRule ..).trans (by rw [z])⟩) a b n St x y p q).trans (le_trans ?_ (OnRequests.Proof.summedKits (a := 0 + Once.Proof.asked + 42 * 35 + 2 ^ 32 * 34) (by norm_num)))
    simp only [Fintype.card_empty, zero_add, Nat.cast_one, one_mul]; rfl
  all_goals have e := eq π.1
  · refine (evaluate_bind ..).trans ?_
    simp only [AnyFiles.Member.client, Check.at_bind, e, batch_at kin h, evaluate_pure, Bool.true_and]
    exact congrArg Option.isSome (Check.at_bind ..)
  · refine (congrFun (evaluate_bind ..) slot).trans ?_
    simp only [AnyFiles.Member.opened, Check.at_bind, e, batch_at kin h, evaluate_pure, if_true]
    exact congrArg (fun x : Option (List (ℕ × ℕ)) => some (π.1, ite _ (some (x.bind (·.lookup slot))) none)) ((Check.at_bind ..).trans (by simp only [Check.at_bind]; rfl))

end Proofs.Among
