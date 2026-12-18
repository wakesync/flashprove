-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Consts.Ten
/- The tests on a key's numbers, for any line-up, without the papers. -/
open KL KL.Klv KL.Bridge KL.Ends KL.Spec KL.Says StatementLanguage
namespace Consts.Small
variable (U : Lineup) (q : Terms) (slots spans verdicts : ℕ) (B : Batch)
def batch : Batch := ⟨U.cards, slots / U.cards, if U.spread ∨ U.lengthy ∧ spans ≤ 1 then q.rows / 32 else if 64 < spans ∧ U.lengthy then spans else 32, false⟩
def rows : ℕ := if U.lengthy then q.rows else 1024
def worked : Batch := if spans ≤ 1 then batch U q slots spans else ⟨8, slots / spans / 8, spans, true⟩
/-- sized and the honest sizes, but for Lineup.suits and served. -/
def Sized : Prop := let m := q.toManner; let all := U.members false B m
  ((∀ S ∈ all, S.ends.toTerms = q ∧ 2 ^ S.ends.flags = verdicts ∧ if B.packed then S.ends.shares else S.ends.ok) ∧ ((∀ X ∈ U.whole B m, X.ok) ∧ ∀ X ∈ U.blend B m, X.toWhole.ok) ∧ (∀ X ∈ U.distant B m, X.ok) ∧
    ∀ S ∈ all, ((S.ends.clamps → S.ends.ticks ≠ 0) ∧ S.ends.start.getD 0 < S.ends.vocabulary) ∧ (S.ends.strict → S.ends.heats = 0)) ∧
  U.roomy B ∧ ∀ x ∈ (U.models false).zip (U.honests false), (x.1.at B m).fits x.2.toHonest x.2.most
instance : Decidable (Sized U q verdicts B) := by unfold Sized; infer_instance
def Meets : Prop := let B := batch U q slots spans; let m := q.toManner
  Sized U q verdicts (worked U q slots spans) ∧ (0 < slots ∧ if spans ≤ 1 then slots % U.cards = 0 ∧ (U.spread ∨ B.spans = 32 ∨ 64 ≤ B.spans ∧ B.spans ≤ 256)
    else slots % (spans * 8) = 0 ∧ (spans = 32 ∨ (spans = 48 ∨ spans = 64) ∨ (64 < spans ∧ U.lengthy) ∧ spans ≤ 256) ∧ q.question ≠ 0) ∧
  ((∀ S ∈ (U.members false oneSlot m).map (·.ends), S.ok ∧ S.question ≠ 0) ∧ q.added + 2 ≤ q.upTo (min (rows U q) 1024)) ∧
  ((U.whole B m).toList.all (decide ·.ok) ∧ (U.distant B m).toList.all (decide ·.ok)) ∧ ∀ X ∈ U.blend B m, X.toWhole.ok
instance : Decidable (Meets U q slots spans verdicts) := by unfold Meets; infer_instance
/-- Says.fits in bf16, but for Words.formed. -/
def fitting : Bool := let m := q.toManner; let told (E : Ends.Model) (a : Architecture) : Bool := ((guarded E).variables = [] ∧ (guarded E).admits 0 (guards E).toTerm) ∧ Rule.AllHold ((guards E).rules a)
  match U with
  | .exact .. => (U.whole B m).any fun X => (X.Z.ok X.B ∧ X.Z.sources < 2 ^ 100 ∧ 0 < X.Z.layers) ∧ told X.ends (Floats.program X 0)
  | .far .. => (U.distant B m).any fun X => (X.ok ∧ Says.room X.ends ≤ 16 * X.Z.turns ∧ 0 < X.Z.layers ∧ X.Z.factors = [none]) ∧ told X.ends (Remote.program X 0)
  | .hybrid _ K .. => (U.blend B m).any fun Y => let X := Y.toWhole
      ((X.Z.ok X.B ∧ K.scan.ok ∧ K.experts.ok) ∧ X.Z.strict = (true, true, true) ∧ X.Z.bound = false ∧ X.Z.alone = [] ∧ X.Z.mix = [] ∧ X.Z.sources < 2 ^ 100 ∧ 0 < X.Z.layers) ∧ told X.ends (Floats.program X 0)
  | _ => false
def formed : Bool := match U with | .exact Z .. | .far Z .. | .hybrid Z .. => Words.formed Z | _ => false
def Suits : Prop := let B := batch U q slots spans; let R := rows U q; let all := U.members false B q.toManner
  (q.heats + q.members = 0 ∧ q.marked ∧ q.question ≠ 0 ∧ (rule q R).maximumLength + q.added = q.upTo R ∧ ¬q.clamps) ∧
  (∀ P ∈ all, rule P.ends.toTerms (min P.ends.rows (32 * P.ends.toBatch.longest)) = rule q R ∧ P.ends.vocabulary ≤ P.ends.lines ∧ P.ends.used ≤ P.ends.vocabulary ∧ P.ends.ranked ∧ room P.ends = q.upTo R) ∧
  fitting U q B
instance : Decidable (Suits U q slots spans) := by unfold Suits; infer_instance
variable (T : Papers) (L : Bridge.Setup)
theorem unshared_eq : unshared T L = batch L.lineup T.terms T.slots T.spans := rfl
theorem rows_eq : Says.rows T L = rows L.lineup T.terms := rfl
theorem pairAt_eq : pairAt T L B = L.lineup.members false B T.terms.toManner := rfl
variable {B T L}
theorem Sized.sized (k : Sized L.lineup T.terms T.verdicts B) (s : L.lineup.suits B) : sized T L B := ⟨s, k.1⟩
theorem Sized.honest {v} (k : Sized L.lineup T.terms v B) : L.lineup.roomy B ∧ ∀ q ∈ honestyAt T L B, q.1.fits q.2.toHonest q.2.most := ⟨k.2.1, List.forall_mem_map.2 k.2.2⟩
theorem Suits.suits (k : Suits L.lineup T.terms T.slots T.spans) (f : formed L.lineup) (text) : Says.suits T L text := by
  refine decide_eq_true ⟨⟨k.1.1, k.1.2.1, k.1.2.2.1, k.1.2.2.2.1, (absurd · k.1.2.2.2.2)⟩, k.2.1, ?_⟩
  replace k := k.2.2; obtain ⟨_, U⟩ := L; cases U <;> try exact absurd f Bool.false_ne_true
  all_goals obtain ⟨a, t⟩ := of_decide_eq_true k; replace t := of_decide_eq_true t
  case exact => exact decide_eq_true ⟨a.1, a.2.1, a.2.2, rfl, ⟨rfl, f⟩, t⟩
  case far => exact decide_eq_true ⟨a.1, a.2.1, a.2.2.1, rfl, ⟨rfl, a.2.2.2, f⟩, t⟩
  case hybrid => obtain ⟨a, b, c, d, e, g, h⟩ := a; exact decide_eq_true ⟨⟨a, b, c, d, (absurd e ·)⟩, g, h, rfl, ⟨rfl, f⟩, t⟩
namespace Meets
variable (k : Meets L.lineup T.terms T.slots T.spans T.verdicts)
include k
theorem whole (one : T.spans ≤ 1) (s : L.lineup.suits (unshared T L)) :
    (0 < T.slots ∧ T.slots % L.lineup.cards = 0 ∧ (L.lineup.spread ∨ Bridge.reach T L = 32 ∨ 64 ≤ Bridge.reach T L ∧ Bridge.reach T L ≤ 256) ∧ sized T L (unshared T L)) ∧
    L.lineup.roomy (unshared T L) ∧ ∀ q ∈ honestyAt T L (unshared T L), q.1.fits q.2.toHonest q.2.most := by
  obtain ⟨z, ⟨a, r⟩, -⟩ := k; rw [worked, if_pos one] at z; rw [if_pos one] at r; exact ⟨⟨a, r.1, r.2, z.sized s⟩, z.honest⟩
theorem packed (many : 1 < T.spans) (s : L.lineup.suits (packedBatch T)) :
    (0 < T.slots ∧ T.slots % (T.spans * 8) = 0 ∧ (T.spans = 32 ∨ (T.spans = 48 ∨ T.spans = 64) ∨ (64 < T.spans ∧ L.lineup.lengthy) ∧ T.spans ≤ 256) ∧ T.terms.question ≠ 0 ∧ sized T L (packedBatch T)) ∧
    L.lineup.roomy (packedBatch T) ∧ ∀ q ∈ honestyAt T L (packedBatch T), q.1.fits q.2.toHonest q.2.most := by
  obtain ⟨z, ⟨a, r⟩, -⟩ := k; rw [worked, if_neg many.not_ge] at z; rw [if_neg many.not_ge] at r; exact ⟨⟨a, r.1, r.2.1, r.2.2, z.sized s⟩, z.honest⟩
theorem sides : (∀ X ∈ (pairAt T L oneSlot).map (·.ends), X.ok ∧ X.question ≠ 0) ∧ Klp.roomy T L := ⟨k.2.2.1.1, decide_eq_true k.2.2.1.2⟩
/-- The line-up's part of pairBlank and blendTurns. -/
theorem blank (s : L.lineup.served) : let B := unshared T L; let m := T.terms.toManner
    (L.lineup.served && (L.lineup.whole B m).toList.all (decide ·.ok) && (L.lineup.distant B m).toList.all (decide ·.ok)) ∧ ∀ X ∈ L.lineup.blend B m, X.toWhole.ok :=
  ⟨Bool.and_eq_true_iff.2 ⟨Bool.and_eq_true_iff.2 ⟨s, k.2.2.2.1.1⟩, k.2.2.2.1.2⟩, k.2.2.2.2⟩
end Meets
end Consts.Small
