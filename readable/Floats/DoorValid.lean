-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- A key of the function in bf16 is valid, by the kind of its batch. -/
import Direct.Valid
import Floats.Doors
noncomputable section
namespace Readable.Key
open KL KL.Klv KL.Bridge KL.Says KL.Says.Further Direct Roll HashCore.F128
variable (K : Key) (N : Labels) (L : Bridge.Setup) (W : Bf16.Whole) (X : Further) (text : String)
/-- The sizes of the batch, and its job with all bits shown. -/
def sizesOf : Spec.Batch := let U := (K.slim N).unfed; if K.batch.lists = [] then unshared U L else packedBatch U
def floatJob : Roll.Job := let U := (K.slim N).unfed
  if K.batch.lists = [] then K.terms.prompted.elim (flatLate U W) (behindLate U W) else packedLate U W
/-- The key is valid, and plans that keep the promises pass. -/
def Passing (J : Roll.Job) (v : Variant) : Prop := let T := v.files.schedules
  (v.Valid ∧ (v.kept.sealed []).isSome ∧ dom ∉ Public.reads v.files.kernel.defined) ∧ ∀ Y : Scrolls,
    honest T Y ⟨[], [], []⟩ (2 ^ 51) →
    (Y.core T.pair).fills T.pair Y.fills ∧ 2 ^ 13 ≤ Y.serves T.pair → Roll.Kept K N L J (Y.core T.pair) → v.Planned Y
/-- **Tests on constants**, of T with all bits told. -/
structure Measured (T : Papers) : Prop where
  (snug : Snug (K.slim N) L) (lone : Lone (K.slim N).unfed L W (K.sizesOf N L)) (served : L.lineup.served)
  sizes : (if K.batch.lists = [] then flatSizes T L else packedSizes T L) = []
  ends : ∀ S ∈ (pairAt T L Ends.oneSlot).map (·.ends), S.ok ∧ S.question ≠ 0
/-- And those on further settings. -/
structure WordsTold (T : Papers) : Prop where
  (takes : X.takes T L text) (top : K.verdicts ≤ 2 ^ 120 ∧ X.top + 1 = K.terms.bits + K.terms.prompted.isSome.toNat)
  facts : let U := T.unfed; ∀ P ∈ pairAt U L Ends.oneSlot, (X.toFacts.ok P.ends (cut U L) ∧
    X.marked U L = X.spots P.ends (cut U L)) ∧
    (X.steps.shown ≠ [] → X.steps.ok P.ends)
  tells : let I := K.floatJob N W; X.toTelling.ok W.ends I.b ∧ Spare (K.slim N).unfed X I W.ends ∧ Spared X W.ends W.late W.more
  behind : ∀ n ∈ K.terms.prompted, behindOk T.unfed L n ∧ Relaxed T.unfed L W n
  blank : ∀ P, X.blankFaults T.unfed L P [] = []
variable {K N L W X text}
theorem _root_.Readable.Roll.Lone.exact {T B} (k : Lone T L W B) : (∀ T, Cards.shapeFaults T L ++ Cards.estates T L = []) ∧
    L.lineup.roomy B ∧
    ∀ B q, L.lineup.distant B q = none ∧ L.lineup.blend B q = none := by
  have := k.whole; unfold Cards.shapeFaults Cards.estates; revert this; cases L.lineup <;> rintro ⟨⟩
  exact ⟨fun _ => rfl, rfl, fun _ _ => ⟨rfl, rfl⟩⟩
theorem _root_.Readable.Roll.Lone.roomy {T B} (k : Lone T L W B) (r : L.lineup.served) : Roomy T L B :=
  ⟨r, k.exact.2.1, fun _ m => absurd k.unplain (List.ne_nil_of_mem m)⟩
theorem _root_.Readable.Roll.Lone.judges {T n} (k : Lone T L W (unshared T L)) (flat : flatSizes (full T) L = []) (empty :
    T.spans = 0)
    (p : T.terms.prompted = some n) (ok : behindOk T L n) : Judges T L W n := by
  rw [behindOk, k.whole] at ok; obtain ⟨⟨a, b, c, ⟨d, e, g, i⟩, j⟩, u, -⟩ := of_decide_eq_true ok
  refine ⟨flat, empty, p, ⟨a, b, c, ⟨d, e, fun x m y => (List.mem_append.1 y).elim (g x m <| List.mem_append_left _ ·) fun y =>
    ?_, i⟩, j⟩, u⟩
  obtain ⟨q, z, rfl⟩ := List.mem_map.1 y
  have := (coherent_floats_behind (whole_sized (full T) L (flat_facts _ L flat).1.2.1 k.whole).2.1 (Behind.floats W n) 0).kind q
    (by simp [z])
  simp only [List.mem_cons, List.not_mem_nil, or_false] at m; rcases m with m | m <;> rw [m] at this <;> cases this
variable (f : K.Formed N L) (certs : Certificates)
include f
theorem Formed.shared_eq : K.shared = (K.terms.prompted.isSome || !K.batch.lists.isEmpty) := by
  rw [f.kind (H := {}) (A := ⟨fun _ => {}, {}, [], [], []⟩)]; simp only [papers, thin, papersBy]; cases K.terms.prompted <;> rfl
theorem Formed.far : ∀ q ∈ K.batch.data, q.1 ≠ 2 ^ 40 := fun q m e => absurd (e ▸ (f.tidy.batch.1.listed.2 q m).1) (by decide)
theorem Formed.floatLists (s : Snug (K.slim N) L) : (K.floatJob N W).Lists K N := by
  have o := f.orderly s; rw [floatJob]; split <;> rename_i e <;> rcases p : K.terms.prompted with _ | n
  exacts [flatLate_lists o e, behindLate_lists o e (p ▸ rfl) f.far, packedLate_lists o p, absurd (f.spans.2.2.2.2 (p ▸ rfl)) e]
include certs
/-- **Under the stock safeguard.** -/
theorem Formed.floats : let J := K.floatJob N W; let M := pairMeaning (K.slim N).unfed L; let v := K.variant N L J M none;
    let T := v.files.schedules
    K.Measured N L W T.unfed → K.terms.prompted = none ∧ K.terms.test.told = 0 → pairBlank T L = [] → K.Sound N L J M →
      K.Passing N L J v := by
  generalize is : K.floatJob N W = I; intro J M v T ⟨s, k, r, fit, b⟩ a z sound
  have kind := f.shared_eq; have p := a.1; have o := f.orderly s; obtain ⟨shapes, -⟩ := k.exact
  by_cases none : K.batch.lists = [] <;> simp only [floatJob, sizesOf, none, p, if_true, if_false,
    Option.elim] at k fit is <;> subst is
  · have e : K.shared = false := by simp [kind, none, p]
    have l := flatLate_lists (W := W) o none; have d := flatLate_doors o ⟨k.1, k.2⟩ none fit
    refine ⟨f.valid certs l (l.placed s o.told o.apart) s.blind sound (shapes _) (agrees_plain rfl (by
      rw [e]; exact ⟨fit, d.1⟩) ⟨p, a.2⟩ b), fun X h c u => passing_stock rfl ?_⟩
    rw [show v.key.shared = _ from e]; exact planned_flat (Door.opened_lets.2 trivial) h c.1 c.2 le_rfl (Lone.roomy (T :=
      T) ⟨k.1, k.2⟩ r) (d.2 _ r u) z
  · have e : K.shared = true := by simp [kind, none]
    have l := packedLate_lists (W := W) o p; have d := packedLate_doors o ⟨k.1, k.2⟩ p fit
    refine ⟨f.valid certs l (l.placed s o.told o.apart) s.blind sound (shapes _) (agrees_plain rfl (by
      rw [e]; exact ⟨fit, d.1⟩) ⟨p, a.2⟩ b), fun X h c u => passing_stock rfl ?_⟩
    rw [show v.key.shared = _ from e]; exact planned_packed (Door.opened_lets.2 trivial) h c.1 c.2 le_rfl (Lone.roomy (T :=
      T) ⟨k.1, k.2⟩ r) (d.2 _ r u) z
omit f certs in
theorem passing_told {T : Papers} {Y most shared B F Q} (one : T.model.part.rules.length = 1) (door :
    T.unfed.part.door.lets True) : let U := T.unfed; let P := Y.core T.pair
    honest T Y ⟨[], [], []⟩ most → P.fills T.pair Y.fills ∧ 2 ^ 13 ≤ Y.serves T.pair → Lone U L W B → L.lineup.served →
    (∀ n ∈ U.terms.prompted, B = unshared U L ∧ Relaxed U L W n) → 2 ^ (X.bits fun _ => false).length ≤ U.verdicts →
    X.backBy U L P [] [] shared = X.backAt U L P [] [] B { Bridge.files U L with free := F } Q → Q →
      X.blankFaults U L P [] = [] → pairBlank T L = [] →
    Cards.Rooms.passing T ⟨[], [], []⟩ L [] [] Y most shared false X := by
  intro U P h c k r easy few e q a b
  simp only [Cards.Rooms.passing, one, true_and, Bool.false_eq_true, if_false, Further.planned, Further.back, Bool.and_eq_true,
    decide_eq_true_eq, List.isEmpty_iff, List.append_eq_nil_iff]
  refine ⟨h, c, ⟨e.trans ?_, a⟩, b⟩
  simp only [Further.backAt, List.append_eq_nil_iff, Even.need_nil, decide_eq_true_eq, Door.spares_open door, U]
  refine ⟨⟨⟨⟨⟨r, fun y => ?_⟩, (k.roomy r).2.2, few, k.exact.2.1⟩, q, one.le⟩, trivial⟩, trivial⟩
  obtain ⟨n, y⟩ := Option.isSome_iff_exists.1 y; obtain ⟨rfl, ⟨x, y, z⟩, -⟩ := easy n y
  exact ⟨x, k.pair ▸ List.length_pos_iff.2 y, z⟩
/-- **With further settings.** -/
theorem Formed.floats_told : let U := (K.slim N).unfed; let J := (K.floatJob N W).told U X W.ends; let M := X.meaning U L
    let v := K.variant N L J M (X, text); let T := v.files.schedules
    K.Measured N L W (full T.unfed) → K.WordsTold N L W X text T → pairBlank T L = [] → K.Sound N L J M →
    K.Passing N L J v := by
  generalize is : K.floatJob N W = I; intro U J M v T ⟨s, k, r, fit, b⟩ ⟨taken, most, facts, tells, past, bare⟩ z sound
  rw [is] at tells
  have kind := f.shared_eq; have o := f.orderly s; obtain ⟨shapes, -, near⟩ := k.exact
  have rules {B free Q} (q : Q) := told_rules (K := K) (N := N) (L := L) (A := v.asides) rfl (X := X) (B := B) (free := free) q
    ⟨most, (facts · · |>.1)⟩ b (facts · · |>.2)
  have fin {B F} {Q : PairPlans → Prop} (l : J.Lists K N) (a : X.faultsBy (K.thin N v.asides).unfed L [] [] K.shared = []) (k :
    Lone T.unfed L W B)
      (easy : ∀ n ∈ K.terms.prompted, B = unshared T.unfed L) (e : ∀ P, X.backBy T.unfed L P [] [] K.shared = X.backAt T.unfed L
        P [] [] B
        { Bridge.files T.unfed L with free := F } (Q P)) (q : ∀ P, Roll.Kept K N L J P → Q P) : K.Passing N L J v :=
    ⟨f.valid certs l (l.placed s o.told o.apart) s.blind_told sound (shapes _) ⟨taken, a⟩, fun Y h c u =>
      passing_told rfl (Door.opened_lets.2 trivial)
      h c k r (fun n p => ⟨easy n p, (past n p).2⟩) tells.2.1.2 (e _) (q _ u) (bare _) z⟩
  by_cases none : K.batch.lists = [] <;> rcases p : K.terms.prompted with _ | n <;>
    simp only [floatJob, sizesOf, none, p, if_true, if_false, Option.elim] at k fit is <;> subst is
  · have e : K.shared = false := by simp [kind, none, p]
    have d := told_flatLate_doors o most ⟨k.1, k.2⟩ none p fit tells.1
    refine fin (let l := flatLate_lists (W := W) o none; ⟨l.1, l.2, l.3⟩) ?_ ⟨k.1, k.2⟩ (fun _ _ => rfl) (fun _ => by
      rw [e]; rfl) fun P => d.2 P r tells.2
    rw [e]; exact List.append_eq_nil_iff.2 ⟨List.append_eq_nil_iff.2 ⟨fit, Even.need_nil.2 (decide_eq_true p)⟩, rules d.1⟩
  · have e : K.shared = true := by simp [kind, p]
    have y : K.terms.prompted.isSome := by simp [p]
    have empty {H A} : (K.papers N H A).unfed.spans = 0 := if_pos y
    have lists : (K.thin N v.asides).unfed.lists = [(2 ^ 40, false, #[])] := if_pos y
    obtain ⟨ok, easy⟩ := past n p; have far := f.far
    have d := behindLate_doors o most ⟨k.1, k.2⟩ none far (Lone.judges ⟨k.1, k.2⟩ fit empty p ok) tells.1
    refine fin (let l := behindLate_lists (W := W) (n := n) o none y far; ⟨l.1, l.2, l.3⟩) ?_ ⟨k.1, k.2⟩ (fun _ _ => rfl)
      (fun _ => by rw [e]; exact if_pos empty) fun P => d.2 P r tells.2 easy
    rw [e]; refine (if_pos (if_pos y)).trans (List.append_eq_nil_iff.2 ⟨List.append_eq_nil_iff.2 ⟨fit,
      Even.need_nil.2 (decide_eq_true ?_)⟩,
      rules d.1⟩)
    rw [lists]; exact ⟨⟨rfl, (absurd (Door.opened_lets.2 trivial) ·), (if_pos (if_pos y)).symm, .inl (if_pos y)⟩, near _ _,
      (absurd (Door.opened_lets.2 trivial) ·), (Option.any_eq_true ..).2 ⟨n, p, ok⟩⟩
  · have e : K.shared = true := by simp [kind, none]
    have some {H A} : (K.papers N H A).unfed.spans ≠ 0 := (if_neg (by simp [p])).trans_ne f.spans.2.2.1
    have d := told_packedLate_doors o most ⟨k.1, k.2⟩ p fit tells.1
    refine fin (let l := packedLate_lists (W := W) o p; ⟨l.1, l.2, l.3⟩) ?_ ⟨k.1, k.2⟩ (by simp [p]) (fun _ => by
      rw [e]; exact if_neg some)
      fun P => d.2 P r tells.2
    rw [e]; exact (if_neg (some (H := v.picks) (A := v.asides))).trans (List.append_eq_nil_iff.2
      ⟨List.append_eq_nil_iff.2 ⟨Even.need_nil.2 (decide_eq_true p), fit⟩,
      rules d.1⟩)
  · exact absurd (f.spans.2.2.2.2 (by simp [p])) none
end Readable.Key
