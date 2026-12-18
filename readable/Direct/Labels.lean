-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Keys on the same commitments, and the prover's plans. -/
import Direct.Accepted
import KL.RoomsSystem
namespace Readable
open KL KL.Klv KL.Bridge KL.Final
theorem opening_trusting {goal checks goal'} : ∀ ms shown, Public.opening (trusting ms goal checks) shown = Public.opening (trusting ms goal' checks) shown
  | [], _ => rfl
  | m :: ms, _ => by have := @opening_trusting goal checks goal' ms; cases m <;> simp only [trusting, List.cons_append, Public.opening] at this ⊢ <;> simp only [this]
namespace Key
variable (K : Key) (N : Labels) (H : Hiding) (A : Asides)
/-- The papers without what only proofs read. -/
def bare : Papers := K.papers N H ⟨fun _ => {}, {}, [], [], []⟩
variable {K N H A}
theorem front_bare (N') (some : K.strings ≠ []) : frontOf (K.papers N' H A) = frontOf (K.bare N H) :=
  have k {A} : (K.papers N' H A).index ≠ {} := fun e => some (congrArg (·.labels) e)
  if_congr (and_congr_right' (iff_of_true k k)) (opening_trusting ..) rfl
theorem reads_bare (some : K.strings ≠ []) : readsOf (K.papers N H A) = readsOf (K.bare N H) := by rw [readsOf, front_bare (N := N) N some]; rfl
/-- **Two keys on the same commitments.** The one-time programs draw no matrix. -/
theorem alike {K' : Key} {N' H' A' L L' F F'} (same : K.weights = K'.weights ∧ K.safeguard = K'.safeguard ∧ K.strings = K'.strings) (aside : H.once = H'.once ∧ A.once = A'.once)
    (named : (N.label, N.proofLabel, N.indexLabel) = (N'.label, N'.proofLabel, N'.indexLabel)) (data : ∀ g, (K.side g).commit.listed N.files = (K.side g).commit.listed N'.files)
    (unfed : Klv.unfed (K.slim N) ∧ Klv.unfed (K'.slim N')) (none : (K.papers N H A).onceDrawn = []) (laid : L.toLayout = L'.toLayout)
    (function : L.lineup.bytes = L'.lineup.bytes ∧ K.terms.toManner = K'.terms.toManner) (long : L.lineup.lengthy = L'.lineup.lengthy) :
    (K.files N H A L F).toFiles.Alike (K'.files N' H' A' L' F').toFiles := by
  have made {K : Key} {N H A} (u : Klv.unfed (K.slim N)) : (K.papers N H A).common = { labels := K.strings, spare := K.safeguard.spare } :=
    congrArg (fun made => ({ labels := _, made, spare := _ } : Index)) (List.filter_eq_nil_iff.2 fun q m k => of_decide_eq_true u _ (of_decide_eq_true k) (List.mem_map_of_mem m))
  have p : (K.papers N H A).model = (K'.papers N' H' A').model ∧ (K.papers N H A).guard = (K'.papers N' H' A').guard ∧ (K.papers N H A).common = (K'.papers N' H' A').common := by
    rw [made unfed.1, made unfed.2]
    have a := data false; have b := data true
    cases K; cases K'; cases N; cases N'; cases H; cases H'; cases A; cases A'; obtain ⟨⟨⟩, ⟨⟩, ⟨⟩⟩ := same; obtain ⟨⟨⟩, ⟨⟩⟩ := aside; cases named
    simp only [papers, Committed.half, side, cond] at a b ⊢
    rw [a, b]; exact ⟨rfl, rfl, trivial⟩
  have none' : (K'.papers N' H' A').onceDrawn = [] := by rw [← none]; simp only [Papers.onceDrawn, p]
  exact ⟨p, by simp only [files, Papers.onceKinds, Papers.onceCerts, none, none', List.not_mem_nil, decide_false, List.filter_false, and_self], laid, function, long⟩
end Key

/-! ## Plans -/
def draftOf (P : Plan) (tails : List Hope := []) : Draft := ⟨P.acts.map .act, P.maskParams, P.maskBody, tails⟩
theorem expand_acts {cfg} : ∀ (l : List KL.Act) ms z, expand cfg (l.map .act) ms z = l
  | [], _, _ => rfl
  | a :: l, ms, z => by cases a <;> cases ms <;> simp only [List.map_cons, expand, expand_acts l, Cue.at]
@[simp] theorem plan_draftOf {P tails cfg h} : (draftOf P tails).plan cfg h = P := by simp only [Draft.plan, draftOf, expand_acts]
variable {T : Papers} {X : Scrolls} {most : ℕ} (o : T.part.door.lets True)
include o
theorem honest_open (none : X.certs = []) : let S := T.pair; let P := X.plans S
    (P.passes S ∧ P.hopeful S X.certs X.tails ∧ P.shut S 3) → P.unkeyed → (0 < S.classes ∧ 0 < X.serves S ∧ S.batchEffort ≤ 4 * most ∧ 2 ^ 48 ≤ most) →
    ((0 < S.slots ∧ ∀ b, light (S.online b) ∧ ∀ g, light ((S.side g).offline b).moves) ∧ X.tails.count ≤ 1 / 2 ^ 180 ∧
      ((madeIn (S.online false)).all fun m => match m.2.2.two with | .far g => g = 3 | _ => true) ∧ S.widest ≤ 2 ^ 24 ∧ S.slots ≤ 2 ^ 24 ∧ S.sizes.start ≤ 2 ^ 48 ∧ S.sizes.batch ≤ most) →
    honest T X ⟨[], [], []⟩ most := fun a b c d => by
  simp only [honest, Task.spawn, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨⟨⟨Door.or_iff.2 (.inl ⟨o, a⟩), by rw [none]; simp [Run.Kinds.tailed, Run.Proofs.only, List.flatMap_eq_nil_iff.2, Sorting.allTasks], b⟩, decide_eq_true c⟩, decide_eq_true d⟩
/-- Without a further statement. -/
theorem planned_flat {L} (h : honest T X ⟨[], [], []⟩ most) (fills : (X.core T.pair).fills T.pair X.fills) (many : 2 ^ 13 ≤ X.serves T.pair) (one : T.model.part.rules.length ≤ 1)
    (sizes : let B := unshared T L; L.lineup.served ∧ L.lineup.roomy B ∧ ∀ q ∈ honestyAt T L B, q.1.fits q.2.toHonest q.2.most) (total : FlatTotal T.unfed L (X.core T.pair)) (blank : pairBlank T L = []) :
    Cards.Thin.planned T ⟨[], [], []⟩ L [] [] X most := by
  have o' : T.unfed.part.door.lets True := o
  simp only [Cards.Thin.planned, pairBack, backAt, Bool.and_eq_true, decide_eq_true_eq, List.isEmpty_iff, List.append_eq_nil_iff, Even.need_nil, Door.spares_open o']
  exact ⟨h, ⟨fills, many⟩, ⟨⟨⟨sizes, total, one⟩, trivial⟩, trivial⟩, blank⟩
theorem planned_packed {L} (h : honest T X ⟨[], [], []⟩ most) (fills : (X.core T.pair).fills T.pair X.fills) (many : 2 ^ 13 ≤ X.serves T.pair) (one : T.model.part.rules.length ≤ 1)
    (sizes : let B := packedBatch T; L.lineup.served ∧ L.lineup.roomy B ∧ ∀ q ∈ honestyAt T L B, q.1.fits q.2.toHonest q.2.most) (total : PackedTotal T.unfed L (X.core T.pair)) (blank : pairBlank T L = []) :
    Cards.Thin.Packed.planned T ⟨[], [], []⟩ L [] [] X most := by
  have o' : T.unfed.part.door.lets True := o
  simp only [Cards.Thin.Packed.planned, sharedBack, packedBack, backAt, Bool.and_eq_true, decide_eq_true_eq, List.isEmpty_iff, List.append_eq_nil_iff, Even.need_nil, Door.spares_open o']
  exact ⟨h, ⟨fills, many⟩, ⟨⟨⟨sizes, total, one⟩, trivial⟩, trivial⟩, blank⟩
end Readable
