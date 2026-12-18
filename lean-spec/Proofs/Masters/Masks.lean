-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Batch.Online
/-! The masks and first arrays of Proofs/Batch/Online, for any number of classes. -/
noncomputable section
open scoped Classical
namespace Proofs.Masters
open Statements HashCore.F128
open Proofs.Batch hiding Describes mask_eq entry_eq start_eq
open Top (tapeOf)
open Proofs.Iop (SameBatch outcomeOf)
structure Describes (Φ : Parameters) (p : Φ.BatchLayout) (S : KL.Guarded p128) (mode : S.Mode) : Prop where
  same : SameBatch Φ S
  slots : Φ.slots = S.slots
  arrays : ∀ string i, Φ.arrays p string i = if i ∈ S.batch.book.base then S.feed string (S.batchData mode) i else 0
  client : ∀ slot < S.slots, ∀ x y, Φ.clientArrays p slot x y = S.input mode slot x y
  bitsRead : ∀ slot verdict, Φ.bitsArrays p slot verdict = S.reading mode slot verdict
variable {Φ : Parameters} {p : Φ.BatchLayout} {S : KL.Guarded p128} {mode : S.Mode} {plan : ProverProgram} {H : KL.PairPlans}
section
variable (D : Describes Φ p S mode) (steers : Steers plan S H) {s : List Bytes} (r : Ready (S.at s) H)
  {W : (S.at s).Witnesses} {x : (S.at s).Secrets} {requests} (zero : W.model.branch x.1 = 0)
  (ruled : 0 < S.batch.rules.length) (met : (S.at s).Met H W x mode requests)
include D steers r zero ruled met
theorem mask_eq (t : S.Reel H) (own own' : Arrays Scalar) (alike : ∀ i ≠ S.told, own i = own' i) :
    bytesOf 16 Φ.maskShape (plan.mask (tapeOf t) (Φ.withOwn (Φ.arrays p []) own)) = (S.at s).sealed H W mode x t own' := by
  have reads := r.maskReads (zero ▸ ruled) met
  rw [zero] at reads
  have blind := ((of_decide_eq_true r.plans).2.2.2.2.2.2 0 ruled).1
  obtain ⟨fin, e, -⟩ := KL.Guarded.final_of r.passes r.plans false (d := 0) ruled
  rw [Top.bytes_eq, KL.Guarded.sealed, zero, D.same.maskShape, steers.mask]
  refine congrArg _ ((Check.defined_id (F := Scalar) _ 0 _ _).trans ?_)
  refine congrArg _ (funext fun l => KL.sumT_congr _ (fun i m => ?_) (fun _ _ => rfl) fun _ _ _ _ => rfl)
  show ((H.plan true false 0).randoms.lookup i).elim (Φ.withOwn (Φ.arrays p []) own i) _ =
    if i ∈ S.config.own then own' i else ((H.plan true false 0).randoms.lookup i).elim (S.feed s (S.batchData mode) i) _
  cases u : (H.plan true false 0).randoms.lookup i with
  | some q =>
    obtain ⟨new, _, ok⟩ := own_ok _ _ e (KL.Plan.cp_mem_randoms.1 (KL.mem_of_lookup u))
    refine (Top.array_eq t _ _ (of_decide_eq_true ok).2).trans (if_neg fun o => new ?_).symm
    rcases List.mem_cons.1 o with rfl | o
    · simp [KL.PairPlans.begin, KL.Pair.begin, KL.Programs.start, KL.State.ids]
    · exact List.map_subset _ (fun _ m => List.mem_append_right _ (List.mem_append_right _ m)) o
  | none =>
    rw [Option.elim_none, Option.elim_none, Parameters.withOwn, D.same.unveilArrays]
    refine if_ctx_congr .rfl (fun _ => alike i (ne_of_mem_of_not_mem m (blind _ (.head _)))) fun n => ?_
    have base : i ∈ S.batch.book.base := (reads i m).elim (fun v => (List.mem_append.1 v).resolve_right n) fun ⟨a, b, v⟩ => by
      simpa using List.lookup_eq_none_iff.1 u (i, a, b) (KL.Plan.cp_mem_randoms.2 v)
    have none : S.index.made.lookup i = none := List.lookup_eq_none_iff.2 fun q mq =>
      bne_iff_ne.2 fun k => blind q.1 (.tail _ (List.mem_map_of_mem mq)) (k ▸ m)
    rw [D.arrays, if_pos base]
    simp only [KL.Guarded.feed, KL.make, none, Option.elim_none]
theorem entry_eq (t : S.Reel H) (texts) {slot} (lt : slot < S.slots) : (S.at s).entry H W mode x t texts slot =
    ⟨(masksOf Φ plan p (tapeOf t) texts slot).1, List.replicate 20 0, (masksOf Φ plan p (tapeOf t) texts slot).2,
      (texts.getD slot ([], [])).1, (texts.getD slot ([], [])).2⟩ := by
  simp only [masksOf, D.client slot lt, D.bitsRead]
  rw [mask_eq D steers r zero ruled met t _ _ fun _ _ => rfl,
    mask_eq D steers r zero ruled met t (S.reading mode slot 0) (S.unveil mode slot) fun _ n => Function.update_of_ne n _ _]
  rfl
end
theorem start_eq (D : Describes Φ p S mode) (plain : Φ.index = none) {format M ρ s} {x : (S.at s).Secrets} {drawn}
    (c : Copies format M ρ s (S.at s) H x.1.1 x.2.1 drawn) (a b) :
    startOf Φ p format M ρ s a b = ((S.at s).startBoth H mode x drawn a b, 0) := by
  simp only [startOf, c.weights, c.rows, c.model, c.safe, D.same.start_eq D.arrays plain]
  refine Prod.ext (funext fun i => ?_) rfl
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 => rfl
  | n + 13 => rfl
end Proofs.Masters
