-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalKeyedSeal.lean: klv seal's check takes what the verifier under a key takes, and so the honest seal. -/
import KL.PathsSame
import KL.PathsHonest
import KL.SealRun
namespace KL.Final.Keyed
open KL.Klv KL.Bridge KL.Hash FlashProve FlashProve.Compiler VerifiableInference HashCore.F128
open Quick.Run (L)
theorem Proof.nodup : ∀ {o : Ops}, o.sane → ∀ d ∈ Public.front o, d.2.1.Nodup := by
  intro o; induction o <;> simp only [Public.front, Ops.sane, Bool.and_eq_true, decide_eq_true_eq, List.not_mem_nil, false_imp_iff, implies_true]
  rename_i ih; refine fun s => List.forall_mem_cons.2 ⟨s.1, ?_⟩; split; exacts [nofun, ih s.2]
variable {files : PublicFiles} (k : files.Indexed) (apart : dom ∉ Public.reads files.kernel.defined) (places : files.Places) {a : ByteArray}
include k apart
/-- **klv's check takes each seal that the verifier under a key takes**, where the index's rows don't read the code's points. -/
theorem takenSealPasses {tag} (taken : Check.at (hashBy true) (files.sealing.take (places, tag) (L a)) = some ()) : let T := files.schedules
    Seal.check T.kinds T.slim.index T.slim.part T.data files.kernel.defined T.indexFrame a := by
  intro T
  simp only [PublicFiles.sealing, Guarded.sealing, Guarded.unseals, Check.at_bind, Check.at_guard, Check.at_liftM, Option.bind_some, Option.bind_eq_some_iff, Option.ite_none_right_eq_some] at taken
  obtain ⟨_, -, _, ⟨⟨-, point⟩, -⟩, ⟨-, long, right⟩, -⟩ := taken
  have F := k.formed; have sized := F.sizes
  have based i (r : i ∈ Public.reads files.kernel.defined) : i ∈ T.part.book.base := by
    have no := (F.reads i r).1; have d : i ≠ dom := fun e => apart (e ▸ r)
    have shown : i ∈ T.pair.begin.shown := by rw [k.front, frontOf] at r; split at r; exacts [Public.reads_shown i r, nomatch r]
    simp only [List.mem_cons, not_or] at no
    show i ∈ (T.pair.part true).book.base
    simpa [Pair.begin, Programs.start, no, d] using shown
  have old : indexZ ∉ T.index.made.map (·.1) := fun m => (of_decide_eq_true F.free).1 _ (List.mem_append_left _ (List.mem_append_left _ m)) (by decide)
  refine Seal.check_of sized (Proof.nodup (Act.opsOf_sane ..)) F.based.1 based (fun m => (F.reads _ m).1 (by simp)) old ((by simp [L] : (L a).length = a.size).symm.trans long) point (G := files.kernel.toGround) rfl (fun _ _ => rfl) (right.trans ?_)
  have same i (b : i ∈ T.part.book.base) (c : i ∉ [dom, givenAns, givenZ]) (d : i ≠ indexZ → files.kernel.batchData places i = T.data.leaves T.part i) (x) :
      files.kernel.seen true (files.kernel.feed ((drawString files.kernel.index.pieces).evaluate (hashBy true)) (Function.update (files.kernel.batchData places) indexZ x)) 0 0 i =
      fed files.kernel.toGround T.slim.index (Function.update (T.data.leaves T.part) indexZ x) i := by
    simp only [List.mem_cons, not_or] at c
    rw [System.seen, if_neg c.1, if_neg c.2.1, if_neg c.2.2.1]; erw [if_pos b, ← fed_eq files.kernel true]
    refine congrArg (Option.elim _ · _) ?_
    rw [Function.update_apply, Function.update_apply]; exact ite_congr rfl (fun _ => rfl) d
  rw [Guarded.indexAt, (Public.sizes_ok (ρ := 0) sized).2.2.2.2.2, (Public.sizes_ok (ρ := 0) sized).2.2.2.2.2]
  exact congrArg₂ _ (same _ F.based.1 (by decide) (absurd rfl) _) (Public.rows_congr (Public.sizes_rows sized).1 (Public.sizes_rows sized).2 fun i m =>
    same i (based i m) (fun u => by have := (F.reads i m).1; have d : i ≠ dom := fun e => apart (e ▸ m); simp only [List.mem_cons] at u this; tauto) (fun _ => k.unlisted.data places i m) _)
/-- **So it takes the honest indexer's seal.** -/
theorem honestSealPasses (made : L a = ((files.sealing.make places).evaluate (hashBy true)).sealed) : let T := files.schedules
    Seal.check T.kinds T.slim.index T.slim.part T.data files.kernel.defined T.indexFrame a :=
  takenSealPasses k apart places (by rw [made]; exact (Guarded.Formed.honest k.formed _ _ _ _ (hashBy true) places places).taken)
end KL.Final.Keyed
