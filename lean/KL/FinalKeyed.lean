-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalKeyed.lean: soundness and binding for the verifier under a key, for one setup and for rooms. -/
import KL.FinalKeyedMany
import KL.FinalRooms
noncomputable section
namespace KL.Final
open KL.Klv KL.Bridge FlashProve FlashProve.Compiler VerifiableInference HashCore.F128
open scoped ENNReal NNRat Classical
namespace Keyed.Proof
theorem granting (s : PublicFiles) (yes : s.Accepted) : grants s.schedules := by
  obtain ⟨_, yes⟩ := Option.isSome_iff_exists.1 yes; rw [Final.Proof.ahead_eq] at yes
  have := (before_ok yes).2.2.2.2; clear yes; revert this; obtain ⟨_, _ | _, _ | _⟩ := s <;> exact fun this => (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 this).2).2
/-- **klv seal's test of the steps gives the form.** -/
theorem formed {s : PublicFiles} {R} (ready : s.ahead () = some R) {checks : Bool → List Claim} (own : ∀ b, (pick R.batch b).checks.filter (!·.shared s.schedules.pair.config) ⊆ checks b)
    (fit : Public.fit R.batch.1.ops R.batch.2.ops (checks false) (checks true) s.schedules.part.book.base (s.schedules.lists.map (·.1))) : s.Formed := by
  have g := granting s (Option.isSome_iff_exists.2 ⟨_, ready⟩)
  rw [Final.Proof.ahead_eq] at ready
  have a b := (Pair.ahead_ok ((prepared_safe (M := s.meaning) (before_ok ready).1).2.2.2 b)).1
  have blank (m : s.Places) : Blank s.schedules (s.kernel.batchData m) := by obtain ⟨_, _, _ | _⟩ := s; exacts [blank_plain _ _, blank_under _ m.1 _]
  refine Guarded.formed_of_fit (checks := checks) (by rw [show s.kernel.steps false = _ from (a false).ops.symm, show s.kernel.steps true = _ from (a true).ops.symm]; exact fit) (fun b => (a b).checks ▸ own b) (fun i n m m' => ?_) (grants_blank _ g).2
    (fun m => ⟨blank m g _ (by decide), blank m g _ (by decide)⟩) fun x m => let k := grants_words _ g x m; ⟨k.1, k.2.1, k.2.2.1, k.2.2.2.1, k.2.2.2.2.1⟩
  obtain ⟨_, _, _ | _⟩ := s; · rfl
  have (T : Papers) (g : ℕ × Bool × Array ℕ → Klv.Datum) (n : i ∉ T.lists.map (·.1)) : (T.lists.map fun q => (q.1, g q)).lookup i = none :=
    List.lookup_eq_none_iff.2 (List.forall_mem_map.2 fun q u => by simpa using fun e : i = q.1 => n (e ▸ List.mem_map_of_mem u))
  show Data.leaves (Papers.under _ _).data _ i = Data.leaves (Papers.under _ _).data _ i
  simp only [Papers.under, Data.leaves, Data.rep, List.lookup_append, this _ _ n]
theorem alike {J : Type} (f : J → Setup) (once : ∀ i j : Seat f, ∀ σ b, (Guarded.half (fun m : Seat f => (f m.1).kernel) i σ b).SameOnce (Guarded.half (fun m : Seat f => (f m.1).kernel) j σ b))
    (apart : Function.Injective fun m : Seat f => (f m.1).kernel.describe m.2) : Guarded.Alike (fun m : Seat f => (f m.1).kernel) (·.2) (fun m => (f m.1).kernel.inputs m.2) (fun _ => []) fun _ _ _ => True where
  wider m := ⟨(Final.Proof.checked (f m.1).accepted).1.distance.2.2.1 m.2, fun _ _ _ => id⟩
  early _ _ _ _ _ _ _ _ _ := id
  once i j σ b _ _ _ _ _ _ := once i j σ b
  point i j σ b _ _ _ _ _ := have k := once i j σ b; ⟨congrArg (·.1) k.sizes, congrArg (·.2.2.1) k.sizes, k.pt⟩
  batch i j σ _ _ _ _ e _ _ := by cases apart e; exact ⟨rfl, rfl, rfl, ⟨rfl, rfl⟩, ⟨rfl, fun _ _ _ => id, rfl⟩, fun _ _ _ _ _ _ _ _ => rfl⟩
theorem alone {s : Setup} (formed : s.Formed) : Kin fun _ : Unit => s :=
  ⟨fun _ => formed, fun _ _ => rfl, fun _ _ _ => ⟨rfl, rfl, fun x => Guarded.Formed.rows_alike formed x⟩, _, alike _ (fun i _ σ b => Guarded.itself _ i σ b) fun _ _ e => congrArg (Sigma.mk ()) (Final.Proof.apart _ e)⟩
theorem all_kept {α} (x : Option α) : x = x.filter fun _ => true := by cases x <;> rfl
theorem wider {q n : ℕ} : errorAt perCheck q n + setupError + 1 / 2 ^ 250 ≤ keyedErrorForMany q n := by
  rw [keyedErrorForMany, errorAt, add_right_comm _ (1 / 2 ^ 250)]
  gcongr
  exact (mul_le_mul_right (up_mono (show _ ≤ (47 / 2 ^ 125 : ℚ≥0) by rw [← NNRat.cast_le (K := ℚ)]; norm_num)) _).trans_eq (by simp [up, div_eq_mul_inv, mul_left_comm, mul_assoc])
theorem atCount {total : ℚ≥0} (counted : total ≤ 15 / 2 ^ 124) {q n : ℕ} (_ : 1 ≤ n) : errorAt total q n + setupError + 1 / 2 ^ 250 ≤ q / 2 ^ 128 + 31 * n / 2 ^ 125 + 2 * collisionError (q + n * 2 ^ 49) + 1 / 2 ^ 250 + setupError := by
  rw [errorAt, add_right_comm _ (1 / 2 ^ 250)]
  gcongr _ + ?_ + _ + _ + _
  exact (mul_le_mul_right (up_mono (show _ ≤ (31 / 2 ^ 125 : ℚ≥0) from (add_le_add_left counted _).trans (by rw [← NNRat.cast_le (K := ℚ)]; norm_num))) _).trans_eq (by simp [up, div_eq_mul_inv, mul_left_comm, mul_assoc])
end Keyed.Proof
namespace Keyed
variable (setup : Setup) (formed : setup.Formed)
include formed
omit formed in
theorem Proof.binds : Binds setup.commit setup.extractor keyedError ∧ Binds setup.commitSafeguard setup.safeguardExtractor keyedError := by
  obtain ⟨k, calls, -⟩ := Final.Proof.checked setup.accepted
  have yes := k.passes; let S := setup.kernel
  have a : 41 * S.code.n + 46 ≤ S.queries := le_max_right _ _; have b : 41 * S.guard.code.n + 46 ≤ S.guard.queries := le_max_right _ _; have n := S.index.length_pieces
  have wide {q} : collisionError (q + S.calls) + 1 / 2 ^ 250 ≤ keyedError q := by
    refine le_add_right (add_le_add_left (le_add_left (le_trans ?_ (le_mul_of_one_le_left' one_le_two))) _)
    unfold collisionError; gcongr <;> exact calls.trans (by norm_num)
  refine ⟨fun t u v w x y z k => ?_, fun t u v w x y z k => ?_⟩
  · exact ((Iop.Proof.iopCompilerBinds (one := S.spun.model) (S.model.decodes (Guarded.sides yes).1) trivial fun _ _ =>
      FewAlg.queryBound (few_le (few_commit _ (small_salted (S.model.sizes (Guarded.sides yes).1).1) rfl (Nat.zero_le _) ..)
        (show 41 * S.code.n + 46 + S.index.pieces.length ≤ S.queries + S.guard.queries + 2 * S.index.counts.sum by omega))).underRule endRule_rare t u v w x y z k).trans wide
  · exact ((Iop.Proof.iopCompilerBinds (one := S.spun.safeguard) (Guarded.index_decodes yes) trivial fun _ _ =>
      FewAlg.queryBound (few_le (few_commit _ (small_salted (S.safe.sizes (Guarded.sides yes).2).1) rfl (Nat.zero_le _) ..)
        (show 41 * S.guard.code.n + 46 + S.index.pieces.length ≤ S.queries + S.guard.queries + 2 * S.index.counts.sum by omega))).underRule endRule_rare t u v w x y z k).trans wide
end Keyed

/-! ## Rooms -/

namespace Rooms.Keyed
open Final.Keyed.Proof
variable {kinds : ℕ → Bool} (rooms : Rooms kinds) (formed : rooms.Formed)
namespace Proof
theorem batch_eq (cs) (π : rooms.KeyedProof) : rooms.sealing.batch cs π = (rooms.setup π.1.1.1).sealing.batch cs ((π.1.1.2, π.1.2), π.2) := by
  let S := (rooms.setup π.1.1.1).kernel.tagged (rooms.files π.1.1.1).schedules.describe.length; let m : S.Mode := (π.1.1.2, π.1.2); let K := (rooms.setup π.1.1.1).sealing.key m π.2.1
  have := Rooms.Proof.once rooms (fun O => let P := Iop.Family.linked (T := typesBy _ Unit) (O.family fun _ => S.strings.batch m) (O.layout fun _ => S.spun.batch m) ()
    (P.resolve P.links cs π.2.2.1 π.2.2.2 >>= fun q => Paths.Key.batch (P := P.toProtocol) ⟨K.name, K.shape, K.root, K.rounds⟩ cs q.1 q.2 : Check (Bytes × System.Outcome p128))) π.1.1.1
  simp only [Paths.Sealing.batch, Paths.Sealing.front, bind_assoc]
  exact congrArg (fun x => _ >>= fun _ => x) this.symm
include formed
theorem kin : Kin rooms.setup := by
  refine ⟨(formed · |>.1), fun i j => (formed i).2.1.trans (formed j).2.1.symm, fun i j e => ⟨?_, (formed i).2.2 j e⟩, _, Final.Keyed.Proof.alike _ (fun i j σ b => ?_) (Rooms.Proof.apart rooms)⟩
  · exact congrArg (·.labels) ((rooms.alike i).programs.2.2.trans (rooms.alike j).programs.2.2.symm)
  have a := (rooms.alike i.1).programs; have a' := (rooms.alike j.1).programs; have k := (rooms.alike i.1).matrices; have k' := (rooms.alike j.1).matrices
  have s : (rooms.setup i.1).kernel.Shares (rooms.setup j.1).kernel := Papers.shares ⟨a.1.trans a'.1.symm, a.2.1.trans a'.2.1.symm, a.2.2.trans a'.2.2.symm⟩ ⟨k.1.trans k'.1.symm, k.2.trans k'.2.symm⟩
    (Rooms.Proof.kernel_is _) (Rooms.Proof.kernel_is _) rfl fun g l _ => by cases g <;> cases l <;> rfl
  have unfed j : CommitKey.Unfed (rooms.files j).schedules := fun x m => List.lookup_eq_none_iff.2 fun q u => by
    simpa using fun e : x = q.1 => grants_unfed _ (granting _ (rooms.accepted j)) x m (e ▸ List.mem_map_of_mem u)
  have h : Tie.halfAt (rooms.files i.1).schedules b = Tie.halfAt (rooms.files j.1).schedules b := by cases b; exacts [a.1.trans a'.1.symm, a.2.1.trans a'.2.1.symm]
  have sizes := congrArg (fun h : Half => (h.code, h.longer, h.rows, h.tail, ([] : List ℕ))) h; have texts := congrArg (fun h : Half => (h.part, h.ties.at, (h.tries true).at, h.bound, h.frame)) h
  have draws l y : Draws (rooms.setup i.1).kernel.toGround (rooms.setup j.1).kernel.toGround (((Tie.halfAt (rooms.files i.1).schedules b).tries l).at y).moves := by
    have := s.draws b l y; rw [h]; cases b <;> cases l <;> exact fun {_ _ _ _} a => this.1 a
  cases b
  · exact ⟨sizes, texts, Eq.refl Word.point, congrArg (fun h : Half => h.data.leaves h.part) h, fun l s => by have := @draws l s; cases l <;> exact @this⟩
  · exact ⟨sizes, texts, Eq.refl Word.point, Final.Proof.unfed_eq (unfed _) (unfed _) h, fun l s => by have := @draws l s; cases l <;> exact @this⟩
end Proof
end Rooms.Keyed
end KL.Final
