-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Alone.Theorems
import Proofs.Extra.LiftPlain

open scoped Proofs.Conditions

/-! The implementation's equality proofs are simulated after given answers, under any names. -/

set_option backward.isDefEq.respectTransparency false
set_option exponentiation.threshold 400
set_option linter.ambiguousOpen false
noncomputable section
open scoped ENNReal Classical
namespace Proofs.Prover.Coupled
variable {α β γ : Type}
theorem given (ω : PMF α) (f : α → β) : ∃ k : β → PMF α, (ω.map f).bind k = ω ∧ ∀ b ∈ (ω.map f).support, ∀ a ∈ (k b).support, f a = b ∧ a ∈ ω.support := by
  refine ⟨fun b => if e : ∃ a ∈ {a | f a = b}, a ∈ ω.support then ω.filter _ e else ω, PMF.ext fun a => ?_, fun b m a u => ?_⟩
  · have mass b : ω.map f b = ∑' x, {a | f a = b}.indicator ω x := (PMF.map_apply ..).trans (tsum_congr fun x => by simp [Set.indicator, eq_comm])
    have none b (e : ¬ ∃ a ∈ {a | f a = b}, a ∈ ω.support) : ω.map f b = 0 := not_not.1 fun c => let ⟨x, u, v⟩ := (PMF.mem_support_map_iff ..).1 c; e ⟨x, v, u⟩
    rw [PMF.bind_apply, tsum_eq_single (f a) fun b ne => ?_]
    · split; swap; · rename_i e; rw [none _ e, zero_mul]; exact Eq.symm (not_not.1 fun c => e ⟨a, rfl, c⟩)
      rename_i e; obtain ⟨x, u, v⟩ := e
      rw [PMF.filter_apply, ← mass, Set.indicator_of_mem (by exact rfl), mul_left_comm, ENNReal.mul_inv_cancel ((PMF.mem_support_map_iff ..).2 ⟨x, v, u⟩) (PMF.apply_ne_top _ _), mul_one]
    · split; swap; · rw [none _ ‹_›, zero_mul]
      rw [PMF.filter_apply, Set.indicator_of_notMem (by exact fun c => ne (Eq.symm c)), zero_mul, mul_zero]
  · obtain ⟨x, v, w⟩ := (PMF.mem_support_map_iff ..).1 m
    dsimp only at u; rw [dif_pos (show ∃ a ∈ {a | f a = b}, a ∈ ω.support from ⟨x, w, v⟩), PMF.support_filter] at u; exact u
theorem trans {R : α → β → Prop} {S : β → γ → Prop} {μ ν ρ} (c : Coupled R μ ν) (c' : Coupled S ν ρ) : Coupled (fun a x => ∃ b, R a b ∧ S b x) μ ρ := by
  obtain ⟨ω, rfl, rfl, s⟩ := c'
  obtain ⟨k, e, on⟩ := given ω Prod.fst
  have := c.bind (S := fun a x => ∃ b, R a b ∧ S b x) (f := PMF.pure) (g := fun b => (k b).map Prod.snd) fun a _ b m r =>
    (of_maps (k b) (fun _ => a) Prod.snd fun z u => ⟨b, r, (on b m z u).1 ▸ s z (on b m z u).2⟩).cast (PMF.map_const ..) rfl
  rwa [PMF.bind_pure, ← PMF.map_bind, e] at this
theorem unmap {R : α → β → Prop} {μ} {ν : PMF γ} {f} (c : Coupled R μ (ν.map f)) : Coupled (fun a x => R a (f x)) μ ν :=
  (c.trans (of_map_left (R := fun b x => b = f x) f rfl fun _ _ => rfl)).mono fun _ _ _ _ ⟨_, r, e⟩ => e ▸ r
end Proofs.Prover.Coupled

namespace Proofs.Extra.Equal
open Proofs.Core.At Proofs.Alone
section
open KL KL.Klv KL.Bond KL.Final KL.Spun FlashProve FlashProve.Compiler VerifiableInference Proofs.Serves Proofs.Blind
variable {S : Spun HashCore.F128.p128} (y : Names S.Mode) (H : PairPlans) (W₀ W : S.Witnesses) (first : S.Mode) (frames : Bool → Bytes) (L : PairLinks)
abbrev stamped (made : Stamps) := S.named (y.stamped (S.tagsOf made))
abbrev adds (made : Stamps) := Plain.adding S.Mode (Proofs.Keyed.pasting ((S.named y).outer frames 0 [] (S.named y).bareKinds id) (S.named y).hasIndex made)
def node (made : Stamps) : Star.Node ℕ := ⟨(stamped y made).dressedTypes H, _, _, _, _, _, (stamped y made).dressed H (W₀.named _) first (2 ^ 26), (stamped y made).later H (W₀.named _) L first (2 ^ 26), ⟨0, 1⟩,
  fun _ _ => (([], []), []), fun _ _ => True⟩
def sets : Star.Program ((Plain.shown S.Mode).also Stamps) (List Bool × List ℕ) (List ℕ) :=
  Core.At.behind (I := Plain.shown S.Mode) ((S.named y).makeOnce frames).asExperimentStep fun made => recasting (I := Alone.Plain.face S.Mode) (adds y frames made) (Extra.Plain.program (node y H W₀ first L made))
abbrev source (x : S.Secrets) : Service ((Plain.shown S.Mode).also Stamps) :=
  (Service.after (I := Plain.shown S.Mode) ((S.named y).makeOnce frames).asExperimentStep fun made => (((stamped y made).dressed H (W.named _) first (2 ^ 26)).service x).recast (adds y frames made)).underRule endRule

variable {H W₀ W}
attribute [local irreducible] ZeroKnowledgeAtValuesBy Given.Close Core.At.Near in
theorem near_source {V certs tails} (yes : S.passes) (plans : H.passes S.toPair) (one : S.Settled) (m₀ : Valid.Meets S H W₀ V) (m : Valid.Meets S H W V)
    (hopes : H.hopeful S.toPair certs tails) (far : Tailed S.toGround certs) (small : S.slots = 1) (big : S.forest ≤ 2 ^ 26) (formed : S.FormedOnce) (calls : S.calls ≤ 2 ^ 48) {x} (valid : V x) (k q parts) (l : QueryLog) :
    let all := q + k * 0 + 2 ^ 49 + (l.length + 2 ^ 42)
    Core.At.Near (l.lookup ·) (source y H W first frames x).world (sets y H W₀ first frames L).at (S.tells W x) ⟨W.admits, k, q, parts⟩
      (S.leakError H (up tails.count) k all + (4 * 1 * k * all : ℕ) * (1 / 2 ^ 256) + stuckAt (l.lookup ·)) := by
  intro all
  have long : S.index.pieces.length ≤ 2 ^ 47 := by have : S.asks + 2 * S.index.counts.sum ≤ _ := calls; rw [Index.length_pieces]; omega
  have few made : (adds y frames made).Asks (2 ^ 49) 0 := ⟨fun _ _ => Sharp.pasting_cheap (fun _ _ =>
    (few_le ((formedOnceNamed y formed).few_paste frames 0 [] (S.named y).bareKinds id (Pair.passes_named _ _ yes) ..) (show S.index.pieces.length + _ ≤ _ by omega)).queryBound) .., fun _ _ _ => by exact trivial⟩
  have z made : Sealed.FromTables (l.length + 2 ^ 42) (((stamped y made).dressed H (W₀.named _) first (2 ^ 26)).simulator ·) (((stamped y made).dressed H (W.named _) first (2 ^ 26)).service x) (S.tells W x)
      ⟨W.admits, k, q + k * 0 + 2 ^ 49, parts⟩ (S.leakError H (up tails.count) k all) := by
    have same y : (S.named y).tells (W.named y) = S.tells W ∧ (S.named y).leakError H = S.leakError H := ⟨rfl, rfl⟩
    obtain ⟨a, b⟩ := same (y.stamped (S.tagsOf made))
    rw [← a, ← b]
    exact valid_cross (stamped y made) H (W₀.named _) (W.named _) first (Pair.passes_named _ _ yes) (PairPlans.passes_named _ _ plans) (settled_named one _) (byKernel% m₀) (byKernel% m)
      (PairPlans.hopeful_named _ _ hopes) far small.ge big x valid k _ parts _
  have salted made : (node y H W₀ first L made).Salted 1 :=
    have u r m : let h := (stamped y made).dressed H (W₀.named _) first (2 ^ 26); Later.Seated (h.seededTape m) fun t => h.strategy m h.blank r t [] :=
      Afterwards.seated _ (by exact fun _ => trivial) (small.le.trans (by norm_num)) _ r
    ⟨fun _ => small.le, fun r m => ⟨u r m, fun _ => u _ m⟩⟩
  refine Core.At.Near.ruled (Core.At.Near.mono (Core.At.Near.after (I := Plain.shown S.Mode) (c := 0) ((formedOnceNamed y formed).few_make frames).queryBound (fun _ => ⟨_, rfl⟩) fun made l' le => ?_) (le_of_eq ((congrArg _ (zero_mul _)).trans (add_zero _))))
  have c := Extra.Plain.close (A := node y H W₀ first L made) Nat.one_pos (salted made) (l := l') (fun _ => ⟨_, rfl⟩) (z made l' le)
  refine Core.At.Near.mono (Core.At.Near.recast (I := Alone.Plain.face S.Mode) (limits := ⟨W.admits, k, q, parts⟩) (fun _ _ _ => id) (fun _ _ => rfl) (few made) (of_close c fun _ => ⟨_, rfl⟩)) ?_
  rw [zero_mul, add_zero]
  exact add_le_add le_rfl (mul_le_mul_left (Nat.cast_le.2 (Nat.mul_le_mul_left _ (Nat.add_le_add_left le _))) _)

/-- The error at q queries and k proofs, without that of the rule for work. -/
def bound (q k : ℕ) : ℝ≥0∞ := closedError (1 / 2 ^ 180) (2 ^ 24) (2 ^ 51) k (q + k + 2 ^ 50) + (4 * k * (q + k + 2 ^ 50) : ℕ) * (1 / 2 ^ 256)
theorem bound_le {q k} (few : k ≤ 2 ^ 15) (asked : q ≤ 2 ^ 64 + 2 ^ 62) : bound q k + (1 : ℕ) / 2 ^ 250 ≤ 1 / 2 ^ 146 := by
  simp only [bound, closedError]
  grw [few, asked]
  rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness)]
  simp (disch := finiteness) only [ENNReal.toReal_add, ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.toReal_pow, ENNReal.toReal_ofNat, ENNReal.toReal_one, ENNReal.toReal_natCast]
  norm_num

theorem bound_mono {q j k} (le : j ≤ k) : bound q j ≤ bound q k := by simp only [bound, closedError]; gcongr

theorem writes_named {setup : Final.Setup} {R : Bond.Root} {g X Z} (accepted : (R.ahead setup.schedules setup.layout g ()).isSome) (ok : R.planned setup.schedules g X Z (tier (R.on setup.schedules g).pair))
    {W : (kernel setup R g).Witnesses} (m : Meets setup R g X Z W) {x} (valid : R.Valid setup.schedules g setup.meaning x) {H} (same : planned setup R g X Z = H) (L y) : let U := (kernel setup R g).named y
    WritesFirst (U.dressed H (W.named _) () (2 ^ 26)) (U.later H (W.named _) L () (2 ^ 26)) x (fun mode => (kernel setup R g).IsRight mode x.1.1 x.2.1) W.admits := by
  subst same
  obtain ⟨⟨plans, -, light, -⟩, -⟩ := honest_plain (S := kernel setup R g) (Bool.and_eq_true_iff.1 ok).1 rfl rfl rfl
  obtain ⟨yes, one, right⟩ := kernel_ok accepted
  intro U hash finds r mr _ files e mode tape mt requests admitted
  obtain ⟨rfl, rfl⟩ := spun_setup (S := U) () _ e mode
  rw [(release_commitments (h := hash) (c := (U.dressed _ (W.named _) () (2 ^ 26)).committers mode x r)).1]
  exact written_valid (S := U) () _ (Pair.passes_named _ _ yes) (PairPlans.passes_named _ _ plans) (settled_named one _) (byKernel% m) valid right (fun s => Pair.toils_named _ _ (light s))
    hash finds mode r tape ⟨Serves.full mr, Serves.full mt⟩ requests admitted _ _
    (prove_files (h := hash) _ ((U.dressed _ (W.named _) () (2 ^ 26)).committers mode x r) _ _ 0).2.2

attribute [local irreducible] Core.At.Near in
theorem near_bond {setup : Final.Setup} {R : Bond.Root} {g X Z} (accepted : (R.ahead setup.schedules setup.layout g ()).isSome) (ok : R.planned setup.schedules g X Z (tier (R.on setup.schedules g).pair))
    {W₀ W : (kernel setup R g).Witnesses} (m : Meets setup R g X Z W) {x} (valid : R.Valid setup.schedules g setup.meaning x) (formed : (kernel setup R g).FormedOnce) {H} (same : planned setup R g X Z = H)
    (m₀ : Meets setup R g X Z W₀) (single : (kernel setup R g).slots = 1) {k : ℕ} (few : k ≤ (scrolls g X Z).serves (R.on setup.schedules g).pair) (y frames L q parts) {n} {l : QueryLog} (short : l.length ≤ n) :
    Core.At.Near (l.lookup ·) (source y H W () frames x).world (sets y H W₀ () frames L).at ((kernel setup R g).tells W x) ⟨W.admits, k, q + k, parts⟩
      (bound (q + n) k + stuckAt (l.lookup ·)) := by
  subst same
  have h := (Bool.and_eq_true_iff.1 ok).1
  obtain ⟨⟨plans, hopes, -, far⟩, rare, guess, u, v, w, z⟩ := honest_plain (S := kernel setup R g) h rfl rfl rfl
  obtain ⟨c, calls, -⟩ := Root.vouched (Final.Proof.owed setup) accepted
  simp only [Klv.honest, KL.Klv.efforts, KL.Klv.measured, Bool.and_eq_true, decide_eq_true_eq] at h
  have core := near_source (S := kernel setup R g) y () frames L (kernel_ok accepted).1 plans (kernel_ok accepted).2.1 m₀ m hopes far single
    ((Nat.add_le_add_right (Nat.add_le_add u v) 2).trans (by norm_num)) formed calls valid k (q + k) parts l
  refine Core.At.Near.mono core (add_le_add (add_le_add ((leak_closed (System.overload_zero (H := (planned setup R g X Z).toPlans) k few)
    v (w.trans h.1.2.2.2.2) _ rare guess u z).trans ?_) (mul_le_mul_left (Nat.cast_le.2 (Nat.mul_le_mul_left _ (by omega))) _)) le_rfl)
  have : tier (R.on setup.schedules g).pair ≤ 2 ^ 51 := by obtain q | q := Lifetime.tiers (R.on setup.schedules g).pair <;> rw [q]; norm_num
  have : q + k + k * 0 + 2 ^ 49 + (l.length + 2 ^ 42) ≤ q + n + k + 2 ^ 50 := by omega
  simp only [closedError]; gcongr
end

end Proofs.Extra.Equal
