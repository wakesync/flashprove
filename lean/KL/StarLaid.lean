-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/StarLaid.lean: the compiler's simulator with links as programs that lay their seals over the hash function. -/
import KL.StarHop
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
noncomputable section
open scoped ENNReal Classical
namespace FlashProve.Compiler.Star
open VerifiableInference Prob Posting Extending Function
open Ride hiding run_map
open RandomizedOracleAlgorithm (each)
local notation "ROA" => RandomizedOracleAlgorithm
open HashCore (bitsOfBytes bitsOfBytes_injective)
local notation "Table" => VerifiableInference.Table
local notation "Seal" => HasUse [6, 23, 24, 26]
variable {α β γ Ω V Report : Type}
abbrev Points : Type := List (Bytes × Digest)
def onTop (L T : Table) : Table := fun y => (L y).or (T y)
section
variable {L T : Table} (only : ∀ y, L y ≠ none → Seal y)
theorem program_over : ∀ (points : Points) (L), (∀ z ∈ points, T (bitsOfBytes z.1) = none) → programAll (onTop L T) points = onTop (programAll L points) T
  | [], _, _ => rfl
  | z :: rest, L, k => (congrArg (programAll · rest) (funext fun y => by
      have := k z (.head _)
      simp only [VerifiableInference.Table.program, onTop]; split
      · next e => rw [show T y = none from e ▸ this]; simp
      · simp)).trans (program_over rest _ fun y m => k y (.tail _ m))
theorem program_some : ∀ (points : Points) (L : Table) y, programAll L points y ≠ none → L y ≠ none ∨ y ∈ points.map (bitsOfBytes ·.1)
  | [], _, _, k => .inl k
  | z :: rest, L, y, k => (program_some rest _ y k).elim (fun u => by_cases (fun e : y = _ => .inr (e ▸ .head _)) fun e => .inl fun c => u ((congrArg (Option.or · _) c).trans (if_neg e))) fun m => .inr (.tail _ m)
theorem over_program {y} (e : L y = none) (d) : (onTop L T).program (y, d) = onTop L (T.program (y, d)) := funext fun _ => Option.or_assoc
include only in
theorem over_answered : ∀ (a : ROA α) (T : Table), a.AsksOnly (¬ Seal ·) → a.answeredBy VerifiableInference.Table.answer (onTop L T) = (a.answeredBy VerifiableInference.Table.answer T).map (fun z => (z.1, onTop L z.2)) ∧
    ∀ z ∈ (a.answeredBy VerifiableInference.Table.answer T).support, ∀ y, Seal y → z.2 y = T y
  | .done _, _, _ => ⟨Eq.symm (PMF.pure_map ..), fun _ m _ _ => by cases (PMF.mem_support_pure_iff ..).1 m; rfl⟩
  | .sample _ k, T, u => ⟨(congrArg (PMF.bind _) (funext fun i => (over_answered (k i) T (u i)).1)).trans (PMF.map_bind ..).symm,
      fun z m => let ⟨i, _, m⟩ := (PMF.mem_support_bind_iff ..).1 m; (over_answered (k i) T (u i)).2 z m⟩
  | .query x k, T, u => by
    have e : L x = none := by_contra fun c => u.1 (only x c)
    refine ⟨(PMF.bind_map ..).trans (Eq.symm ((PMF.map_bind ..).trans ((PMF.bind_map ..).trans (congrArg _ (funext fun d => ?_))))), fun z m y s => ?_⟩
    · simp only [comp_apply, over_program e, show onTop L T x = T x by simp [onTop, e]]
      exact (over_answered (k _) _ (u.2 _)).1.symm
    obtain ⟨_, v, m⟩ := (PMF.mem_support_bind_iff ..).1 m; obtain ⟨d, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 v
    exact ((over_answered (k _) _ (u.2 _)).2 z m y s).trans ((congrArg (T y).or (if_neg fun c : y = x => u.1 (c ▸ s))).trans Option.or_none)
end
theorem avoids_of {P h} : ∀ {a : ROA α}, a.AsksOnly P → Avoids h P a
  | .done _, _ => trivial
  | .query _ _, u => ⟨u.1, avoids_of (u.2 _)⟩
  | .sample _ _, u => fun i => avoids_of (u i)
theorem asks_map {P} (f : α → β) : ∀ {a : ROA α}, a.AsksOnly P → (a.bind fun x => .done (f x)).AsksOnly P
  | .done _, _ => trivial
  | .query _ _, u => ⟨u.1, fun d => asks_map f (u.2 d)⟩
  | .sample _ _, u => fun i => asks_map f (u i)
theorem asks_unasked : ∀ a : ROA α, (a.withValues unasked).AsksOnly (¬ Seal ·)
  | .done _ => trivial
  | .sample _ k => fun i => asks_unasked (k i)
  | .query x k => by
    rw [RandomizedOracleAlgorithm.withValues]; split
    exacts [asks_unasked (k _), ⟨fun s => by simp_all [unasked], fun d => asks_unasked (k d)⟩]
/-- The program asks no seal, and lays at most w of them, at inputs that can't be foretold. -/
structure Lays (a : ROA (α × Points)) (w : ℕ) (Q : α → Prop) : Prop where
  blind : a.AsksOnly (¬ Seal ·)
  few : ∀ h, ∀ z ∈ (a.run h).support, Q z.1 ∧ z.2.length ≤ w ∧ ∀ x ∈ z.2, Seal (bitsOfBytes x.1)
  fresh : ∀ h y, eventProbability (a.run h) {z | y ∈ z.2.map (bitsOfBytes ·.1)} ≤ w * (1 / 2 ^ 256)
theorem Lays.nothing {a : ROA β} {f : β → α} {w} {Q : α → Prop} (blind : a.AsksOnly (¬ Seal ·)) (all : ∀ x, Q (f x)) : Lays (a.bind fun x => .done (f x, [])) w Q :=
  ⟨asks_map _ blind, fun h z m => let ⟨_, _, e⟩ := mem_map_run m; e ▸ ⟨all _, w.zero_le, nofun⟩, fun h y => event_none fun z m => let ⟨_, _, e⟩ := mem_map_run m; e ▸ nofun⟩
theorem Lays.lift {a : ROA (α × Points)} {w Q} (k : Lays a w Q) {L T : Table} (only : ∀ y, L y ≠ none → Seal y) {Z : List BitString} (known : ∀ y, Seal y → T y ≠ none → y ∈ Z)
    {F : α → Table → β} {G : α → Table → Table → γ} {R c} (next : ∀ x L' T', Q x → (∀ y, L' y ≠ none → Seal y) → (∀ y, Seal y → T' y ≠ none → y ∈ Z) → R c (F x (onTop L' T')) (G x L' T')) :
    Lift ((a.answeredBy VerifiableInference.Table.answer (onTop L T)).map fun z => F z.1.1 (programAll z.2 z.1.2)) ((a.answeredBy VerifiableInference.Table.answer T).map fun z => G z.1.1 (programAll L z.1.2) z.2) R
      (c + Z.length * (w * (1 / 2 ^ 256))) := by
  obtain ⟨e, same⟩ := over_answered only a T k.blind
  rw [e, PMF.map_comp]
  refine .miss (bad := {z | ∃ y ∈ Z, z ∈ {z : (α × Points) × Table | y ∈ z.1.2.map (bitsOfBytes ·.1)}}) (union_le _ _ _ fun y _ => ?_) fun z m good => .pure ?_
  · have : MeasureTheory.IsProbabilityMeasure uniformRandomOracle := by unfold uniformRandomOracle; infer_instance
    have u := Twin2.AtStart.lrun_made .done a T
    rw [HashCore.Hide.Twin2.roa_done] at u
    refine (event_map' _ Prod.fst {z : α × Points | y ∈ z.2.map (bitsOfBytes ·.1)}).symm.trans_le ?_
    rw [show PMF.map Prod.fst _ = _ from u.symm, event_eq, HashCore.ZK.expect_lrun]
    exact (MeasureTheory.lintegral_mono fun h => (event_eq ..).symm.trans_le (k.fresh _ y)).trans_eq (by rw [MeasureTheory.lintegral_const, MeasureTheory.measure_univ, mul_one])
  obtain ⟨u, -, v⟩ := k.few _ _ ((run_of_table a T z m).2 _ (.refl _))
  simp only [comp_apply]
  rw [program_over _ _ fun x n => by_contra fun c => good ⟨_, known _ (v x n) (same z m _ (v x n) ▸ c), List.mem_map.2 ⟨x, n, rfl⟩⟩]
  exact next _ _ _ u (fun y c => (program_some _ _ y c).elim (only y) fun n => let ⟨x, n, e⟩ := List.mem_map.1 n; e ▸ v x n) fun y s c => known y s (same z m y s ▸ c)
theorem Covered.program {L N} (k : Covered L N) {points : Points} (v : ∀ x ∈ points, Seal (bitsOfBytes x.1)) : Covered (programAll L points) (N + points.length) :=
  let ⟨Z, a, b⟩ := k; ⟨Z ++ points.map (bitsOfBytes ·.1), by simpa, fun y c => (program_some _ _ y c).elim (fun u => ⟨List.mem_append_left _ (b y u).1, (b y u).2⟩)
    fun n => ⟨List.mem_append_right _ n, let ⟨x, n, e⟩ := List.mem_map.1 n; e ▸ v x n⟩⟩
/-- The input begins with the salt. -/
def Heads (y : BitString) (salt : Bytes) : Prop := ∃ u x, y = bitsOfBytes (tagged u (salt ++ x))
theorem Heads.one {y s s'} (a : Heads y s) (b : Heads y s') (l : s.length = s'.length) : s = s' := by
  have k {s} : Heads y s → ∃ w, y = bitsOfBytes (s ++ w) := by rintro ⟨u, x, rfl⟩; unfold tagged; split <;> exact ⟨_, by rw [List.append_assoc]⟩
  obtain ⟨_, rfl⟩ := k a; obtain ⟨_, e⟩ := k b
  exact (List.append_inj (bitsOfBytes_injective e) l).1
theorem heads_fresh {law : PMF Ω} {value : Ω → V} {n replace} (fresh : FreshIn law value n replace) (long : 32 ≤ n) (read : V → Bytes) (reads : ∀ s v, read (replace s v) = s) (y) :
    eventProbability law {ω | Heads y (read (value ω))} ≤ 1 / 2 ^ 256 := by
  refine (event_map' law value {v | Heads y (read v)}).symm.trans_le ?_
  rw [fresh]
  refine bind_le_on fun ω _ => ?_
  have := HashCore.Hide.Twin2.list_fresh (n := n) [()] 0 Nat.one_pos {l | Heads y (l.headD [])} fun xs s s' a b lt u v => by
    obtain _ | _ := xs; exacts [absurd lt (lt_irrefl _), Heads.one u v (a.trans b.symm)]
  rw [HashCore.Hide.Twin2.mapM_cons_law, event_map'] at this
  rw [event_map']
  simp only [Set.preimage, Set.mem_ofPred_eq, reads]
  refine le_trans (HashCore.Hide.Twin2.kernel_fst _ (fun _ => _) {s | Heads y s}).ge (this.trans ?_)
  exact ENNReal.div_le_div_left (by rw [show (2 : ℝ≥0∞) ^ 256 = 256 ^ 32 by norm_num]; exact pow_le_pow_right₀ (by norm_num) long) _
theorem seat_fresh {W S : Type} {p : Protocol W S V} {law : PMF Ω} {prover : Ω → p.Prover} (fresh : ∀ n replace, Protocol.Prover.Resalts n replace → FreshIn law prover n replace) {w} (few : p.slots ≤ w) (y)
    {l : List (Seat → Bytes)} (kinds : l ⊆ [(·.replySalt), (·.salt), (·.nameSalt), (·.verdictSalt)]) :
    eventProbability law {ω | ∃ slot < p.slots, ∃ f ∈ l, Heads y (f ((prover ω).seat slot))} ≤ (l.length * w : ℕ) * (1 / 2 ^ 256) := by
  refine le_trans (event_mono _ fun ω _ ⟨slot, lt, f, m, k⟩ => by exact ⟨(f, slot), List.mem_product.2 ⟨m, List.mem_range.2 lt⟩, k⟩) ((union_le law (l ×ˢ List.range p.slots) (fun z => {ω | Heads y (z.1 ((prover ω).seat z.2))}) fun ⟨f, slot⟩ m => ?_).trans
    (mul_le_mul_left (Nat.cast_le.2 (by simpa [List.length_product] using Nat.mul_le_mul_left _ few)) _))
  have lt := List.mem_range.1 (List.mem_product.1 m).2
  have := kinds (List.mem_product.1 m).1
  simp only [List.mem_cons, List.not_mem_nil, or_false] at this
  rcases this with rfl | rfl | rfl | rfl
  · exact heads_fresh (fresh _ _ (.seat slot lt _ _ (.tail _ (.head _)))) (by norm_num) (·.seat slot |>.replySalt) (by simp) y
  · exact heads_fresh (fresh _ _ (.seat slot lt _ _ (.head _))) (by norm_num) (·.seat slot |>.salt) (by simp) y
  · exact heads_fresh (fresh _ _ (.seat slot lt _ _ (.tail _ (.tail _ (.tail _ (.head _)))))) le_rfl (·.seat slot |>.nameSalt) (by simp) y
  · exact heads_fresh (fresh _ _ (.seat slot lt _ _ (.tail _ (.tail _ (.head _))))) le_rfl (·.seat slot |>.verdictSalt) (by simp) y
theorem qb_after {f : α → DeterministicOracleAlgorithm β} : ∀ (a : DeterministicOracleAlgorithm α) {q}, (a.bind f).asExperimentStep.QueryBound q → (f (a.evaluate default)).asExperimentStep.QueryBound q
  | .done _, _, b => b
  | .query _ _, 0, b => b.elim
  | .query _ k, q + 1, b => qb_mono _ (qb_after (k _) (b _)) q.le_succ
theorem qb_cheaper {f : α → DeterministicOracleAlgorithm β} {g : α → DeterministicOracleAlgorithm γ} (k : ∀ x q, (f x).asExperimentStep.QueryBound q → (g x).asExperimentStep.QueryBound q) {a a' : DeterministicOracleAlgorithm α}
    (same : SameQueries Eq a a') : ∀ q, (a >>= f).asExperimentStep.QueryBound q → (a' >>= g).asExperimentStep.QueryBound q := by
  induction same with
  | done e => exact e ▸ k _
  | query _ ih => rintro (_ | q) b; exacts [b.elim, fun d => ih d q (b d)]
theorem qb_draft {W S : Type} {p : Protocol W S V} {c prover names q} (b : (p.prove c prover names).asExperimentStep.QueryBound q) {seals : List Bytes} (len : seals.length = p.slots) :
    (p.writeBatch c prover seals false).asExperimentStep.QueryBound q := by
  replace b := qb_after _ b
  generalize e : DeterministicOracleAlgorithm.evaluate _ _ = made at b
  have l : made.length = p.slots := by simp [← e]
  simp only [Protocol.writeBatch, Attempts.write, bind_assoc, pure_bind, Bool.false_eq_true, false_and, if_false] at b ⊢
  refine qb_cheaper (fun _ => qb_cheaper (fun _ => ?_) ?_) (.refl _) q b
  · iterate 7 refine qb_cheaper (fun _ => ?_) (.refl _)
    exact fun _ _ => trivial
  have : ∀ a b : List Bytes, a.length = b.length → SameQueries Eq (a.mapM fun s => hash (tagged 22 s)) (b.mapM fun s => hash (tagged 22 s)) := fun a => by
    induction a with
    | nil => rintro (_ | _) e; exacts [.refl _, by cases e]
    | cons x a ih => rintro (_ | ⟨y, b⟩) e; · cases e
                     simp only [List.mapM_cons]; exact (SameQueries.hash ..).bind fun _ _ u => (ih b (Nat.succ.inj e)).bind fun _ _ v => u ▸ v ▸ .refl _
  exact this _ _ (by simp [l, len])
end FlashProve.Compiler.Star
