-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Checks.CountsEq
import Proofs.Existence.Tables
import Proofs.Goals.Judges
import Proofs.Judges.Meaning
import Proofs.Judges.Protocol
import Proofs.Own.Total
import Proofs.Witnesses.Forward

/-! A judge's witnesses on the page give the implementation's, and the reverse. -/

noncomputable section
open scoped Classical
namespace Proofs.Judges
open Statements
open Proofs.Witnesses (OnceOk OnceFor Fills Related BatchOk Describes Sane Settled)
variable {J : Judge} (plans : JudgeProverSetup J)
local notation "T" => J.contents.schedules
local notation "K" => KL.Final.Judge.kernel (src J)

abbrev planned : KL.PairPlans := plans.description.plans (T).pair
abbrev plain (J : Judge) : KL.Final.PublicFiles := ⟨J.contents, none, false⟩
def secretsEquiv (J : Judge) : J.iop.Secrets ≃ (src J).kernel.Secrets := (weightsEquiv J).prodCongr (safeguardEquiv J)

theorem sane : Sane T J.contents.certificates plans.description := by
  have := plans.accepted
  simp only [KL.Says.Judging.planned, Bool.and_eq_true] at this
  exact ⟨⟨_, Witnesses.tier_le J.contents.schedules.pair, this.1⟩, this.2.1.1⟩

theorem provides : Nonempty (K).Secrets ∧ ∃ W, (K).Meets (planned plans) W ∧ (∀ m l, l.length ≤ (T).slots → W.admits m l) ∧
    ∀ m x, W.verdict m x = (src J).verdicts x.1 x.2 := by
  obtain ⟨⟨x⟩, k⟩ := KL.Says.Judging.provides J.accepted plans.accepted (fun _ => True) trivial
  obtain ⟨W, a, b, c, -⟩ := k x
  exact ⟨⟨x⟩, W, a, fun m l few => (b m l).2 ⟨few, trivial⟩, c⟩

include plans in
theorem some_branch : 0 < (T).model.part.rules.length := by
  obtain ⟨W, meets, -⟩ := (provides plans).2
  exact (Nat.zero_lt_of_lt (meets.1 W.model.blank).1).trans_eq (List.length_map _)

theorem describes (p s) : Describes ((K).at s) (planned plans) () J.parameters (batchProgramOf (plain J) plans.description) p s where
  rules pub σ := Witnesses.batch_rules (plain J) plans.description pub σ ((some_branch plans).trans_eq (sane plans).branches)
  arrays j b := ((ownFrames J).arrays_eq p s j).trans (if_pos b)
  own := rfl
  slots := rfl
  bitsRead := (ownFrames J).bitsReadArrays_eq p
  client _ lt := (ownFrames J).clientArrays_eq p lt
  passes := passes J
  some := (sane plans).slots

theorem relation_iff (w : J.iop.Weights) (x y) : (K).relation (weightsOf J w) () x y ↔ J.iop.ValidOutput w x y :=
  (KL.Final.Judge.Proof.relation_iff (src J) _ ⟨0, x, y⟩).trans (validOutput_iff J w 0 x y).symm

abbrev FillsAt (secrets : J.iop.Secrets) (texts : List (List Token × List Token)) (s : List Bytes) (rows : List ℕ → Scalar) (σ : Arrays Scalar) : Prop :=
  Fills ((K).at s) (planned plans) () (arrayOf secrets.1.1) rows (Related ((K).at s) () (arrayOf secrets.1.1)) texts
    (J.iop.bitsAt default secrets.1 secrets.2 texts) σ

theorem batchOk_iff (secrets : J.iop.Secrets) (p texts s rows σ) :
    BatchOk J.parameters (batchProgramOf (plain J) plans.description) p s (arrayOf secrets.1.1) rows (J.iop.ValidOutput secrets.1) texts
      (J.iop.bitsAt p secrets.1 secrets.2 texts) σ ↔ FillsAt plans secrets texts s rows σ :=
  ((describes plans p s).batchOk_iff (weightsOf J secrets.1).2.2 ..).trans
    ⟨fun k => k.congr (fun t _ => (relation_iff secrets.1 t.1 t.2).1) fun _ _ => rfl,
      fun k => k.congr (fun t _ => (relation_iff secrets.1 t.1 t.2).2) fun _ _ => rfl⟩

theorem onceOk_iff (g s) (M : List ℕ → Scalar) (σ : Arrays Scalar) :
    σ 5 = M ∧ (oneTimeProgramOf (plain J) plans.description g false).Rules ((J.format g).arrays s) σ ↔ OnceOk K (planned plans) g s M σ := by
  have e : (J.format g).arrays = (formatOf T g ⊤).arrays := by cases g <;> rfl
  rw [e]
  exact (Witnesses.onceOk_iff (plain J) plans.description g ⊤ s M σ).trans ⟨fun ⟨a, b, c, d⟩ => ⟨a, b, c, d⟩, fun ⟨a, b, c, d⟩ => ⟨a, b, c, d⟩⟩

theorem matrix_eq (secrets s) : plans.matrix secrets true s = (K).full (arrayOf secrets.2.1) (plans.spareRows secrets s) :=
  Witnesses.full_eq K (Setup.sizes_of_passes (passes J)).spare _ _

/-- The batches for which the page asks witnesses. -/
def Good (J : Judge) (_ : J.iop.Weights) (texts : List (List Token × List Token)) : Prop := texts.length ≤ J.parameters.slots

theorem haveWitnesses_iff : plans.AllWitnesses ↔ ∀ secrets s,
    (∀ g, OnceOk K (planned plans) g s (plans.matrix secrets g s) (plans.oneTime g ((J.format g).arrays s) (plans.matrix secrets g s))) ∧
    ∀ texts, Good J secrets.1 texts → FillsAt plans secrets texts s (plans.matrix secrets true s) (plans.batch secrets texts s) := by
  refine forall₂_congr fun secrets s => and_congr (forall_congr' fun g => onceOk_iff plans g s _ _) ⟨fun k texts good => ?_, fun k p texts few => ?_⟩
  · exact (batchOk_iff plans secrets (default : J.iop.BatchLayout) ..).1 (k (default : J.iop.BatchLayout) texts good)
  · exact (batchOk_iff plans secrets p ..).2 (k texts few)

/-- The implementation's witnesses W are the page's. -/
structure AreTables (W : (K).Witnesses) : Prop where
  meets : (K).Meets (planned plans) W
  once : ∀ secrets, OnceFor K W (secretsEquiv J secrets) (plans.matrix secrets true) fun g s => plans.oneTime g ((J.format g).arrays s) (plans.matrix secrets g s)
  batch : ∀ secrets texts s, W.batch s () (secretsEquiv J secrets) texts = plans.batch secrets texts s
  verdict : ∀ secrets p, W.verdict () (secretsEquiv J secrets) = J.iop.bitsAt p secrets.1 secrets.2
  admits : ∀ w l, W.admits () l ↔ Good J w (KL.System.texts l)
  settled : ∀ secrets texts, Good J secrets.1 texts → ∀ s,
    Settled ((K).at s) (((K).at s).batchData ()) (arrayOf secrets.1.1) (plans.matrix secrets true s) (plans.batch secrets texts s)

theorem verdictAt_lt (p w g texts slot) : J.iop.bitsAt p w g texts slot < (T).verdicts := by
  rw [(checks J).2.1.2.2.1]; dsimp only [Judge.iop]
  have le {α} (o : Option α) (f : α → ℕ) (h : ∀ x, f x < 4) : o.elim 0 f < 4 := by cases o; exacts [Nat.succ_pos 3, h _]
  exact le _ _ fun _ => le _ _ fun _ => by split_ifs <;> decide

theorem tables_exist (witnesses : plans.AllWitnesses) : ∃ W, AreTables plans W := by
  obtain ⟨W₀, meets, -⟩ := (provides plans).2
  have ok := (haveWitnesses_iff plans).1 witnesses
  have blind : (K).Blind := KL.Says.Judging.blind (of_decide_eq_true (KL.Says.Judging.parts J.accepted).1).2.2 _
  have rows (secrets s) : (K).full (secretsEquiv J secrets).2.1 (plans.spareRows ((secretsEquiv J).symm (secretsEquiv J secrets)) s) = plans.matrix secrets true s := by
    rw [Equiv.symm_apply_apply]; exact (matrix_eq plans secrets s).symm
  obtain ⟨W, ⟨b, a, v⟩, total, once⟩ := Witnesses.witnesses_exist (S := K) (passes J) blind W₀ meets (fun s x => plans.spareRows ((secretsEquiv J).symm x) s)
    (plans.oneTime false ((J.format false).arrays [])) (fun s => plans.oneTime true ((J.format true).arrays s))
    (fun x s => by
      obtain ⟨secrets, rfl⟩ := (secretsEquiv J).surjective x
      refine ⟨(ok secrets s).1 false, ?_⟩
      beta_reduce; rw [rows]; exact (ok secrets s).1 true)
    (fun s _ x texts => plans.batch ((secretsEquiv J).symm x) texts s) (fun _ l => ∀ w, Good J w (KL.System.texts l))
    fun _ x => J.iop.bitsAt default ((secretsEquiv J).symm x).1 ((secretsEquiv J).symm x).2
  have once (secrets) : OnceFor K W (secretsEquiv J secrets) (plans.matrix secrets true) fun g s => plans.oneTime g ((J.format g).arrays s) (plans.matrix secrets g s) := by
    have k := once (secretsEquiv J secrets)
    have e s := congrArg (plans.oneTime true ((J.format true).arrays s)) (rows secrets s)
    exact ⟨k.branch, k.safeBranch, fun s => (k.rows s).trans (rows secrets s), k.model, fun s => (k.safe s).trans (e s), k.rawModel, fun s => (k.rawSafe s).trans (e s)⟩
  have batch (secrets texts s) : W.batch s () (secretsEquiv J secrets) texts = plans.batch secrets texts s := by rw [b]; simp only [Equiv.symm_apply_apply]
  have verdict (secrets p) : W.verdict () (secretsEquiv J secrets) = J.iop.bitsAt p secrets.1 secrets.2 := by rw [v]; simp only [Equiv.symm_apply_apply]; rfl
  have admits (w l) : W.admits () l ↔ Good J w (KL.System.texts l) := by rw [a]; exact ⟨(· w), fun h _ => h⟩
  refine ⟨W, ⟨total.1, total.2, fun s x m l h => ?_⟩, once, batch, verdict, admits, fun secrets texts good s => ((ok secrets s).2 texts good).settled⟩
  obtain ⟨secrets, rfl⟩ := (secretsEquiv J).surjective x
  have good : Good J secrets.1 (KL.System.texts l) := h.elim (admits _ l).1 fun e => e ▸ Nat.zero_le _
  exact Fills.met_of_eq rfl .rfl rfl ((ok secrets s).2 _ good) (sane plans).slots (once secrets).branch ((List.length_map _).symm.trans_le good)
    (fun _ _ => verdictAt_lt ..) rfl ((once secrets).rows s) (congrFun (verdict secrets default) _) (batch ..)

theorem witnesses_of_tables {W : (K).Witnesses} (meets : (K).Meets (planned plans) W) (admits : ∀ m l, l.length ≤ (T).slots → W.admits m l)
    (verdict : ∀ m x, W.verdict m x = (src J).verdicts x.1 x.2) : ∃ plans' : JudgeProverSetup J, plans'.description = plans.description ∧ plans'.AllWitnesses ∧
    ∀ secrets s, plans'.spareRows secrets s = W.index s (secretsEquiv J secrets) := by
  have few : Existence.OneBranch T := (exists_model J).elim fun _ M => Existence.oneBranch_of_judge J.accepted (congrArg List.length M.pair)
  let new : JudgeProverSetup J := ⟨plans.description, plans.accepted, Existence.onceFor (plain J) plans.description,
    fun secrets texts s => Classical.epsilon (FillsAt plans secrets texts s (W.load s (secretsEquiv J secrets)).2.1),
    fun secrets s => W.index s (secretsEquiv J secrets)⟩
  refine ⟨new, rfl, (haveWitnesses_iff new).2 fun secrets s => ⟨fun g => ?_, fun texts good => ?_⟩, fun _ _ => rfl⟩
  · have k : ∃ σ, OnceOk K (planned new) g s (new.matrix secrets g s) σ := by
      have := Existence.once_exists (S := K) few meets (passes J) (secretsEquiv J secrets) s g
      cases g; · exact this
      rw [matrix_eq]; exact this
    exact (onceOk_iff new ..).1 (Classical.epsilon_spec (k.imp fun σ => (onceOk_iff new g s _ σ).2))
  · obtain ⟨requests, rfl⟩ := Existence.exists_requests texts
    obtain ⟨σ, k⟩ := Existence.fills_exists (S := K) few meets (passes J) (secretsEquiv J secrets) s
      (admits () requests ((List.length_map _).symm.trans_le good))
    rw [matrix_eq]
    refine Classical.epsilon_spec (p := FillsAt plans secrets _ s (W.load s (secretsEquiv J secrets)).2.1) ⟨σ, k.congr (fun _ _ => id) fun slot _ => ?_⟩
    exact (congrFun₂ (verdict _ _) _ _).trans (verdictAt_eq J _ _ _ _ slot).symm

end Proofs.Judges

open Statements Proofs.Judges in
theorem Proved.judgeWitnessesExist : delta% Statements.Goal.judgeWitnessesExist := by
  intro J plans
  obtain ⟨⟨x⟩, W, meets, admits, verdict⟩ := provides plans
  refine ⟨⟨(secretsEquiv J).symm x, default⟩, (witnesses_of_tables plans meets admits verdict).imp fun _ k => ⟨k.1, k.2.1⟩, ?_, fun text two takes => wellFormed_of_takes J two takes⟩
  have := plans.accepted
  simp only [KL.Says.Judging.planned, Bool.and_eq_true, decide_eq_true_eq] at this
  rw [Counts.serves_eq]; exact this.2.1.2
