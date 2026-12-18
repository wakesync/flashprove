-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/ArchKeyTrees.lean: the honest commitment to the model and its proof don't follow the number of salted trees, if there are enough for the commit proof.
Limit. That there are enough stays a premise, which no program tests. -/
import KL.ArchKeyCommit
noncomputable section
open scoped ENNReal Classical
namespace KL
open FlashProve FlashProve.Compiler VerifiableInference HashCore.F128
namespace Arch.Proof
variable {α : Type}
/-- The prover sends at most so many words. -/
def Few : Iop.Prover ℕ α → ℕ → Prop
  | .done .., _ => True
  | .message _ next, n | .answer _ _ next, n => Few next n
  | .oracle _ _ _ next, n => 0 < n ∧ Few next (n - 1)
  | .toss _ next, n => ∀ coins, Few (next coins) n
theorem Few.more : ∀ {P : Iop.Prover ℕ α} {n m}, Few P n → n ≤ m → Few P m
  | .done .., _, _, _, _ => trivial
  | .message _ next, _, _, k, le | .answer _ _ next, _, _, k, le => Few.more (P := next) k le
  | .oracle .., _, _, k, le => ⟨k.1.trans_le le, k.2.more (by omega)⟩
  | .toss .., _, _, k, le => fun c => (k c).more le
theorem Few.salted {L} : ∀ {P : Iop.Prover ℕ α} {n i j k found} {σ σ' : ℕ × ℕ → Bytes}, Few P n → (∀ t < n, ∀ l, σ (t, l) = σ' (t, l)) → (P.dress L i j k found).salted σ = (P.dress L i j k found).salted σ'
  | .done .., _, _, _, _, _, _, _, _, _ => rfl
  | .message _ next, _, _, _, _, _, _, _, a, e => congrArg (Strategy.message _) (Few.salted (P := next) a e)
  | .answer _ _ next, _, _, _, _, _, _, _, a, e => congrArg (Strategy.answer _ _ _) (Few.salted (P := next) a e)
  | .oracle .., _, _, _, _, _, _, _, a, e => congrArg₂ (Strategy.oracle _ _) (congrArg _ (funext (e 0 a.1))) (Few.salted a.2 fun t lt => e (t + 1) (by omega))
  | .toss .., _, _, j, _, _, _, _, a, e => by
    simp only [Iop.Prover.dress]
    cases L.cells j <;> split <;> simp only [Option.elim, Strategy.salted, Few.salted (a _) e]
def sentWords (ms : List Move) : ℕ := ms.countP (· matches .commit ..)
theorem sent_le : ∀ ms, sentWords ms ≤ spokenIn ms
  | [] => le_rfl
  | m :: ms => by have := sent_le ms; rw [spokenIn_cons]; cases m <;> first | exact this.trans (Nat.le_add_right ..) | exact (List.countP_cons ..).trans_le (Nat.succ_le_succ this)
theorem few_prover {p} [Big p] {cfg G ω rand} {out : _ → _ → α} {keeps} : ∀ {acts ms z σ ρ}, Few (prover (p := p) cfg G ω rand out keeps acts ms z σ ρ) (sentWords ms)
  | [], _, _, _, _ => trivial
  | .own .. :: _, _, _, _, _ | .know .. :: _, _, _, _, _ | .hope _ :: _, _, _, _, _ | .drop _ :: _, _, _, _, _ | .next .. :: _, [], _, _, _ => by simp only [prover]; exact few_prover
  | .next .. :: _, m :: ms, _, _, _ => by
    have le : sentWords ms ≤ sentWords (m :: ms) := (List.sublist_cons_self ..).countP_le
    cases m <;> simp only [prover, Few] <;> first | exact few_prover.more le | exact fun _ => few_prover.more le | exact ⟨by simp [sentWords], few_prover.more (by simp [sentWords])⟩
/-- The table on the first trees. -/
def cut (n : ℕ) (σ : Salts) : Salts := fun x => if x.2.1 < n then σ x else []
theorem cut_table (n length) : ∀ l, (tableOver length l).map (cut n) = (tableOver length (l.filter (·.2.1 < n))).map (cut n)
  | [] => rfl
  | x :: l => by
    have ih := cut_table n length l
    by_cases lt : x.2.1 < n
    · have e (l) : (tableOver length (x :: l)).map (cut n) = ((tableOver length l).map (cut n)).bind fun t => (lawOf (drawBytes (length x))).map (Function.update t x) := by
        simp only [tableOver, PMF.map_bind, PMF.bind_map, PMF.map_comp, Function.comp_def]
        refine congrArg _ (funext fun t => congrArg (PMF.map · _) (funext₂ fun b y => ?_))
        by_cases q : y = x; · subst q; simp [cut, lt]
        simp [cut, q]
      rw [List.filter_cons_of_pos (by simpa), e, e, ih]
    · rw [List.filter_cons_of_neg (by simpa using lt), ← ih, tableOver, PMF.map_bind]
      refine congrArg _ (funext fun t => (PMF.map_comp ..).trans (.trans (congrArg (PMF.map · _) (funext₂ fun b y => ?_)) (PMF.map_const _ (cut n t))))
      by_cases q : y = x; · subst q; simp [cut, lt]
      simp [cut, q]
theorem cut_law {n trees} (le : n ≤ trees) (leaves first) : (saltLaw trees leaves first).map (cut n) = (saltLaw n leaves first).map (cut n) := by
  have k m : (List.range 8 ×ˢ List.range m ×ˢ List.range leaves).filter (·.2.1 < n) = List.range 8 ×ˢ (List.range m).filter (· < n) ×ˢ List.range leaves := by
    simp only [SProd.sprod, List.product, List.filter_flatMap, List.filter_map, Function.comp_def]
    refine congrArg (List.flatMap · _) (funext fun _ => congrArg _ ?_)
    induction List.range m with
    | nil => rfl
    | cons a l ih => by_cases q : a < n <;> simp [q, ih]
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le le
  have r : (List.range (n + d)).filter (· < n) = (List.range n).filter (· < n) := by
    rw [List.range_add, List.filter_append, (List.filter_eq_nil_iff (l := List.map _ _)).2 (by simp), List.append_nil]
  rw [saltLaw, saltLaw, cut_table, cut_table n _ (_ ×ˢ List.range n ×ˢ _), k, k, r]
end Arch.Proof
open Arch.Proof
/-- The trees that a commit proof salts: two, or as many as an attempt sends words. -/
def CommitKey.trees (key : CommitKey) : ℕ := max 2 (max (sentWords (key.half.ties.at false).moves) (sentWords (key.half.ties.at true).moves))
theorem Arch.Proof.released_cut {p} [Big p] (M : System p) (H W w tape s h) {n} (two : 2 ≤ n) (few : ∀ b, sentWords (M.offline b).moves ≤ n) (σ : Salts) : (M.released H W w tape σ s h).1 = (M.released H W w tape (cut n σ) s h).1 := by
  have e g t l (lt : t < n) : σ (g, t, l) = cut n σ (g, t, l) := (if_pos lt).symm
  let part := (M.scheme.dress M.schemeLayout).salted; let P := M.committer H W w tape
  have a : part.leaf s (P σ).secret (P σ).randomness = part.leaf s (P (cut n σ)).secret (P (cut n σ)).randomness := congrArg (part.anchor.2.salted _) (funext fun l => e 0 0 l (by omega))
  have b : part.sealLeaf s (P σ).secret (P σ).randomness = part.sealLeaf s (P (cut n σ)).secret (P (cut n σ)).randomness := by
    have : part.answer s (P σ).secret (P σ).randomness = part.answer s (P (cut n σ)).secret (P (cut n σ)).randomness := funext fun _ => congrArg (·, _) (e 0 1 0 (by omega))
    funext _ _ _; simp only [Committed.sealLeaf, this]
  have c : (P σ).copy s (0 + 1) = (P (cut n σ)).copy s (0 + 1) := congrArg (part.copy.2.salted _) (funext fun l => e 1 1 l (by omega))
  have d : (P σ).attempts s = (P (cut n σ)).attempts s := funext₃ fun _ _ second => congrArg (_, Strategy.answer _ _ _ ·) ((few_prover.more (few second)).salted fun t lt l => e _ t l lt)
  have one : List.range part.copies = [0] := rfl
  show (fun made : Release ℕ => (made.commitment, made.weightsFile)) ((part.release s (P σ)).evaluate h) = (fun made : Release ℕ => (made.commitment, made.weightsFile)) ((part.release s (P (cut n σ))).evaluate h)
  simp only [Committed.release, one, List.mapM_cons, List.mapM_nil, a, b, c, d]
namespace Arch
open KL.Final
open CommitAndProve.Architecture (Budget)
open Keyed.OneSetup (PublicParameters)
theorem Proof.law_cut (key : CommitKey) (plan : CommitPlan) (enough : key.trees ≤ plan.trees) (tables w h) : let shown (x : Keyed.Sealed × Bytes × (List ℕ → ZMod p128) × Salts) := (x.1, x.2.1, x.2.2.1)
    (key.commitLaw plan tables w h).map shown = (key.commitLaw { plan with trees := key.trees } tables w h).map shown := by
  intro shown
  have law t : (withSalts (.done ()) t (2 ^ 35) 32).run h = (saltLaw t (2 ^ 35) 32).map ((), ·) := by
    have none {α} : ∀ a : RandomizedOracleAlgorithm α, a.QueryBound 0 → a.run h = lawOf a := fun a q => by
      induction a with
      | done => rfl
      | query => exact q.elim
      | sample _ _ ih => exact congrArg _ (funext fun i => ih i (q i))
    rw [none _ (withSalts_noQuery (program := .done ()) trivial ..), drawn_withSalts]; exact PMF.pure_bind ..
  have few b : sentWords (key.half.ties.at b).moves ≤ key.trees := by unfold CommitKey.trees; cases b <;> omega
  have k t tape σ : shown (key.commitAt { plan with trees := t } tables w h tape σ) = shown (key.commitAt plan tables w h tape (cut key.trees σ)) := by
    have := fun tag => released_cut (key.system.model.tagged tag) plan.plans (key.witness tables w tag) w tape [] h (n := key.trees) (le_max_left ..) few σ
    simp only [shown, CommitKey.commitAt, ← this]; rfl
  simp only [CommitKey.commitLaw, law, PMF.map_bind, PMF.map_comp, Function.comp_def]
  refine congrArg _ (funext fun tape => ?_)
  have e t : (saltLaw t (2 ^ 35) 32).map (fun σ => shown (key.commitAt { plan with trees := t } tables w h tape σ)) = ((saltLaw t (2 ^ 35) 32).map (cut key.trees)).map fun σ => shown (key.commitAt plan tables w h tape σ) := by
    rw [PMF.map_comp]; exact congrArg (PMF.map · _) (funext (k t tape))
  exact (e plan.trees).trans ((congrArg _ (cut_law enough ..)).trans (e key.trees).symm)
variable [Lifetime] {pp pp' : PublicParameters} {passes : Passes pp} {passes' : Passes pp'} (rule : Rule passes) (rule' : Rule passes') (count count' : Budget Unit (Option Unit))
omit [Lifetime] in
/-- The trees are enough if the second attempt sends at most two words more than the first has moves. -/
theorem enoughTrees (pp : PublicParameters) (short : let T := pp.files.schedules.model.ties; sentWords (T.at true).moves ≤ pp.files.schedules.model.part.door.weigh (T.at false).moves + 2) : pp.files.modelKey.trees ≤ pp.trees := by
  have a : pp.files.schedules.model.part.door.weigh (pp.files.schedules.model.ties.at false).moves + 2 ≤ pp.trees := le_max_of_le_left (Nat.add_le_add_right (le_add_right (le_max_of_le_left (le_max_left ..))) 2)
  exact max_le (by omega) (max_le (((sent_le _).trans (Door.le_weigh pp.files.schedules.model.part.door _)).trans (by exact (Nat.le_add_right _ 2).trans a)) (short.trans a))
/-- **Two runs with other numbers of trees commit alike**: commitment, commit proof and tail have one law, if commit files, acts, size of the tape and tables are the same. The unread salts differ. -/
theorem oneCommitLaw_anyTrees (same : pp.files.modelKey = pp'.files.modelKey) (plan : { commitPlan pp with trees := 0 } = { commitPlan pp' with trees := 0 })
    (enough : pp.files.modelKey.trees ≤ pp.trees ∧ pp.files.modelKey.trees ≤ pp'.trees) (weights : pp.files.Weights) (weights' : pp'.files.Weights) (vector : weights.1 = weights'.1)
    (tables : ((rule.model weights).branch weights, (rule.model weights).once weights) = ((rule'.model weights').branch weights', (rule'.model weights').once weights')) (f : Hash) :
    (committed rule count weights f).map (fun x => (x.1, x.2.1, x.2.2.1)) = (committed rule' count' weights' f).map fun x => (x.1, x.2.1, x.2.2.1) := by
  have k {K K' : CommitKey} (e : K = K') (w : K.Weights) (w' : K'.Weights) (v : w.1 = w'.1) {P P' : CommitPlan} {T T'} (a : { P with trees := 0 } = { P' with trees := 0 }) (b : T = T') h :
      K.commitLaw { P with trees := K.trees } T w h = K'.commitLaw { P' with trees := K'.trees } T' w' h := by
    subst e b; obtain ⟨⟩ := P; obtain ⟨⟩ := P'; cases a; rw [Subtype.ext v]
  rw [commit_ofCommitFiles, commit_ofCommitFiles]
  exact (Proof.law_cut _ _ enough.1 ..).trans ((congrArg _ (k same _ _ vector plan tables _)).trans (Proof.law_cut _ _ (same ▸ enough.2) ..).symm)
end Arch
end KL
