-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Extra.DeployExist
import Proofs.Extra.DeployIndex
import Proofs.Extra.DeployRuns
import Proofs.Extra.LiftPublished
import Proofs.Extra.PublicRuns
import Proofs.Goals.ExtraPublished

open scoped Proofs.Conditions

/-! Deployments whose masters are released with public coins. -/

set_option maxRecDepth 20000
set_option exponentiation.threshold 400
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Classical ENNReal
namespace Proofs.Extra.Public
open Statements Proofs.Joint Proofs.Published Proofs.Core.At Proofs.Core.Shared Proofs.Extra.Deploy Proofs.Extra.Lift.Deployed

abbrev Masters (D : KeyedSystem) := ∀ j, (D.comparison (D.committing j)).Safeguard
abbrev Committers (D : KeyedSystem) (Tape : Type) := ∀ j, (D.comparison (D.committing j)).Safeguard → RandomizedAlgorithm (Committer (D.comparison (D.committing j)).safeguard × Tape)
def bound (N t q : ℕ) : ℝ≥0∞ := if q ≤ 2 ^ 69 then N * t / 2 ^ 156 + t / 2 ^ 160 + 5 * t / 2 ^ 160 else 1
def Hidden (D : KeyedSystem) (Specified : D.Provers → Set D.Secrets → (∀ i, (D.iop i).Provability) → Prop) (N : ℕ) : Prop :=
  ∃ S : Masters D → (Fin D.references → PublishedRandomness) → ∀ Tape, Committers D Tape → StatefulSimulator (Keys D) Unit D.Step Answer, ∀ H secrets Fits, Specified H secrets Fits →
    ∀ master coins, (∀ x ∈ secrets, x.reference = master) → ∀ t : StepCount,
      HidesAfter (D.prover H secrets Fits fun j => (coins j).run) (S master coins H.Tape H.committer) 5 D.index t fun n m _ => bound N t (n + m)

theorem Hidden.move {D D' U U' N} (e : D = D') (k : Hidden D' U' N) (u : ∀ H s F, U H s F → ∃ H' s' F', H ≍ H' ∧ s ≍ s' ∧ F ≍ F' ∧ U' H' s' F') : Hidden D U N := by
  subst e
  refine k.imp fun S k H s F m => ?_
  obtain ⟨_, _, _, ⟨⟩, ⟨⟩, ⟨⟩, m⟩ := u H s F m
  exact k H s F m

def idle (D : KeyedSystem) : StatefulSimulator (Keys D) Unit D.Step Answer := ⟨Unit, fun _ => pure ((), ()), fun _ _ => none, fun _ _ => pure ((default, .empty, []), ())⟩

section
variable {n : ℕ} {S : Statements.Searches}
def committers {K : PublicInstallation n} (m : More K S) (σ : Fin K.ties.masters → Arrays Scalar) : Committers (partsOf m) RandomTape := fun j x => let E := K.ties.tie (K.ties.maker j); do
  let offline := oneTimeProgramOf E.sameWeights.joint E.joint true false ((K.coServices.verifierDescription (K.ties.setupOf (K.ties.maker j))).IsWeights, ⊤)
  let ρ ← RandomTape.sample offline.lines offline.cells
  let M := arrayOf x.1
  let own := E.sameWeights.format.committer false offline (fun _ => M) (fun _ => Function.update (σ j) 5 M) ρ
  pure ({ own with }, ρ)
/-- Arrays that give these committers. -/
def arraysFor {K : PublicInstallation n} (m : More K S) (Tape) (C : Committers (partsOf m) Tape) : Fin K.ties.masters → Arrays Scalar := Classical.epsilon fun σ => C ≍ committers m σ

variable {V : Installation n} (m : More V.publicPart S) (y : V.Secrets) (c : Fin (V.coServices.last + 1))
abbrev refill (σ : Fin V.ties.masters → Arrays Scalar) : V.Secrets := ⟨y.coServices, { y.masters with masterArrays := σ }, y.judge, y.tied, y.witnesses⟩
set_option smartUnfolding false in
theorem provers_refill : proversOf m y c = proversOf m (refill y (arraysFor m _ (proversOf m y c).committer)) c :=
  congrArg (fun C => ({ proversOf m y c with committer := C } : (partsOf m).Provers))
    (eq_of_heq (Classical.epsilon_spec (p := fun σ => (proversOf m y c).committer ≍ committers m σ) ⟨y.masters.masterArrays, .rfl⟩))

attribute [local irreducible] Stand.Backs Under in
theorem under_refill {M records secrets Fits coins d N} (fit : Fitted m y M records Fits) (backed : BackedWith d (classed (refill y (arraysFor m _ (proversOf m y c).committer))) coins N) (t : StepCount)
    {q k : ℕ} {keys} {Q : Trace} (le : k ≤ t) (asks : q + k + Q.length ≤ 2 ^ 70) (made : ∀ h, (partsOf m).index.evaluate (HashCore.ZK.ovr (Q.lookup ·) h) = some keys)
    (session : ((partsOf m).prover (proversOf m y c) secrets Fits fun j => (coins j).run).Session q k) (e : session.secrets.1 = secretsOf m y records) :
    Under (Q.lookup ·) (session.real keys).run (ideal (sim m d) session keys).run (N * t / 2 ^ 156 + t / 2 ^ 160 + 5 * t / 2 ^ 160 + (5 : ℕ) * stuckAt (Q.lookup ·)) := by
  have same := provers_refill m y c
  generalize arraysFor m _ (proversOf m y c).committer = σ at backed same
  generalize proversOf m y c = H at same session e
  subst same
  refine (hidesBy (y := refill y σ) (records := records) ⟨fit.1, fit.2, fit.3, fit.4, fit.5⟩ (backed t c M Q (q + k) asks) le made session e).mono ?_
  rw [add_right_comm]
  exact add_le_add (add_le_add le_rfl (opened_le t (by omega) le)) le_rfl
end

structure Room (z : Whole) : Prop where
  few : z.batchProvers + z.judges ≤ 16
  beside : ∀ j, let pp := z.judge j; checkJudgeBesideSameWeights pp.description pp.proverDescription pp.chosen.links (List.ofFn (z.comparison · |>.1))
  apart : ∀ e j, let l := (z.judge j).separators.batchLabel 0; ¬ (z.separators e).2.2 <+: l ∧ ¬ l <+: (z.separators e).2.2
  copies : ∑ i, ((z.translated.component i).bound.links + 1) ≤ 2 ^ 16

open KL.Klp.Rooms Reading in
attribute [local irreducible] stack in
theorem Room.gives {z : Whole} (k : Room z) (r : Reading z) (j) : let T := (r.J j).contents.schedules
    (∀ g, let S := stack T ((z.judge j).proverDescription.programs 0) g; S.only ∧ S.once + (z.judge j).chosen.links * S.link + 2 ≤ S.form.1.1.reach S.form.1.2.2.1) ∧
    ∀ e, ¬ (r.E e).contents.papers.describe <+: T.describe ∧ ¬ T.describe <+: (r.E e).contents.papers.describe := by
  have := k.beside j
  simp only [checkJudgeBesideSameWeights, show _ = some _ from (r.is j).2.1, Option.any_some, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.forall_mem_ofFn_iff, fun e => (r.reads e).parsed] at this
  exact this

theorem copies_eq {z : Whole} {r : Reading z} (f : r.Fill) : ∑ i, ((f.install.server i).bound.links + 1) = ∑ i, ((z.translated.component i).bound.links + 1) :=
  Finset.sum_congr rfl fun | .inl _, _ | .inr _, _ => rfl

open Reading in
theorem Room.fit {z : Whole} (k : Room z) {r : Reading z} (f : r.Fill) : f.install.Fit .univ := by
  let V := f.install
  obtain ⟨-, ⟨-, words⟩, ⟨a, b, c⟩, d⟩ := f.fit {i | i.isLeft} fun _ m => (Finset.mem_filter.1 m).2
  let opens (j : V.Server) g := symbolsOpened (listedOneTimeProgram (V.server j).schedules (V.server j).proverDescription g false).moves.1 1 +
    (V.server j).bound.links * symbolsOpened (listedOneTimeProgram (V.server j).schedules (V.server j).proverDescription g true).moves.1 1
  have sum (s : Finset V.Server) (i g) : ∑ j ∈ Finset.univ.filter fun j : s => (V.server j.1).commitmentOf g = (V.server i).commitmentOf g, opens j.1 g = ∑ j ∈ s with (V.server j).commitmentOf g = (V.server i).commitmentOf g, opens j g := by
    rw [Finset.sum_filter, Finset.sum_filter]; exact Finset.sum_coe_sort s fun j => if (V.server j).commitmentOf g = (V.server i).commitmentOf g then opens j g else 0
  refine ⟨by simpa using k.few, ⟨((Finset.sum_coe_sort _ fun i => (V.server i).bound.links + 1).trans (copies_eq f)).trans_le k.copies, ?_⟩, ⟨a, fun e x m => ?_, c⟩, d⟩
  · rintro ⟨i | j, _⟩
    · refine (words ⟨.inl i, by simp⟩).imp_right fun u g => (u g).imp_right fun u => le_of_eq_of_le (congrArg (· + 2) ((sum ..).trans (.trans ?_ (sum ..).symm))) u
      refine Finset.sum_congr (Finset.ext ?_) fun _ _ => rfl
      rintro (_ | _) <;> simp only [Finset.mem_filter, Finset.mem_univ, true_and, Sum.isLeft_inl, Sum.isLeft_inr]
      exact iff_of_false (fun e => number_ne e.symm) (by simp)
    refine ⟨(z.judge j).covered.2, fun g => ((k.gives r j).1 g).imp (fun u => by cases g <;> exact @of_decide_eq_true _ (_) u) fun u => le_of_eq_of_le (congrArg (· + 2) ((sum ..).trans ?_)) u⟩
    rw [show Finset.filter _ _ = {.inr j} from Finset.ext fun i => by simpa using ⟨f.apart i j g, by rintro rfl; rfl⟩, Finset.sum_singleton]
    simp only [opens, Counts.opened_eq]
    cases g <;> rfl
  obtain ⟨⟨i | j, _⟩, m⟩ := Set.mem_iUnion.1 m
  · exact b e x (Set.mem_iUnion.2 ⟨⟨.inl i, by simp⟩, m⟩)
  · cases m; exact k.apart e j

theorem index_short (z : Whole) : z.translated.index.toRandomized.QueryBound (2 ^ 68) := by
  obtain ⟨r⟩ := reading z
  exact Keys.bound_mono (Deploy.index_few (some_fill (r := r) ⊤).choose) (by norm_num)

attribute [local irreducible] Stand.Backs Under BackedWith in
set_option smartUnfolding false in
set_option maxHeartbeats 1000000 in
theorem hidden (z : Whole) (room : Room z) : Hidden z.translated (fun H s F => H ∈ flashProveSystemTranslator.provers z s F) (∑ i, ((z.translated.component i).bound.links + 1)) := by
  obtain ⟨r⟩ := reading z
  obtain ⟨any, -⟩ := some_fill (r := r) ⊤
  refine Hidden.move any.parts_eq (U' := fun H s F => ∃ f : r.Fill, Made f H s F) ?_ fun _ _ _ m => let ⟨f, H, s, F, a, b, c, d⟩ := specified (r := r) m; ⟨H, s, F, a, b, c, f, d⟩
  obtain ⟨D, backed⟩ := published_backed (n := z.commitments + z.judges * 2) (S := r.searches) rfl
  refine ⟨fun master coins T C => (D any.install.publicPart (fun j => (master j).1) (arraysFor any.more T C) coins).elim (idle _) (sim any.more), fun H secrets Fits ⟨f, made⟩ master coins same t n u j session keys Q short keyed => ?_⟩
  unfold bound; dsimp only; split; swap; · exact Under.one le_self_add
  obtain ⟨y, M, rfl, e, fit⟩ := made.2 _ session.secrets.2
  obtain rfl : master = fun j => ⟨y.masters.master j, trivial⟩ := (same _ session.secrets.2).symm.trans (congrArg (·.reference) e)
  obtain ⟨d, m, k⟩ := backed f.install ⟨f.consistent, room.fit f⟩ (quiet y) (classed (refill y (arraysFor f.more _ (proversOf f.more y 0).committer))) coins
  rw [copies_eq] at k
  have := t.2.2
  have w := under_refill f.more y 0 (secrets := byKernel% secrets) fit k t (q := n) (keys := byKernel% keys) (Q := Q) (k := min j t.1) (min_le_right ..) (by omega) (byKernel% keyed) (byKernel% session) (byKernel% e)
  rw [show sim f.more d = (D f.install.publicPart _ _ coins).elim (idle _) (sim f.more) by rw [m]; rfl] at w
  exact byKernel% w

theorem bound_le (N : ℕ) (t : StepCount) : (N * t / 2 ^ 156 + t / 2 ^ 160 + 5 * t / 2 ^ 160 + (5 : ℕ) / 2 ^ 250 : ℝ≥0∞) ≤ (N + 1) * (t : ℕ) / 2 ^ 156 := by
  rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness)]
  simp (disch := finiteness) only [ENNReal.toReal_add, ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.toReal_pow, ENNReal.toReal_ofNat, ENNReal.toReal_one, ENNReal.toReal_natCast]
  have b : (1 : ℝ) ≤ (t : ℕ) := by exact_mod_cast le_trans (by norm_num) t.2.1
  push_cast; linarith

theorem swap (z : Whole) (s F s' F') : (flashProveSystemTranslator.provers z s F).Nonempty → ∀ H' ∈ flashProveSystemTranslator.provers z s' F',
    ∃ H ∈ flashProveSystemTranslator.provers z s F, H.Tape = H'.Tape ∧ H.committer ≍ H'.committer := by
  rintro ⟨⟨P, A, draw, use, _, _, online, layout⟩, V, J, E, tables, alone, scores, setup, place, -, σ', ties, services, judges, some, held, a, b, c, d, ⟨⟩, -, g⟩
    ⟨_, _, _, _, _, C, _, _⟩ ⟨V', _, E', _, _, _, _, _, σ, _, ties', services', -, -, -, -, -, -, -, ⟨⟩, f, -⟩
  obtain rfl : V = V' := funext fun i => Option.mem_unique (services i) (services' i)
  obtain rfl : E = E' := funext fun e => by
    obtain ⟨u, v, w⟩ := ties e; obtain ⟨u', v', w'⟩ := ties' e
    generalize E e = X at u v w; generalize E' e = X' at u' v' w'
    obtain ⟨_, _, _, _⟩ := X; obtain ⟨_, _, _, _⟩ := X'
    cases eq_of_heq (Sigma.mk.inj (Option.mem_unique u u')).2; cases v; cases w; cases v'; cases w'; rfl
  exact ⟨⟨P, A, draw, use, _, C, online, layout⟩, ⟨V, J, E, tables, alone, scores, setup, place, σ, σ', ties, services, judges, some, held, a, b, c, d, rfl, f, g⟩, rfl, .rfl⟩

theorem _root_.Proved.publishedReferencesKeepRunsAndHide : delta% Statements.Goal.publishedReferencesKeepRunsAndHide := by
  refine ⟨fun z H secrets Fits coins => ⟨outcomes z H secrets Fits coins, bounds z H secrets Fits coins⟩, swap, ?_⟩
  have each (z : Whole) : Hidden z.translated (fun H s F => Room z ∧ H ∈ flashProveSystemTranslator.provers z s F) (∑ i, ((z.translated.component i).bound.links + 1)) := by
    by_cases none : Room z
    exacts [(hidden z none).imp fun _ k H s F m => k H s F m.2, ⟨fun _ _ _ _ => idle _, fun _ _ _ m => (none m.1).elim⟩]
  choose S each using each
  refine ⟨S, fun ι z H secrets Fits master coins N t most given => picked 5 (ε := fun n m _ => bound N t (n + m)) (fun a => index_short (z a))
    (fun a n u j session keys Q b c => (each (z a) _ _ _ ⟨⟨(given a).1, (given a).2.1, (given a).2.2.1, (given a).2.2.2.2.2.trans most⟩, (given a).2.2.2.1⟩ _ _ (given a).2.2.2.2.1 t n u j session keys Q b c).mono (add_le_add ?_ le_rfl)) fun n m _ => ?_⟩
  · dsimp only; unfold bound; split; swap; · rfl
    gcongr; exact (given a).2.2.2.2.2
  · split; swap; · exact .inl le_rfl
    exact .inr (by rw [bound, if_pos (by omega)]; exact bound_le N t)

end Proofs.Extra.Public
