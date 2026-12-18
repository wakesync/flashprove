-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Extra.DeployIndex
import Proofs.Extra.DeployRuns
import Proofs.Extra.ShowEager
import Proofs.Extra.ShowStandsJoint

open scoped Proofs.Conditions

/-! Zero knowledge of deployments, for any prover that is built on theirs. -/

set_option maxRecDepth 20000
set_option exponentiation.threshold 400
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Classical ENNReal
namespace Proofs.Extra.Deploy
open Statements Proofs.Joint Proofs.Core.At Proofs.Core.Shared Proofs.Extra.Lift.Deployed

def errorOf (plain : Prop) (N J t : ℕ) : ℝ≥0∞ := if plain then N * t / 2 ^ 156 + t / 2 ^ 160 else courtError N J t

theorem late_small {q : ℕ} (t : StepCount) (few : q ≤ 2 ^ 66) : opened q t + lateError (q + t) t ≤ 5 * t / 2 ^ 160 + t / 2 ^ 160 := by
  have := t.2.2
  refine add_le_add (opened_le t (by omega) le_rfl) (le_trans (mul_le_mul_left (Nat.cast_le.2 (show _ ≤ 2 ^ 68 by omega)) _) ?_)
  rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness)]
  simp (disch := finiteness) only [ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.toReal_pow, ENNReal.toReal_ofNat, ENNReal.toReal_one, ENNReal.toReal_natCast]
  have b : (0 : ℝ) ≤ (t : ℕ) := Nat.cast_nonneg _
  push_cast; linarith

theorem errors_le {plain N N' J J'} (t : StepCount) (a : N' ≤ N) (b : J' ≤ J) : errorOf plain N' J' t ≤ courtError N J t ∧ (plain → errorOf plain N' J' t ≤ N * t / 2 ^ 156 + t / 2 ^ 160) := by
  unfold errorOf courtError
  split
  · exact ⟨le_trans (by gcongr <;> norm_num) le_self_add, fun _ => by gcongr⟩
  · exact ⟨by gcongr, (absurd · ‹_›)⟩

theorem sums_le (N J : ℕ) (t : StepCount) : courtError N J t + (5 * t / 2 ^ 160 + t / 2 ^ 160) + (5 : ℕ) / 2 ^ 250 ≤ (N + 1) * t / 2 ^ 154 + J * t ^ 2 / 2 ^ 172 ∧
    (N * t / 2 ^ 156 + t / 2 ^ 160 + (5 * t / 2 ^ 160 + t / 2 ^ 160) + (5 : ℕ) / 2 ^ 250 : ℝ≥0∞) ≤ (N + 1) * t / 2 ^ 156 := by
  have b : (1 : ℝ) ≤ (t : ℕ) := by exact_mod_cast le_trans (by norm_num) t.2.1
  unfold courtError
  constructor <;>
  · rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness)]
    simp (disch := finiteness) only [ENNReal.toReal_add, ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.toReal_pow, ENNReal.toReal_ofNat, ENNReal.toReal_one, ENNReal.toReal_natCast]
    push_cast; linarith

variable {z : Whole} {r : Reading z}
attribute [local irreducible] Backed in
variable (r) in
/-- One simulator for each public part. -/
theorem stands : ∃ D : ∀ K, Option (LateFor K r.searches), ∀ f : r.Fill, f.install.publicPart.HasQuietSecrets → Nonempty r.searches.Secrets →
    ∃ d ∈ D f.install.publicPart, ∃ most ≥ 2 ^ 68, Backed f.install d.toStand most (errorOf (z.judges + z.searches = 0) (∑ i, ((z.batchProver i).chosen.links + 1)) z.judges) 5 := by
  unfold errorOf
  by_cases plain : z.judges + z.searches = 0
  · obtain ⟨D, k⟩ := ring_late (n := z.commitments + z.judges * 2) (S := r.searches) rfl
    refine ⟨D, fun f quiet _ => ?_⟩
    have no : IsEmpty (Fin z.judges) := ⟨fun j => by have := j.2; omega⟩
    obtain ⟨d, m, k⟩ := k f.install ⟨f.consistent, f.fit _ fun | .inl _, _ => rfl | .inr j, _ => no.elim j⟩ quiet
    rw [Fintype.sum_sum_type, show ∑ j : Fin z.judges, _ = 0 from Fintype.sum_empty _] at k
    simp only [if_pos plain]
    exact ⟨d, m, _, by norm_num, k⟩
  obtain ⟨D, k⟩ := court_late (n := z.commitments + z.judges * 2) (S := r.searches) (Nat.zero_le _)
  refine ⟨D, fun f quiet some => ?_⟩
  obtain ⟨d, m, k⟩ := k f.install ⟨f.consistent, f.fit _ fun _ m => (Finset.mem_filter.1 m).2, r.check_gives.2.2.2, f.apart⟩ quiet some
  simp only [if_neg plain]
  exact ⟨d, m, _, le_rfl, k⟩

variable {X Pf : KeyedSystem → Type} (W : ∀ (p : KeyedSystem), p.Provers → Set p.Secrets → (∀ i, (p.iop i).Provability) → ℕ → StatefulProver (Keys p) Unit (X p) (Pf p))
  (held : ∀ {p H s F t}, (W p H s F t).Secrets → s) (Few : ℕ → ℕ → Prop) (Nice : ∀ p, StatefulSimulator (Keys p) Unit (X p) (Pf p) → Prop)

def Hidden (ε : ℕ → ℝ≥0∞) (p : KeyedSystem) (S : StatefulSimulator (Keys p) Unit (X p) (Pf p)) (H : p.Provers) (s : Set p.Secrets) (F : ∀ i, (p.iop i).Provability) : Prop := ∀ (t : StepCount) N, (∀ k, Few (min k N) t) →
  HidesAfter (W p H s F t) S 5 p.index N fun n m _ => if n + m ≤ 2 ^ 66 then ε t + (5 * t / 2 ^ 160 + t / 2 ^ 160) else 1
theorem Hidden.move {ε p p' S S' H H' s s' F F'} (k : Hidden W Few ε p' S' H' s' F') (e : p = p') (a : S ≍ S') (b : H ≍ H') (c : s ≍ s') (d : F ≍ F') : Hidden W Few ε p S H s F := by
  subst e; cases a; cases b; cases c; cases d; exact k
theorem same_at {n S} {β : ∀ K : PublicInstallation n, More K S → Type 1} (g : ∀ K m, β K m) {K K' m m'} (e : K = K') (a : m ≍ m') : g K m ≍ g K' m' := by subst e; cases a; rfl
set_option smartUnfolding false in
theorem same_more (f f' : r.Fill) : f.more ≍ f'.more := .rfl

/-- The provers are an installation's, at each of the secrets. -/
def Built (f : r.Fill) (H : (partsOf f.more).Provers) (secrets : Set (partsOf f.more).Secrets) (Fits : ∀ i, ((partsOf f.more).iop i).Provability) : Prop :=
  ∀ x ∈ secrets, ∃ y : f.install.Secrets, ∃ M, H = proversOf f.more y 0 ∧ x = secretsOf f.more y x.records ∧ Fitted f.more y M x.records Fits
def Read : Prop := ∀ z (r : Reading z), Nonempty r.Fill ∧
  ∀ s F, ∀ H ∈ flashProveSystemTranslator.provers z s F, ∃ f : r.Fill, ∃ H' s' F', H ≍ H' ∧ s ≍ s' ∧ F ≍ F' ∧ Built f H' s' F' ∧ f.install.publicPart.HasQuietSecrets

/-- The prover hides at each installation, after given answers. -/
def Wraps : Prop := (∀ p, ∃ S, Nice p S) ∧ ∀ n (S : Statements.Searches), ∃ sim : ∀ (K : PublicInstallation n) (m : More K S), LateFor K S → StatefulSimulator (Keys (partsOf m)) Unit (X (partsOf m)) (Pf (partsOf m)), (∀ K m d, Nice _ (sim K m d)) ∧
  ∀ (V : Installation n) (m : More V.publicPart S) y c M records secrets Fits, Fitted m y M records Fits → ∀ d T t q k ε keys, Backs (classed y) c (fun _ A => A) M d.toStand T t (q + t) ε → Few k t →
    (∀ h, (partsOf m).index.evaluate (HashCore.ZK.ovr T h) = some keys) → ∀ session : (W _ (proversOf m y c) secrets Fits t).Session q k, (held session.secrets).1 = secretsOf m y records →
    Under T (session.real keys).run (ideal (sim _ m d) session keys).run (ε + opened q t + lateError (q + t) t)

variable {W held Few Nice} (wraps : Wraps W held Few Nice)
include wraps
attribute [local irreducible] Stand.Backs in
variable (r) in
theorem hidden_built : ∃ sim : ∀ K (m : More K r.searches), _, (∀ K m, Nice (partsOf m) (sim K m)) ∧ ∀ f : r.Fill, f.install.publicPart.HasQuietSecrets → ∀ H s F, Built f H s F →
    Hidden W Few (errorOf (z.judges + z.searches = 0) (∑ i, ((z.batchProver i).chosen.links + 1)) z.judges) (partsOf f.more) (sim _ f.more) H s F := by
  obtain ⟨D, backed⟩ := stands r
  choose blank nice using wraps.1
  obtain ⟨sim, fine, under⟩ := wraps.2 (z.commitments + z.judges * 2) r.searches
  refine ⟨fun K m => (D K).elim (blank _) (sim K m), fun K m => by dsimp only; cases D K; exacts [nice _, fine ..], fun f quiet H s F made t N few n m k session keys Q short got => ?_⟩
  dsimp only; split; swap; · exact Under.one le_self_add
  obtain ⟨y, M, rfl, e, fit⟩ := made _ (held session.secrets).2
  obtain ⟨d, (at' : _ = _), most, le, near⟩ := backed f quiet ⟨M⟩
  rw [at']
  have := t.2.2
  refine (under f.install f.more y 0 M _ s F fit d _ t n _ _ keys (near t 0 _ M Q (n + t) (by omega)) (few k) got session e).mono ?_
  rw [add_assoc, add_right_comm]
  exact add_le_add (add_le_add le_rfl (late_small t (by omega))) le_rfl

/-- **Zero knowledge with picks after queries.** -/
theorem wrapped_hide (read : Read) :
    ∃ simulator : ∀ z : Whole, StatefulSimulator (Keys z.translated) Unit (X z.translated) (Pf z.translated), (∀ z, Nice _ (simulator z)) ∧
      ∀ (ι : Type) (z : ι → Whole) (H secrets Fits : ∀ _, _), (∀ a, H a ∈ flashProveSystemTranslator.provers (z a) (secrets a) (Fits a)) →
      ∀ (N J : ℕ) (t : StepCount), (∀ a, ∑ i, (((z a).batchProver i).chosen.links + 1) ≤ N ∧ (z a).judges ≤ J) →
      let Hides (ε : ℝ≥0∞) := ∀ calls : ι → ℕ, (∀ a k, Few (min k (calls a)) t) → StatefulProver.ZeroKnowledge (fun a => (z a).translated.index) (fun a => W _ (H a) (secrets a) (Fits a) t)
        (simulator <| z ·) calls fun n _ => if n ≤ 2 ^ 64 then ε else 1
      Hides ((N + 1) * t / 2 ^ 154 + J * t ^ 2 / 2 ^ 172) ∧ ((∀ a, (z a).judges + (z a).searches = 0) → Hides ((N + 1) * t / 2 ^ 156)) := by
  have each (z : Whole) : z.translated.index.toRandomized.QueryBound (2 ^ 60) ∧ ∃ S, Nice _ S ∧ ∀ H s F, H ∈ flashProveSystemTranslator.provers z s F →
      Hidden W Few (errorOf (z.judges + z.searches = 0) (∑ i, ((z.batchProver i).chosen.links + 1)) z.judges) z.translated S H s F := by
    obtain ⟨r⟩ := reading z
    obtain ⟨⟨any⟩, built⟩ := read z r
    obtain ⟨sim, nice, hidden⟩ := hidden_built r wraps
    have back {p p'} (e : p = p') {S'} (k : Nice p' S') : ∃ S, S ≍ S' ∧ Nice p S := by subst e; exact ⟨_, .rfl, k⟩
    obtain ⟨S, same, nice⟩ := back any.parts_eq (nice _ any.more)
    refine ⟨index_few any, S, nice, fun H s F m => ?_⟩
    obtain ⟨f, _, _, _, a, b, c, d, quiet⟩ := built s F H m
    exact (hidden f quiet _ _ _ d).move _ _ f.parts_eq (same.trans (same_at sim (any.public_eq f) (same_more any f))) a b c
  choose few S nice each using each
  refine ⟨S, nice, fun ι z H secrets Fits given N J t le => ?_⟩
  intro Hides
  have all δ ε (le : ∀ a, errorOf ((z a).judges + (z a).searches = 0) (∑ i, (((z a).batchProver i).chosen.links + 1)) (z a).judges t ≤ δ) (small : δ + (5 * t / 2 ^ 160 + t / 2 ^ 160) + (5 : ℕ) / 2 ^ 250 ≤ ε) : Hides ε := fun calls ok => by
    refine picked 5 (ε := fun n m _ => if n + m ≤ 2 ^ 66 then δ + (5 * t / 2 ^ 160 + t / 2 ^ 160) else 1) (fun a => few _) (fun a n u k session keys Q b c => ?_) fun n m _ => ?_
    · refine (each _ _ _ _ (given a) t _ (ok a) n u k session keys Q b c).mono (add_le_add ?_ le_rfl)
      dsimp only; split; exacts [add_le_add (le a) le_rfl, le_rfl]
    · split; swap; · exact .inl le_rfl
      exact .inr (by rw [if_pos (by omega)]; exact small)
  exact ⟨all _ _ (fun a => (errors_le t (le a).1 (le a).2).1) (sums_le N J t).1, fun plain => all _ _ (fun a => (errors_le t (le a).1 (le a).2).2 (plain a)) (sums_le N J t).2⟩
omit wraps

section
variable {Item D Own : Type} {C : KeyedSystem → Type} (read : ∀ p : KeyedSystem, p.Step → C p × List Item) (split : Answer → D × List Own)
  (sim : ∀ {z : KeyedSystem} {E} (_ : (jointInterface z.iop).Published → E → (Fin z.comparisons → Answer) × (Fin z.searches → Answer)) {slots},
    LateStand (jointInterface z.iop).Mode ((jointInterface z.iop).Published × E) slots → StatefulSimulator (Keys z) Unit (C z × ℕ ⊕ ℕ × Item) (Option D × List Own))
abbrev Nameless (p : KeyedSystem) (S : StatefulSimulator (Keys p) Unit (C p × ℕ ⊕ ℕ × Item) (Option D × List Own)) : Prop := ∀ state turn name name', S.simulateProof state (.inl (turn, name)) = S.simulateProof state (.inl (turn, name'))

attribute [local irreducible] Stand.Backs Under in
/-- Provers that show later, from a lemma in the form of later_under. -/
theorem later_wraps (blind : ∀ z E see slots d, Nameless z (@sim z E see slots d))
    (under : ∀ {z : KeyedSystem} {E} see {slots} (d : LateStand _ (_ × E) slots) {H : z.Provers} {secrets Fits S score admits leak T ε t n k}, d.toStand.Backs S score admits leak T t (n + t) ε → Late.Splits leak admits (fun _ => id) id →
      ∀ (session : ((z.prover H secrets Fits).disclosingLater (read z) split t).Session n k) keys, (∀ f, Front.Acts (Z := eager H secrets Fits) (front see) S session.secrets.1 keys t (HashCore.ZK.ovr T f)) →
      (∀ earlier y u, (eager H secrets Fits).Admits session.secrets.1 earlier y u → admits ((front see).mode y) (((front see).batch y u).members.map (·.1)) ∧ (front see).Serves score slots leak y u) →
      Under T (session.real keys).run (ideal (sim see d) session keys).run (ε + opened n t + lateError (n + t) t)) :
    Wraps (fun p H s F t => (p.prover H s F).disclosingLater (read p) split t) (·.1) ⊤ Nameless := by
  refine ⟨fun p => ⟨⟨Unit, fun _ => pure default, fun _ _ => none, fun _ _ => pure ((none, []), ())⟩, fun _ _ _ _ => rfl⟩, fun n S => ⟨fun K m d => sim (see m) d, fun _ _ _ => blind _ _ _ _ _, ?_⟩⟩
  intro V m y c M records secrets Fits fit d T t q k ε keys near _ made
  let φ (H : (partsOf m).Provers) (_ : H.Tape = RandomTape) := ∀ session : (((partsOf m).prover H secrets Fits).disclosingLater (read _) split t).Session q k, session.secrets.1.1 = secretsOf m y records →
    Under T (session.real keys).run (ideal (sim (see m) d) session keys).run (ε + opened q t + lateError (q + t) t)
  have main : φ (proversOf m (classed y) c) rfl := by
    rintro ⟨⟨⟨_, held⟩, _⟩, _, _, _, _, _, _⟩ rfl
    have fit : Fitted m (classed y) M records Fits := ⟨fit.1, fit.2, fit.3, fit.4, fit.5⟩
    exact under (see m) d near (leak_splits _) _ keys (fun f => classed_acts fit rfl (made f)) fun _ _ _ => classed_fair fit rfl
  exact provers_ext (P := (rescored (proversOf m (classed y) c)).provers) (use := (rescored (proversOf m (classed y) c)).use) (online := (rescored (proversOf m (classed y) c)).onlineProver)
    (P' := (rescored (proversOf m y c)).provers) (use' := (rescored (proversOf m y c)).use) (online' := (rescored (proversOf m y c)).onlineProver) (funext fun | .inl _ | .inr _ => rfl)
    (Function.hfunext rfl fun _ _ e => by cases e; exact Function.hfunext rfl fun i _ e => by cases e; cases i <;> rfl) .rfl φ main
end

theorem own_wraps : Wraps (fun p H s F _ => p.prover H s F) id (· ≤ ·) ⊤ :=
  ⟨fun p => ⟨⟨Unit, fun _ => pure default, fun _ _ => none, fun _ _ => pure ((default, .empty, []), ())⟩, trivial⟩, fun n S => ⟨fun K m d => sim m d.toStand, fun _ _ _ => trivial,
    fun V m y c M records secrets Fits fit d T t q k ε keys near le made session e =>
      (hidesBy fit near le_rfl made ⟨session.1, session.2, session.3.trans le, session.4, session.5, session.6, session.7⟩ e).mono le_self_add⟩⟩

theorem hidden (read : Read) : ∃ simulator : ∀ z : Whole, StatefulSimulator (Keys z.translated) Unit z.translated.Step Answer, ∀ (ι : Type) (z : ι → Whole) (H secrets Fits : ∀ _, _), (∀ a, H a ∈ flashProveSystemTranslator.provers (z a) (secrets a) (Fits a)) →
      ∀ (N J : ℕ) (t : StepCount), (∀ a, ∑ i, (((z a).batchProver i).chosen.links + 1) ≤ N ∧ (z a).judges ≤ J) →
      let Hides (ε : ℝ≥0∞) := StatefulProver.ZeroKnowledge (fun a => (z a).translated.index) (fun a => (z a).translated.prover (H a) (secrets a) (Fits a)) (simulator <| z ·) (fun _ => t) fun n _ => if n ≤ 2 ^ 64 then ε else 1
      Hides ((N + 1) * t / 2 ^ 154 + J * t ^ 2 / 2 ^ 172) ∧ ((∀ a, (z a).judges + (z a).searches = 0) → Hides ((N + 1) * t / 2 ^ 156)) :=
  (wrapped_hide own_wraps read).imp fun _ k ι z H s F a N J t b => (k.2 ι z H s F a N J t b).imp (· _ fun _ _ => min_le_right ..) fun k c => k c _ fun _ _ => min_le_right ..

theorem shows_wraps : Wraps (fun p H s F t => (p.prover H s F).disclosingLater readTurn splitAnswer t) (·.1) ⊤ Nameless :=
  later_wraps (fun _ => readTurn) splitAnswer (fun see => lateSimulator see) (fun _ _ see _ d => late_blind see d) fun see _ d => later_under see d

end Proofs.Extra.Deploy
