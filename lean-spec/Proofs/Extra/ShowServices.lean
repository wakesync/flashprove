-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Extra.LiftLater
import Proofs.Extra.LongServes
import Proofs.Extra.ShowFront
import Proofs.Extra.ShowServes
import Proofs.Extra.ShowStandsLong
import Proofs.Goals.ExtraShownLater

open scoped Proofs.Conditions

/-! Services with partial length variants and co-committed services hide also if they show later. -/

set_option maxRecDepth 20000
set_option exponentiation.threshold 400
set_option backward.isDefEq.respectTransparency false
set_option linter.ambiguousOpen false
noncomputable section
open scoped Classical ENNReal Proofs.Own

namespace Proofs.Extra.Long
open Statements Proofs.Prover Proofs.Front Proofs.Core Proofs.Core.At Proofs.Core.Shared Proofs.Core.Hand Proofs.Blind.Kernel

def Nameless {Keys K X Y Pf : Type} (S : StatefulSimulator Keys K (X × ℕ ⊕ Y) Pf) : Prop := ∀ σ x a b, S.simulateProof σ (.inl (x, a)) = S.simulateProof σ (.inl (x, b))

theorem fitted_later [KL.Final.Intake] {files data marks A} {V : ParsedVerifierDescription} {s par} (is : Is files V) (passes : flashProveExtendedProverCheck files data marks = some A) (meant : Says s par V) (x : DomainSeparators) (test) {bound : ChosenProofBound}
    (covered : A.Covers bound) : let I := interp files V x; ∃ S, Nameless S ∧ ∀ own Fits H, Spec'd V data marks own Fits H → ∀ t N,
    HidesAfter ((fitted I s (H.labelled x) bound own marks Fits).disclosingLater DisclosedStep.read id t) S 1 (I.forSpec s test).index N fun n m _ => lateBound bound.links n m t := by
  intro I
  obtain ⟨D, backs⟩ := late_backed (files := V) x bound (wide data V)
  let F := closed I.iop
  let S (D : Option (LateStand _ ProofStrings (Option.map I.iop.maxBatchSize))) : StatefulSimulator (I.forSpec s test).Keys _ _ _ :=
    D.elim ⟨Unit, fun _ => pure (F.key default .empty, ()), fun _ _ => none, fun _ _ => pure ((none, []), ())⟩ ((F.later F.mode id).simulator _)
  refine ⟨S D, by cases D; exacts [fun _ _ _ _ => rfl, fun _ _ _ _ => Calls.blind _ _ _ _ _ rfl rfl rfl], ?_⟩
  rintro own Fits _ ⟨T, al, classes, rfl, right⟩ t N
  let plans := plansOf (gives is passes).1 Fits
  have := plans.faithful
  let H := (T.provers (wide data V) al classesOf).labelled x
  let Z := fitted I s H bound own marks Fits
  suffices main : HidesAfter (Z.disclosingLater DisclosedStep.read id t) (S D) 1 (I.forSpec s test).index N fun n m _ => lateBound bound.links n m t from same% main
  intro n m k session keys Q short made
  let z := session.secrets.1
  obtain ⟨d, ⟨⟩, near⟩ := backs plans T al classesOf z.1 rfl (right _ z.2) (renews is passes covered.1 covered.2) (n + t) m t Q short
  refine (Front.later_hides (Z := Z) (F := F) (read := DisclosedStep.read) (split := id) (mode := F.mode) (common := id) ⟨fun | none | some _ => rfl, fun | none | some _ => rfl, fun _ => rfl⟩ d near (Late.renewing_splits H z.1 fun _ _ => Late.few_fitting (H := T.provers (wide data V) al classesOf)) session keys (fun f => ?_)
    fun l y u a => ⟨?_, _, H, z.1, up y, rfl, rfl, rfl, by cases y <;> rfl, rfl, fun p shown e => fair_of meant (e ▸ admits_up test a.1)⟩).mono (le_of_eq (by simp only [lateBound, handBound]; ring))
  · obtain ⟨All, a, b⟩ := closed_acts test <| alone_acts (I := I) (H := H) (bound := bound) (own := own) (x := z) (k := t) rfl (made f) fun _ _ _ _ => fair_of meant
    exact ⟨All, a, fun l y u s t lt ok => b l y u s t lt ok.1⟩
  · obtain _ | ⟨p, shown⟩ := y; · rfl
    have e := (fair_of meant (admits_up test a.1)).scored (H := H) rfl
    exact (congrArg (plans.Fits z.1 p) ((congrArg (H.scored z.1.1) members_fst).trans e)).mpr (fits_of is passes a _ rfl)

theorem partial_later [KL.Final.Intake] (ck : Bool) (pp : ExtendedParameters flashProveTranslator flashProveExtendedProverCheck) : pp.chosen.links ≤ 2 ^ 15 ∧ ∃ S, Nameless S ∧ ∀ own Fits, ∀ H ∈ pp.provers flashProveExtendedTranslator own Fits, ∀ t N,
    HidesAfter ((pp.batchProver H own Fits).disclosingLater DisclosedStep.read id t) S 1 (pp.indexer ck) N fun n m _ => lateBound pp.chosen.links n m t := by
  obtain ⟨V, chose, meant⟩ := reads pp.toSeparatedParameters
  refine ⟨(renews chose.is pp.proverPasses pp.covered.1.1 pp.covered.1.2).2.1.1, at_chosen chose pp.proverDescription pp.isRestricted (φ := fun I₀ X => let I := I₀.under pp.separators
    ∃ S, Nameless S ∧ ∀ own Fits, ∀ H ∈ (HonestProvers.under · pp.separators) '' X own Fits, ∀ t N, HidesAfter ((fitted I pp.onTensors H pp.chosen own pp.isRestricted Fits).disclosingLater DisclosedStep.read id t) S 1
      (I.forSpec pp.onTensors (if ck then pp.separatorsPass else pure true)).index N fun n m _ => lateBound pp.chosen.links n m t) ?_⟩
  obtain ⟨S, blind, k⟩ := fitted_later chose.is pp.proverPasses meant pp.separators (if ck then pp.separatorsPass else pure true) pp.covered.1
  refine ⟨S, blind, ?_⟩
  rintro own Fits _ ⟨H, m, rfl⟩
  exact same% (k own Fits H m)
end Proofs.Extra.Long

namespace Proofs.Core.Shared
open Statements Proofs.Prover Proofs.Sites Proofs.Framing Proofs.Joint Proofs.BlindSites Proofs.Core.At Proofs.Core.Hand Proofs.Core.Without
open Proofs.Extra.Long (Nameless)

theorem late_le {n : ℕ} (t : StepCount) (few : n + t ≤ 2 ^ 72) : opened n t + lateError (n + t) t ≤ 5 * t / 2 ^ 160 := by
  unfold opened lateError
  have := t.2.2
  calc _ ≤ ((9 * 2 ^ 69 : ℕ) * ((t * 2 ^ 25 : ℕ) * (1 / 256 ^ 32)) + (2 ^ 73 : ℕ) * ((t * 2 ^ 32 : ℕ) * (1 / 2 ^ 319)) : ℝ≥0∞) := by gcongr <;> omega
    _ ≤ _ := by
      rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness)]
      simp (disch := finiteness) only [ENNReal.toReal_add, ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.toReal_pow, ENNReal.toReal_ofNat, ENNReal.toReal_one, ENNReal.toReal_natCast]
      have b : (0 : ℝ) ≤ (t : ℕ) := Nat.cast_nonneg _
      push_cast; linarith

section
variable {n : ℕ} {I : Fin n → KeyedIOP ProverDescription} {spec : Fin n → SpecOnTensors} (test : Fin n → DeterministicAlgorithm Bool) {bound : Fin n → ChosenProofBound} {J : JointProvers fun i => (I i).iop} {own : Set (∀ i, (I i).iop.Secrets)}
variable (I) in
def shut : Front (jointInterface fun i => (I i).iop).Mode (jointInterface fun i => (I i).iop).Published (Fin n → Commitment × ProofStrings) (Σ i, DisclosedStep (I i).iop) (List ProofRequest) StepAnswer :=
  ⟨fun _ => id, fun y => (jointly I).mode (intoAt y), fun y => (jointly I).seen (intoAt y), fun _ => id, cut ()⟩
def readAt (y : Σ i, DisclosedStep (I i).iop) : (Σ i, DisclosedStep (I i).iop) × List (ℕ × ProofRequest) := (⟨y.1, y.2.read.1⟩, y.2.read.2)
theorem back_into (l : List (Σ i, DisclosedStep (I i).iop)) : (l.map intoAt).map backAt = l := by
  rw [List.map_map]; exact List.map_id'' (fun | ⟨_, none⟩ | ⟨_, some _⟩ => rfl) _
theorem shut_acts {S x keys k h} (acts : Front.Acts (Z := openJoint I spec test bound J own) (jointly I) S x keys k h) : Front.Acts (Z := jointBatchProver I (spec · |>.IsValid) bound J own) (shut I) S x keys k h := by
  obtain ⟨All, a, b⟩ := acts
  refine ⟨fun l => All (l.map intoAt), a, fun l y u s t lt ok r => ?_⟩
  have c := joint_reads (test := test) x (l.map intoAt) y u ((back_into l).symm ▸ ok)
  refine ((b _ _ u s t (by rwa [List.length_map]) c.1 r).map_right (g := fun b => (cut () b.1, b.2)) fun _ _ ⟨e, π, c, d, f, g⟩ => by
    exact ⟨e, π, List.length_map intoAt ▸ c, d, congrArg (cut ()) f, (congrArg (All · _ _) List.map_append).mpr g⟩).cast rfl (Eq.symm ?_)
  exact (congrArg (RandomizedAlgorithm.run h) (c.2.2 keys t)).trans (RandomizedAlgorithm.run_bind ..)
end

section
variable (K : PublicCoServices) (x : K.Labellings) (files : Fin K.count → VerifierDescription) (spec : Fin K.count → SpecOnTensors) (test : Fin K.count → DeterministicAlgorithm Bool)

/-- As Hidden, with later showings. -/
def HiddenLater (r : Rest K) (S : StatefulSimulator (∀ i, (under K x files i).iop.Keys) (Fin K.count → Commitment × ProofStrings) ((Σ i, DisclosedStep (under K x files i).iop) × ℕ ⊕ ℕ × ℕ × ProofRequest) (Option ProofStrings × List (Bytes × Bytes))) : Prop :=
  ∀ (y : r.sites.Secrets) (c) (J : JointProvers fun i => (under K x files i).iop) (own) (m : y.own ∈ own), (∀ i, (J.provers i).scoresToTry = classesOf) →
  J.service K.bound y.own = innerWith (J := r.sites) x y c → (fun m : (jointInterface fun i => (under K x files i).iop).Mode => (J.provers m.1).score (y.own m.1).1) = scores (c := c) y →
  (∀ b, r.sites.leak y b = (J.provers b.mode.1).renewingLeak (y.own _) ⟨b.mode.2, b.members⟩) →
  (∀ earlier w u, (openJoint (under K x files) spec test K.bound J own).Admits ⟨y.own, m⟩ earlier w u →
    (r.sites.limits y 0).admits ((jointly _).mode w) (((jointly _).batch w u).members.map (·.1)) ∧ ∀ p shown, w.2 = some (p, shown) → Fair (P := (under K x files w.1).iop) (y.own w.1) p shown u) →
  ∀ (t : StepCount) n k (session : ((jointBatchProver (under K x files) (spec · |>.IsValid) K.bound J own).disclosingLater readAt id t).Session n k) keys (Q : Trace), session.secrets.1 = ⟨y.own, m⟩ → n + t + Q.length ≤ 2 ^ 72 →
    (∀ h i, ((under K x files i).forSpec (spec i) (test i)).index.evaluate (HashCore.ZK.ovr (Q.lookup ·) h) = some (keys i)) →
    Under (Q.lookup ·) (session.real keys).run (ideal S session keys).run (sharedBound r.sites.copies t + (3 : ℕ) * stuckAt (Q.lookup ·))

attribute [local irreducible] Stand.Backs Under in
set_option maxHeartbeats 2000000 in
theorem sites_later : ∃ S : {S // Nameless S}, ∀ r : Rest K, r.sites.Fit → K.HasQuietSecrets → HiddenLater K x files spec test r S.1 := by
  refine from_any ⟨⟨⟨Unit, fun _ => pure (fun _ => (default, .empty), ()), fun _ _ => none, fun _ _ => pure ((none, []), ())⟩, fun _ _ _ _ => rfl⟩⟩ fun places r₀ blank fit₀ quiet₀ => ?_
  let v := framesOf (J := r₀.sites) x
  let I := under K x files
  let D : LateStand (jointInterface fun i => (I i).iop).Mode (jointInterface fun i => (I i).iop).Published fun m => m.2.map (I m.1).iop.maxBatchSize := byKernel% (lateSites places blank v fit₀)
  refine ⟨⟨((shut I).later (shut I).mode id).simulator _ D, fun _ _ _ _ => Calls.blind _ _ _ _ _ rfl rfl rfl⟩, fun r fit y c J own m classes same score leak fair t n k session keys Q e few made => ?_⟩
  have near : D.toStand.Backs (innerWith (J := r.sites) x y c) (scores (c := c) y) (r.sites.limits y 0).admits (r.sites.leak y) (Q.lookup ·) t (n + t) (r.sites.copies * (9 * t) / 2 ^ 160 + (2 + 1) * stuckAt (Q.lookup ·)) :=
    byKernel% (sites_backed places v fit₀ c quiet₀ y t Q (q := n + t) few)
  rw [← same, ← score] at near
  have z := Front.later_hides (Z := jointBatchProver I (spec · |>.IsValid) K.bound J own) (F := shut I) (read := readAt) (split := id) (mode := (shut I).mode) (common := id) ⟨fun | ⟨_, none⟩ | ⟨_, some _⟩ => rfl, fun | ⟨_, none⟩ | ⟨_, some _⟩ => rfl, fun _ => rfl⟩ D near
    (Late.sites_split r.sites y) session keys (fun f => by rw [e]; exact shut_acts test (jointly_acts m classes (made f) fun l w u a => (fair l w u a).2)) fun l w u a => by
      rw [e] at a
      have b := fair _ _ u (joint_reads (test := test) _ (l.map intoAt) w u ((back_into l).symm ▸ a)).1
      exact ⟨b.1, _, J.provers w.1, y.own w.1, into w.2, classes _, rfl, rfl, Option.map_map .., leak _, b.2⟩
  refine z.mono ?_
  rw [sharedBound, add_assoc, add_right_comm]
  exact add_le_add (add_le_add le_rfl (late_le t (by omega))) (by norm_num)
end

variable [KL.Final.Intake] {z : Shared'} {V : Fin (z.last + 1) → ParsedVerifierDescription} (k : Facts z V)

omit k in
variable (z) in
def HidesLater (ck : Bool) (I : Fin (z.last + 1) → KeyedIOP ProverDescription) : Prop := ∃ S, Nameless S ∧ ∀ secrets, ∀ J ∈ joint z (fun i => (I i).iop) secrets, ∀ (t : StepCount) N,
  HidesAfter ((jointBatchProver I (z.member · |>.onTensors.IsValid) (z.member · |>.chosen) J secrets).disclosingLater readAt id t) S 3 (indexBy ck z I) N fun n m _ => capped (∑ i, ((z.member i).chosen.links + 1)) t (n + m)

include k in
set_option maxHeartbeats 2000000 in
theorem later_at (ck : Bool) : HidesLater z ck (interps z V) := by
  obtain ⟨⟨S, blind⟩, hide⟩ := sites_later (publicOf z V) (labellings k) (fun i => (z.member i).description) (fun i => (z.member i).onTensors) fun i => (if ck then (z.member i).separatorsPass else pure true)
  refine ⟨S, blind, fun secrets J m t N n u j => ?_⟩
  obtain ⟨tables, alone, levels, rfl, held, -⟩ := joint_gives k m
  suffices main : ∀ (session : ((jointBatchProver (interps z V) (z.member · |>.onTensors.IsValid) (z.member · |>.chosen) (jointOf k tables alone fun _ => classesOf) secrets).disclosingLater readAt id t).Session n (min j N)) keys (Q : Trace), Q.length ≤ u →
      (∀ h, (indexBy ck z (interps z V)).evaluate (HashCore.ZK.ovr (Q.lookup ·) h) = some keys) → Under (Q.lookup ·) (session.real keys).run (ideal S session keys).run
        (capped (∑ i, ((z.member i).chosen.links + 1)) t (n + u) + (3 : ℕ) * stuckAt (Q.lookup ·)) from byKernel% main
  intro session keys Q short made
  unfold capped; split; swap; · exact Under.one le_self_add
  let J := coOf k tables alone
  let y := secretsOf k tables alone (held _ session.secrets.1.2) fun _ => classesOf
  have faithful i : (V i).Faithful := (J.member i).faithful
  have total : (Own.totalSites J).Total := ⟨fun c i => Own.filled_all (J.member i).proverDescription (J.tables · i) c⟩
  have := t.2.2
  refine hide (byKernel% (rest (Own.totalSites J))) (byKernel% (fit k tables alone)) (hasQuiet k tables alone y) (byKernel% (Own.liftSites y)) 0 (jointOf k tables alone fun _ => classesOf) secrets (byKernel% session.secrets.1.2)
    (fun _ => rfl) (byKernel% (inner_total (labellings k) y 0)) (byKernel% (Eq.refl (scores (c := 0) (Own.liftSites y)))) (fun b => byKernel% (Eq.refl ((Own.totalSites J).leak (Own.liftSites y) b)))
    (fun earlier w u a => ?_) t n _ (byKernel% session) keys Q (byKernel% (Eq.refl session.secrets.1)) (by omega) fun h => all_each (made h)
  have fine p shown (e : w.2 = some (p, shown)) : Fair (P := (V w.1).iopWith (z.member w.1).separators) (session.secrets.1.1 w.1) p shown u := by
    exact fair_of (k.tells w.1) (own := .univ) (y := ⟨session.secrets.1.1 w.1, trivial⟩) (byKernel% (joint_admits a e))
      (x := (z.member w.1).separators) (files := (z.member w.1).description) (test := (if ck then (z.member w.1).separatorsPass else pure true)) (H := (jointOf k tables alone fun _ => classesOf).provers w.1) (bound := (z.member w.1).chosen) (l := part w.1 earlier)
  refine ⟨?_, fine⟩
  obtain ⟨i, _ | ⟨p, shown⟩⟩ := w; · exact rfl
  refine ⟨(Front.admitted_iff (V i) _ _ p _).2 ?_, .inr rfl⟩
  exact (congrArg ((V i).iop.Admitted p) members_fst).mpr (fine p shown rfl).admitted

theorem _root_.Proved.batchProversDiscloseLater : delta% Statements.Goal.batchProversDiscloseLater := by
  let ck := false
  refine ⟨fun Z read split t => ⟨fun a b few => ⟨fun _ x => At.bound_bind (n := 0) (few.1 _ _) fun _ => trivial, fun
    | _, _, .inl _, _ => At.bound_bind (n := 0) (few.2 ..) fun _ => trivial | _, _, .inr _, _ => Keys.bound_pure ..⟩, Extra.Lift.shown_early Z read split t⟩, ?_, ?_⟩
  · choose few S blind each using Extra.Long.partial_later ck
    refine ⟨S, blind, fun ι pp H own Fits specified => ?_⟩
    intro Hides
    have all (links t ε) (le : ∀ i, (pp i).chosen.links ≤ links) (small : lateBound links (2 ^ 64) (2 ^ 54) t + (1 : ℕ) / 2 ^ 250 ≤ ε) : Hides t ε := fun calls => by
      refine picked 1 (ε := fun n m _ => lateBound links n m t) (fun i => (Hand.indexers_few ck _).bound) (fun i n u k session keys Q a b => ?_) fun n m _ => ?_
      · exact (each (pp i) _ _ _ (specified i) t _ n u k session keys Q a b).mono (add_le_add (lateBound_mono (le i) le_rfl le_rfl) le_rfl)
      · split; swap; · exact .inl le_rfl
        exact .inr ((add_le_add (lateBound_mono le_rfl (by omega) (by omega)) le_rfl).trans small)
    exact ⟨fun t => all _ _ _ (fun i => few _) (lateBound_links t), fun none => all 0 _ _ (fun i => (none i).le) lateBound_copy⟩
  have each (z : Shared') : HidesLater z ck fun i => (z.member i).translated := by
    obtain ⟨V, k⟩ := facts z
    rw [k.interpret]; exact later_at k ck
  choose S blind each using each
  refine ⟨S, blind, fun ι z J secrets N given t calls => picked 3 (ε := fun n m _ => capped N t (n + m)) (fun a => indexers_few ck (z a))
    (fun a n u j session keys Q b c => (each (z a) _ _ ((Set.ext_iff.1 (provers_eq _) _).1 (given a).1) t _ n u j session keys Q b c).mono (add_le_add ?_ le_rfl)) fun n m _ => ?_⟩
  · dsimp only; unfold capped sharedBound; split; swap; · rfl
    gcongr; exact (given a).2
  · split; swap; · exact .inl le_rfl
    exact .inr (by rw [capped, if_pos (by omega)]; exact sharedBound_le N t)

end Proofs.Core.Shared
