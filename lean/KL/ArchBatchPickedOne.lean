-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/ArchBatchPickedOne.lean: the notion of KL/ArchPicked is the case of one client of KL/ArchBatchPicked, at the same errors. After KL/ArchBatchRead and ArchBatchOne. General steps. -/
import KL.ArchBatchOne
import KL.ArchBatchPicked
import KL.ArchPickedFrom
noncomputable section
set_option autoImplicit false
open scoped ENNReal Classical
namespace CommitAndProve.Architecture
open Preprocessing.Proof (bind_assoc pure_bind withTrace_map PrCoins_map prob_map)
open FromKeyed (within wins_eq mean_eq test_eq)
variable {lam : ℕ}
namespace Reading
section
variable {blocks : ℕ} {Key X X' P' Told : Type} {Data : Part blocks → Type} {A : Argument lam Key Data X} {prove : A.ProverKey → A.State → X' → OracleAlgorithm lam (Option P' × A.State)}
  {verify : A.VerifierKey → (Part blocks → A.Commitment) → X' → P' → OracleAlgorithm lam Bool} {up : X' → X} {back : X → Option X'} {down : A.Proof → P'} (inverse : ∀ x, back (up x) = some x)
theorem watcher_under (keys : A.Keys) (V : AdvVerifier lam (Key × X') (Option P')) : watcher (A := A.under keys) back down V = watcher back down V := by
  induction V with
  | halt => rfl
  | query q k ih => exact congrArg (AdvVerifier.query q) (funext ih)
  | sample n k ih => exact congrArg (AdvVerifier.sample n) (funext ih)
  | request k ih => rw [watcher, watcher]; refine congrArg _ (funext₂ fun x π => ?_); cases back x.2; exacts [rfl, ih ..]
theorem allAsked {f data V Z w} (m : some w ∈ ((realExp A data V (asker (prove := prove) (verify := verify) up back down Z)).run f).support) : ∀ s ∈ w.sessions, ∃ x, s.1.2 = up x := by
  simp only [realExp, Argument.withKeys, run_bind, PMF.mem_support_bind_iff] at m
  obtain ⟨⟨_ | keys, _⟩, -, m⟩ := m; · cases (PMF.mem_support_pure_iff ..).1 m
  simp only [run_bind, PMF.mem_support_bind_iff] at m
  obtain ⟨_, ⟨_, -, m⟩, e⟩ := m; cases (PMF.mem_support_pure_iff ..).1 e
  exact asked Z f _ _ _ (fun _ h => (List.not_mem_nil h).elim) _ m
include inverse
theorem real_eq (proves : ∀ pk st x, prove pk st x = (A.prove pk st (up x)).bind fun out => .pure (out.1.map down, out.2)) (data V Z) :
    realExp (A.proving prove verify) data V Z = (realExp A data (watcher back down <| V ·) (asker up back down Z)).bind fun o => .pure (o.map (seen back down)) := by
  unfold realExp; rw [withKeys_eq, Argument.withKeys, Argument.withKeys, bind_assoc]
  refine congrArg _ (funext fun | (none, _) => rfl | (.some keys, _) => ?_)
  simp only [commitAll_eq, bind_assoc, pure_bind, Option.map_some]
  exact congrArg _ (funext fun made => (congrArg (OracleAlgorithm.bind · _) (realLoop_eq inverse Z proves _ ⟨_, [], [], []⟩ _)).trans (bind_assoc ..))
theorem ideal_eq {R : Relation Key Data X Told} {R' : Relation Key Data X' Told} (shown : ∀ key data x, R'.shown key data x = R.shown key data (up x)) (S data V Z) :
    idealExp R' (A.proving prove verify) (simulator up down S) data V Z = (idealExp R A S data (watcher back down <| V ·) (asker up back down Z)).map (Option.map (seen back down)) := by
  refine Eq.trans ?_ (PMF.map_bind ..).symm
  refine congrArg (PMF.bind S.start) (funext fun o => ?_)
  obtain _ | ⟨start, st⟩ := o; · exact Eq.symm (PMF.pure_map ..)
  exact (congrArg (PMF.map some) (idealLoop_eq inverse Z S _ _ (fun _ => shown ..) _ ⟨start, [], [], []⟩ st)).trans ((PMF.map_comp ..).trans (PMF.map_comp some _ (Option.map (seen back down))).symm)
theorem served_of {budget budget' f} (passes : ∀ vk cm x π, Passes f (A.verify vk cm (up x) π) → Passes f (verify vk cm x (down π))) (same : ∀ served x, budget (served.map (Prod.map id up)) (x.1, up x.2) ↔ budget' served x)
    {w : A.View} (all : ∀ s ∈ w.sessions, ∃ x, s.1.2 = up x) (ok : ServedOrDeclined A budget f w) : ServedOrDeclined (A.proving prove verify) budget' f (seen back down w) := by
  refine ⟨ok.1, fun earlier session h => ?_⟩
  obtain ⟨ivk, ss, tr, cs⟩ := w
  obtain ⟨l, rfl⟩ : ∃ l : List ((Key × X') × Option A.Proof), ss = l.map fun s => ((s.1.1, up s.1.2), s.2) := by
    clear ok h; dsimp only at all
    induction ss with
    | nil => exact ⟨[], rfl⟩
    | cons s ss ih =>
      obtain ⟨l, rfl⟩ := ih fun s h => all s (.tail _ h); obtain ⟨x, e⟩ := all s (.head _)
      exact ⟨((s.1.1, x), s.2) :: l, by rw [List.map_cons, ← e]⟩
  simp only [seen, List.filterMap_map, Function.comp_def, inverse, Option.map_some, List.filterMap_eq_map'] at h
  obtain ⟨l', pre, e⟩ := List.prefix_map_iff.1 h
  obtain ⟨a, b, rfl, rfl, e'⟩ := List.map_eq_append_iff.1 e.symm
  obtain ⟨s, rfl, rfl⟩ := List.map_eq_singleton_iff.1 e'
  have k := ok.2 (a.map _) _ (List.map_append ▸ pre.map fun s : (Key × X') × Option A.Proof => ((s.1.1, up s.1.2), s.2))
  have u : served (a.map fun s : (Key × X') × Option A.Proof => ((s.1.1, up s.1.2), s.2)) = (served (a.map fun s => ((s.1.1, s.1.2), s.2.map down))).map (Prod.map id up) := by
    simp [served, List.filter_map, Function.comp_def]
  rw [u, same _ s.1] at k
  split_ifs at k ⊢
  · obtain ⟨p, m, k⟩ := k; exact ⟨down p, congrArg (Option.map down) m, passes _ _ _ _ k⟩
  · exact congrArg (Option.map down) k
end
variable {Input : Type} {blocks : Input → ℕ} {Key X X' Told : Input → Type} {Data : ∀ i, Part (blocks i) → Type} (F : Family lam Key Data X) {P' : ∀ i, F.Digests i → Type}
  (prove : ∀ i d, let A := F.argument i d; A.ProverKey → A.State → X' i → OracleAlgorithm lam (Option (P' i d) × A.State)) (verify : ∀ i d, let A := F.argument i d; A.VerifierKey → (Part (blocks i) → A.Commitment) → X' i → P' i d → OracleAlgorithm lam Bool)
abbrev family : Family lam Key Data X' := ⟨F.Digests, F.digests, fun i d => (F.argument i d).proving (prove i d) (verify i d)⟩
variable {F prove verify}
theorem afterPick_eq {Rest Rest' : Input → Type} {α} (p : OracleAlgorithm lam (Σ i, Rest i)) (φ : ∀ i, Rest i → Rest' i) (Y) (G : α → ℝ≥0∞) (Y') (G' : α → ℝ≥0∞) (f) (le : ∀ i d r keys tr, expect ((Y i d r keys tr).run f) G ≤ expect ((Y' i d (φ i r) keys tr).run f) G') :
    expect (((family F prove verify).afterPick p Y).run f) (·.elim 0 G) ≤ expect ((F.afterPick (p.bind fun a => .pure ⟨a.1, φ _ a.2⟩) Y').run f) (·.elim 0 G') ∧
    ((∀ i d r keys tr, expect ((Y' i d (φ i r) keys tr).run f) G' ≤ expect ((Y i d r keys tr).run f) G) → expect ((F.afterPick (p.bind fun a => .pure ⟨a.1, φ _ a.2⟩) Y').run f) (·.elim 0 G') ≤ expect (((family F prove verify).afterPick p Y).run f) (·.elim 0 G)) := by
  simp only [Family.afterPick, Argument.withKeys, withTrace_map, bind_eq, run_bind, expect_bind, OracleAlgorithm.run, expect_pure]
  refine ⟨?_, fun ge => ?_⟩ <;> refine expect_mono _ fun a => expect_mono _ fun d => expect_mono _ fun | (none, _) => (expect_pure ..).trans_le zero_le | (some keys, _) => ?_
  all_goals simp only [run_bind, expect_bind, OracleAlgorithm.run, expect_pure, Option.elim_some]
  exacts [le .., ge ..]
theorem familyCheats {E : F.Extractor} {Answer Answer' : ∀ i, F.Digests i → Type} {judge Wrong ε} {judge' : ∀ i d, _ → _ → Answer' i d → _} {Wrong' : ∀ i d, _ → Answer' i d → Prop} (g : ∀ i d, Answer' i d → Answer i d) (same : ∀ i d keys cm x, judge' i d keys cm x = judge i d keys cm (g i d x))
    (wrong : ∀ i d found x, Wrong' i d found x → Wrong i d found (g i d x)) (h : F.CheatsAtMost E judge Wrong ε) : (family F prove verify).CheatsAtMost E judge' Wrong' ε := by
  intro tI tC tP cheater
  refine le_trans (MeasureTheory.lintegral_mono fun f => ?_) (h tI tC tP (within (fun a => ⟨a.1, fun d keys => (a.2 d keys).map (within fun x => (x.1, within (g _ d) x.2))⟩) cheater))
  unfold PrCoins; rw [wins_eq, wins_eq]
  refine (afterPick_eq cheater.1 (fun i r d keys => (r d keys).map (within fun x => (x.1, within (g _ d) x.2))) _ _ _ _ f fun i d r keys tr => ?_).1
  dsimp only; cases r d keys; · exact le_rfl
  simp only [Option.map_some, Option.elim_some, within, withTrace_map, bind_eq, pure_eq, run_bind, expect_bind, OracleAlgorithm.run, expect_pure, same]
  refine expect_mono _ fun a => expect_mono _ fun x => expect_mono _ fun yes => ?_
  split_ifs with u v; exacts [le_rfl, absurd ⟨u.1, wrong _ _ _ _ u.2⟩ v, zero_le, le_rfl]
variable {up : ∀ i, X' i → X i} {back : ∀ i, X i → Option (X' i)} {down : ∀ i d, (F.argument i d).Proof → P' i d} {R : ∀ i, Relation (Key i) (Data i) (X i) (Told i)} {R' : ∀ i, Relation (Key i) (Data i) (X' i) (Told i)}
/-- **All properties**, as Reading.isArgument. -/
theorem picked (inverse : ∀ i x, back i (up i x) = some x) {budget budget' E S α β ε ζ}
    (proves : ∀ i d pk st x, prove i d pk st x = ((F.argument i d).prove pk st (up i x)).bind fun out => .pure (out.1.map (down i d), out.2))
    (passes : ∀ i d f vk cm x π, Passes f ((F.argument i d).verify vk cm (up i x) π) → Passes f (verify i d vk cm x (down i d π))) (lift : ∀ i d, X' i → P' i d → (F.argument i d).Proof) (lifts : ∀ i d vk cm x π, verify i d vk cm x π = (F.argument i d).verify vk cm (up i x) (lift i d x π))
    (holds : ∀ i key data x, (R' i).holds key data x ↔ (R i).holds key data (up i x)) (takes : ∀ i key x, (R' i).takes key x → (R i).takes key (up i x)) (shown : ∀ i key data x, (R' i).shown key data x = (R i).shown key data (up i x))
    (same : ∀ i served x, budget i (served.map (Prod.map id (up i))) (x.1, up i x.2) ↔ budget' i served x) (secure : (F.Binding E β ∧ F.Soundness R E ε) ∧ F.Completeness R budget α ∧ F.ZeroKnowledge R S ζ) :
    let F' := family F prove verify; (F'.Binding E β ∧ F'.Soundness R' E ε) ∧ F'.Completeness R' budget' α ∧ F'.ZeroKnowledge R' (fun i d l => simulator (up i) (down i d) (S i d l)) ζ := by
  obtain ⟨⟨⟨a, b, c, d⟩, sound⟩, complete, hides⟩ := secure
  intro F'
  let φ {t} i d (c : Choice (R' i) (F'.argument i d) t) : Choice (R i) (F.argument i d) t := ⟨c.data, (watcher (back i) (down i d) <| c.watcher ·), asker (up i) (back i) (down i d) c.environment, seen (back i) (down i d) ⁻¹' c.test, fun _ => watcher_bound _ _ (c.few _),
    fun v x e => by obtain ⟨y, a, rfl⟩ := Option.map_eq_some_iff.1 e; exact ⟨(holds ..).1 (c.fair _ y a).1, takes _ _ _ (c.fair _ y a).2⟩⟩
  let below {tI tW tV} (picker : F'.Picker R' tI tW tV) : F.Picker R tI tW tV := within (fun a => ⟨a.1, fun d keys => (a.2 d keys).map (within (φ _ d))⟩) picker
  have means {tI tW tV} (picker : F'.Picker R' tI tW tV) {value value'} (le : ∀ i d keys c l f, value' i d keys c l f ≤ value i d keys (φ i d c) l f) :
      Family.mean picker value' ≤ Family.mean (below picker) value ∧ ((∀ i d keys c l f, value i d keys (φ i d c) l f ≤ value' i d keys c l f) → Family.mean (below picker) value ≤ Family.mean picker value') := by
    unfold Family.mean; simp only [mean_eq]
    have k f := afterPick_eq (prove := prove) (verify := verify) picker.1 (fun i r d keys => (r d keys).map (within (φ i d))) (fun i d next keys first => (next d keys).elim (pure 0) fun second => do let (choice, trace) ← second.1.withTrace; pure (value' i d keys choice (first ++ trace))) (· f)
      (fun i d next keys first => (next d keys).elim (pure 0) fun second => do let (choice, trace) ← second.1.withTrace; pure (value i d keys choice (first ++ trace))) (· f) f fun i d r keys tr => by
        dsimp only; cases r d keys; · exact le_rfl
        simp only [Option.map_some, Option.elim_some, within, withTrace_map, bind_eq, pure_eq, run_bind, expect_bind, OracleAlgorithm.run, expect_pure]; exact expect_mono _ fun _ => le ..
    refine ⟨MeasureTheory.lintegral_mono fun f => (k f).1, fun ge => MeasureTheory.lintegral_mono fun f => (k f).2 fun i d r keys tr => ?_⟩
    dsimp only; cases r d keys; · exact le_rfl
    simp only [Option.map_some, Option.elim_some, within, withTrace_map, bind_eq, pure_eq, run_bind, expect_bind, OracleAlgorithm.run, expect_pure]; exact expect_mono _ fun _ => ge ..
  have real {t} i d keys (c : Choice (R' i) (F'.argument i d) t) : c.real keys = ((φ i d c).real keys).bind fun o => .pure (o.map (seen (back i) (down i d))) :=
    (real_eq (A := (F.argument i d).under keys) (inverse i) (proves i d) c.data c.watcher c.environment).trans (by simp only [watcher_under]; rfl)
  have ideal {t} i d keys (c : Choice (R' i) (F'.argument i d) t) l : c.ideal keys (fun l => simulator (up i) (down i d) (S i d l)) l = ((φ i d c).ideal keys (S i d) l).map (Option.map (seen (back i) (down i d))) := by
    have e : (simulator (prove := prove i d) (verify := verify i d) (up i) (down i d) (S i d l)).after keys l = simulator (up i) (down i d) ((S i d l).after keys l) :=
      congrArg (Simulator.mk _ _ _) (funext₃ fun _ _ _ => (PMF.map_comp ..).trans (Eq.symm (PMF.map_comp ..)))
    exact (congrArg (idealExp (R' i) _ · c.data c.watcher c.environment) e).trans (ideal_eq (inverse i) (shown i) ..)
  refine ⟨⟨⟨familyCheats (fun _ _ => id) (fun _ _ _ _ _ => rfl) (fun _ _ _ _ => id) a, familyCheats (fun _ _ => id) (fun _ _ _ _ _ => rfl) (fun _ _ _ _ => id) b, familyCheats (fun _ _ => id) (fun _ _ _ _ _ => rfl) (fun _ _ _ _ => id) c,
    familyCheats (fun _ _ => id) (fun _ _ _ _ _ => rfl) (fun _ _ _ _ => id) d⟩, familyCheats (fun i d x => (x.1, x.2.1, up i x.2.2.1, lift i d x.2.2.1 x.2.2.2)) (fun _ _ _ _ _ => by exact both_congr (lifts ..)) (fun _ _ _ _ bad ⟨d, a, b⟩ => bad ⟨d, a, (holds ..).2 b⟩) sound⟩,
    fun tI tW tV picker => ⟨(means picker fun i d keys c l f => le_of_eq (congrArg (PrCoins f · _) ?_)).1.trans (complete _ _ _ _).1, (means picker fun i d keys c l f => ?_).1.trans (complete _ _ _ _).2⟩, fun tI tW tV picker => ?_⟩
  · show openExp (((F.argument i d).under keys).proving (prove i d) (verify i d)) c.data = _
    unfold openExp; rw [withKeys_eq]; simp only [commitAll_eq]; rfl
  · rw [real, PrCoins_map]
    refine PMF.toOuterMeasure_mono _ ?_
    rintro (_ | w) ⟨⟨v, ⟨⟩, bad⟩, m⟩
    refine ⟨w, rfl, fun ok => bad (served_of (inverse i) (passes i d f) (same i) ?_ ok)⟩
    exact allAsked (A := (F.argument i d).under keys) (prove := prove i d) (verify := verify i d) m
  · have x i d keys (c : Choice (R' i) (F'.argument i d) tV) f : PrCoins f (c.real keys) (some '' c.test) = PrCoins f ((φ i d c).real keys) (some '' (φ i d c).test) := by rw [real, PrCoins_map]; exact congrArg _ (test_eq ..)
    have y i d keys (c : Choice (R' i) (F'.argument i d) tV) l : prob (c.ideal keys (fun l => simulator (up i) (down i d) (S i d l)) l) (some '' c.test) = prob ((φ i d c).ideal keys (S i d) l) (some '' (φ i d c).test) := by rw [ideal, prob_map]; exact congrArg _ (test_eq ..)
    have u := means picker (value := fun _ _ keys c _ f => PrCoins f (c.real keys) (some '' c.test)) fun i d keys c _ f => (x i d keys c f).le
    have v := means picker (value := fun i d keys c l _ => prob (c.ideal keys (S i d) l) (some '' c.test)) fun i d keys c l _ => (y i d keys c l).le
    obtain ⟨p, q⟩ := hides _ _ _ (below picker)
    exact ⟨u.1.trans (p.trans (add_le_add (v.2 fun i d keys c l _ => (y i d keys c l).ge) le_rfl)), v.1.trans (q.trans (add_le_add (u.2 fun i d keys c _ f => (x i d keys c f).ge) le_rfl))⟩
end Reading
variable {C : Claims} {D : C.OnBatches}
/-- The scheme whose provider proves each request in a batch of one. -/
def HashedBatches.alone (X : HashedBatches lam D) (spare : ∀ pp d, (X.batching pp d).Shared → (X.batching pp d).Own) : Hashed lam D.alone :=
  { X with
    argument := fun pp d => (X.batching pp d).alone
    links := fun pp d => (X.batching pp d).linksAlone (X.links pp d)
    simulator := fun pp d l => (X.batching pp d).simulatorAlone (spare pp d) (X.simulator pp d l)
    linkedSimulator := fun pp d l => (X.batching pp d).linkedSimulatorAlone (spare pp d) (X.linkedSimulator pp d l) }
/-- **A scheme that is secure with batches is secure in the notion of KL/ArchPicked**, if every proof has a shared part and an own. -/
theorem HashedBatches.IsSecure.alone {X : HashedBatches lam D} (spare) (onto : ∀ pp d π, ∃ shared own, (X.batching pp d).proof shared own = π) {Admits α β ε ζ} (secure : X.IsSecure Admits α β ε ζ) : (X.alone spare).IsSecure Admits α β ε ζ := by
  obtain ⟨⟨keys, gives, ⟨a, b⟩, c, d⟩, -⟩ := secure
  choose shared own parts using onto
  let B (i : C.Spec × C.Par) := X.batching (X.at' i); let L (i : C.Spec × C.Par) := X.links (X.at' i); let A (i : C.Spec × C.Par) := X.argument (X.at' i); let Y := X.alone spare
  have u := Reading.picked (F := X.hashed.onInputs) (prove := fun i d => (Y.onInputs.argument i d).prove) (verify := fun i d => (A i d).verify) (R' := fun i => D.alone.relation (X.at' i)) (up := fun _ => BatchOf.one) (back := fun _ b => b.head?.map (·.1)) (down := fun i d => (B i d).first (spare _ d))
    (budget' := fun i => byGroup (X.group (X.at' i)) (X.turns (X.at' i)) fun g => upTo (X.requests _ g)) (fun _ _ => rfl) (fun _ _ _ _ _ => Eq.symm ((bind_assoc ..).trans (congrArg _ (funext fun out => by obtain ⟨_ | _, _⟩ := out <;> rfl))))
    (fun i d _ vk cm _ π k => passes_one (check := fun r o => (A i d).verify vk cm r ((B i d).proof π.1 o)) k) (fun _ d _ π => (shared _ d π, [own _ d π]))
    (fun i d vk cm _ π => (congrArg _ (parts _ d π).symm).trans (eachMarked_one (fun r o => (A i d).verify vk cm r ((B i d).proof (shared _ d π) o)) ..).symm) (fun _ _ _ _ => (holds_one ..).symm) (fun _ _ _ => id) (fun _ _ _ _ => rfl)
    (budget := fun i => byGroup (X.group (X.at' i)) (X.turns (X.at' i)) fun g => upTo (X.requests _ g)) (fun _ _ _ => by simp [byGroup, upTo, List.filter_map, Function.comp_def]) ⟨a, c⟩
  refine (fun v => ⟨keys, gives, ⟨u.1, ⟨v.1.1.1, v.1.1.2, v.1.1.3, v.1.1.4⟩, v.1.2⟩, u.2, v.2⟩) <| Reading.picked (F := X.hashed.linked) (prove := fun i d => (Y.linked.argument i d).prove) (verify := fun i d => (Y.linked.argument i d).verify) (R' := fun i => (D.alone.relation (X.at' i)).withLinks) (up := fun _ => Option.map BatchOf.one)
    (back := fun _ b => b.elim (some none) (·.head?.map (some ·.1))) (down := fun i d => Sum.map id (Prod.map id ((B i d).first (spare _ d)))) (budget' := fun i => byGroup (X.group (X.at' i)) (X.turns (X.at' i)) fun g => renewing (X.most _ g) (X.requests _ g))
    (fun | _, none | _, some _ => rfl) (fun i d _ _ x => ?_) (fun i d f vk cm x π k => ?_) (fun _ d _ => Sum.map id (Prod.map id fun π => (shared _ d π, [own _ d π]))) (fun i d vk cm x π => ?_) (fun _ _ _ x => ?_) (fun _ _ x k _ e => ?_) (fun _ _ _ x => by cases x <;> rfl) (budget := fun i => byGroup (X.group (X.at' i)) (X.turns (X.at' i)) fun g => renewing (X.most _ g) (X.requests _ g)) (fun _ _ x => ?_) ⟨b, d⟩
  · cases x <;> simp only [Y, B, HashedBatches.alone, HashedBatches.hashed, Hashed.linked, Links.argument, Batching.alone, Batching.argument, Batching.links, Batching.linksAlone, Option.map_some, Option.map_none, bind_assoc, pure_bind] <;>
      exact congrArg _ (funext fun out => by obtain ⟨_ | _, _⟩ := out <;> rfl)
  · match x, π with
    | none, .inl _ | none, .inr _ | some _, .inl _ => exact k
    | some _, .inr (none, p) => exact passes_one (check := fun r o => (A i d).verify vk.2 cm r ((B i d).proof p.1 o)) k
    | some r, .inr (some l, sh, owns) =>
      match owns with
      | [o] => exact (congrArg (Passes f) (verify_one (B := B i d) (L := L i d) (group := X.group _) vk cm r (some l) sh o)).mpr k
      | [] | _ :: _ :: _ =>
        refine absurd k fun k => ?_
        simp only [Passes, PrCoins, HashedBatches.hashed, Hashed.linked, Links.argument, Batching.links, Option.map_some, BatchOf.marked, List.zipIdx, List.filter, List.map, eachMarked, run_bind, OracleAlgorithm.run, PMF.pure_bind, Bool.and_false, PMF.bind_const, prob_pure] at k
        simp at k
  · match x, π with
    | none, .inl _ | none, .inr _ | some _, .inl _ => rfl
    | some r, .inr (l, π) => exact Eq.trans (by cases l <;> rfl) ((congrArg (fun p => ((L i d).argument (X.group _)).verify vk cm (some r) (.inr (l, p))) (parts _ d π).symm).trans (verify_one ..))
  · cases x; exacts [iff_of_true nofun nofun, ⟨fun k _ e => by cases e; exact (holds_one ..).2 (k _ rfl), fun k _ e => by cases e; exact (holds_one ..).1 (k _ rfl)⟩]
  · cases x <;> cases e; exact k _ rfl
  · obtain ⟨_, _ | _⟩ := x <;> simp [byGroup, renewing, List.filter_map, Function.comp_def, ← List.map_reverse, List.takeWhile_map]
end CommitAndProve.Architecture
