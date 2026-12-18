-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/ArchPickedFrom.lean: the step from KL/PickedNotion and KL/PickedHides to KL/ArchPicked, by the renderings of KL/ArchFromKeyed. The errors stay. -/
import KL.ArchPicked
import KL.ArchFromKeyed
import KL.PickedByKeySound
noncomputable section
set_option autoImplicit false
open scoped ENNReal Classical
namespace CommitAndProve.Architecture.FromKeyed
open Preprocessing.Proof (bind_assoc pure_bind withTrace_map queryBound_map Pr_map PrCoins_map prob_map)
variable {lam : ℕ}

/-! ## At one input -/

section
variable {Key Model Safeguards Request Asked Shown : Type} {A : Preprocessing.Argument lam Key Model Safeguards Request}
variable (A) in
/-- The keys of B follow from those of A. -/
structure Keying (B : Argument lam Key (pair Model Safeguards) Asked) where
  Made : Type
  base : OracleAlgorithm lam (Option Made)
  old : Made → A.Keys
  oldIndex : A.index = base.bind fun made => .pure (made.map old)
  keys : A.Keys → B.Keys
  index : B.index = A.index.bind fun made => .pure (made.map keys)
variable {budget : Preprocessing.Budget Key Request} {T : Rest A} (P : Renders budget T)
def Renders.keying : Keying A T.argument := { P with }
def Rest.under (T : Rest A) (keys : A.Keys) (own : T.argument.Keys) : Rest (A.under keys) := { T with index := .pure (some own) }
def Renders.under (made : P.Made) : Renders budget (T.under (P.old made) (P.keys (P.old made))) :=
  { P with Made := Unit, base := .pure (some ()), old := fun _ => P.old made, oldIndex := rfl, index := rfl, prove := fun _ => P.prove made, verify := fun _ => P.verify made }
theorem idealLoop_via {blocks} {Data : Part blocks → Type} {B : Argument lam Key Data Request} {S S' : Simulator B Shown} (ψ : S.State → S'.State) (answer : ∀ st q, S'.answer (ψ st) q = (S.answer st q).map fun o => (o.1, ψ o.2))
    (prove : ∀ st x shown, S'.prove (ψ st) x shown = (S.prove st x shown).map fun o => (o.1, ψ o.2)) (shown Z) (V : AdvVerifier lam (Key × Request) (Option B.Proof)) : ∀ v st, idealLoop B S' shown Z V v (ψ st) = idealLoop B S shown Z V v st := by
  induction V with
  | halt => exact fun _ _ => rfl
  | query q k ih => intro v st; rw [idealLoop, idealLoop, answer, PMF.bind_map]; exact congrArg _ (funext fun o => ih _ _ _)
  | sample m k ih => exact fun v st => congrArg (PMF.bind _) (funext fun r => ih r _ st)
  | request k ih =>
    intro v st; rw [idealLoop, idealLoop]
    cases Z v with
    | none => rfl
    | some x => dsimp only; rw [prove, PMF.bind_map]; exact congrArg _ (funext fun o => ih _ _ _ _)
theorem Renders.after_eq (R) (S : Preprocessing.Simulator A Shown) (keys asked data V Z) :
    idealExp R T.argument ((P.simulator S).after (P.keys keys) asked) data V Z = idealExp R T.argument (P.simulator (S.after keys asked)) data V Z := by
  simp only [idealExp, Simulator.after, Renders.simulator, Preprocessing.Simulator.after, Preprocessing.Simulator.counting, PMF.bind_map, PMF.map_comp]
  refine congrArg _ (funext fun | none => rfl | some (start, st) => congrArg (PMF.map some) ?_)
  refine idealLoop_via (S := P.simulator (S.after keys asked)) (S' := (P.simulator S).after (P.keys keys) asked) (fun st => (st.2.1, st.1, st.2.2)) (fun st q => ?_) (fun st x shown => ?_) _ _ _ _ ([], asked, st)
  · simp only [Simulator.after, Renders.simulator, Preprocessing.Simulator.after, Preprocessing.Simulator.counting, PMF.map_comp]; rfl
  · obtain ⟨served, tr, st⟩ := st
    simp only [Simulator.after, Renders.simulator, Preprocessing.Simulator.after, Preprocessing.Simulator.counting]
    split; exacts [(PMF.map_comp ..).trans (Eq.symm ((PMF.map_comp ..).trans ((PMF.map_comp ..).trans rfl))), (PMF.pure_map ..).trans (Eq.symm ((PMF.pure_map ..).trans rfl))]
variable {R : Preprocessing.Relation Key Model Safeguards Request Shown} {wide : Preprocessing.Budget Key Request} (wider : ∀ served x, budget served x → wide served x) {t : ℕ} (c : Choice (relation R) T.argument t)
open Preprocessing.Proof.Counting
def Renders.back (v : A.View) : T.argument.View := P.view (Preprocessing.Proof.Counting.back (c.environment ∘ P.view) (c.watcher ∘ P.start) v)
/-- The same pick below. -/
def Renders.down : Preprocessing.Choice R A wide t := let Z := c.environment ∘ P.view; let V := c.watcher ∘ P.start
  ⟨c.data none, c.data (some 0), watcher Z V, asker Z (Preprocessing.Proof.Counting.back Z V), P.back c ⁻¹' c.test, fun _ => down_bound Z _ _ _ (c.few _),
    fun v x e => let k := fair_asker (R := R) (fun _ x e => ⟨(c.fair _ x e).1, (c.fair _ x e).2, trivial⟩) _ v x e; ⟨k.1, k.2.1, wider _ _ k.2.2⟩⟩
theorem under_eq (keys : A.Keys) (Z : (A.counting budget).Environment) (V : AdvVerifier lam (Key × Request) (Option A.Proof)) :
    (∀ u, down (A := A.under keys) (budget := budget) Z V u = down Z V u) ∧ ∀ u ss tr cs, replay (A := A.under keys) (budget := budget) Z V u ss tr cs = replay Z V u ss tr cs := by
  induction V with
  | halt => exact ⟨fun _ => rfl, fun _ _ _ _ => rfl⟩
  | query q k ih => exact ⟨fun u => congrArg (AdvVerifier.query q) (funext fun r => (ih r).1 _), fun | _, _, [], _ => rfl | _, _, e :: _, _ => (ih e.2).2 ..⟩
  | sample n k ih => exact ⟨fun u => congrArg (AdvVerifier.sample n) (funext fun r => (ih r).1 _), fun | _, _, _, [] => rfl | _, _, _, _ :: _ => (ih _).2 ..⟩
  | request k ih =>
    refine ⟨fun u => ?_, fun u ss tr cs => ?_⟩
    · erw [down, down]; cases Z u with
      | none => rfl
      | some x => exact ite_congr rfl (fun _ => congrArg AdvVerifier.request (funext₂ fun _ π => (ih ..).1 _)) fun _ => (ih ..).1 _
    · erw [replay.eq_def (A := A.under keys), replay.eq_def (A := A)]; dsimp only; cases Z u with
      | none => rfl
      | some x => cases ss; exacts [ite_congr rfl (fun _ => rfl) fun _ => (ih ..).2 .., ite_congr rfl (fun _ => (ih ..).2 ..) fun _ => (ih ..).2 ..]
theorem test_eq {α β} (g : α → β) (test : Set β) : Option.map g ⁻¹' (some '' test) = some '' (g ⁻¹' test) := Set.ext fun | none => by simp | some _ => by simp
theorem Renders.real_eq (made f) : let run := ((P.down wider c).real (P.old made)).run f
    (c.real (P.keys (P.old made))).run f = run.map (Option.map (P.back c)) ∧ ∀ w, some w ∈ run.support → Preprocessing.Served A f w → ServedOrDeclined T.argument budget f (P.back c w) := by
  have a := (P.under made).realExp_eq (c.data none) (c.data (some 0)) c.watcher c.environment
  obtain ⟨e, fits⟩ := Preprocessing.Proof.Counting.real_eq (A := A.under (P.old made)) (budget := budget) (c.environment ∘ P.view) (c.watcher ∘ P.start) (c.data none) (c.data (some 0)) f
  have w : watcher (A := A.under (P.old made)) (budget := budget) (c.environment ∘ P.view) (c.watcher ∘ P.start) = watcher (c.environment ∘ P.view) (c.watcher ∘ P.start) := funext fun _ => (under_eq (P.old made) _ _).1 _
  have b : Preprocessing.Proof.Counting.back (A := A.under (P.old made)) (budget := budget) (c.environment ∘ P.view) (c.watcher ∘ P.start) = Preprocessing.Proof.Counting.back (c.environment ∘ P.view) (c.watcher ∘ P.start) := funext fun _ => (under_eq (P.old made) _ _).2 ..
  rw [w, b] at e fits
  rw [both_eq] at a
  refine ⟨(congrArg (OracleAlgorithm.run f) a).trans ((run_bind ..).trans ((congrArg (PMF.bind · _) e).trans ((PMF.bind_map ..).trans ?_))), fun w m ok => ?_⟩
  · unfold PMF.map; congr 1; funext o; cases o <;> rfl
  obtain ⟨_, k⟩ := (P.under made).keys_old ((congrArg (_ ∈ PMF.support ·) e).mpr ((PMF.mem_support_map_iff ..).2 ⟨_, m, rfl⟩))
  exact P.servedOrDeclined ⟨made, k⟩ (counted (let z := fits w m; ⟨z.1, z.2, z.3, z.4⟩) ok)
theorem Renders.ideal_eq (S : Trace lam → Preprocessing.Simulator A Shown) (keys asked) : c.ideal (P.keys keys) (fun asked => P.simulator (S asked)) asked = ((P.down wider c).ideal keys S asked).map (Option.map (P.back c)) := by
  have a := P.idealExp_eq R ((S asked).after keys asked) (c.data none) (c.data (some 0)) c.watcher c.environment
  rw [both_eq] at a
  refine (P.after_eq ..).trans (a.trans ((congrArg (PMF.map _) (Preprocessing.Proof.Counting.ideal_eq _ _ _ _ _).1).trans ((PMF.map_comp ..).trans (congrArg (PMF.map · _) (funext fun | none => rfl | some _ => rfl)))))
end

/-! ## Over a family -/

section
variable {Input : Type} {Key Model Safeguards Request Asked Shown : Input → Type} (F : Preprocessing.Family lam Key Model Safeguards Request)
def family (B : ∀ i, F.Digests i → Argument lam (Key i) (pair (Model i) (Safeguards i)) (Asked i)) : Family lam (blocks := fun _ => 1) Key (fun i => pair (Model i) (Safeguards i)) Asked := ⟨F.Digests, F.digests, B⟩
variable {F} {B : ∀ i, F.Digests i → Argument lam (Key i) (pair (Model i) (Safeguards i)) (Asked i)} (K : ∀ i d, Keying (F.argument i d) (B i d))
section
variable {Rest Rest' : Input → Type} {α : Type} (p : OracleAlgorithm lam (Σ i, Rest i)) (f : Oracle lam)
def staged (H : ∀ i d, Rest i → (K i d).Made → Trace lam → ℝ≥0∞) : ℝ≥0∞ :=
  expect (p.withTrace.run f) fun a => expect ((F.digests a.1.1).withTrace.run f) fun d => expect ((K a.1.1 d.1).base.withTrace.run f) fun o => o.1.elim 0 fun m => H _ d.1 a.1.2 m (a.2 ++ d.2 ++ o.2)
theorem staged_mono {H H'} (le : ∀ i d r m tr, H i d r m tr ≤ H' i d r m tr) : staged K p f H ≤ staged K p f H' :=
  expect_mono _ fun _ => expect_mono _ fun _ => expect_mono _ fun | (none, _) => le_rfl | (some _, _) => le ..
theorem new_eq (X) (G : α → ℝ≥0∞) : expect (((family F B).afterPick p X).run f) (·.elim 0 G) = staged K p f fun i d r m tr => expect ((X i d r ((K i d).keys ((K i d).old m)) tr).run f) G := by
  simp only [Family.afterPick, family, Argument.withKeys, (K _ _).index, (K _ _).oldIndex, bind_eq, withTrace_map, run_bind, expect_bind, staged, OracleAlgorithm.run, expect_pure]
  refine expect_congr _ fun a => expect_congr _ fun d => expect_congr _ fun | (none, _) => expect_pure .. | (some m, _) => ?_
  simp only [Option.map_some, run_bind, expect_bind, OracleAlgorithm.run, expect_pure, Option.elim_some]
theorem old_eq (φ : ∀ i, Rest i → Rest' i) (X) (G : α → ℝ≥0∞) : expect ((F.afterPick (p.bind fun a => .pure ⟨a.1, φ _ a.2⟩) X).run f) (·.elim 0 G) = staged K p f fun i d r m tr => expect ((X i d (φ i r) ((K i d).old m) tr).run f) G := by
  simp only [Preprocessing.Family.afterPick, Preprocessing.Argument.withKeysAndTrace, (K _ _).oldIndex, bind_eq, withTrace_map, run_bind, expect_bind, staged, OracleAlgorithm.run, expect_pure]
  refine expect_congr _ fun a => expect_congr _ fun d => expect_congr _ fun | (none, _) => expect_pure .. | (some m, _) => ?_
  simp only [Option.map_some, run_bind, expect_bind, OracleAlgorithm.run, expect_pure, Option.elim_some]
theorem wins_eq (q : PMF (Option Prop)) : prob q {some True} = expect q (·.elim 0 fun won => if won then 1 else 0) :=
  (prob_eq_expect ..).trans (expect_congr _ fun | none => if_neg nofun | some won => by simp)
theorem mean_eq (q : PMF (Option (Oracle lam → ℝ≥0∞))) : ∑' out, q (some out) * out f = expect q (·.elim 0 (· f)) :=
  (Option.some_injective _).tsum_eq (f := fun o => q o * o.elim 0 (· f)) fun | none, k => absurd (mul_zero _) k | some _, _ => ⟨_, rfl⟩
end
def within {n} {α β : Type} (g : α → β) (step : Within lam n α) : Within lam n β := ⟨step.1.bind fun a => .pure (g a), queryBound_map _ _ _ step.2⟩
theorem cheats {E : F.Extractor} {E' : (family F B).Extractor} (c : ∀ i d, (B i d).Commitment → (F.argument i d).Commitment) {Answer Answer' : ∀ i, F.Digests i → Type}
    {judge : ∀ i d, (B i d).Keys → (Part 1 → (B i d).Commitment) → Answer i d → OracleAlgorithm lam Bool} {Wrong : ∀ i d, (∀ part, Option (pair (Model i) (Safeguards i) part)) → Answer i d → Prop} {judge' Wrong' ε} (g : ∀ i d, Answer i d → Answer' i d)
    (model : ∀ i d made cm, E' i d none (((K i d).keys made).1 none) cm = (E i d).model made.1.1 (c i d cm)) (block : ∀ i d made cm, E' i d (some 0) (((K i d).keys made).1 (some 0)) cm = (E i d).safeguards made.1.2 (c i d cm))
    (same : ∀ i d m cm x, judge i d ((K i d).keys ((K i d).old m)) cm x = judge' i d ((K i d).old m) (c i d (cm none)) (c i d (cm (some 0))) (g i d x))
    (wrong : ∀ i d found x, Wrong i d found x → Wrong' i d (found none) (found (some 0)) (g i d x)) (h : F.CheatsAtMost E judge' Wrong' ε) : (family F B).CheatsAtMost E' judge Wrong ε := by
  intro tI tC tP cheater
  refine le_trans (MeasureTheory.lintegral_mono fun f => ?_) (h tI tC tP (within (fun a => ⟨a.1, fun d made => (a.2 d ((K _ d).keys made)).map (within fun x => (c _ d (x.1 none), c _ d (x.1 (some 0)), within (g _ d) x.2))⟩) cheater))
  unfold PrCoins; rw [wins_eq, wins_eq, new_eq K]
  refine le_of_le_of_eq (staged_mono K _ f fun i d r m tr => ?_) (old_eq K cheater.1 f (fun i r d made => (r d ((K i d).keys made)).map (within fun x => (c _ d (x.1 none), c _ d (x.1 (some 0)), within (g _ d) x.2))) _ _).symm
  dsimp only; generalize r d ((K i d).keys ((K i d).old m)) = next
  cases next with
  | none => exact le_of_eq rfl
  | some committer =>
    simp only [Option.map_some, Option.elim_some, within, withTrace_map, bind_eq, pure_eq, run_bind, expect_bind, OracleAlgorithm.run, expect_pure, same]
    refine expect_mono _ fun a => expect_mono _ fun x => expect_mono _ fun yes => ?_
    split_ifs with u v; exacts [le_rfl, absurd ⟨u.1, by simpa only [model, block] using wrong _ _ _ _ u.2⟩ v, zero_le, le_rfl]
omit K in
theorem linkedBinding {L : ∀ i d, Preprocessing.Linking (F.argument i d)} {E : F.Extractor} {β} (h : F.Binding E β) : (F.linked L).Binding (fun i d => (L i d).extractor (E i d)) β := by
  have k {Answer : ∀ i, F.Digests i → Type} {judge Wrong} (h : F.CheatsAtMost E (Answer := Answer) (fun i d keys => judge i d keys.withCommitKeys) Wrong β) : (F.linked L).CheatsAtMost (fun i d => (L i d).extractor (E i d)) judge Wrong β := fun tI tC tP cheater => by
    refine le_of_eq_of_le (congrArg (Pr · _) ?_) (h tI tC tP (within (fun a => ⟨a.1, fun d keys => a.2 d keys.withCommitKeys⟩) cheater))
    simp only [Preprocessing.Family.afterPick, Preprocessing.Family.linked, within, withTrace_map, bind_eq, bind_assoc, pure_bind, Preprocessing.Proof.withKeysAndTrace_linked]; rfl
  exact ⟨k h.1, k h.2, k h.3, k h.4⟩
variable {R : ∀ i, Preprocessing.Relation (Key i) (Model i) (Safeguards i) (Request i) (Shown i)} {budget wide : ∀ i, Preprocessing.Budget (Key i) (Request i)} {T : ∀ i d, Rest (F.argument i d)}
  (P : ∀ i d, Renders (budget i) (T i d)) (wider : ∀ i served x, budget i served x → wide i served x)
omit K
section
variable {tI tW tV : ℕ} (picker : (family F fun i d => (T i d).argument).Picker (fun i => relation (R i)) tI tW tV)
def downPicker : F.Picker R wide tI tW tV := within (fun a => ⟨a.1, fun d made => (a.2 d ((P _ d).keys made)).map (within ((P _ d).down (wider _)))⟩) picker
theorem means {value value'} {rel : ℝ≥0∞ → ℝ≥0∞ → Prop} (le : rel = (· ≤ ·) ∨ rel = (· ≥ ·)) (k : ∀ i d m c tr f, rel (value' i d ((P i d).keys ((P i d).old m)) c tr f) (value i d ((P i d).old m) ((P i d).down (wider i) c) tr f)) :
    rel (Family.mean picker value') (Preprocessing.Family.mean (downPicker P wider picker) value) := by
  unfold Family.mean Preprocessing.Family.mean
  simp only [mean_eq, new_eq fun i d => (P i d).keying]
  have e f := old_eq (fun i d => (P i d).keying) picker.1 f (fun i r d made => (r d ((P i d).keys made)).map (within ((P i d).down (wider i))))
    (fun input digests next keys first => (next digests keys).elim (pure 0) fun second => do let (choice, trace) ← second.1.withTrace; pure (value input digests keys choice (first ++ trace))) (· f)
  rcases le with rfl | rfl
  on_goal 1 => refine MeasureTheory.lintegral_mono fun f => le_of_le_of_eq (staged_mono _ _ f fun i d r m tr => ?_) (e f).symm
  on_goal 2 => refine MeasureTheory.lintegral_mono fun f => le_of_eq_of_le (e f) (staged_mono _ _ f fun i d r m tr => ?_)
  all_goals dsimp only [Renders.keying] ; generalize r d ((P i d).keys ((P i d).old m)) = next; cases next; · exact le_of_eq rfl
  all_goals
    erw [Option.map_some]
    simp only [Option.elim_some, within, withTrace_map, bind_eq, pure_eq, run_bind, expect_bind, OracleAlgorithm.run, expect_pure]
    exact expect_mono _ fun a => k ..
end
omit wider in
include P in
/-- **A rendering at each input carries binding and soundness.** -/
theorem pickedSound {E : F.Extractor} {β ε} (bound : F.Binding E β) (sound : F.Soundness R E ε) : let F' := family F fun i d => (T i d).argument; let E' i d := (T i d).extractor (E i d)
    F'.Binding E' β ∧ F'.Soundness (fun i => relation (R i)) E' ε := by
  have model i d made (cm : (T i d).argument.Commitment) : (T i d).extractor (E i d) none (((P i d).keys made).1 none) cm = (E i d).model made.1.1 cm := by rw [(P i d).commitKeys]; rfl
  have block i d made (cm : (T i d).argument.Commitment) : (T i d).extractor (E i d) (some 0) (((P i d).keys made).1 (some 0)) cm = (E i d).safeguards made.1.2 cm := by rw [(P i d).commitKeys]; rfl
  have cheat {Answer Answer' judge Wrong judge' Wrong' ε} := @cheats _ _ _ _ _ _ _ _ _ (fun i d => (P i d).keying) E (fun i d => (T i d).extractor (E i d)) (fun _ _ => id) Answer Answer' judge Wrong judge' Wrong' ε
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · exact cheat (fun _ _ => id) model block (fun i d m cm x => by dsimp only [Renders.keying]; rw [(P i d).commitKeys]; rfl) (fun _ _ _ _ => id) bound.1
  · exact cheat (fun _ _ x => x.2) model block (fun i d m cm ⟨0, x⟩ => by dsimp only [Renders.keying]; rw [(P i d).commitKeys]; rfl) (fun _ _ _ ⟨0, _⟩ => id) bound.2
  · exact cheat (fun _ _ => id) model block (fun i d m cm x => by dsimp only [Renders.keying]; rw [(P i d).commitKeys]; rfl) (fun _ _ _ _ => id) bound.3
  · exact cheat (fun _ _ x => x.2) model block (fun i d m cm ⟨0, x⟩ => by dsimp only [Renders.keying]; rw [(P i d).commitKeys]; rfl) (fun _ _ _ ⟨0, _⟩ => id) bound.4
  · refine cheat (fun _ _ x => (x.1, (x.2.1 none, x.2.1 (some 0)), x.2.2)) model block (fun i d m cm x => (P i d).accepts ..) ?_ sound
    rintro i d found x bad ⟨m, hm, s, hs, right⟩
    exact bad ⟨both m s, fun | none => hm | some 0 => hs, right⟩
include wider in
/-- **And completeness and zero knowledge**, now for a provider that counts. -/
theorem pickedServes {S : F.Simulator Shown} {α ζ} (complete : F.Completeness R wide α) (hides : F.ZeroKnowledge R wide S ζ) : let F' := family F fun i d => (T i d).argument
    F'.Completeness (fun i => relation (R i)) budget α ∧ F'.ZeroKnowledge (fun i => relation (R i)) (fun i d asked => (P i d).simulator (S i d asked)) ζ := by
  refine ⟨fun tI tW tV picker => ⟨?_, ?_⟩, fun tI tW tV picker => ?_⟩
  · refine (means P wider picker (.inl rfl) fun i d m c tr f => le_of_eq (congrArg (PrCoins f · _) ?_)).trans (complete _ _ _ _).1
    exact (congrArg _ (both_eq c.data).symm).trans (((P i d).under m).openExp_eq ..)
  · refine (means P wider picker (.inl rfl) fun i d m c tr f => ?_).trans (complete _ _ _ _).2
    obtain ⟨e, k⟩ := (P i d).real_eq (wider i) c m f
    refine (congrArg (prob · _) e).trans_le ((prob_map ..).trans_le (Preprocessing.Proof.Counting.prob_on ?_))
    rintro (_ | w) y ⟨v, ⟨⟩, bad⟩
    exact ⟨w, rfl, fun ok => bad (k w y ok)⟩
  · have real {rel : ℝ≥0∞ → ℝ≥0∞ → Prop} (le) (refl : ∀ {a b}, a = b → rel a b) := means P wider picker (value := fun _ _ keys choice _ f => PrCoins f (choice.real keys) (some '' choice.test)) (value' := fun _ _ keys choice _ f => PrCoins f (choice.real keys) (some '' choice.test)) le
      fun i d m c tr f => refl ((congrArg (prob · _) ((P i d).real_eq (wider i) c m f).1).trans ((prob_map ..).trans (congrArg _ (test_eq ..))))
    have ideal {rel : ℝ≥0∞ → ℝ≥0∞ → Prop} (le) (refl : ∀ {a b}, a = b → rel a b) := means P wider picker (value := fun i d keys choice asked _ => prob (choice.ideal keys (S i d) asked) (some '' choice.test))
      (value' := fun i d keys choice asked _ => prob (choice.ideal keys (fun asked => (P i d).simulator (S i d asked)) asked) (some '' choice.test)) le
      fun i d m c tr f => refl ((congrArg (prob · _) ((P i d).ideal_eq (wider i) c ..)).trans ((prob_map ..).trans (congrArg _ (test_eq ..))))
    obtain ⟨a, b⟩ := hides _ _ _ (downPicker P wider picker)
    exact ⟨(real (.inl rfl) le_of_eq).trans (a.trans (add_le_add (ideal (.inr rfl) ge_of_eq) le_rfl)), (ideal (.inl rfl) le_of_eq).trans (b.trans (add_le_add (real (.inr rfl) ge_of_eq) le_rfl))⟩
end

/-! ## For all inputs, where links serve all keys -/

section
variable {C : Preprocessing.Claims} (X : Preprocessing.HashedScheme lam C) (N most turns : C.PublicParameters → ℕ) (E : X.toFamily.Extractor) (S : ∀ pp digests, Trace lam → (X.linking pp digests).Simulator (C.Shown pp))
/-- **The scheme**: one group, and a provider that counts. -/
def hashed : Hashed lam (claims C) := let own pp := count (N pp) (most pp) (turns pp)
  { Digests := X.Digests, digests := X.digests, derive := X.derive, Group _ := Unit, group _ _ := (), requests pp _ := N pp, most pp _ := most pp, turns
    argument pp d := argument (X.argument pp d) (fun _ => ()) (own pp)
    links pp d := links _ _ (X.linking pp d).byKey
    extractor pp d := extractor _ _ (E pp d)
    simulator pp d asked := (core (fun _ => ()) (fun _ => N pp) (fun _ => most pp) (turns pp)).simulator (S pp d asked).toSimulator
    linkedSimulator pp d asked := (linkedOne (X.linking pp d) (N pp) (most pp) (turns pp)).simulator (S pp d asked).linked }
variable {X N most turns E S}
theorem hashed_isSound {β ε} (sound : X.IsSound E β ε) : (hashed X N most turns E S).IsSound β ε :=
  have a := pickedSound (F := X.onInputs) (fun i _ => core (fun _ => ()) (fun _ => N (X.at' i)) (fun _ => most (X.at' i)) (turns (X.at' i))) sound.binding sound.soundness
  have b := pickedSound (F := X.onInputs.linked (X.linking <| X.at' ·)) (fun i d => linkedOne (X.linking _ d) (N (X.at' i)) (most (X.at' i)) (turns (X.at' i))) (linkedBinding sound.binding) sound.linked
  ⟨⟨a.1, a.2⟩, ⟨b.1.1, b.1.2, b.1.3, b.1.4⟩, b.2⟩
variable (told : ∀ spec par, let pp := X.derive spec par; N pp = X.requests par ∧ most pp = X.links par ∧ turns pp = X.turns par)
include told
theorem hashed_servesAndHides {α ζ} (secure : X.ServesAndHides S α ζ) : (hashed X N most turns E S).ServesAndHides α ζ := by
  obtain ⟨⟨a, b⟩, c, d⟩ := secure
  refine ⟨pickedServes (F := X.onInputs) (fun i _ => core (fun _ => ()) (fun _ => N (X.at' i)) (fun _ => most (X.at' i)) (turns (X.at' i))) (fun i served x k => ?_) a b,
    pickedServes (F := X.onInputs.linked (X.linking <| X.at' ·)) (fun i d => linkedOne (X.linking _ d) (N (X.at' i)) (most (X.at' i)) (turns (X.at' i))) (fun i served x k => ?_) c d⟩
  · simpa only [Preprocessing.upTo, upTo, decide_true, List.filter_true, (told i.1 i.2).1] using k.2
  · obtain ⟨u, v, w⟩ := told i.1 i.2
    exact ⟨w ▸ k.1, by have k := k.2; simp only [renewing, decide_true, List.filter_true, u, v] at k; exact k⟩
theorem hashed_isSecure {Admits : C.Spec → C.Par → Prop} {α β ε ζ} (some : ∀ spec par, Admits spec par → 0 < X.turns par) (secure : X.IsSecure S Admits E α β ε ζ) : (hashed X N most turns E S).IsSecure Admits α β ε ζ := by
  refine ⟨fun pp d => ⟨(core ..).namesCommitKeys, (linkedOne (X.linking pp d) ..).namesCommitKeys⟩, fun spec par f => ?_, hashed_isSound secure.isSound, hashed_servesAndHides told secure.servesAndHides⟩
  obtain ⟨digests, e, k⟩ := secure.givesKeys spec par f
  refine ⟨digests, e, fun admits => ?_⟩
  obtain ⟨x, ⟨key⟩, y⟩ := k admits
  exact ⟨(PrCoins_map f _ _ _).trans ((congrArg _ (Set.ext fun | none => ⟨fun _ => rfl, fun _ => rfl⟩ | .some _ => ⟨nofun, nofun⟩)).trans x), ⟨⟨key⟩, fun _ => ⟨key, rfl⟩⟩, (some spec par admits).trans_eq (told spec par).2.2.symm, fun _ => y.trans_eq (told spec par).1.symm⟩
end

/-! ## With links by key -/

variable {C : Preprocessing.Claims} (X : Preprocessing.HashedByKey lam C) (turns : C.PublicParameters → ℕ) (E : X.toFamily.Extractor) (S : ∀ pp digests, Trace lam → (X.linking pp digests).Simulator (C.Shown pp))
def hashedByKey : Hashed lam (claims C) := let own pp := counts (X.requests pp) (X.links pp) (turns pp)
  { X with
    most := X.links, turns
    argument pp d := argument (X.argument pp d) (X.group pp) (own pp)
    links pp d := links _ _ (X.linking pp d)
    extractor pp d := extractor _ _ (E pp d)
    simulator pp d asked := simulator _ _ _ _ (S pp d asked)
    linkedSimulator pp d asked := linkedSimulator _ _ _ _ (S pp d asked) }
variable {X turns E S}
theorem traced_byKey {Key Model Safeguards Request Group α : Type} {A : Preprocessing.Argument lam Key Model Safeguards Request} (group : Key → Group) (L : Preprocessing.LinkingByKey A Group) (rest : (L.argument group).Keys → Trace lam → OracleAlgorithm lam α) :
    (L.argument group).withKeysAndTrace rest = A.withKeysAndTrace fun keys => rest (keys.withGroups group) :=
  (congrArg (OracleAlgorithm.bind · _) (withTrace_map A.index _)).trans ((bind_assoc A.index.withTrace _ _).trans (congrArg A.index.withTrace.bind (funext fun | (none, _) => rfl | (some _, _) => rfl)))
theorem byKeyBinding {Input : Type} {Key Model Safeguards Request Group : Input → Type} {F : Preprocessing.Family lam Key Model Safeguards Request} {group} {L : ∀ i d, Preprocessing.LinkingByKey (F.argument i d) (Group i)} {E : F.Extractor} {β} (h : F.Binding E β) :
    (F.byKey group L).Binding (fun i d => (L i d).extractor (group i) (E i d)) β := by
  have k {Answer : ∀ i, F.Digests i → Type} {judge Wrong} (h : F.CheatsAtMost E (Answer := Answer) (fun i d keys => judge i d (keys.withGroups (group i))) Wrong β) : (F.byKey group L).CheatsAtMost (fun i d => (L i d).extractor (group i) (E i d)) judge Wrong β := fun tI tC tP cheater => by
    refine le_of_eq_of_le (congrArg (Pr · _) ?_) (h tI tC tP (within (fun a => ⟨a.1, fun d keys => a.2 d (keys.withGroups (group _))⟩) cheater))
    simp only [Preprocessing.Family.afterPick, Preprocessing.Family.byKey, within, withTrace_map, bind_eq, bind_assoc, pure_bind, traced_byKey]; rfl
  exact ⟨k h.1, k h.2, k h.3, k h.4⟩
theorem hashedByKey_isSound {β ε} (sound : X.IsSound E β ε) : (hashedByKey X turns E S).IsSound β ε :=
  have a := pickedSound (F := X.onInputs) (fun i _ => core (X.group _) (X.requests _) (X.links _) (turns (X.at' i))) sound.binding sound.soundness
  have b := pickedSound (F := X.onInputs.byKey _ (X.linking <| X.at' ·)) (fun i d => linked (X.group _) (X.linking _ d) (X.requests _) (X.links _) (turns (X.at' i))) (byKeyBinding sound.binding) sound.linked
  ⟨⟨a.1, a.2⟩, ⟨b.1.1, b.1.2, b.1.3, b.1.4⟩, b.2⟩
theorem hashedByKey_servesAndHides {α ζ} (told : ∀ spec par, turns (X.derive spec par) = X.turns par) (secure : X.ServesAndHides S α ζ) : (hashedByKey X turns E S).ServesAndHides α ζ :=
  ⟨pickedServes (F := X.onInputs) (fun i _ => core (X.group _) (X.requests _) (X.links _) (turns (X.at' i))) (fun i _ _ k => told i.1 i.2 ▸ k) secure.1.1 secure.1.2,
    pickedServes (F := X.onInputs.byKey _ (X.linking <| X.at' ·)) (fun i d => linked (X.group _) (X.linking _ d) (X.requests _) (X.links _) (turns (X.at' i))) (fun i _ _ k => by rw [renewing_eq, ← told i.1 i.2]; exact k) secure.2.1 secure.2.2⟩
theorem hashedByKey_isSecure {Admits : C.Spec → C.Par → Prop} {α β ε ζ} (told : ∀ spec par, turns (X.derive spec par) = X.turns par) (secure : X.IsSecure S Admits E α β ε ζ) : (hashedByKey X turns E S).IsSecure Admits α β ε ζ := by
  refine ⟨fun pp d => ⟨(core ..).namesCommitKeys, (linked _ (X.linking pp d) ..).namesCommitKeys⟩, fun spec par f => ?_, hashedByKey_isSound secure.isSound, hashedByKey_servesAndHides told secure.servesAndHides⟩
  obtain ⟨digests, e, k⟩ := secure.givesKeys spec par f
  refine ⟨digests, e, fun admits => ?_⟩
  obtain ⟨x, y, z, w⟩ := k admits
  exact ⟨(PrCoins_map f _ _ _).trans ((congrArg _ (Set.ext fun | none => ⟨fun _ => rfl, fun _ => rfl⟩ | .some _ => ⟨nofun, nofun⟩)).trans x), y, z.trans_eq (told spec par).symm, w⟩
end CommitAndProve.Architecture.FromKeyed
