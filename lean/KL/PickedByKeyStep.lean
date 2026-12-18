-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/PickedByKeyStep.lean: zero knowledge after given answers with links by key, counts, relays and tries in order; and the step to picks after queries. After KL/KeyedGByKeyCore, KeyedGCountCore, KeyedGRelay and KeyedInOrderByKey. -/
import KL.PickedByKey
import KL.PickedOnce
import KL.KeyedInOrderByKey
import KL.KeyedGRelay
import KL.KeyedGKitsWrap
noncomputable section
open scoped ENNReal Classical
namespace CommitAndProve.Preprocessing
open VerifiableInference.Given Picked Proof
section
variable {Key Model Safeguards Request Shown Group : Type} {R : Relation Key Model Safeguards Request Shown} {A : Argument 256 Key Model Safeguards Request} {budget : Budget Key Request} {l : Trace 256} {ζ : ℕ → ℝ≥0∞} {group : Key → Group}
theorem Picked.HidesAt.coreByKey {L : LinkingByKey A Group} {S : L.Simulator Shown} {N links : Group → ℕ} {turns} (k : HidesAt l R.withLinks (L.argument group) (byGroup group turns fun g => renewing (links g) (N g) turns) (S.linked group) ζ) :
    HidesAt l R A (byGroup group turns fun g => Preprocessing.upTo (N g)) S.toSimulator ζ := fun m s t V Z fair bound E => by
  have := k m s t (ByKey.upStart group L V) _ (ByKey.fair_up group L fair) (fun _ => ByKey.upWatcher_queryBound group L _ t (bound _)) (Option.map (ByKey.upView group L) '' E)
  simpa only [ByKey.idealExp_up, ByKey.realExp_up, PrCoins_map, prob_map, (Option.map_injective (ByKey.upView_injective group L)).preimage_image] using this
open Counting in
theorem Picked.HidesAt.counting {S : Simulator A Shown} (k : HidesAt l R A budget S ζ) : HidesAt l R (A.counting budget) anyNumber (S.counting budget) ζ := fun m s t V Z fair bound => by
  rw [(ideal_eq (R := R) Z V S m s).1]
  exact Under.map _ (fun f => (real_eq Z V m s f).1) (k m s t (watcher Z V) _ (fair_asker fair (back Z V)) fun _ => down_bound Z _ _ _ (bound _))
theorem Picked.HidesAt.relays {B' : Argument 256 Key Model Safeguards Request} {X : Relays A B'} (runs : ∀ f, ∃ names, X.Runs f names) {S S'} (T : X.Simulates S S') (h : HidesAt l R A budget S ζ) : HidesAt l R B' budget S' ζ := fun m s t V Z fair bound => by
  rw [Relays.ideal_eq T]
  exact Under.map _ (fun f => let ⟨_, k⟩ := runs f; (Relays.real_eq k).1) (h m s _ (X.watcher V) _ (Relays.fair_back (X := X) fair) fun _ => Relays.down_bound _ _ _ (bound _))
open Try.ByKey in
open Try (seen down_bound pick Good claimed) in
theorem Picked.HidesAt.inOrder {kept} {X : NamedByKey 256 Key Model Safeguards Request Unit Group} {R R' : Relation Key Model Safeguards Request Unit} (T : Try (R.showing kept) X.argument) {tried} {N links : Group → ℕ} {turns} (stays : ∀ key, group (tried key) = group key) {S : X.linking.Simulator Unit}
    (hidden : HidesAt l R'.withLinks (X.linking.argument group) (byGroup group turns fun g => renewing (links g) (N g) turns) (S.linked group) ζ) (asked : Key → Key × Bool) (kin : ∀ key, group (asked key).1 = group key)
    (runs : ∀ key model guard request, R.holds key model guard request → R.takes key request → let bit := kept key model guard request; let ran := ranAt tried key bit
      (R'.holds ran model guard request ∧ R'.takes ran request) ∧ asked ran = (key, bit)) :
    HidesAt l (R.showing kept).withLinks ((X.inOrder T tried).linking.argument group) (byGroup group turns fun g => renewing (links g) (N g) turns) ((T.simulatorByKey tried S).linked group) ζ := by
  obtain ⟨A, L, E, _⟩ := X
  have fair {m s Z} (k : Fair (R.showing kept).withLinks ((T.byKey tried L).argument group) (byGroup group turns fun g => renewing (links g) (N g) turns) m s Z) :
      (∀ v x, Z v = some x → Good (R.showing kept) tried asked m s x) ∧ Fair R'.withLinks (L.argument group) (byGroup group turns fun g => renewing (links g) (N g) turns) m s (asker asked m s Z) := by
    refine ⟨fun v x e r y => ⟨⟨(k v x e).1 r y, (k v x e).2.1 r y⟩, (runs _ _ _ _ ((k v x e).1 r y) ((k v x e).2.1 r y)).2⟩, fun v _ e => ?_⟩
    obtain ⟨⟨key, request⟩, u, rfl⟩ := Option.map_eq_some_iff.1 e; obtain ⟨a, b, c⟩ := k _ _ u
    refine ⟨by rintro r ⟨⟩; exact (runs _ _ _ _ (a r rfl) (b r rfl)).1.1, by rintro r ⟨⟩; exact (runs _ _ _ _ (a r rfl) (b r rfl)).1.2, ?_⟩
    have u (y : (Key × Option Request) × (L.argument group).Proof) : group (y.1.2.elim y.1.1 fun _ => (asked y.1.1).1) = group y.1.1 := by cases y.1.2; exacts [rfl, kin _]
    have w : group (request.elim key fun r => ranAt tried key ((R.showing kept).shown key m s r)) = group key := by cases request; exacts [rfl, ran_group stays ..]
    simp only [byGroup, List.filter_map, List.map_map, u, w, renewing, seen, Try.ByKey.back, pick, List.length_map, List.countP_map, ← List.map_reverse, List.takeWhile_map, Function.comp_def] at c ⊢; exact c
  intro m s t V Z k bound
  erw [ideal_eq stays (fair k).1 R' S]
  exact Under.map _ (fun f => (real_eq (V := V) stays (fair k).1 f).1) (hidden m s t (watcher asked V) _ (fair k).2 fun _ => down_bound _ _ _ (bound _))
/-- NamedByKey, with a simulator for each list of earlier queries. -/
def NamedByKey.simulatorIf {Passes : Prop} {keyed : Passes → NamedByKey 256 Key Model Safeguards Request Shown Group} (S : ∀ passes, (keyed passes).linking.Simulator Shown) : (NamedByKey.ifPasses Passes keyed).linking.Simulator Shown :=
  if passes : Passes then cast (by rw [NamedByKey.ifPasses, dif_pos passes]) (S passes) else (NamedByKey.ifPasses Passes keyed).simulator
theorem NamedByKey.ifPasses_cases {Passes : Prop} {keyed : Passes → NamedByKey 256 Key Model Safeguards Request Shown Group} {S : ∀ passes, (keyed passes).linking.Simulator Shown} (P : ∀ X : NamedByKey 256 Key Model Safeguards Request Shown Group, X.linking.Simulator Shown → Prop)
    (yes : ∀ passes, P _ (S passes)) (no : P .refusing NamedByKey.refusing.simulator) : P _ (NamedByKey.simulatorIf S) := by
  have move {X Y : NamedByKey 256 Key Model Safeguards Request Shown Group} (e : X = Y) {a b} (u : a ≍ b) (k : P X a) : P Y b := by cases e; cases u; exact k
  by_cases passes : Passes
  · exact move (dif_pos passes).symm ((heq_of_eq (dif_pos passes : NamedByKey.simulatorIf S = _)).trans (cast_heq ..)).symm (yes passes)
  · exact move (dif_neg passes).symm ((heq_of_eq (dif_neg passes : NamedByKey.simulatorIf S = _)).trans (by rw [NamedByKey.ifPasses, dif_neg passes])).symm no
end
open Counting in
theorem Family.servesAndHides {Input : Type} {Key Model Safeguards Request Shown : Input → Type} {F : Family 256 Key Model Safeguards Request} {R budget n most} (brief : F.Brief n) {S : F.Simulator Shown} {ε ζ c : ℝ≥0∞} (small : ε + c * (1 / 2 ^ 250) ≤ ζ)
    (complete : ∀ i x, Preprocessing.Completeness (R i) (F.argument i x) (budget i) 0)
    (each : ∀ i x l, l.length ≤ most + 2 * n → HidesAt l (R i) (F.argument i x) (budget i) (S i x l) fun t => if t ≤ most then ε + c * stuckAt l else 1) : F.ServesAndHides R budget S 0 fun t => if t ≤ most then ζ else 1 := by
  have b : (F.counting budget).Brief n := fun i => ⟨(brief i).1, fun x => Coinless.map ((brief i).2 x) _⟩
  refine ⟨Family.completeness brief complete, picked brief small each, fun _ _ _ picker => ⟨Family.opens b picker fun i x m s => (congrArg (Pr · _) (openExp_eq m s)).trans_le ((complete i x).opens m s), Family.never b picker fun i x _ c _ f y => ?_⟩,
    picked b small fun i x l le => HidesAt.counting (each i x l le)⟩
  refine (congrArg (prob · _) (real_under y ..)).trans_le (le_trans ?_ ((complete i x).serves _ _ (watcher c.environment c.watcher) _ (fair_asker c.fair (back c.environment c.watcher)) f))
  obtain ⟨e, k⟩ := real_eq (A := F.argument i x) c.environment c.watcher c.model c.safeguards f
  refine (congrArg (prob · _) e).trans_le ((prob_map ..).trans_le (prob_on ?_))
  rintro (_ | w) m ⟨v, ⟨⟩, bad⟩
  exact ⟨w, rfl, fun ok => bad (counted (k w m) ok)⟩
/-- **All picks after queries, with links by key.** -/
theorem HashedByKey.servesAndHides {C : Claims} {X : HashedByKey 256 C} {S n most} {ε ζ c : ℝ≥0∞} (digests : ∀ pp, (X.digests pp).QueryBound n) (small : ε + c * (1 / 2 ^ 250) ≤ ζ)
    (each : ∀ spec par d, let pp := X.derive spec par; let L := (X.linking pp d).argument (X.group pp); let budget := byGroup (X.group pp) (X.turns par) fun g => renewing (X.links pp g) (X.requests pp g) (X.turns par)
      Coinless n (X.argument pp d).index ∧ (Completeness (C.relation pp) (X.argument pp d) (byGroup (X.group pp) (X.turns par) fun g => upTo (X.requests pp g)) 0 ∧ Completeness (C.relation pp).withLinks L budget 0) ∧ ∀ l, l.length ≤ most + 2 * n →
        HidesAt l (C.relation pp).withLinks L budget ((S pp d l).linked (X.group pp)) fun t => if t ≤ most then ε + c * stuckAt l else 1) : X.ServesAndHides S 0 fun t => if t ≤ most then ζ else 1 :=
  ⟨Family.servesAndHides (F := X.onInputs) (fun i => ⟨digests _, fun d => (each i.1 i.2 d).1⟩) small (fun i d => (each i.1 i.2 d).2.1.1) fun i d l le => HidesAt.coreByKey ((each i.1 i.2 d).2.2 l le),
    Family.servesAndHides (F := X.onInputs.byKey _ _) (fun i => ⟨digests _, fun d => (each i.1 i.2 d).1.map _⟩) small (fun i d => (each i.1 i.2 d).2.1.2) fun i d l le => (each i.1 i.2 d).2.2 l le⟩
end CommitAndProve.Preprocessing
namespace KL.Keyed.CommitKeys.ByKey
open FlashProve FlashProve.Compiler VerifiableInference Counted Given CommitAndProve.Preprocessing CommitAndProve.Preprocessing.Picked Indexed.Proof
theorem hidesAt {Key Model Safeguards Request Shown Group : Type} {A : Argument 256 Key Model Safeguards Request} {L : Linking A} {O : CommitKeys L} {M : LinkingByKey A Group} {check} {group : Key → Group} {R : Relation Key Model Safeguards (Option Request) (Option Shown)} {budget l}
    (steady : ∀ f, ∃ names, A.index.run f = .pure (some names)) {first each : ℕ} (short : FewAlg O.index first fun made => (∀ c π, FewAlg (O.pasteModel made.1 c π) each Any) ∧ ∀ c π, FewAlg (O.pasteSafeguards made.2 c π) each Any)
    {S : M.Simulator Shown} {ζ} (below : HidesAt l R (M.argument group) budget (S.linked group) ζ) : HidesAt l R ((O.byKey M check).argument group) budget ((O.simulatorByKey check S).linked group) fun t => ζ (t + (first + 2 * each)) + stuckAt l := by
  refine HidesAt.lifts (X := lifts O M check group plainly) (fun f e => let ⟨_, k⟩ := steady f; ⟨_, _, runs e.symm k⟩) (fun start => few_of (Q := Any) ?_) (simulates S) below
  simp only [lifts, plainly_eq]
  exact FewAlg.bind (P := Any) (FewAlg.bind short (fun _ k => FewAlg.bind (k.1 ..) (fun _ _ => FewAlg.bind (k.2 ..) (fun _ _ => trivial) (by omega)) (by omega)) le_self_add) (fun _ _ => trivial) le_rfl
end KL.Keyed.CommitKeys.ByKey
