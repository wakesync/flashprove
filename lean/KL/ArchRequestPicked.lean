-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/ArchRequestPicked.lean: the step of KL/ArchRequest where inputs and secrets are picked after queries to the oracle (KL/PickedNotion, PickedHides). All four properties carry at the same errors. -/
import KL.ArchRequestCore
import KL.PickedHides
noncomputable section
set_option autoImplicit false
open scoped ENNReal Classical
namespace CommitAndProve.Preprocessing
open Proof
variable {lam : ℕ}
namespace Overlay.Through
section
variable {K K' M G Rq Rq' Sh Sh' T : Type} {B : Argument lam K M G Rq} {O : Overlay B K' Rq'} (X : O.Through) {R : Relation K M G Rq Sh} {R' : Relation K' M G Rq' Sh'}
/-- After the indexer. -/
def under {k} (made : X.Made k) : Through (B := B.under k) ⟨O.ProverKey, O.VerifierKey, O.Proof, .pure (some (X.up k)), O.prove, O.verify⟩ :=
  ⟨X.keys, X.draws, X.pick, X.pack, X.unpack, X.Made, fun _ _ mem => by cases (PMF.mem_support_pure_iff ..).1 mem; exact made, rfl, X.proves, X.verifies⟩
variable {X}
def Simulates.after {S S'} (Y : X.Simulates R R' S S') (k asked) : X.Simulates R R' (S.after k asked) (Simulator.after (A := O.argument) (X.up k) S' asked) where
  state s := (s.1, Y.state s.2)
  start := by simp only [Simulator.after, Y.start, PMF.map_comp]; exact congrArg (PMF.map · _) (funext fun o => by cases o <;> rfl)
  answer s q := by simp only [Simulator.after, Y.answer, PMF.map_comp]; rfl
  prove m g x a b s := by simp only [Simulator.after, Y.prove m g x a b, PMF.map_bind, PMF.map_comp]; rfl
/-- The second pick, below. -/
def choice {budget budget'} {tag : K × Rq → T} {tag'} (C : X.Carries R R' budget budget' tag tag') {q} (c : Choice R' O.argument budget' q) : Choice R B budget q :=
  ⟨c.model, c.safeguards, X.watcher c.watcher c.environment, X.asker tag tag' c.watcher c.environment, X.back c.watcher c.environment ⁻¹' c.test, fun _ => Drawing.down_bound _ _ _ _ _ _ (c.few _), fair_asker (V := c.watcher) C c.fair⟩
theorem tested {α β} (p : PMF (Option α)) (g : α → β) (test : Set β) : prob (p.map (Option.map g)) (some '' test) = prob p (some '' (g ⁻¹' test)) :=
  (prob_map ..).trans (congrArg _ (Set.ext fun | none => by simp | some _ => by simp))
end
variable {Input : Type} {K K' M G Rq Rq' Sh Sh' T : Input → Type} {F : Family lam K M G Rq} {O : ∀ i d, Overlay (F.argument i d) (K' i) (Rq' i)} (X : ∀ i d, (O i d).Through)
variable (O) in
abbrev family : Family lam K' M G Rq' := ⟨F.Digests, F.digests, fun i d => (O i d).argument⟩
theorem expect_on {α} {p : PMF α} {u v : α → ℝ≥0∞} (h : ∀ a ∈ p.support, u a ≤ v a) : expect p u ≤ expect p v := ENNReal.tsum_le_tsum fun a => by
  by_cases z : p a = 0; · simp only [z, zero_mul, le_refl]
  exact mul_le_mul_right (h a z) _
/-- Both games pick alike, and differ after the keys. -/
theorem afterPick {Rest Rest' : Input → Type} {α α'} (f) (picker : OracleAlgorithm lam (Σ i, Rest' i)) (down : ∀ i, Rest' i → Rest i) {rest rest'} {H : Option α → ℝ≥0∞} {H' : Option α' → ℝ≥0∞} :
    let new := expect (((family O).afterPick picker rest').run f) H'; let old := expect ((F.afterPick (picker.bind fun p => .pure ⟨p.1, down _ p.2⟩) rest).run f) H
    let new' i d p k tr := expect ((rest' i d p ((X i d).up k) tr).run f) (H' ∘ some); let old' i d p k tr := expect ((rest i d (down i p) k tr).run f) (H ∘ some)
    (H' none ≤ H none → (∀ i d p k tr, (X i d).Made k → new' i d p k tr ≤ old' i d p k tr) → new ≤ old) ∧ (H none ≤ H' none → (∀ i d p k tr, (X i d).Made k → old' i d p k tr ≤ new' i d p k tr) → old ≤ new) := by
  intro new old new' old'
  have e i d : (O i d).argument.index.withTrace = _ := (congrArg OracleAlgorithm.withTrace (X i d).index).trans (withTrace_map _ _)
  have made i d k tr (mem : (some k, tr) ∈ ((F.argument i d).index.withTrace.run f).support) := (X i d).made f k (run_withTrace f (F.argument i d).index ▸ (PMF.mem_support_map_iff ..).2 ⟨_, mem, rfl⟩)
  constructor <;> intro none step <;>
    simp only [new, old, Family.afterPick, Argument.withKeysAndTrace, withTrace_map, e, bind, run_bind, OracleAlgorithm.run, PMF.bind_bind, PMF.pure_bind, expect_bind] <;>
    refine expect_mono _ fun p => expect_mono _ fun d => expect_on fun o mem => ?_ <;> obtain ⟨_ | k, tr⟩ := o <;>
    simp only [Option.map, run_bind, OracleAlgorithm.run, expect_bind, expect_pure] <;> first | exact none | exact step _ _ _ _ _ (made _ _ _ _ mem)
/-- **A cheat is one below.** -/
theorem pickedCheats {E : F.Extractor} {A A' : ∀ i, F.Digests i → Type} {judge judge' Wrong Wrong' ε} (read : ∀ i d, A' i d → Option (A i d))
    (same : ∀ f i d k, (X i d).Made k → ∀ c c' a, OracleAlgorithm.run f (judge' i d ((X i d).up k) c c' a) = OracleAlgorithm.run f ((read i d a).elim (.pure false) (judge i d k c c')))
    (wrong : ∀ i d m g a, ∀ y ∈ read i d a, Wrong' i d m g a → Wrong i d m g y) (h : F.CheatsAtMost E (Answer := A) judge Wrong ε) :
    (family O).CheatsAtMost (fun i d => ⟨(E i d).model, (E i d).safeguards⟩) (Answer := A') judge' Wrong' ε := by
  intro a b c cheater
  let down i (next : ∀ d, let A₀ := (O i d).argument; A₀.Keys → Option (Within lam b (A₀.Commitment × A₀.Commitment × Within lam c (A' i d)))) (d) (k : (F.argument i d).Keys) :
      Option (Within lam b ((F.argument i d).Commitment × (F.argument i d).Commitment × Within lam c (A i d))) := if some : Nonempty (A i d) then (next d ((X i d).up k)).map fun committer =>
    ⟨committer.1.bind fun o => .pure (o.1, o.2.1, ⟨o.2.2.1.bind fun x => .pure ((read i d x).getD some.some), queryBound_map _ _ _ o.2.2.2⟩), queryBound_map _ _ _ committer.2⟩ else none
  refine le_trans (MeasureTheory.lintegral_mono fun f => ?_) (h a b c ⟨cheater.1.bind fun p => .pure ⟨p.1, down p.1 p.2⟩, queryBound_map _ _ _ cheater.2⟩)
  simp only [PrCoins, prob_eq_expect]
  refine (afterPick X f cheater.1 down).1 le_rfl fun i d p k tr made => ?_
  have zero {P : Prop} {i x} (no : ¬P) : @ite ℝ≥0∞ (some P ∈ ({some True} : Set (Option Prop))) i 1 0 ≤ x := (if_neg fun e => no (of_eq_true (Option.some.inj e))).trans_le zero_le
  dsimp only [down]
  cases p d ((X i d).up k) with
  | none => simp only [Option.elim, pure, OracleAlgorithm.run, expect_pure, Function.comp]; exact zero not_false
  | some committer =>
    by_cases some : Nonempty (A i d)
    · simp only [dif_pos some, Option.map, Option.elim, withTrace_map, bind, pure, run_bind, OracleAlgorithm.run, PMF.bind_bind, PMF.pure_bind, expect_bind, expect_pure, Function.comp, same f i d k made]
      refine expect_mono _ fun o => expect_mono _ fun x => ?_
      obtain e | ⟨y, e⟩ := Option.eq_none_or_eq_some (read i d x) <;> rw [e]
      · simp only [OracleAlgorithm.run, expect_pure]; exact zero fun z => nomatch z.1
      · refine expect_mono _ fun yes => ?_
        split_ifs with u v; exacts [le_rfl, absurd (congrArg Option.some (eq_true ((of_eq_true (Option.some.inj u)).imp_right (wrong _ _ _ _ _ y e)))) v, zero_le, le_rfl]
    · simp only [Option.elim, bind, pure, run_bind, OracleAlgorithm.run, expect_bind, expect_pure, Function.comp, same f i d k made]
      refine le_trans (expect_mono _ fun o => (expect_mono _ fun x => ?_).trans_eq (expect_const _ 0)) ((expect_const _ 0).trans_le zero_le)
      rw [show read i d x = none from Option.eq_none_iff_forall_ne_some.2 fun y _ => some ⟨y⟩]
      simp only [OracleAlgorithm.run, expect_pure]; exact zero fun z => nomatch z.1
include X in
theorem pickedBinding {E : F.Extractor} {β} (h : F.Binding E β) : (family O).Binding (fun i d => ⟨(E i d).model, (E i d).safeguards⟩) β :=
  ⟨pickedCheats X (fun _ _ => some) (fun _ _ _ _ _ _ _ _ => rfl) (fun _ _ _ _ _ _ e => by cases e; exact id) h.1, pickedCheats X (fun _ _ => some) (fun _ _ _ _ _ _ _ _ => rfl) (fun _ _ _ _ _ _ e => by cases e; exact id) h.2,
    pickedCheats X (fun _ _ => some) (fun _ _ _ _ _ _ _ _ => rfl) (fun _ _ _ _ _ _ e => by cases e; exact id) h.3, pickedCheats X (fun _ _ => some) (fun _ _ _ _ _ _ _ _ => rfl) (fun _ _ _ _ _ _ e => by cases e; exact id) h.4⟩
variable {X} {R : ∀ i, Relation (K i) (M i) (G i) (Rq i) (Sh i)} {R' : ∀ i, Relation (K' i) (M i) (G i) (Rq' i) (Sh' i)} {budget : ∀ i, Budget (K i) (Rq i)} {budget' : ∀ i, Budget (K' i) (Rq' i)}
  {tag : ∀ i, K i × Rq i → T i} {tag' : ∀ i, K' i × Rq' i → T i} (C : ∀ i d, (X i d).Carries (R i) (R' i) (budget i) (budget' i) (tag i) (tag' i))
include C
theorem pickedSoundness {E : F.Extractor} {ε} (h : F.Soundness R E ε) : (family O).Soundness R' (fun i d => ⟨(E i d).model, (E i d).safeguards⟩) ε :=
  pickedCheats X (fun i d => (X i d).below) (fun f _ _ _ => accepts f) (fun i d m g x y e bad ⟨w, a, s, b, right⟩ => by
    obtain ⟨z, u, rfl⟩ := Option.map_eq_some_iff.1 e; exact bad ⟨w, a, s, b, (C i d).sound _ _ _ _ z u right⟩) h
def second {b c} (i) (next : ∀ d, (O i d).argument.Keys → Option (Within lam b (Choice (R' i) (O i d).argument (budget' i) c))) (d) (k : (F.argument i d).Keys) : Option (Within lam b (Choice (R i) (F.argument i d) (budget i) c)) :=
  (next d ((X i d).up k)).map fun pick => ⟨pick.1.bind fun x => .pure (choice (C i d) x), queryBound_map _ _ _ pick.2⟩
def picker {a b c} (p : (family O).Picker R' budget' a b c) : F.Picker R budget a b c := ⟨p.1.bind fun p => .pure ⟨p.1, second C p.1 p.2⟩, queryBound_map _ _ _ p.2⟩
theorem mean {a b c} (p : (family O).Picker R' budget' a b c) {value value'} :
    ((∀ i d k x tr f, (X i d).Made k → value' i d ((X i d).up k) x tr f ≤ value i d k (choice (C i d) x) tr f) → Family.mean p value' ≤ Family.mean (picker C p) value) ∧
    ((∀ i d k x tr f, (X i d).Made k → value i d k (choice (C i d) x) tr f ≤ value' i d ((X i d).up k) x tr f) → Family.mean (picker C p) value ≤ Family.mean p value') := by
  have e (q : PMF (Option (Oracle lam → ℝ≥0∞))) (f) : ∑' out, q (some out) * out f = expect q (·.elim 0 (· f)) :=
    (Option.some_injective _).tsum_eq (f := fun o => q o * o.elim 0 (· f)) fun | none, z => absurd (mul_zero _) z | some _, _ => ⟨_, rfl⟩
  constructor <;> intro step <;> refine MeasureTheory.lintegral_mono fun f => ?_ <;> simp only [e] <;> [refine (afterPick X f p.1 (second C)).1 le_rfl fun i d q k tr made => ?_; refine (afterPick X f p.1 (second C)).2 le_rfl fun i d q k tr made => ?_] <;>
    dsimp only [second] <;> cases q d ((X i d).up k) <;>
    simp only [Option.map, Option.elim, withTrace_map, bind, pure, run_bind, OracleAlgorithm.run, PMF.bind_bind, PMF.pure_bind, expect_bind, expect_pure, Function.comp, le_refl] <;> exact expect_mono _ fun o => step _ _ _ _ _ _ made
theorem pickedCompleteness {α} (h : F.Completeness R budget α) : (family O).Completeness R' budget' α := fun a b c p =>
  ⟨((mean C p).1 fun _ _ _ _ _ _ _ => le_rfl).trans (h a b c (picker C p)).1,
    ((mean C p).1 fun i d _ x _ f made => unserved (X := (X i d).under made) ⟨(C i d).1, (C i d).2, (C i d).3⟩ x.fair f).trans (h a b c (picker C p)).2⟩
theorem pickedZeroKnowledge {S : F.Simulator Sh} {S' : (family O).Simulator Sh'} (Y : ∀ i d asked, (X i d).Simulates (R i) (R' i) (S i d asked) (S' i d asked)) {ζ} (h : F.ZeroKnowledge R budget S ζ) : (family O).ZeroKnowledge R' budget' S' ζ := fun a b c p => by
  have real i d k (x : Choice (R' i) (O i d).argument (budget' i) c) f (made : (X i d).Made k) : PrCoins f (x.real ((X i d).up k)) (some '' x.test) = PrCoins f ((choice (C i d) x).real k) (some '' (choice (C i d) x).test) :=
    (congrArg (prob · _) (real_eq (X := (X i d).under made) (V := x.watcher) ⟨(C i d).1, (C i d).2, (C i d).3⟩ x.fair f).1).trans (tested ..)
  have ideal i d k (x : Choice (R' i) (O i d).argument (budget' i) c) tr : prob (x.ideal ((X i d).up k) (S' i d) tr) (some '' x.test) = prob ((choice (C i d) x).ideal k (S i d) tr) (some '' (choice (C i d) x).test) :=
    (congrArg (prob · _) (ideal_eq (V := x.watcher) (C i d) x.fair ((Y i d tr).after k tr)).1).trans (tested ..)
  obtain ⟨u, v⟩ := h a b c (picker C p)
  exact ⟨((mean C p).1 fun i d k x _ f made => (real i d k x f made).le).trans (u.trans (add_le_add ((mean C p).2 fun i d k x tr _ _ => (ideal i d k x tr).ge) le_rfl)),
    ((mean C p).1 fun i d k x tr _ _ => (ideal i d k x tr).le).trans (v.trans (add_le_add ((mean C p).2 fun i d k x _ f made => (real i d k x f made).ge) le_rfl))⟩
end Overlay.Through
open Overlay.Through Moves

/-! ## The step of KL/ArchRequest -/

namespace Family
variable {Input : Type} {Key M G Rq Sh Room Asked Group : Input → Type} (F : Family lam Key M G Rq) (X : ∀ i, Moves (Key i) (Rq i) (Room i) (Asked i)) (P : ∀ i d, RoomKeys (F.argument i d) (X i).room)
def moved : Family lam Room M G Asked := ⟨F.Digests, F.digests, fun i d => (X i).argument (P i d)⟩
variable {F X P} {R : ∀ i, Relation (Key i) (M i) (G i) (Rq i) (Sh i)} {R' : ∀ i, Relation (Room i) (M i) (G i) (Asked i) (Sh i)} (faithful : ∀ i d, (P i d).Faithful) (C : ∀ i, (X i).Carries (R i) (R' i))
  {E : F.Extractor} {α : ℝ≥0∞} {β ε : ℕ → ℕ → ℝ≥0∞} {ζ : ℕ → ℝ≥0∞}
include faithful C
/-- **Without links**, at budgets that read the room's group alone. -/
theorem moved_core (group : ∀ i, Room i → Group i) {budget budget'} (within : ∀ i, Tagged (fun y => group i ((X i).room y.1)) (group i ·.1) (budget i) (budget' i)) {S : F.Simulator Sh} :
    let F' := F.moved X P; let E' i d := (X i).extractor (P i d) (E i d)
    (F.Binding E β → F'.Binding E' β) ∧ (F.Soundness R E ε → F'.Soundness R' E' ε) ∧ (F.Completeness R budget α → F'.Completeness R' budget' α) ∧
      (F.ZeroKnowledge R budget S ζ → F'.ZeroKnowledge R' budget' (fun i d asked => (X i).simulator (P i d) (S i d asked)) ζ) :=
  have k i d := carries (faithful i d) (C i) (group i) (within i)
  ⟨pickedBinding fun i d => through (faithful i d), pickedSoundness k, pickedCompleteness k, pickedZeroKnowledge k fun i d _ => simulates (faithful i d) (C i) _⟩
variable (any : ∀ i, Asked i)
include any
/-- **With links.** -/
theorem moved_linked {L : ∀ i d, Linking (F.argument i d)} {budget budget'} (within : ∀ i, Tagged (·.2.isSome) (·.2.isSome) (budget i) (budget' i)) {S : ∀ i d, Trace lam → (L i d).Simulator (Sh i)} :
    let F₀ := F.linked L; let L' i d := (X i).linking (P i d) (L i d); let F' := (F.moved X P).linked L'; let E₀ i d := (L i d).extractor (E i d); let E' i d := (L' i d).extractor ((X i).extractor (P i d) (E i d))
    (F₀.Binding E₀ β → F'.Binding E' β) ∧ (F₀.Soundness (R · |>.withLinks) E₀ ε → F'.Soundness (R' · |>.withLinks) E' ε) ∧ (F₀.Completeness (R · |>.withLinks) budget α → F'.Completeness (R' · |>.withLinks) budget' α) ∧
      (F₀.ZeroKnowledge (R · |>.withLinks) budget (fun i d asked => (S i d asked).linked) ζ →
        F'.ZeroKnowledge (R' · |>.withLinks) budget' (fun i d asked => Linking.Simulator.linked (L := L' i d) ⟨(X i).simulator (P i d) (S i d asked).toSimulator, (S i d asked).renew⟩) ζ) :=
  have k i d := linkingCarries (L := L i d) (any i) (faithful i d) (C i) (within i)
  ⟨pickedBinding (F := F.linked L) (O := fun i d => (X i).linkingOverlay (P i d) (L i d)) fun i d => linkingThrough (L := L i d) (any i) (faithful i d), pickedSoundness (F := F.linked L) k, pickedCompleteness (F := F.linked L) k,
    pickedZeroKnowledge (F := F.linked L) k fun i d _ => linkingSimulates (any i) (faithful i d) (C i) _⟩
end Family
namespace HashedScheme
variable {C : Claims} (Y : HashedScheme lam C) {Room Asked : C.PublicParameters → Type} (R' : ∀ pp, Relation (Room pp) (C.Model pp) (C.Safeguards pp) (Asked pp) (C.Shown pp))
  (X : ∀ pp, Moves (C.Key pp) (C.Request pp) (Room pp) (Asked pp)) (P : ∀ pp d, RoomKeys (Y.argument pp d) (X pp).room)
def moved : HashedScheme lam { C with Key := Room, Request := Asked, relation := R' } :=
  { Y with argument pp d := (X pp).argument (P pp d), linking pp d := (X pp).linking (P pp d) (Y.linking pp d) }
/-- **The primitive with all picks after queries carries over**, at the same errors. -/
theorem IsSecure.moved [∀ pp, Nonempty (Asked pp)] (faithful : ∀ pp d, (P pp d).Faithful) (carries : ∀ pp, (X pp).Carries (C.relation pp) (R' pp)) {S Admits E α β ε ζ} (h : Y.IsSecure S Admits E α β ε ζ) :
    (Y.moved R' X P).IsSecure (fun pp d asked => ⟨(X pp).simulator (P pp d) (S pp d asked).toSimulator, (S pp d asked).renew⟩) Admits (fun pp d => (X pp).extractor (P pp d) (E pp d)) α β ε ζ := by
  have a := Family.moved_core (F := Y.onInputs) (X := (X <| Y.at' ·)) (P := (P <| Y.at' ·)) (E := (E <| Y.at' ·)) (α := α) (β := β) (ε := ε) (ζ := ζ) (fun _ => faithful _) (fun _ => carries _) (fun _ _ => ()) (fun i => tagged_upTo (N := Y.requests i.2))
    (S := fun _ d asked => (S _ d asked).toSimulator)
  have b := Family.moved_linked (F := Y.onInputs) (X := (X <| Y.at' ·)) (P := (P <| Y.at' ·)) (E := (E <| Y.at' ·)) (α := α) (β := β) (ε := ε) (ζ := ζ) (fun _ => faithful _) (fun _ => carries _) (fun _ => Classical.arbitrary _)
    (L := (Y.linking <| Y.at' ·)) (fun i => tagged_renewing (links := Y.links i.2) (N := Y.requests i.2) (turns := Y.turns i.2)) (S := fun _ => S _)
  refine ⟨fun spec par f => (h.givesKeys spec par f).imp fun d => .imp_right fun k admits => ⟨?_, (k admits).2.1.map (X _).room, (k admits).2.2⟩, ⟨a.1 h.isSound.1, a.2.1 h.isSound.2, b.2.1 h.isSound.3⟩,
    ⟨a.2.2.1 h.servesAndHides.1.1, a.2.2.2 h.servesAndHides.1.2⟩, b.2.2.1 h.servesAndHides.2.1, b.2.2.2 h.servesAndHides.2.2⟩
  exact ((PrCoins_map ..).trans (congrArg _ (Set.ext fun | none => ⟨fun _ => rfl, fun _ => rfl⟩ | some _ => ⟨nofun, nofun⟩))).trans (k admits).1
end HashedScheme
end CommitAndProve.Preprocessing
