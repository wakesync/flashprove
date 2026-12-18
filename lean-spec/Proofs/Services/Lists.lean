-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import KL.FinalSpecShown
import Proofs.Services.Base

/-! Beside their names, instances hold nothing beyond the lists of the key, and scores and bits tell little. -/

noncomputable section
open scoped ENNReal Classical
namespace TwoParty
open KL KL.Klv KL.Paths KL.Final FlashProve FlashProve.Compiler VerifiableInference
open StatementLanguage (Learned Statement)
open Statements (StatefulProver AnsweringSimulator InstanceView InstanceVerifier)
/-- **What a word tells of a batch** that is asked for at some places and proved at others, under these files. -/
def wordTells {Places : Type} (asked ran : Places) (own : List (ClientRequest × Option Revealed)) (files : PublicFiles) (places : files.Places) (weights : files.Weights) (safeguard : files.Safeguard)
    (score : ClientRequest → Option ℕ) (requests : List ClientRequest) : Learned → Told Places
  | .ownRequests => .requests (own.map (·.1)) | .ownScores => .scores (own.map (·.2.bind (·.score))) | .orderInBatch => .numbers (own.map (·.2.elim 0 (·.number))) | .ownBits => .scores (own.map (·.2.bind (·.bits)))
  | .otherLengthClasses => .places asked | .mode => .places ran
  | word => .ofVerdicts files.further ((List.range files.schedules.slots).map (files.wholeVerdict places weights safeguard (requests.map fun member => ((score member).getD 0 :: member.prompt, member.output)))) word
/-- If two batches tell the same by the first list, their turns are equal instances but for the name. If they also do by the second list, so are their slots. -/
def ListsFix {I : Interface} {D Places : Type} (claims claims' : Claims I D) (mode : Places → I.Mode) (tells tells' : Places → List (ClientRequest × Bool) → Learned → Told Places) (statement : Statement) : Prop :=
  ∀ asked members asked' members', (∀ word ∈ statement.clientLearns, tells asked members word = tells' asked' members' word) → let requests := members.map (·.1); let requests' := members'.map (·.1)
    (asked = asked' ∧ claims.declared (mode asked) requests = claims'.declared (mode asked') requests' ∧ claims.values.own (mode asked) members = claims'.values.own (mode asked') members') ∧
    ((∀ word ∈ statement.bitsShown, tells asked members word = tells' asked' members' word) → claims.bits (mode asked) requests = claims'.bits (mode asked') requests')
variable {setup : Setup} {kinds} {rooms : Rooms kinds}
def OneSetup.tells (provider : Provider setup) (safeguard weights) (places : setup.Places) (members : List (ClientRequest × Bool)) :=
  wordTells places places ((OneSetup.claims provider safeguard weights).values.own places members) setup places weights safeguard (provider.score weights) (members.map (·.1))
def OneSet.tells (provider : rooms.Provider) (safeguard weights) (asked : rooms.Places) (members : List (ClientRequest × Bool)) := let ran := provider.pick weights safeguard asked (members.map (·.1))
  wordTells asked ran ((OneSet.claims provider safeguard weights).values.own (some asked) members) (rooms.setup ran.1) ran.2 (weights.at ran.1) (safeguard.at ran.1) (provider.score weights ran.1) (members.map (·.1))

namespace Carry
def Plain (own : List (ClientRequest × Option Revealed)) : Prop := ∀ x ∈ own, ∃ c, x.2 = some c ∧ c.served = c.score.isSome
theorem ownEq : ∀ {a b : List (ClientRequest × Option Revealed)}, Plain a → Plain b → a.map (·.1) = b.map (·.1) → a.map (·.2.bind (·.score)) = b.map (·.2.bind (·.score)) →
    a.map (·.2.elim 0 (·.number)) = b.map (·.2.elim 0 (·.number)) → a.map (·.2.bind (·.bits)) = b.map (·.2.bind (·.bits)) → a = b
  | [], [], _, _, _, _, _, _ => rfl
  | (_, _) :: _, (_, _) :: _, p, q, u, v, y, z => by
    obtain ⟨⟨_, _, _, _⟩, ⟨⟩, e⟩ := p _ (.head _); obtain ⟨⟨_, _, _, _⟩, ⟨⟩, f⟩ := q _ (.head _); dsimp only at e f; subst e f
    have := ownEq (fun x m => p x (.tail _ m)) (fun x m => q x (.tail _ m)) (List.cons.inj u).2 (List.cons.inj v).2 (List.cons.inj y).2 (List.cons.inj z).2
    cases (List.cons.inj u).1; cases (List.cons.inj v).1; cases (List.cons.inj y).1; cases (List.cons.inj z).1; rw [this]
theorem plain {I : Interface} {D} {claims : Claims I D} {m members files places w s score l} (e : claims.batch m (members.map (·.1)) = some (graded files places w s score l) := by rfl) : Plain (claims.values.own m members) := fun x u => by
  obtain ⟨y, -, rfl⟩ := List.mem_map.1 u; exact ⟨_, congrArg (Option.map _) e, rfl⟩
theorem bitsEq {files : PublicFiles} {m w s score l w' s' score' l'} (e : ((List.range files.schedules.slots).map (files.wholeVerdict m w s (l.map fun r => ((score r).getD 0 :: r.prompt, r.output)))).map files.shown =
    ((List.range files.schedules.slots).map (files.wholeVerdict m w' s' (l'.map fun r => ((score' r).getD 0 :: r.prompt, r.output)))).map files.shown) : (graded files m w s score l).bits = (graded files m w' s' score' l').bits := by
  simp only [List.map_map, List.map_inj_left, List.mem_range, Function.comp] at e
  exact funext fun i => ite_congr rfl (fun lt => congrArg (some <| ite _ 0 ·) (e i lt)) fun _ => rfl
section
variable {ι K X Y : Type}
def mass {β : Type} (I : Finset ι) (a : ι → PMF β) (g : β → ι) : ℝ≥0∞ := ∑ i ∈ I, (a i).toOuterMeasure {y | g y = i}
theorem mass_pure {β} (I : Finset ι) (y : β) (g) : mass I (fun _ => .pure y) g ≤ 1 := by
  simp only [mass, PMF.toOuterMeasure_pure_apply, Set.mem_setOf_eq, Finset.sum_ite_eq]; split <;> simp
theorem mass_bind {α β : Type} {I : Finset ι} (a : PMF α) {f : ι → α → PMF β} {g B} (le : ∀ x, mass I (f · x) g ≤ B) : mass I (fun i => a.bind (f i)) g ≤ B := by
  simp only [mass, PMF.toOuterMeasure_bind_apply] at *
  rw [← Summable.tsum_finsetSum fun _ _ => ENNReal.summable]
  simp only [← Finset.mul_sum]
  refine (ENNReal.tsum_le_tsum fun x => mul_le_mul' le_rfl (le x)).trans_eq ?_
  rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
theorem mass_steps {State : Type} {W : ι → Type} {draw answer} {prove : State → X → PMF (Y × State)} {Z : ∀ i, InstanceView K X Y → Option (X × W i)} {m : ℕ} (pos : 1 ≤ m)
    (few : ∀ v, ∃ T : Finset (Option X), T.card ≤ m ∧ ∀ i, (Z i v).map (·.1) ∈ T) (g) (V : InstanceVerifier X Y) : ∀ (I : Finset ι) k v s, mass I (fun i => V.steps draw answer (fun s x _ => prove s x) (Z i) k v s) g ≤ m ^ k := by
  have one k : (1 : ℝ≥0∞) ≤ m ^ k := one_le_pow₀ (by exact_mod_cast pos)
  induction V with
  | stop => exact fun I k v s => (mass_pure ..).trans (one k)
  | query q next ih => exact fun I k v s => mass_bind _ fun x => ih ..
  | sample b next ih => exact fun I k v s => mass_bind _ fun x => ih ..
  | requestProof next ih =>
    rintro I (_ | k) v s; · exact (mass_pure ..).trans (one 0)
    obtain ⟨T, card, all⟩ := few v
    rw [mass, ← Finset.sum_fiberwise_of_maps_to (g := fun i => (Z i v).map (·.1)) fun i _ => all i]
    refine (Finset.sum_le_card_nsmul _ _ ((m : ℝ≥0∞) ^ k) fun o _ => ?_).trans (by rw [nsmul_eq_mul, pow_succ']; gcongr)
    obtain _ | x := o
    · refine le_trans (le_of_eq (Finset.sum_congr rfl fun i mem => ?_)) ((mass_pure _ v g).trans (one k))
      simp only [InstanceVerifier.steps, Option.map_eq_none_iff.1 (Finset.mem_filter.1 mem).2]; rfl
    · refine le_trans (le_of_eq (Finset.sum_congr rfl fun i mem => ?_)) (mass_bind (prove s x) fun y => ih x y.1 _ k { v with proofs := v.proofs ++ [(x, y.1)] } y.2)
      obtain ⟨⟨_, u⟩, e, rfl⟩ := Option.map_eq_some_iff.1 (Finset.mem_filter.1 mem).2
      simp only [InstanceVerifier.steps, e]; rfl
theorem guesses [Fintype ι] {Z : ι → StatefulProver Unit K X Y} {S q ε k n V} {m : ℕ} (hides : ∀ i, HidesAhead (Z i) S q ε) (z : ∀ i, (Z i).Session q k) (same : ∀ i, (z i).proofs = n ∧ (z i).verifier = V) (pos : 1 ≤ m)
    (few : ∀ v, ∃ T : Finset (Option X), T.card ≤ m ∧ ∀ i, ((z i).environment v).map (·.1) ∈ T) (g : _ → ι) : ∑ i, Statements.Prob ((z i).real ()) {v | g v = i} ≤ m ^ n + Fintype.card ι * ε := by
  refine (Finset.sum_le_sum fun i _ => tsub_le_iff_left.1 (max_le_iff.1 (iSup_le_iff.1 (hides i k (z i)).1 {v | g v = i})).1).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
  simp only [(same _).1, (same _).2]
  exact add_le_add (mass_bind S.start fun y => mass_steps pos few g ..) le_rfl
end
end Carry
open Carry
variable [Lifetime] (N : Type)
namespace OneSetup
variable (formed : setup.FormedOnce) (provider : Provider setup)
include formed
/-- **Scores and own bits tell little.** One verifier meets one of several providers, on the same turns, each with at most k own requests, and no slot is called. If the shown bits have so many values, its guess beats a blind one by at most this factor, but for the error. -/
theorem scoresAndBitsTellLittle {budget : LinkBudget} (renews : provider.Renews budget) {W : Type} [Fintype W] (secret : W → setup.Weights) (safeguard : W → setup.Safeguard) (endTokens : W → _)
    (routine : ∀ i, Routine setup provider.plans (safeguard i) (secret i)) (k values : ℕ) : let one i : Provider setup := { provider with endTokens := endTokens i }; let claims i := claimsWithLinks (one i) (safeguard i) (secret i)
    (∀ i asked requests slot, ∀ bits ∈ (claims i).bits asked requests slot, bits < values) →
    ∀ most (session : ∀ i, (prover ((one i).onceServiceWithLinks (routine i) budget).handsBitsInTurns { provider.limitsWithLinks with parts := 0 } (claims i).values N).Session (2 ^ 64) most) turns verifier
      (members : N → List (ClientRequest × Bool)) (next : _ → Option (N × Option setup.Places)), (∀ name, (members name).countP (·.2) ≤ k) →
      (∀ i, ((session i).proofs = turns ∧ (session i).verifier = verifier) ∧ (session i).secrets = members ∧ ∀ view, ((session i).environment view).bind (·.1.named) = next view) → ∀ guess : _ → W,
      ∑ i, Statements.Prob ((session i).real ()) {view | guess view = i} ≤ (((43 * (values + 1)) ^ k : ℕ) : ℝ≥0∞) ^ turns + Fintype.card W * (keyedHidingErrorWithLinks setup + Lifetime.turns / 2 ^ 166) := by
  intro P claims small most z n V members next few same guess
  have hides i : HidesBy _ { provider.limitsWithLinks with parts := 0 } (claims i) _ _ := hidesBy (N := N) (count := Lifetime.turns) (S := provider.bitsSimulatorWithLinks formed budget)
    (fun run => ((Once.servesWithBits formed provider (P i) rfl _ _ (routine i)).2 budget renews).2 ⟨run.scheduler, run.adversary, run.batchCount, run.fits, fun c p => (run.bounded c p).mono le_rfl (Nat.zero_le _), run.few⟩) tellsLinked
  refine guesses (fun i => (hides i).1) z (fun i => (same i).1) (Nat.one_le_pow _ _ (by omega)) (fun v => ?_) guess
  have form i : ((z i).environment v).map (·.1) = (next v).map fun x => .turn x.1 x.2 () ((claims i).values.own x.2 (members x.1)) := by
    rw [← (same i).2.2 v]; rcases e : (z i).environment v with _ | ⟨x, u⟩; · rfl
    have f := (z i).fair _ _ _ e; rw [(same i).2.1] at f
    obtain _ | _ := x; exacts [by obtain ⟨-, -, -, rfl⟩ := f; rfl, absurd f.1 (Nat.not_lt_zero _)]
  simp only [form]
  obtain _ | ⟨name, m⟩ := next v; · exact ⟨{none}, Nat.one_le_pow _ _ (by omega), fun _ => Finset.mem_singleton_self _⟩
  let read {n} (x : Fin (n + 1)) : Option ℕ := if x.val < n then some x.val else none
  have reads {n} (y : Option ℕ) (h : ∀ c ∈ y, c < n) : ∃ x : Fin (n + 1), read x = y := by
    cases y; exacts [⟨.last n, if_neg (lt_irrefl _)⟩, ⟨⟨_, (h _ rfl).trans (Nat.lt_succ_self _)⟩, if_pos (h _ rfl)⟩]
  let l := (members name).zipIdx.filter (·.1.2)
  refine ⟨Finset.univ.image fun f : Fin l.length → Fin (42 + 1) × Fin (values + 1) => some (.turn name m () (List.ofFn fun j => (l[j].1.1, m.map fun _ => ⟨l[j].2, read (f j).1, (read (f j).1).isSome, read (f j).2⟩))), Finset.card_image_le.trans ?_, fun i => ?_⟩
  · simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_prod, Fintype.card_fin]
    refine Nat.pow_le_pow_right (by omega) (le_of_eq_of_le ?_ (few name))
    rw [← List.countP_eq_length_filter]; exact (List.countP_map (f := Prod.fst) (p := Prod.snd) (l := (members name).zipIdx)).symm.trans (by rw [List.zipIdx_map_fst])
  choose f hf using fun r => reads ((P i).score (secret i) r) fun c e => (by simpa using List.mem_rotate.1 (List.mem_of_find?_eq_some e) : c < 42)
  choose g hg using fun x : (ClientRequest × Bool) × ℕ => reads (if ((P i).score (secret i) x.1.1).isSome then (claims i).bits m ((members name).map (·.1)) x.2 else none) fun c e => small i _ _ _ c (Option.ite_none_right_eq_some.1 e).2
  refine Finset.mem_image.2 ⟨fun j => (f l[j].1.1, g l[j]), Finset.mem_univ _, congrArg (some <| Call.turn (I := (keyedTurns setup.Places).withBits SlotOpening) name m () ·) (List.ext_getElem (List.length_ofFn.trans (List.length_map _).symm) fun j _ _ => ?_)⟩
  simp only [List.getElem_ofFn, hf, hg, Values.own, List.getElem_map]; cases m <;> rfl
/-- **Nothing is revealed beyond the lists** that follow from spec and parameters: they fix the instances but for their names, and at equal instances providers look alike. -/
theorem listsAreComplete {safeguard weights} (routine : Routine setup provider.plans safeguard weights) {pin texts text tokens} (read : setup.Read pin texts (some text) tokens)
    (inputs : Dsl.Inputs) (tie : inputs.Ties setup.schedules setup.layout text) :
    ∃ statement : Statement, statement.clientLearns = inputs.clientLearns ∧ statement.bitsShown = inputs.slotsShow ∧
    ∀ other : Provider setup, other.plans = provider.plans → ∀ safeguard' weights' (routine' : Routine setup other.plans safeguard' weights'),
    let words := tells provider safeguard weights; let words' := tells other safeguard' weights'
    (let error := keyedHidingError setup + 1 / 2 ^ 151; let one := claims provider safeguard weights; let two := claims other safeguard' weights'
      ListsFix one two id words words' statement ∧ Alike (provider.onceService routine).handsBits (other.onceService routine').handsBits provider.limits one two N (error + error)) ∧
    let error := keyedHidingErrorWithLinks setup + Lifetime.turns / 2 ^ 166; let one := claimsWithLinks provider safeguard weights; let two := claimsWithLinks other safeguard' weights'
    ListsFix one two some words words' statement ∧ ∀ budget, provider.Renews budget →
      Alike (provider.onceServiceWithLinks routine budget).handsBitsInTurns (other.onceServiceWithLinks routine' budget).handsBitsInTurns provider.limitsWithLinks one two N (error + error) := by
  obtain ⟨told, alike⟩ := Dsl.Inputs.lists tie.whole; obtain ⟨S, s, c, u⟩ := Final.Proof.lists read; have listed := (Entry.tellsOwnBits_iff s.2).1 (s.1 ▸ told)
  refine ⟨S, (alike S s.1 s.2).1, (alike S s.1 s.2).2, fun other e g w r' => ?_⟩
  have fix : ListsFix (claims provider safeguard weights) (claims other g w) id (tells provider safeguard weights) (tells other g w) S := fun m l m' l' h => by
    have bits := Told.scores.inj (h _ listed); replace h x m := h x (c m)
    obtain rfl : m = m' := by
      by_cases y : setup.shared → setup.schedules.spans = 0; · exact Final.Proof.onePlace y ..
      obtain ⟨y, n⟩ := Classical.not_imp.1 y; rw [read.kind] at y
      exact Told.places.inj (h .otherLengthClasses (List.mem_append_left _ (List.mem_append_right _ (by rw [if_neg (by simp_all)]; exact .head _))))
    exact ⟨⟨rfl, rfl, ownEq plain plain (Told.requests.inj (h .ownRequests (.head _))) (Told.scores.inj (h .ownScores (.tail _ (.head _)))) (Told.numbers.inj (h .orderInBatch (by simp [Says.stated, Says.learnt]))) bits⟩,
      fun h => bitsEq (Final.Proof.sameShown u fun x m k => by have := h x m; cases x <;> first | exact this | cases k)⟩
  have a := Once.servesWithBits formed provider provider rfl _ _ routine; have b := Once.servesWithBits formed provider other e.symm _ _ r'
  have same : other.limits = provider.limits := by simp only [Provider.limits, Provider.batchLimit, e]
  refine ⟨⟨fix, (hidesBy a.1.2 tellsSetup).alike (hidesBy (same ▸ b.1.2) tellsSetup)⟩, fix, fun n r => (hidesBy (a.2 n r).2 tellsLinked).alike (hidesBy (b.2 n ?_).2 tellsLinked)⟩
  simpa only [Provider.Renews, Provider.batchLimit, e] using r
end OneSetup
/-- **For a set.** The text is one key's. -/
theorem OneSet.listsAreComplete (formed : rooms.FormedOnce) (provider other : rooms.Provider) (same : other.plans = provider.plans ∧ other.first = provider.first)
    (room) (long : (rooms.files room).layout.lineup.lengthy) {pin texts text tokens} (read : (rooms.setup room).Read pin texts (some text) tokens)
    (inputs : Dsl.Inputs) (tie : inputs.Ties (rooms.files room).schedules (rooms.files room).layout text) :
    ∃ statement : Statement, statement.clientLearns = inputs.clientLearns ∧ statement.bitsShown = inputs.slotsShow ∧
    ((.mode ∈ statement.clientLearns ∨ ∀ one ∈ [provider, other], ∀ weights safeguard asked requests, one.pick weights safeguard asked requests = asked) → ∀ budget, provider.Renews budget → ∀ safeguard safeguard' weights weights'
      (routine : Rooms.Routine provider.toStaff safeguard weights) (routine' : Rooms.Routine other.toStaff safeguard' weights'), provider.PicksBy routine ∧ other.PicksBy routine' →
      let error := Lifetime.error (2 ^ 51 + 5 * 2 ^ 47) + Lifetime.turns / 2 ^ 166; let one := claims provider safeguard weights; let two := claims other safeguard' weights'
      ListsFix one two some (tells provider safeguard weights) (tells other safeguard' weights') statement ∧
      Alike (Service.handsBitsInTurns (provider.onceService routine budget)) (Service.handsBitsInTurns (other.onceService routine' budget)) provider.limits one two N (error + error)) := by
  obtain ⟨told, alike⟩ := Dsl.Inputs.lists tie.whole; obtain ⟨S, s, c, u⟩ := Final.Proof.lists read; have listed := (Entry.tellsOwnBits_iff s.2).1 (s.1 ▸ told)
  refine ⟨S, (alike S s.1 s.2).1, (alike S s.1 s.2).2, fun mode n r safeguard g weights w routine routine' picks => ⟨fun m l m' l' h => ?_, ?_⟩⟩
  · have e : m = m' := Told.places.inj (h .otherLengthClasses (c <| List.mem_append_left _ <| List.mem_append_right _ (by rw [if_neg fun k => k.2 long]; exact .head _)))
    have p : provider.pick weights safeguard m (l.map (·.1)) = other.pick w g m' (l'.map (·.1)) := mode.elim (fun k => Told.places.inj (h _ k)) fun k => (k _ (.head _) ..).trans (e.trans (k _ (.tail _ (.head _)) ..).symm)
    refine ⟨⟨e, congrArg some p, ownEq plain plain (Told.requests.inj (h .ownRequests (c <| .head _))) (Told.scores.inj (h .ownScores (c <| .tail _ (.head _)))) (Told.numbers.inj (h .orderInBatch (c (by simp [Says.stated, Says.learnt])))) (Told.scores.inj (h _ listed))⟩, fun h => ?_⟩
    have far (i) {P l x} : Told.ofVerdicts (Places := P) (rooms.further i) l x = .ofVerdicts (rooms.further room) l x ∧ (rooms.setup i).shown = (rooms.setup room).shown := by
      have := (rooms.settings i).trans (rooms.settings room).symm; unfold PublicFiles.shown; simp only [Rooms.setup]; revert this
      rcases rooms.further i with _ | ⟨_, _⟩ <;> rcases rooms.further room with _ | ⟨_, _⟩ <;> rintro ⟨⟩ <;> exact ⟨by cases x <;> rfl, rfl⟩
    have v := Final.Proof.sameShown u fun x m k => by have := h x m; cases x <;> first | exact (far _).1.symm.trans (this.trans (far _).1) | cases k
    change (gradedAt provider safeguard weights (provider.pick weights safeguard m _) _).bits = (gradedAt other g w (other.pick w g m' _) _).bits
    rw [← p] at v ⊢; rw [← (far _ (P := Unit) (l := []) (x := .bits)).2] at v; exact bitsEq v
  have eq : other.limits = provider.limits ∧ other.Renews n = provider.Renews n := by unfold Rooms.Provider.limits Rooms.Staff.Admitted Rooms.Staff.Renews Rooms.Staff.serves; rw [same.1, same.2]; exact ⟨rfl, rfl⟩
  exact (hidesBy ((Rooms.Once.routinesServeWithBits formed provider provider.toStaff rfl n r).1 routine picks.1).2 tellsRooms).alike
    (hidesBy (eq.1 ▸ ((Rooms.Once.routinesServeWithBits formed other provider.toStaff same.1.symm n (eq.2 ▸ r)).1 routine' picks.2).2) tellsRooms)
end TwoParty
