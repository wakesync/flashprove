-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/CardsBare.lean: card 18, card 5 with no credit for proofs of work, at numbers that the program counts. -/
import KL.CardsThin
namespace KL
open KL.Klv KL.Bridge FlashProve FlashProve.Compiler VerifiableInference
open scoped ENNReal NNRat
namespace Pair
variable (S : Pair)
def bareOnce (guard linking second : Bool) : List ℚ≥0 := (S.side guard).bare false ((S.side guard).tie linking second).moves
/-- The count with no work credited: two samples, two one-time proofs and the batch. Links only keep the bound on a round. -/
def Unworked (round total : ℚ≥0) : Prop := (S.sample ≤ round ∧ (∀ g l b, ∀ e ∈ S.bareOnce g l b, e ≤ round) ∧ ∀ c, ∀ e ∈ (S.dues c).map (·.2), e ≤ round) ∧
  ∀ a b c, S.sample + (S.bareOnce false false a).sum + (S.sample + (S.bareOnce true false b).sum) + ((S.dues c).map (·.2)).sum ≤ total
def plainly (l : List (ℕ × ℚ≥0)) : ℕ × ℕ := KL.tally (l.map fun q => (0, q.2))
def onceTosses (guard linking second : Bool) : Option (List (ℕ × ℚ≥0)) := let P := S.side guard
  (Swift.counted (P.cfg false) (P.tie linking second).moves (P.start false) {} none [] [] P.once.door).toOption.map (·.2)
def batchTosses (second : Bool) : Option (List (ℕ × ℚ≥0)) :=
  let paths := (List.range S.index.choices.length).map fun d => Task.spawn (prio := .dedicated) fun _ => (S.tried (S.path second d) (S.solo d)).toOption
  (S.tried (S.online second) S.begin).toOption.bind fun A => if S.index.picks = [] then some A.2 else if paths.all (·.get.isSome) then some ((paths.map (·.get.elim [] (·.2))).foldl worse (A.2.map (·.1, 0))) else none
variable {S}
theorem plainly_ok (l : List (ℕ × ℚ≥0)) : (∀ e ∈ l.map (·.2), e ≤ ((plainly l).1 : ℚ≥0) / 2 ^ 256) ∧ (l.map (·.2)).sum ≤ ((plainly l).2 : ℚ≥0) / 2 ^ 256 := by
  simpa only [plainly, List.map_map, Function.comp_def, pow_zero, div_one] using tally_ok (l.map fun q => (0, q.2))
theorem onceTosses_ok {g l b t} (h : S.onceTosses g l b = some t) : t = (S.side g).tossesOf false ((S.side g).tie l b).moves := by
  obtain ⟨A, e, rfl⟩ := Option.map_eq_some_iff.1 h
  revert e; cases k : Swift.counted _ _ _ _ _ _ _ _ <;> rintro ⟨⟩
  rw [(Swift.counted_ok ((S.side g).start_ok false).sides k).1]; rfl
theorem batchTosses_ok {b t} (h : S.batchTosses b = some t) : t = S.dues b := by
  obtain ⟨A, e, h⟩ := Option.bind_eq_some_iff.1 h
  revert e; cases k : S.tried (S.online b) S.begin <;> rintro ⟨⟩
  have a := (tried_ok (live := S.begin.live) (List.forall_mem_map.2 fun _ _ => rfl) k).1
  simp only [Task.spawn, List.all_map, List.map_map, List.all_eq_true, Function.comp_def, List.mem_range] at h
  unfold dues
  split at h <;> rename_i k
  · cases h; rw [if_pos k]; exact a
  split at h <;> cases h
  rename_i all
  rw [if_neg k, a, List.map_congr_left (g := fun d => tosses S.config (S.path b d) (S.solo d)) fun d m => ?_]; · rfl
  have := all d (List.mem_range.1 m)
  revert this; cases e : S.tried (S.path b d) (S.solo d) <;> intro this; · cases this
  exact (tried_ok (ms := S.path b d) (live := (S.solo d).live) (List.forall_mem_singleton.2 rfl) e).1
end Pair
/-- Work and error of each toss: the one-time programs by side, linking and attempt, then the batch's by attempt. -/
def Klv.tossed (T : Papers) : Option ((Bool → Bool → Bool → List (ℕ × ℚ≥0)) × (Bool → List (ℕ × ℚ≥0))) := let S := T.pair
  let once := [(false, false), (false, true), (true, false), (true, true)].map fun q => Task.spawn (prio := .dedicated) fun _ => [false, true].mapM (S.onceTosses q.1 q.2)
  let first := S.batchTosses false; let second := if T.moves.2.isSome then S.batchTosses true else first
  match once.map (·.get), first, second with
  | [some [a, a'], some [x, x'], some [b, b'], some [y, y']], some c, some c' =>
    some (fun g l s => if g then if l then if s then y' else y else if s then b' else b else if l then if s then x' else x else if s then a' else a, fun s => if s then c' else c)
  | _, _, _ => none
attribute [local irreducible] Pair.onceTosses Pair.dues in
theorem Klv.tossed_ok {T : Papers} {o c} (h : tossed T = some (o, c)) : (∀ g l s, o g l s = (T.pair.side g).tossesOf false ((T.pair.side g).tie l s).moves) ∧ ∀ s, c s = T.pair.dues s := by
  have two {α} {f : Bool → Option α} {a a'} (h : [false, true].mapM f = some [a, a']) (b) : f b = some (if b then a' else a) := by
    cases e : f false <;> cases e' : f true <;> simp [e, e'] at h; obtain ⟨rfl, rfl⟩ := h; cases b <;> assumption
  simp only [tossed, Task.spawn, List.map_cons, List.map_nil] at h
  split at h <;> cases h
  rename_i e e₁ e₂
  simp only [List.cons.injEq, and_true] at e
  refine ⟨fun g l s => ?_, fun s => Pair.batchTosses_ok ?_⟩
  · cases g <;> cases l
    exacts [Pair.onceTosses_ok (two e.1 s), Pair.onceTosses_ok (two e.2.1 s), Pair.onceTosses_ok (two e.2.2.1 s), Pair.onceTosses_ok (two e.2.2.2 s)]
  cases s; · exact e₁
  split at e₂; · exact e₂
  rename_i k
  have k : T.moves.2 = none := by simpa using k
  simpa [Pair.batchTosses, Pair.path, Papers.programs, Papers.pair, at_same k] using e₂
/-- **The counts**: the largest error of a toss and the sum, with no work credited; the sum of card 2, with work credited; and what two links add to the first sum. -/
def Klv.counts (T : Papers) : Option ((ℚ≥0 × ℚ≥0) × ℚ≥0 × ℚ≥0) := let sample := T.pair.sample; (tossed T).map fun (o, c) =>
  let both := [false, true]; let most (f : Bool → ℕ) : ℚ≥0 := (max (f false) (f true) : ℕ) / 2 ^ 256
  let worst := ((both.flatMap fun s => c s :: both.flatMap fun g => both.map (o g · s)).map (Pair.plainly · |>.1)).foldr max 0
  ((max sample ((worst : ℚ≥0) / 2 ^ 256), 2 * sample + (most (fun s => (Pair.plainly (o false false s)).2) + most (fun s => (Pair.plainly (o true false s)).2) + most (fun s => (Pair.plainly (c s)).2))),
    4 * sample + (most (fun s => (KL.tally (o false false s)).2) + most (fun s => (KL.tally (o false true s)).2) + most (fun s => (KL.tally (o true false s)).2) + most (fun s => (KL.tally (o true true s)).2) + most (fun s => (KL.tally (c s)).2)),
    2 * sample + (most (fun s => (Pair.plainly (o false true s)).2) + most (fun s => (Pair.plainly (o true true s)).2)))
attribute [local irreducible] Pair.plainly KL.tally Pair.sample Pair.dues Programs.tossesOf tossed in
theorem Klv.counts_ok {T : Papers} {round total all} (h : counts T = some ((round, total), all)) : T.pair.Unworked round total ∧ (∀ {r t}, T.pair.bounded r t → T.pair.bounded r all.1) ∧
    ∀ a b, T.pair.sample + (T.pair.bareOnce false true a).sum + (T.pair.sample + (T.pair.bareOnce true true b).sum) ≤ all.2 := by
  obtain ⟨⟨o, c⟩, e, h⟩ := Option.map_eq_some_iff.1 h
  obtain ⟨ho, hc⟩ := tossed_ok e
  cases h
  have most {x : ℚ≥0} (f : Bool → ℕ) (s) (h : x ≤ f s / 2 ^ 256) : x ≤ (max (f false) (f true) : ℕ) / 2 ^ 256 := h.trans (by gcongr; cases s <;> simp)
  have top {n} {l : List ℕ} (m : n ∈ l) : (n : ℚ≥0) / 2 ^ 256 ≤ (l.foldr max 0 : ℕ) / 2 ^ 256 := by
    gcongr
    induction l with
    | nil => cases m
    | cons a l ih => exact (List.mem_cons.1 m).elim (· ▸ le_max_left _ _) fun m => (ih m).trans (le_max_right _ _)
  have mp (F : Bool → List (ℕ × ℚ≥0)) (s) := most (fun s => (Pair.plainly (F s)).2) s (Pair.plainly_ok (F s)).2
  have mt (F : Bool → List (ℕ × ℚ≥0)) (s) := most (fun s => (KL.tally (F s)).2) s (tally_ok (F s)).2
  have all (b : Bool) : b ∈ [false, true] := by cases b <;> simp
  have b (g l s) : T.pair.bareOnce g l s = (o g l s).map (·.2) := by rw [ho]; rfl
  have d (g l s) : T.pair.creditedOnce g l s = (o g l s).map fun q => q.2 / 2 ^ q.1 := by rw [ho]; rfl
  refine ⟨⟨⟨le_max_left _ _, fun g l s e m => le_max_of_le_right (((Pair.plainly_ok _).1 e (b g l s ▸ m)).trans (top (List.mem_map_of_mem ?_))),
    fun s e m => le_max_of_le_right (((Pair.plainly_ok _).1 e (hc s ▸ m)).trans (top (List.mem_map_of_mem ?_)))⟩, fun s t u => ?_⟩, fun k => ?_, fun s t => ?_⟩
  · exact List.mem_flatMap.2 ⟨s, all s, .tail _ (List.mem_flatMap.2 ⟨g, all g, List.mem_map_of_mem (all l)⟩)⟩
  · exact List.mem_flatMap.2 ⟨s, all s, hc s ▸ .head _⟩
  · rw [b, b, ← hc]
    exact le_of_eq_of_le (by ring) (add_le_add_right (add_le_add (add_le_add (mp (o false false) s) (mp (o true false) t)) (mp c u)) _)
  · simp only [Pair.bounded, decide_eq_true_eq, List.sum_append] at k ⊢
    refine fun a a' b b' s => ⟨(k a a' b b' s).1, ?_⟩
    rw [d, d, d, d, ← hc]
    exact add_le_add_right (add_le_add (add_le_add (add_le_add (add_le_add (mt (o false false) a) (mt (o false true) a')) (mt (o true false) b)) (mt (o true true) b')) (mt c s)) _
  · rw [b, b]
    exact le_of_eq_of_le (by ring) (add_le_add_right (add_le_add (mp (o false true) s) (mp (o true true) t)) _)
section
variable {rule : HashRule} {δ : ℝ≥0∞} (r : rule.Rare δ)
include r in
theorem counting_ruled {A : ArgumentSystem} {e claim variants counted ε} (s : SoundAdaptiveCounting A e claim variants counted ε) : SoundAdaptiveCounting (A.underRule rule) e claim variants counted fun k q n => ε k q n + δ :=
  fun cq cr pq pr n St com hc hc' prover hp hp' => by
    refine le_trans (r.prob (fun h k => ?_) _) (add_le_add (s cq cr pq pr n St com hc hc' prover hp hp') le_rfl)
    have ve c : ∀ l, ((A.underRule rule).verifyEach c l).run h = (A.verifyEach c l).run h := fun l => by
      induction l with
      | nil => rfl
      | cons x l ih =>
        simp only [ArgumentSystem.verifyEach, bind, through_run_bind, through_run_step, ih]
        simp only [ArgumentSystem.underRule, evaluate_underRule, k]
    have all c (P : AdaptiveProverEach A.Proof) : ((A.underRule rule).interactEach variants c P).run h = (A.interactEach variants c P).run h := by
      induction P with
      | «stop» => rfl
      | query x n ih => exact ih _
      | sample b n ih => exact congrArg (PMF.bind _) (funext ih)
      | send p o π n ih => simp only [ArgumentSystem.interactEach, through_run_bind, ve, ih]; rfl
    simp only [bind, through_run_bind, all]
    exact ((through_run_bind ..).trans (congrArg _ (funext fun _ => through_run_bind ..))).symm
include r in
theorem counted_ruled {W S : Type} {A : BitCheck} {e : _ → _ → Option W} {e' : _ → _ → Option S} {right variants counted ε} (s : VerdictsSoundAdaptiveCounting A variants e e' right counted ε) :
    VerdictsSoundAdaptiveCounting ((A.trying ([·])).underRule rule) variants e e' right counted fun k q n => ε k q n + δ :=
  fun cq cr pq pr n St com hc hc' prover hp hp' => by
    refine le_trans (r.prob (fun h k => ?_) _) (add_le_add (s cq cr pq pr n St com hc hc' prover hp hp') le_rfl)
    have one c x : (((A.trying ([·])).underRule rule).answer variants c x).evaluate h = (A.answer variants c x).evaluate h := by
      have (l : List (List Token)) : (checkEach (fun v => ((A.trying ([·])).underRule rule).check c v x.2.1 x.2.2.1) l).evaluate h = (checkEach (fun v => A.check c v x.2.1 x.2.2.1) l).evaluate h := by
        induction l with
        | nil => rfl
        | cons v l ih =>
          simp only [checkEach, bind, through_evaluate_bind, ih]
          simp only [BitCheck.underRule, BitCheck.trying, evaluate_underRule, k, List.map, anyAccepts, through_evaluate_bind]
          cases (A.check c v x.2.1 x.2.2.1).evaluate h <;> rfl
      simp only [BitCheck.answer, bind, through_evaluate_bind, this]
      simp only [BitCheck.underRule, evaluate_underRule, k]; rfl
    have all c (P : AdaptiveParty _ _) : (P.interact (((A.trying ([·])).underRule rule).answer variants c)).run h = (P.interact (A.answer variants c)).run h := by
      induction P with
      | «stop» => rfl
      | query x n ih => exact ih _
      | sample b n ih => exact congrArg (PMF.bind _) (funext ih)
      | send x n ih => simp only [AdaptiveParty.interact, through_run_bind, through_run_step, one, ih]; rfl
    simp only [bind, through_run_bind, all]
    exact ((through_run_bind ..).trans (congrArg _ (funext fun _ => through_run_bind ..))).symm
end
namespace Guarded
variable {p : ℕ} [Big p] {S : Guarded p} {round total round' total' : ℚ≥0} (T : ServiceTypes) (proof : T.Package → ProofFiles) (mode : S.Mode)
theorem Vouched.regularBare (c : S.Vouched round total) (b : S.Unworked round' total') : (S.spoken T proof mode).Regular (idleAll _ (S.spunAt T proof mode)) S.odds ⟨up round', up total', up strung⟩ :=
  have r₀ := c.regular T proof mode
  have m (l o) : (idleScheme S.model.schemeLayout).credit S.chances.model l o = (S.bareOnce false l (Iop.isSecond o)).map up := credit_idle ..
  have m' (l o) : (idleScheme S.guardLayout).credit S.chances.safeguard l o = (S.bareOnce true l (Iop.isSecond o)).map up := credit_idle ..
  have m'' (o) : (idle (S.batchLayout (Iop.isSecond o))).credit (S.chances.online o) = ((S.dues (Iop.isSecond o)).map (·.2)).map up := credit_idle ..
  have f (l s o) : (S.model.scheme.rounds (idleScheme S.model.schemeLayout) l s o).Regular (up round') ((idleScheme S.model.schemeLayout).credit S.chances.model l o) 0 0 := by
    refine ⟨List.nodup_singleton _, fun found => ?_⟩
    rw [if_neg Bool.false_ne_true]
    dsimp only
    rw [S.model.proof_eq, m]
    exact (verifier_costs ..).regular (work := fun _ => 0) (fun _ => Nat.zero_le _) (List.forall_mem_map.2 fun e k => up_mono (b.1.2.1 _ _ _ e k))
  have g (l s o) : (S.indexScheme.rounds (idleScheme S.guardLayout) l s o).Regular (up round') ((idleScheme S.guardLayout).credit S.chances.safeguard l o) 0 0 := by
    refine ⟨List.nodup_singleton _, fun found => ?_⟩
    rw [if_neg Bool.false_ne_true]
    dsimp only
    rw [index_proof, m']
    exact (verifier_costs ..).regular (work := fun _ => 0) (fun _ => Nat.zero_le _) (List.forall_mem_map.2 fun e k => up_mono (b.1.2.1 _ _ _ e k))
  { pieces := r₀.pieces, string := r₀.string, masks := r₀.masks, words := r₀.words, label := r₀.label, labels := r₀.labels, sample := up_mono b.1.1
    model := by
      refine ⟨r₀.model.sealName, r₀.model.cells, fun l => ?_⟩
      cases l
      · refine ⟨trivial, trivial, fun s o => ?_, (r₀.model.rounds false).2.2.2⟩
        show (ite _ _ _ : Rounds _ _).Regular _ _ _ _
        split
        exacts [f false s o, trivial]
      · exact ⟨trivial, trivial, f true, (r₀.model.rounds true).2.2.2⟩
    safeguard := by
      rintro _ ⟨⟩
      have g₀ := r₀.safeguard _ rfl
      refine ⟨g₀.sealName, g₀.cells, fun l => ?_⟩
      cases l
      · refine ⟨trivial, trivial, fun s o => ?_, (g₀.rounds false).2.2.2⟩
        show (ite _ _ _ : Rounds _ _).Regular _ _ _ _
        split
        exacts [g false s o, trivial]
      · exact ⟨trivial, trivial, g true, (g₀.rounds true).2.2.2⟩
    online := fun o => ⟨(r₀.online o).1, fun _ _ _ => (verifier_costs ..).regular' (work := fun _ => 0) (fun _ => Nat.zero_le _) (verifier_wide ..)
      (m'' o ▸ List.forall_mem_map.2 fun e k => up_mono (b.1.2.2 _ e k))⟩
    total := fun x y z => by
      refine le_of_eq_of_le ?_ (up_mono (b.2 (Iop.isSecond x) (Iop.isSecond y) (Iop.isSecond z)))
      simp only [up_add, ← up_sum, ← m, ← m', ← m'']; rfl }
end Guarded
namespace Cards.Thin
/-- The error after s queries that move a transcript, among q, and n checks. -/
noncomputable def unworked (round total : ℚ≥0) (s q n : ℕ) : ℝ≥0∞ := s * up round + n * up total + stringError + Compiler.collisionError (q + n * 2 ^ 49) + 1 / 2 ^ 250
end Cards.Thin
end KL
