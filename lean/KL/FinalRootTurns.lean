-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalRootTurns.lean: many proofs under a root and all keys, where sites name commitments, twins and proofs at any time. The teller of root and safeguards sees no decision. After KL/FinalRootOnce. -/
import KL.FinalRootOnce
import KL.FinalOnceNamed
import KL.RootTurnsKeys
noncomputable section
namespace KL.Final
open KL.Klv KL.Visit KL.Bond HashCore.F128 FlashProve FlashProve.Compiler VerifiableInference
open scoped ENNReal Classical
/-- Each site has a family for its proofs and one for its twin. -/
def errorUnderRootInTurns (last queries checks : ℕ) : ℝ≥0∞ := (2 * last + 1 + 1 : ℕ) * errorInTurns queries checks
variable {last : ℕ} (variants : List Token → List (List Token))
/-- The experiment of SoundUnderRoot. The prover wins if a record passes on scores that were accepted at one site under one commitment whose twin passes, and isn't near under weights of the root's rows. -/
def RuleSoundUnderRootInTurns {Files Rows : Type} (hold : Fin (last + 1) → Commitment → Commitment → Files → Test) (rows : Bond.Reader Rows) (system : Fin (last + 1) → ArgumentSystem)
    (Of : ∀ site, Rows → (system site).Weights → Prop) (Gaps : ∀ site, (system site).Weights → Line → (ℕ → ℤ) → Prop) (ε : (queries checks : ℕ) → ℝ≥0∞) : Prop :=
  ∀ (tellerQueries proverQueries checks : ℕ) (State : Type) (teller : RandomizedOracleAlgorithm (Commitment × State)), teller.QueryBound tellerQueries →
    ∀ prover : State → AdaptiveParty ((Σ site, Commitment × List Token × List Token × (system site).Proof) ⊕ Fin (last + 1) × Commitment × Files) (List (List Token × Bool) ⊕ Bool),
      (∀ state, (prover state).Bound proverQueries checks) →
      Prob (do
          let ((root, state), queryLog) ← teller.withQueryLog
          let turns ← (prover state).interact (amid (fun (site, own, files) => hold site root own files)
            fun ⟨site, own, prompt, output, proof⟩ => checkEach ((system site).verify own · output proof) (variants prompt))
          pure (rows root queryLog, turns))
        {(told, turns) | ∃ site own files, (.inr (site, own, files), .inr true) ∈ turns ∧ ∃ record : Record, record.Passes ∧
          record.Backed (fun prompt output => ∃ sent proof each, (.inl ⟨site, own, sent, output, proof⟩, .inl each) ∈ turns ∧ (prompt, true) ∈ each) ∧ ¬ ∃ x ∈ told, ∃ weights, Of site x weights ∧ record.Near (Gaps site weights)}
        ≤ ε (tellerQueries + proverQueries) checks
theorem Ruled.underRootInTurns {F R} {hold : _ → _ → _ → F → Test} {rows : Bond.Reader R} {A : Fin (last + 1) → ArgumentSystem} {Of : ∀ i, R → (A i).Weights → Prop} {claim : ∀ i, (A i).Weights → List Token → List Token → Prop} {Gaps ε}
    (s : SoundUnderRoot hold rows variants A (fun i x w p o => Of i x w ∧ claim i w p o) ε) (k : ∀ i w (R : Record), R.Passes → R.Backed (claim i w) → R.Near (Gaps i w)) :
    RuleSoundUnderRootInTurns variants hold rows A Of Gaps ε := fun a b n S c d p q => by
  refine le_trans (MeasureTheory.lintegral_mono fun _ => MeasureTheory.measure_mono ?_) (s a b n S c d p q)
  rintro ⟨x, l⟩ ⟨i, own, f, tied, R, yes, backed, no⟩ one
  refine by_contra fun z => no ?_
  have all {p o s π each} (m : (.inl ⟨i, own, s, o, π⟩, .inl each) ∈ l) (j : (p, true) ∈ each) : ∃ y ∈ x, ∃ w ∈ one i own, Of i y w ∧ claim i w p o := by_contra fun y => z ⟨_, _, _, _, _, _, _, _, tied, m, j, y⟩
  obtain ⟨_, _, _, _, _, m, j⟩ := someLine yes backed; obtain ⟨y, u, w, v, of, -⟩ := all m j
  exact ⟨y, u, w, of, k i w R yes fun x m s e => (backed x m s e).imp fun _ => And.imp_right fun ⟨_, _, _, m, j⟩ => by obtain ⟨_, -, _, v', -, t⟩ := all m j; exact Option.mem_unique v' v ▸ t⟩
namespace Proof
theorem numbers : up perCheck + 3 * (1 / 2 ^ 256) ≤ 369 / 2 ^ 128 ∧ setupError ≤ stringError := by
  refine ⟨?_, setup_le_string⟩; simp only [up]; rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness)] <;>
    simp (disch := finiteness) only [ENNReal.toReal_add, ENNReal.toReal_div, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofNat, ENNReal.toReal_one, ENNReal.coe_toReal] <;> norm_num
theorem stillRoot {roots : Fin (last + 1) → Bond.Root} {rows} (same : ∀ site, rowsOfRoot (roots site) = rows) : ∃ place, ∀ c log later, Stays [place] c log later → ∀ x ∈ rows c later, x ∈ rows c log :=
  ⟨_, fun _ _ _ k _ m => by rw [← same 0] at m ⊢; unfold rowsOfRoot rowsOf at m ⊢; exact k ((roots 0).papers.guard.committed false) _ trivial (.head _) _ m⟩
theorem twinBench {setup : Setup} {root : Bond.Root} (shaped : TwinFormed setup root) {W} {e : Bond.Reader W} {value} (k : Reads e value setup.schedules.model setup.schedules.model.shape) :
    Bench (fun c : Ids => twinToOnce setup root c.2 c.1) fun log l => ∃ y ∈ l, Untied (rowsOfRoot root) e (fun x w => root.Weighs setup.schedules setup.layout x (value w)) y.1 log y.2.1 y.2.2 := by
  by_cases taken : TakesRoot setup root; swap
  · refine (Bench.shut (Sent := Bond.Given × Tag × Bytes) (Lost := fun _ l => ∃ y ∈ l, y.2.2 = true) fun _ _ ⟨_, m, y⟩ => by obtain ⟨_, -, rfl⟩ := List.mem_map.1 m; cases y).map (·, ·) (fun _ _ => id) (fun h _ c x => ?_) ?_
    · simp only [twinToOnce, comparesOnce, Cards.Rooted.checkOnce, Option.elim_some, Root.checkOnce, Root.bitCheckOnce, Bond.passes, BitCheck.underRule, Bool.eq_false_iff.2 (show ¬(root.ahead setup.schedules setup.layout false ()).isSome = true from taken)]; rfl
    · rintro _ l ⟨_, m, y, -⟩; obtain ⟨x, m', rfl⟩ := List.mem_map.1 m; exact ⟨_, List.mem_map_of_mem m', y⟩
  obtain ⟨c, calls, fits⟩ := Root.vouched (owed setup) taken; let U := setup.kernel.bareKinds
  have g : grants (root.on setup.schedules false) := (Bool.and_eq_true_iff.1 (before_ok (Option.some_get taken).symm).2.2.2.2).2
  refine (Guarded.twinBench c calls shaped.1 shaped.2 U id () setup.schedules.model.indexFrame (fun _ _ _ => grants_ok _ g rfl _ _ (blank_plain _ _)) numbers.1).map
    (fun c (x : Bond.Given × Tag × Bytes) => (c, x.1.1, x.1.2.1, (x.1.2.2.1, x.2), x.1.2.2.2)) (fun _ _ => id) (fun h _ c x => ?_) ?_
  · simp only [twinToOnce, comparesOnce, Cards.Rooted.checkOnce, Option.elim_some, Root.checkOnce, Root.bitCheckOnce, Bond.passes, BitCheck.underRule, if_pos (show (root.ahead setup.schedules setup.layout false ()).isSome = true from taken)]; rfl
  rintro log l ⟨_, m, yes, no⟩; obtain ⟨x, m', rfl⟩ := List.mem_map.1 m
  refine ⟨_, List.mem_map_of_mem m', yes, fun ⟨w, a, z, b, _, _, _, eq⟩ => no fun s m => ?_⟩
  obtain ⟨u, a, e⟩ := (reads (root.on setup.schedules false) _ U id).1 _ _ w a; obtain ⟨v, b, e'⟩ := (reads (root.on setup.schedules false) _ U id).2 _ _ z b; obtain ⟨u', m, e''⟩ := k _ _ s m
  obtain rfl : u = u' := Option.some.inj (a.symm.trans m)
  obtain ⟨t, all, word⟩ := of_decide_eq_true fits
  replace eq : Equal root.pairs (value s) v := (congrArg₂ (Equal root.pairs) (e.trans e''.symm) (((congrArg _ e').trans (clip_clip _ _)).trans (rows_clip b))).mp eq
  exact ⟨v, b, t, fun d => carries_ok eq (Bond.each all rfl d), fun n => congrArg ZMod.val (terms_ok eq (word.resolve_left n) ok_zero)⟩
end Proof
namespace Once.Proof
open Keyed.Proof (Seat Brought toldAt)
variable {J : Type} {f : J → Setup} (kin : Kin f) (some : Nonempty J) (one : ∀ i j, (f i).schedules.model = (f j).schedules.model ∧ (f i).schedules.guard = (f j).schedules.guard)
include kin some one
attribute [local irreducible] PublicFiles.outer
theorem close : ∃ wide front fronts, let M := Guarded.underAll (fun m : Seat f => (f m.1).kernel) (·.2) wide front (fun m => (f m.1).indexFrame) fun m => (f m.1).onceFrame
    AnyFiles.Roster M (up (1 / 2 ^ 128)) (up (perCheck + 3 / 2 ^ 140)) Final.Proof.Fine (Guarded.allPlace front fronts) (fun _ _ _ => True) ∧ AnyFiles.Close M (up (1 / 2 ^ 128)) Final.Proof.Fine (Guarded.allPlace front fronts) ∧
    (∀ h (π : Brought f), let m := M (seat f π); let X := marked f fun (c : Commitment) _ => c
      (∀ c p o, (X.check c p o π).evaluate h = (Check.at h (m.client c.1 p o π.2.2.2)).isSome) ∧ ∀ c y slot, (X.read c (X.shared π) y).evaluate h slot =
        .some (⟨π.1, π.2.1.1⟩, if π.2.2.2.1.safeguardCommitment = c.2 then .some ((Check.at h (m.opened c π.2.2.2 y)).getD []) else none, slot)) ∧ (Keyed.Proof.Tested f →
    (∀ i j, (M i).configuration = (M j).configuration → (M i).model.frame = (M j).model.frame → (M i).guard.frame = (M j).guard.frame → ∀ o s x p y, (M i).holds o s x p y → (M j).holds o s x p y) ∧
    ∀ h (π : Brought f), let m := M (seat f π); let X := (f π.1).outer
      (∀ c p o, Check.at h (m.client c p o π.2.2.2) = Check.at h (X.check false c p o π.2)) ∧ ∀ c, (m.name c π.2.2.2).evaluate h = (X.name c π.2).evaluate h ∧
        ∀ y slot, (m.unveil c π.2.2.2 y).evaluate h slot = (Check.at h (X.read c π.2 y)).bind (·.lookup slot)) := by
  obtain ⟨wide, k⟩ := kin.alike; obtain ⟨fronts, K⟩ := kin.seats
  obtain ⟨front, e⟩ : ∃ front, ∀ j, front = (f j).schedules.describe.length := ⟨⨆ j, (f j).schedules.describe.length, fun j => (iSup_congr (kin.front · j)).trans ciSup_const⟩
  have long (m : Seat f) : front ≤ ((f m.1).kernel.describe m.2).length := by rw [e m.1, (Final.Proof.at_seats _ m.2).1]; simp
  have c (m : Seat f) := (Final.Proof.checked (f m.1).accepted).1
  have near := Guarded.underAll_close (S := fun m : Seat f => (f m.1).kernel) (m := (·.2)) (bitCheckTypes Unit Unit Unit Unit) (fun _ => CodeToy.Argument.noFiles) K k (fun i j b => by
    cases b; exacts [⟨congrArg (·.bound) (one ..).1, congrArg (·.frame) (one ..).1⟩, ⟨congrArg (·.bound) (one ..).2, congrArg (·.frame) (one ..).2⟩]) c (fun m => kin.formed m.1) long kin.one fun m => toldAt _ m.2
  refine ⟨wide, front, fronts, Guarded.underAll_roster (S := fun m : Seat f => (f m.1).kernel) (m := (·.2)) (bitCheckTypes Unit Unit Unit Unit) (fun _ => CodeToy.Argument.noFiles) c (fun m => kin.formed m.1) K long k kin.one (fun m => toldAt _ m.2) (by rw [← NNRat.cast_le (K := ℚ)]; norm_num),
    ⟨some.elim fun j => (Final.Proof.facts (f j)).2.1.map fun m => have t : Tag := ⟨.replicate 64 0, List.length_replicate⟩; ((⟨j, m⟩, fun _ => (t, [])), t, []), by simp [up], fun _ => show 1 ≤ 22 by omega, fun _ _ _ _ => (near.2 ..).trans Final.Proof.numbers.1,
      Final.Proof.rare.trans Final.Proof.numbers.2, near.1, fun q _ _ _ => few_le ((brief kin q).few ..) (by norm_num)⟩, fun h π => ?_, fun tests => ⟨fun i j a => tests i.1.1 j.1.1 (Guarded.underAll_tests long i j a), fun h π => ?_⟩⟩ <;> obtain rfl := e π.1
  swap; · exact name_at kin h π
  refine ⟨fun c p o => (evaluate_bind ..).trans (congrArg _ (.trans (Check.at_bind ..) (.symm ((Check.at_bind ..).trans (congrArg (Option.bind · _) (batch_at kin h _ π)))))), fun c y slot => (congrFun (evaluate_bind ..) slot).trans ?_⟩
  rw [AnyFiles.Member.opened, Check.at_bind, ← AnyFiles.Member.batch_client]
  exact congrArg (fun x : Option _ => Option.some (_, ite _ (Option.some (x.getD [])) none, slot)) ((Check.at_bind ..).trans (congrArg (Option.bind · _) (batch_at kin h _ ((marked f fun (c : Commitment) _ => c).shared π)).symm))
variable {variants : List Token → List (List Token)} (few : ∀ prompt, (variants prompt).length ≤ 42)
include few
/-- As spread, for the games on one log. -/
theorem benches : (∀ (B : ArgumentSystem) (pick : B.Proof → Brought f), (∀ h, endRule.on h = h → ∀ c p o π, (B.verify c p o π).evaluate h = (Check.at h ((f _).outer.check false c p o (pick π).2)).isSome) →
      ∀ found claim, (∀ c log j p o, ∀ w ∈ (f j).extractor c log, (f j).ValidOutput w p o → ∃ v, found c log = .some v ∧ claim v p o) →
      Bench (fun c (x : _ × _ × B.Proof) => checkEach (B.verify c.1 · x.2.1 x.2.2) (variants x.1)) fun log l => ∃ y ∈ l, Replies B found claim y.1.1 log y.2.1 y.2.2) ∧
    ∀ (B : BitCheck) (pick : B.ClientFiles → Brought f) (told : B.Evidence → List Bytes) (keep : J → List (ℕ × ℕ) → Bool) (back : Seat f → ℕ → B.Reading), (∀ h, endRule.on h = h → ∀ c π, let own := (f _).outer.bitCheck false
        (∀ p o, (B.check c p o π).evaluate h = (own.check c p o (pick π).2).evaluate h) ∧ ∀ y, (B.read c (B.shared π) y).evaluate h =
          fun slot => (((Check.at h ((f _).outer.readSome c (((f _).sealing.bitCheck false).shared (pick π).2) (told y))).filter (keep (pick π).1)).bind (·.lookup slot)).map (back ⟨_, (pick π).2.1.1⟩)) → (∀ π, B.slot π = number (((pick π).2.2.2.1.client.drop 1).take 4)) →
      ∀ {W G : Type} (d : _ → _ → Option W) (d' : _ → _ → Option G) right, (∀ c c' log (m : Seat f) p o x, ∀ w ∈ (f m.1).extractor c log, ∀ s ∈ (f m.1).safeguardExtractor c' log, (f m.1).IsVerdict w s p o x →
        ∃ v ∈ d c log, ∃ t ∈ d' c' log, right v t p o (back m x)) → Bench (B.answer variants) fun log l => ∃ y ∈ l, Readings B d d' right y.1 log y.2.1 y.2.2 := by
  obtain ⟨wide, front, fronts, R, near, k, -⟩ := close kin some one
  have b := R.bench near few (F := Brought f) (seat f) (·.2.2.2)
  refine ⟨fun B pick same found claim gives => b.map (fun c x => (c, x.1, x.2.1, pick x.2.2, [])) (fun _ _ s => s.1) (fun h ruled c x => ?_) ?_, fun B pick told keep back same slot _ _ d d' right gives =>
    b.map (fun c x => let π := pick x.2.2.1; (c, x.1, x.2.1, ⟨π.1, π.2.1, π.2.2.1, { π.2.2.2.1 with safeguardCommitment := c.2 }, π.2.2.2.2⟩, told x.2.2.2))
      (fun c x s => let π := pick x.2.2.1; (s.1.map fun y => (y.1, decide (π.2.2.2.1.safeguardCommitment = c.2) && y.2), fun slot => ((s.2.filter (keep π.1)).bind (·.lookup slot)).map (back ⟨_, π.2.1.1⟩))) (fun h ruled c x => ?_) ?_⟩
  · simp only [AnyFiles.heard, evaluate_bind, evaluate_pure, FlashProve.Proof.TryingEach.evaluate_checkEach]
    exact List.map_congr_left fun v _ => congrArg (Prod.mk v) ((same h ruled ..).trans ((evaluate_bind ..).symm.trans ((k h _).1 c v _)))
  · rintro log l ⟨_, m, p, yes, no⟩; obtain ⟨y, m', rfl⟩ := List.mem_map.1 m
    exact ⟨_, List.mem_map_of_mem m', p, yes, fun ⟨w, a, b, _⟩ => no (gives _ _ _ _ _ w a ((Final.Proof.relation_iff ..).1 b))⟩
  · obtain ⟨p, o, π, y⟩ := x
    simp only [evaluate_answer, AnyFiles.heard, evaluate_bind, evaluate_pure, FlashProve.Proof.TryingEach.evaluate_checkEach, List.map_map, if_true]
    refine Prod.ext (List.map_congr_left fun v _ => congrArg (Prod.mk v) (((same h ruled c π).1 v o).trans ((evaluate_bind ..).trans ?_))) (((same h ruled c π).2 y).trans (funext fun slot => congrArg (Option.map _) ?_))
    · by_cases e : (pick π).2.2.2.1.safeguardCommitment = c.2; swap; · exact (decide_eq_false fun z => e z.2).trans (by simp only [decide_eq_false e]; rfl)
      simp only [decide_eq_true e, Bool.true_and]; rw [← e]
      exact (Bool.eq_iff_iff.2 (decide_eq_true_iff.trans (and_iff_left rfl))).trans ((evaluate_bind ..).symm.trans ((k h _).1 c v _))
    · have t := ((congrFun (evaluate_bind ..) slot).symm.trans ((k h ⟨_, (pick π).2.1, (pick π).2.2.1, { (pick π).2.2.2.1 with safeguardCommitment := c.2 }, (pick π).2.2.2.2⟩).2 c (told y) slot) :)
      have (r : Option (List (ℕ × ℕ))) (k) : ((Option.some (r.getD [])).filter k).bind (·.lookup slot) = (r.filter k).bind (·.lookup slot) := by
        cases r; swap; · rfl
        simp only [Option.getD_none, Option.filter]; split <;> rfl
      replace t := Option.some.inj ((if_pos rfl).symm.trans ((congrArg (·.2.1) (Option.some.inj t)).trans (if_pos rfl)))
      rw [← blind _ _ (((f _).sealing.bitCheck false).shared (pick π).2) _ c.2, ← this]; exact congrArg (fun r => ((Option.some r).filter _).bind _) t
  · rintro log l ⟨_, m, p, yes, r, got, no⟩; obtain ⟨y, m', rfl⟩ := List.mem_map.1 m
    obtain ⟨z, mz, e⟩ := List.mem_map.1 yes; obtain ⟨rfl, e'⟩ := Prod.mk.inj e
    obtain ⟨x, n, rfl⟩ := Option.map_eq_some_iff.1 got; obtain ⟨u, n', i⟩ := Option.bind_eq_some_iff.1 n
    refine ⟨_, List.mem_map_of_mem m', z.1, (Bool.and_eq_true_iff.1 e').2 ▸ mz, fun ⟨w, a, _, b⟩ => ?_⟩
    obtain ⟨s, j, b⟩ := b u (Option.filter_eq_some_iff.1 n').1
    exact no (gives _ _ _ _ _ _ _ w a s j ((Final.Proof.right_iff ..).1 (b x (mem_of_lookup (slot _ ▸ i)))))
theorem benchByName (tests : Keyed.Proof.Tested f) {B : BitCheck} {N : ByName.Naming B} (pick : B.Shared → Brought f) (own : B.ClientFiles → Bytes) (told : B.Evidence → List Bytes) (back : B.Shared → ℕ → B.Reading)
    (brought : ∀ π, N.brought π = (pick (B.shared π)).2.2.2.1.safeguardCommitment ∧ B.slot π = number (((own π).drop 1).take 4))
    (same : ∀ h, endRule.on h = h → (∀ c p o π, let x := pick (B.shared π); (B.check (c, N.brought π) p o π).evaluate h = (Check.at h ((f _).outer.check false c p o (x.2.1, x.2.2.1, { x.2.2.2.1 with client := own π }, x.2.2.2.2))).isSome) ∧
      ∀ c x, (N.name c x).evaluate h = ((f _).outer.name c (pick x).2).evaluate h ∧ ∀ y slot, (B.read c x y).evaluate h slot = ((Check.at h ((f _).outer.read c (pick x).2 (told y))).bind (·.lookup slot)).map (back x))
    {W G : Type} {d : _ → _ → Option W} {d' : _ → _ → Option G} {right} (gives : ∀ c c' log x p o n, ∀ w ∈ (f (pick x).1).extractor c log, ∀ s ∈ (f (pick x).1).safeguardExtractor c' log, (f _).IsVerdict w s p o n →
      ∃ v ∈ d c log, ∃ t ∈ d' c' log, right v t p o (back x n)) : Bench (N.answer variants) fun log l => ∃ x ∈ l, ∃ y ∈ l, x.1.2 = y.1.2 ∧ ByName.Fooled right (d y.1.1 log) (d' y.1.2 log) [x.2, y.2] := by
  obtain ⟨wide, front, fronts, R, near, -, k⟩ := close kin some one; obtain ⟨tests, k⟩ := k tests
  exact R.names near few tests (fun x => seat f (pick x)) (fun x => (pick x).2.2.2) own told back brought
    (fun h a => ⟨fun c p o π => let x := pick (B.shared π); ((same h a).1 c p o π).trans (congrArg Option.isSome ((k h ⟨x.1, x.2.1, x.2.2.1, { x.2.2.2.1 with client := own π }, x.2.2.2.2⟩).1 ..).symm),
      fun c x => ⟨fun y slot => (((same h a).2 c x).2 y slot).trans (congrArg _ (((k h (pick x)).2 _).2 ..).symm), ((same h a).2 c x).1.trans ((k h (pick x)).2 _).1.symm⟩⟩)
    fun c log x p o n w a g b t => gives _ _ log x p o n w a g b ((Final.Proof.right_iff ..).1 t)
end Once.Proof
/-- With up to 2^64 queries and 2^15 checks: for each family 2^-128 a query and 24/2^124 a check. -/
theorem errorUnderRootInTurns_le {queries checks : ℕ} (asked : queries ≤ 2 ^ 64) (few : checks ≤ 2 ^ 15) : errorUnderRootInTurns last queries checks ≤ (2 * last + 2 : ℕ) * (queries / 2 ^ 128 + 24 * checks / 2 ^ 124 + 8 / 2 ^ 124) := by
  refine mul_le_mul_right (le_of_eq_of_le (b := _ + (3 * collisionError (queries + checks * 2 ^ 49) + 1 / 2 ^ 250 + stringError)) (by rw [errorInTurns]; ring) (add_le_add (le_refl (queries / 2 ^ 128 + 24 * checks / 2 ^ 124 : ℝ≥0∞)) ?_)) _
  rw [collisionError, stringError, setupError]; push_cast; grw [show (queries : ℝ≥0∞) ≤ 2 ^ 64 by exact_mod_cast asked, show (checks : ℝ≥0∞) ≤ 2 ^ 15 by exact_mod_cast few]
  rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness)]
  simp (disch := finiteness) only [ENNReal.toReal_add, ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.toReal_pow, ENNReal.toReal_ofNat, ENNReal.toReal_one]; norm_num
variable (roots : Fin (last + 1) → Bond.Root) {rows} (same : ∀ site, rowsOfRoot (roots site) = rows) (few : ∀ prompt, (variants prompt).length ≤ 42)
include same few
attribute [local irreducible] PublicFiles.outer Rooms.outer
/-- **Many proofs under all keys and a root, with commitments and twins at any time**: replies, verdicts with all slots or some, verdicts by name, and the rule. Equal frames of the root give the premise on rows (OneRoot.rows). -/
theorem Once.underRootInTurns (setups : Fin (last + 1) → Setup) (formed : ∀ site, (setups site).FormedOnce) (shaped : ∀ site, TwinFormed (setups site) (roots site)) (prover : ∀ site, (setups site).KeyedProver) :
    let hold site := twinToOnce (setups site) (roots site); let Of site := OfTheRoot (setups site) (roots site); let system site := (setups site).onceSystem (prover site); let safeguard site := (setups site).safeguardExtractor
    let Right site rows weights safeguard prompt output reading := Of site rows weights ∧ (setups site).IsOnceReading weights safeguard prompt output reading; let error := errorUnderRootInTurns last
    SoundUnderRoot hold rows variants system (fun site rows weights prompt output => Of site rows weights ∧ (setups site).ValidOutput weights prompt output) error ∧
    VerdictsSoundUnderRoot hold rows variants (fun site => (setups site).onceBitCheck) safeguard Right error ∧
    VerdictsSoundUnderRoot hold rows variants (fun site => (setups site).onceBitCheckSome) safeguard Right error ∧
    VerdictsSoundByNameUnderRoot hold rows variants (fun site => (setups site).onceNaming) safeguard Right error ∧
    RuleSoundUnderRootInTurns variants hold rows system Of (fun site => (setups site).Gaps) error := by
  obtain ⟨_, still⟩ := Final.Proof.stillRoot same
  have twins i := same i ▸ Final.Proof.twinBench (shaped i) (Final.Proof.rows _).1
  have steady i c log later (k : Stays [_] c log later) : ∀ x ∈ (setups i).safeguardExtractor c later, x ∈ (setups i).safeguardExtractor c log := k (setups i).safeguardPart _ trivial (.head _)
  have k i := Proof.benches (Proof.alone (formed i)) ⟨()⟩ (fun _ _ => ⟨rfl, rfl⟩) few
  have one := replies_under (A := fun i => (setups i).onceSystem (prover i)) (claim := fun i => (setups i).ValidOutput) still twins fun i =>
    (k i).1 _ (⟨(), ·⟩) (fun h ruled _ _ _ _ => (evaluate_underRule ..).trans (by rw [ruled]; exact evaluate_bind ..)) _ _ fun _ _ _ _ _ w a b => ⟨w, a, b⟩
  refine ⟨one, verdicts_under twins still (fun i => ?_) steady, verdicts_under twins still (fun i => ?_) steady, names_under twins still (fun i => ?_) steady,
    Ruled.underRootInTurns variants one fun i w _ y b => by simpa using Ruled.near y (at' := fun _ : Unit => ⟨setups i, w⟩) b fun _ _ v => ⟨⟨(), v.1⟩, fun _ _ => v⟩⟩
  · exact (k i).2 (setups i).onceBitCheck (⟨(), ·⟩) id (fun _ l => (l.map Prod.fst).Perm (List.range (setups i).schedules.slots)) (fun m x => (m.2, x)) (fun h ruled c π => ⟨fun _ _ => (evaluate_underRule ..).trans (by rw [ruled]),
      fun y => (evaluate_underRule ..).trans (by rw [ruled]; exact (evaluate_bind ..).trans (funext fun _ => congrArg (Option.map _ <| Option.bind · _) (Proof.whole ..)))⟩) (fun _ => rfl) _ _ _ fun _ _ _ _ _ _ _ w a g b v => ⟨w, a, g, b, v⟩
  · exact (k i).2 (setups i).onceBitCheckSome (⟨(), ·⟩) id (fun _ _ => true) (fun m x => (m.2, x)) (fun h ruled c π => ⟨fun _ _ => (evaluate_underRule ..).trans (by rw [ruled]; rfl),
      fun y => (evaluate_underRule ..).trans (by rw [ruled]; exact (evaluate_bind ..).trans (funext fun _ => congrArg (Option.map _ <| Option.bind · _) (Keyed.Proof.all_kept _)))⟩) (fun _ => rfl) _ _ _ fun _ _ _ _ _ _ _ w a g b v => ⟨w, a, g, b, v⟩
  · exact Proof.benchByName (Proof.alone (formed i)) ⟨()⟩ (fun _ _ => ⟨rfl, rfl⟩) few (Keyed.Proof.tested fun _ _ e => congrArg (Sigma.mk ()) (Final.Proof.apart _ e)) (N := (setups i).onceNaming) (⟨(), ·⟩)
      (fun π : (setups i).KeyedProof => π.2.2.1.client) id (fun (x : (setups i).KeyedProof) n => (x.1.1, n)) (fun _ => ⟨rfl, rfl⟩) (fun _ k => Proof.ruled (setups i).outer k) fun _ _ _ _ _ _ _ w a g b v => ⟨w, a, g, b, v⟩
/-- **The same for sites with rooms.** -/
theorem Rooms.Once.underRootInTurns {kinds : Fin (last + 1) → ℕ → Bool} (kits : ∀ site, Rooms (kinds site)) (formed : ∀ site, (kits site).FormedOnce) (room : ∀ site, (kits site).Room) (shaped : ∀ site, TwinFormed ((kits site).setup (room site)) (roots site)) (prover : ∀ site, (kits site).KeyedProver) :
    let setup site := (kits site).setup (room site); let hold site := twinToOnce (setup site) (roots site); let Of site rows (weights : (kits site).Weights) := OfTheRoot (setup site) (roots site) rows (weights.at (room site))
    let system site := (kits site).onceSystem (prover site); let safeguard site := (kits site).safeguardExtractor
    let Right site rows weights safeguard prompt output reading := Of site rows weights ∧ (kits site).IsOnceReading weights safeguard prompt output reading; let error := errorUnderRootInTurns last
    SoundUnderRoot hold rows variants system (fun site rows weights prompt output => Of site rows weights ∧ (kits site).ValidOutput weights prompt output) error ∧
    VerdictsSoundUnderRoot hold rows variants (fun site => (kits site).onceBitCheck) safeguard Right error ∧
    VerdictsSoundUnderRoot hold rows variants (fun site => (kits site).onceBitCheckSome) safeguard Right error ∧
    VerdictsSoundByNameUnderRoot hold rows variants (fun site => (kits site).onceNaming) safeguard Right error ∧
    RuleSoundUnderRootInTurns variants hold rows system Of (fun site weights line gap => ∃ room, ((kits site).setup room).Gaps (Rooms.Weights.at weights room) line gap) error := by
  obtain ⟨_, still⟩ := Final.Proof.stillRoot same
  have twins i := same i ▸ Final.Proof.twinBench (shaped i) (Rooms.Proof.rows (kits i) (room i)).1
  have steady i c log later (k : Stays [_] c log later) : ∀ x ∈ (kits i).safeguardExtractor c later, x ∈ (kits i).safeguardExtractor c log := k ((kits i).setup 0).safeguardPart _ trivial (.head _)
  have alike i a b : ((kits i).setup a).schedules.model = ((kits i).setup b).schedules.model ∧ ((kits i).setup a).schedules.guard = ((kits i).setup b).schedules.guard :=
    ⟨((kits i).alike a).programs.1.trans ((kits i).alike b).programs.1.symm, ((kits i).alike a).programs.2.1.trans ((kits i).alike b).programs.2.1.symm⟩
  have k i := Final.Once.Proof.benches (Proof.kin (kits i) (formed i)) ⟨0⟩ (alike i) few
  let pick i (π : (kits i).KeyedProof) : Final.Keyed.Proof.Brought (kits i).setup := ⟨π.1.1.1, (π.1.1.2, π.1.2), π.2⟩
  have check i c p o (π : (kits i).KeyedProof) : (kits i).outer.check false c p o π = ((kits i).setup _).outer.check false c p o (pick i π).2 := congrArg (· >>= _) (Proof.batch_eq (kits i) (formed i) ..)
  have some i c (π : (kits i).KeyedProof) y : (kits i).outer.readSome c π y = ((kits i).setup _).outer.readSome c (pick i π).2 y := congrArg (· >>= _) (Proof.batch_eq (kits i) (formed i) ..)
  have lift i c c' log (m : Final.Keyed.Proof.Seat (kits i).setup) p o x : ∀ w ∈ ((kits i).setup m.1).extractor c log, ∀ s ∈ ((kits i).setup m.1).safeguardExtractor c' log, ((kits i).setup m.1).IsVerdict w s p o x →
      ∃ v ∈ (kits i).extractor c log, ∃ t ∈ (kits i).safeguardExtractor c' log, (kits i).IsOnceReading v t p o (m, x) := fun w a g b v => by
    obtain ⟨w, a', rfl⟩ := Option.map_eq_some_iff.1 ((Rooms.Proof.finds (kits i) m.1 c log).1.symm.trans a)
    obtain ⟨g, b', rfl⟩ := Option.map_eq_some_iff.1 ((Rooms.Proof.finds (kits i) m.1 c' log).2.symm.trans b); exact ⟨w, a', g, b', v⟩
  have checks i h (ruled : endRule.on h = h) c (π : (kits i).KeyedProof) p o : ((kits i).onceBitCheck.check c p o π).evaluate h = ((((kits i).setup _).outer.bitCheck false).check c p o (pick i π).2).evaluate h :=
    (evaluate_underRule ..).trans (by rw [ruled]; exact (evaluate_bind ..).trans (.trans (by rw [check]) (evaluate_bind ..).symm))
  have one := replies_under (A := fun i => (kits i).onceSystem (prover i)) (claim := fun i => (kits i).ValidOutput) still twins fun i =>
    (k i).1 _ (pick i) (fun h ruled _ _ _ _ => (evaluate_underRule ..).trans (by rw [ruled]; exact (evaluate_bind ..).trans (congrArg (Option.isSome <| Check.at _ ·) (check ..)))) _ _ fun c log j p o w a b => by
      obtain ⟨w, a', rfl⟩ := Option.map_eq_some_iff.1 ((Rooms.Proof.finds (kits i) j c log).1.symm.trans a); exact ⟨w, a', Rooms.Proof.valid b⟩
  refine ⟨one, verdicts_under twins still (fun i => ?_) steady, verdicts_under twins still (fun i => ?_) steady, names_under twins still (fun i => ?_) steady,
    Ruled.underRootInTurns variants one fun i w _ y b => Ruled.near y (at' := fun r => ⟨(kits i).setup r, Rooms.Weights.at w r⟩) b fun _ _ => id⟩
  · exact (k i).2 (kits i).onceBitCheck (pick i) id (fun j l => (l.map (·.1)).Perm (List.range ((kits i).files j).schedules.slots)) (fun m x => (m, x)) (fun h ruled c π => ⟨checks i h ruled c π, fun y => (evaluate_underRule ..).trans (by
      rw [ruled]; exact (evaluate_bind ..).trans (funext fun _ => congrArg (Option.map _ <| Option.bind · _) ((Final.Once.Proof.whole ..).trans (congrArg (Option.filter _ <| Check.at _ ·) (some ..)))))⟩) (fun _ => rfl) _ _ _ (lift i)
  · exact (k i).2 (kits i).onceBitCheckSome (pick i) id (fun _ _ => true) (fun m x => (m, x)) (fun h ruled c π => ⟨checks i h ruled c π, fun y => (evaluate_underRule ..).trans (by
      rw [ruled]; exact (evaluate_bind ..).trans (funext fun _ => congrArg (Option.map _ <| Option.bind · _) ((congrArg (Check.at _) (some ..)).trans (Final.Keyed.Proof.all_kept _))))⟩) (fun _ => rfl) _ _ _ (lift i)
  · exact Final.Once.Proof.benchByName (Proof.kin (kits i) (formed i)) ⟨0⟩ (alike i) few (Final.Keyed.Proof.tested (Rooms.Proof.apart (kits i))) (N := (kits i).onceNaming) (pick i) (fun π : (kits i).KeyedProof => π.2.2.1.client) id
      (fun (x : (kits i).KeyedProof) n => (x.1.1, n)) (fun _ => ⟨rfl, rfl⟩) (fun _ k => ⟨fun c p o π => ((Proof.inRoom (kits i) (formed i) k π).1 c p o).1, fun c x => (Proof.inRoom (kits i) (formed i) k x).2 c⟩) fun c c' log (x : (kits i).KeyedProof) p o n => lift i c c' log x.1.1 p o n
end KL.Final
