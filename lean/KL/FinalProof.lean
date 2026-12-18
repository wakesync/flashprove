-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalProof.lean: lemmas under the final statements on the verifier. -/
import KL.FinalSystem
import KL.KlvThin
import KL.Counted
namespace KL.Final.Proof
open KL.Klv KL.Bridge KL.Ends FlashProve FlashProve.Compiler VerifiableInference HashCore.F128 Counted PublicFiles
open Quick.Run (L)
open scoped ENNReal NNRat Classical
def noPlans : Scrolls := let z : Scroll := ⟨0, 0, [], { items := [], answers := [], solve := [], maskCheck := ([], []), maskWhy := [] }, (⟨[], []⟩, []), []⟩
  { model := (z, none), guard := (z, none), batch := (z, none), link := (z, none), guardLink := (z, none) }
theorem trying_check (A : BitCheck) : (A.trying ([·])).check = A.check := by
  have k (c : DeterministicOracleAlgorithm Bool) : anyAccepts [c] = c := by
    induction c with
    | done a => cases a <;> rfl
    | query _ _ ih => exact congrArg _ (funext ih)
  funext a b c d; exact k _
theorem tiers (files : PublicFiles) {n} (h : n ≤ 2 ^ 15) : closedError (1 / 2 ^ 180) (2 ^ 24) (tier files.schedules.pair) n (2 ^ 64 + (1 + n)) + 1 / 2 ^ 250 ≤ zeroKnowledgeError files := by
  unfold zeroKnowledgeError tier; split
  · rw [if_pos rfl]; exact Cards.leak h le_rfl
  · rw [if_neg (by norm_num)]; exact (Cards.leakMore (links := 0) le_rfl).2.1 h
theorem picked {S : Spun p128} {total} (c : S.Vouched (1 / 2 ^ 128) total) (calls : S.calls ≤ 2 ^ 48) (apart : Function.Injective S.describe) (mode : S.Mode) {variants} (few : ∀ prompt, (variants prompt : List (List Token)).length ≤ 42)
    {B : ArgumentSystem} (pick : B.Proof → S.Mode) (files : B.Proof → ProofFiles × LinkFiles) (same : ∀ x p o π, B.verify x p o π = Iop.Family.verifyWithLinks (T := S.kinds S.bareKinds id) S.strings S.spun (pick π) x p o (files π))
    {e claim} (gives : ∀ x log w, S.weightsOf S.bareKinds id x log = some w → ∃ w', e x log = some w' ∧ ∀ m p o, S.relation w m p o → claim w' p o) :
    SoundAdaptiveAtEachWith (B.underRule endRule) e claim variants (Cards.Thin.errorAt total) := by
  obtain ⟨spell, read, back⟩ := System.exists_spelling apart
  let naming : ModeNaming S.Mode := fun l => (read l).bind fun q => q.1.map (·, q.2)
  let spelt (l : List Token) := (read l).elim [] fun q => (variants q.2).map (spell q.1)
  have named (m l) : naming (spell m l) = m.map (·, l) := by simp only [naming, back, Option.bind_some]
  have keeps : naming.Keeps spelt 42 := fun l => by
    cases e : read l with
    | none => simp [spelt, e]
    | some q =>
      simp only [spelt, e, Option.elim_some, List.length_map, List.forall_mem_map, named]
      exact ⟨few _, fun _ _ => by simp only [naming, e, Option.bind_some, Option.map_map]; rfl⟩
  obtain ⟨pure⟩ := Guarded.Vouched.allRounds S.bareKinds id c (goal := fun m => (S.spoken S.bareKinds id m).replyGoal fun w => S.relation w m) fun mode _ _ outcome slot entry h prompt a b => by
    have c : S.client mode outcome slot entry.masks prompt entry.output := b
    simp only [Guarded.client, System.input, decide_eq_true_eq] at c
    refine ⟨(h prompt a b).1, c.1, fun _ _ => ?_⟩
    cases e : S.inputs mode prompt entry.output <;> simp_all [System.input]
  have sound := ((Compiler.Proof.Once.linked (claim := fun m w => S.relation w m) (Iop.Proof.Once.laidOutModes_regular pure (Guarded.Vouched.allRegular S.bareKinds id c apart mode))
    (fun _ => (show S.slots < _ from (of_decide_eq_true c.passes).2.1).le) keeps (fun m => Guarded.spun_linked S.bareKinds id m c.passes false) (fun _ _ => none) (.done (fun _ => 0, fun _ => []))
    fun _ _ _ _ => .done (CodeToy.Argument.noFiles, none, none)).any (fun _ => False) nofun).fromOne (ε' := Errors.compiledForMany ⟨up (1 / 2 ^ 128), up total, up strung⟩ (S.calls + 42 * 35))
    fun q m pos => Pair.charged_more c.count.1 _ q m pos fun _ => by simp
  have moved : SoundAdaptiveAtEachWith B e claim variants _ := moveBy (fun π => spell (some (pick π))) files (fun π l => by simp only [spelt, back, Option.elim_some]) (fun h c l o π => by
      show _ = ((Iop.Family.modes (T := S.kinds S.bareKinds id) S.strings S.spun).verifyLinked naming c (spell (some (pick π)) l) o (files π)).evaluate h
      rw [Modes.verifyLinked, named, same]; rfl) (fun c log l o π w found ⟨q, hq, holds⟩ => by
      obtain ⟨w', a, b⟩ := gives c log w found
      cases (named ..).symm.trans hq; exact ⟨w', a, b _ _ _ holds⟩) sound
  exact fun u v n w x y z k => (many_ruled endRule_rare moved u v n w x y z k).trans (Cards.Thin.many_at (by omega))
theorem ruled {W S} {A : BitCheck} {variants} {e : _ → _ → Option W} {e' : _ → _ → Option S} {right ε} (h : VerdictsSoundAdaptiveAtEach A variants e e' right ε) :
    VerdictsSoundAdaptiveAtEach (A.underRule endRule) variants e e' right fun q n => ε q n + 1 / 2 ^ 250 :=
  have same (c) (k : c = A.check) {right ε} (h : VerdictsSoundAdaptiveAtEach (BitCheck.underRule endRule { A with check := c }) variants e e' right ε) : VerdictsSoundAdaptiveAtEach (A.underRule endRule) variants e e' right ε := by subst k; exact h
  same _ (trying_check _) (readings_ruled endRule_rare h)
def once {Sent Seen} : RandomizedOracleAlgorithm Sent → AdaptiveParty Sent Seen
  | .done x => .send x fun _ => .stop
  | .query x next => .query x fun d => once (next d)
  | .sample b next => .sample b fun d => once (next d)
theorem once_bound {Sent Seen} : ∀ (a : RandomizedOracleAlgorithm Sent) (q), a.QueryBound q → (once (Seen := Seen) a).Bound q 1
  | .done _, q, _ => by cases q <;> exact fun _ => trivial
  | .query _ _, 0, h => h.elim
  | .query _ next, q + 1, h => fun d => once_bound (next d) q (h d)
  | .sample _ next, q, h => by cases q <;> exact fun d => once_bound (next d) _ (h d)
theorem once_eq {Sent Seen β} (answer : Sent → DeterministicOracleAlgorithm Seen) (k : _ → RandomizedOracleAlgorithm β) : ∀ a : RandomizedOracleAlgorithm Sent,
    ((once a).interact answer).bind k = a.bind fun x => ((answer x).asExperimentStep.bind fun y => .done [(x, y)]).bind k
  | .done _ => rfl
  | .query _ next | .sample _ next => congrArg _ (funext fun d => once_eq answer k (next d))
theorem oneReading {W S} {A : BitCheck} {e : _ → _ → Option W} {e' : _ → _ → Option S} {right ε} (h : VerdictsSoundAdaptiveAtEach A ([·]) e e' right ε) : VerdictsSound A e e' right (ε · 1) := by
  intro a b St c bc p bp
  refine le_trans ?_ (h a b 1 St c bc (fun s => once (p s)) fun s => once_bound _ _ (bp s))
  refine le_of_le_of_eq ?_ (congrArg (fun f => Prob (c.withQueryLog.bind f) _) (funext fun x => (once_eq (A.answer ([·]) x.1.1) (fun l => .done (e x.1.1.1 x.2, e' x.1.1.2 x.2, l)) (p x.1.2)).symm))
  refine FlashProve.Proof.prob_two_stages c.withQueryLog (fun x => p x.1.2) _ _ _ _ (fun h x y => (FlashProve.Proof.run_step h _ _).trans (FlashProve.Proof.run_step h _ _))
    (fun h x y => by rw [HashCore.Sh.Game.ro_bind_assoc]; exact FlashProve.Proof.run_step h _ _) _ _ ?_
  rintro h x y ⟨yes, no⟩
  refine ⟨y.1, y.2.1, y.2.2.1, y.2.2.2, _, _, y.1, List.mem_singleton.2 rfl, ?_, ?_⟩ <;> simp only [BitCheck.answer, checkEach, evaluate_bind, evaluate_pure]
  · exact List.mem_singleton.2 (congrArg (y.1, ·) (Eq.symm yes))
  · exact no
theorem marked {Name S} [DecidableEq Name] {part : Committed Name S} (zero : ∀ s o, List.getD o 0 0 ≠ 0 → part.rounds s o = .reject) {h s c w n r} (e : Check.at h (part.check s c w n none) = some r) : w.head? = some 0 := by
  by_contra k
  rcases w with _ | ⟨a, _ | ⟨b, w⟩⟩
  · simp [Committed.check, finished] at e
  · simp [Committed.check, finished] at e
  have := zero s [a, b] (by simpa using k)
  simp [Committed.check, finished, this, Rounds.start, Rounds.run] at e
theorem unlinked {W S V} (P : LinkedProtocol W S V) (zero : ∀ s o, List.getD o 0 0 ≠ 0 → P.model.rounds s o = .reject) (part) (m : P.safeguard = some part) (zero' : ∀ s o, List.getD o 0 0 ≠ 0 → part.rounds s o = .reject)
    {β} (h cc files) (k : _ → Check β) {k'} (e : k (files, none, none) = P.checkBatch cc files (none, none) >>= k') :
    Check.at h (P.resolve P.links cc files (none, none) (none, none) (none, none) >>= k) = Check.at h (k (files, none, none)) := by
  by_cases y : files.weights.head? = some 0 ∧ files.safeguardWeights.head? = some 0
  · rw [Check.at_bind, resolve_none _ _ y.1 y.2]; rfl
  have a : Check.at h (P.resolve P.links cc files (none, none) (none, none) (none, none)) = none := by
    simp only [Protocol.resolve, Check.at_bind, Check.at_liftM, Option.bind_some, m]
    by_cases a : files.weights.head? = some 0 <;> simp_all [Committed.resolve]
  have b : Check.at h (P.checkBatch cc files (none, none)) = none := by
    by_contra n; obtain ⟨_, n⟩ := Option.ne_none_iff_exists'.1 n
    simp only [Protocol.checkBatch, Check.at_bind, Check.at_liftM, Option.bind_some, m, Option.bind_eq_some_iff] at n
    obtain ⟨_, u, _, v, -⟩ := n; exact y ⟨marked zero u, marked zero' v⟩
  rw [e, Check.at_bind, Check.at_bind, a, b]; rfl

variable (path : PublicFiles)
def rest : Unit → Bool := match path.further with
  | none => (bif path.shared then Cards.Thin.Packed.rest else Cards.Thin.rest) path.schedules path.layout path.oneTimeNames path.batchNames
  | some (X, a) => X.rest path.schedules path.layout path.oneTimeNames path.batchNames a path.shared
theorem ahead_eq : path.ahead = fun _ => before path.schedules (1 / 2 ^ 128) perCheck path.certificates (rest path) := by obtain ⟨_, _ | _, _ | _⟩ := path <;> rfl
theorem checked {path : PublicFiles} (yes : path.Accepted) : path.kernel.Vouched (1 / 2 ^ 128) perCheck ∧ path.schedules.pair.calls ≤ 2 ^ 48 ∧ path.schedules.slots < 2 ^ 32 := by
  obtain ⟨_, _ | _, _ | _⟩ := path
  exacts [Cards.Thin.Taken.checked yes, Cards.Thin.Packed.checked yes, (Says.Further.checked yes).1, (Says.Further.checked yes).1]
theorem apart : Function.Injective path.kernel.describe := by obtain ⟨_, _, _ | _⟩ := path; exacts [fun _ _ _ => rfl, packed_apart _ _]
theorem claim_eq : path.meaning.claim = (pairMeaning path.schedules path.layout).claim := by obtain ⟨_, _ | _, _⟩ := path <;> rfl
theorem right_eq : (fun w s => (pairMeaning path.schedules path.layout).IsRight w.1 s.1) = path.IsWholeVerdict := by
  funext w s p o v
  refine propext ⟨fun ⟨_, m, h⟩ => ?_, fun ⟨P, m, h⟩ => ⟨P.branch, List.getElem?_map.trans (congrArg _ m), h⟩⟩
  obtain ⟨P, m', rfl⟩ := Option.map_eq_some_iff.1 (List.getElem?_map.symm.trans m)
  exact ⟨P, m', h⟩
theorem right_iff (w : path.Weights) (s : path.Safeguard) (p o v) : path.meaning.IsRight w.1 s.1 p o v ↔ path.IsVerdict w s p o v := by
  unfold IsVerdict; obtain ⟨_, _ | _, _⟩ := path
  exacts [(iff_of_eq (congrFun₃ (congrFun₂ (right_eq _) w s) p o v)).trans ⟨fun h => ⟨nofun, _, h, rfl⟩, fun ⟨_, _, h, e⟩ => e ▸ h⟩, ⟨fun h => ⟨fun _ => h.1, h.2⟩, fun h => ⟨h.1 rfl, h.2⟩⟩]
theorem answers (yes : path.Accepted) (log c c' bytes f links all evidence) : let said := executableVerifier path log c c' bytes f links all evidence
    match path.readPlaces bytes with
    | some places => said.1 = all.map (fun x => (path.verify c x.1 x.2.1 (places, f.files c' x.2.2, links.files)).evaluate blake2b) ∧
      (fun slot => (said.2.bind (·.lookup slot)).map (places, ·)) = (path.bitCheck.read (c, c') (path.bitCheck.shared (places, f.files c' .empty, links.files)) (evidence.map L)).evaluate blake2b
    | none => said = (all.map fun _ => false, none) := by
  unfold PublicFiles.Accepted at yes; unfold executableVerifier; rw [ahead_eq] at *
  obtain ⟨files, X, _ | _⟩ := path
  · obtain ⟨R, h⟩ := Option.isSome_iff_exists.1 yes
    let path : PublicFiles := ⟨files, X, false⟩
    have := relinked_eq path.kernel.bareKinds id (T := { files.schedules with spans := 1, room := #[] }) (M := path.meaning) one_span log true c c' f (before_ok h).1 links
    have same : plainOn files.schedules (fun _ => some R) log c c' f = linkedOn files.schedules (fun _ => some R) log c c' f (none, none) := by
      funext all evidence; simp only [plainOn, linkedOn, Option.bind_some, checkedLinked, Klv.checked, Cards.Packed.unlinked (q := Klv.once _ log _ _ _) fun _ k => if_neg k]; rfl
    rw [if_neg Bool.false_ne_true, show (fun _ => _) = fun _ : Unit => some R from funext fun _ => h, same, show ite _ _ _ = linkedOn files.schedules (fun _ => some R) log c c' f links by split <;> simp [*]]
    show _ ∧ _
    simp only [linkedOn, Option.bind_some, show files.schedules.light = Papers.thin { files.schedules with spans := 1, room := #[] } from rfl, linked_light]
    refine ⟨List.map_map.trans <| List.map_congr_left fun x _ => (((evaluate_underRule ..).trans (some_eq ..)).trans (congrArg _ (this.1 x))).symm, ?_⟩
    refine ((evaluate_underRule ..).trans ((evaluate_bind ..).trans ?_)).symm
    exact congrArg (fun (r : ℕ → Option ℕ) slot => (r slot).map ((), ·)) ((read_linked (path.protocols.linked ()) ..).trans (congrArg (fun v slot => Option.bind v (·.lookup slot)) (this.2 evidence .empty)))
  · let path : PublicFiles := ⟨files, X, true⟩
    have k := packedOn_eq files.schedules (1 / 2 ^ 128) perCheck files.certificates (rest path) path.meaning path.kernel.bareKinds id log c c' bytes f links all evidence .empty
    dsimp only [readPlaces] at k ⊢; rw [if_pos rfl]
    by_cases fits : files.schedules.Fits bytes
    · have reads := k.2.2 _ (dif_pos fits) yes
      rw [Papers.pick, dif_pos fits] at k ⊢; rw [show Option.isSome _ = true from yes] at k
      exact ⟨k.1.trans (List.map_congr_left fun _ _ => (Bool.true_and _).trans (evaluate_underRule ..).symm), reads.trans (evaluate_underRule ..).symm⟩
    · rw [Papers.pick, dif_neg fits]; simp only [packedOn, if_neg fits]; exact Prod.ext List.map_map rfl
theorem refuses [SlotsRead] (no : ¬path.Accepted) (log c c' bytes f links all evidence) : executableVerifier path log c c' bytes f links all evidence = (all.map fun _ => false, none) := by
  unfold executableVerifier; rw [show path.ahead = fun _ => none from funext fun _ => Option.not_isSome_iff_eq_none.1 no]
  split_ifs <;> simp only [plainOn, linkedOn, packedOn, Option.bind_none, ite_self] <;> exact Prod.ext List.map_map (readingsBy_none ..)

variable (setup : Setup)
theorem facts' : setup.schedules.classes = 42 ∧ Nonempty setup.Places ∧ (setup.further.isSome → setup.shared → setup.schedules.spans ≠ 1) ∧
    Single.rows setup.schedules setup.layout = 32 * Bridge.reach setup.schedules setup.layout ∧ Single.Sized setup.schedules setup.layout := by
  obtain ⟨⟨⟨T, proofs, L, once, batch⟩, _ | ⟨X, a⟩, shared⟩, yes, -⟩ := setup
  · cases shared
    · have := Single.sized_alone yes; exact ⟨this.1, ⟨()⟩, nofun, this.2.2.1.2, this.2.2.2⟩
    · have := Single.sized_shared yes; exact ⟨this.1, let ⟨m, k⟩ := Single.someLayout yes; ⟨⟨m, k⟩⟩, nofun, this.2.2⟩
  obtain ⟨_, h⟩ := Option.isSome_iff_exists.1 yes
  obtain ⟨t, r⟩ := Bool.and_eq_true_iff.1 (before_ok h).2.2.2.2
  replace r := List.isEmpty_iff.1 (Bool.and_eq_true_iff.1 r).1
  have few (near : ¬L.lineup.lengthy) : T.terms.rows ≤ 1024 := by
    replace t := (Bool.and_eq_true_iff.1 t).2; unfold Says.Further.takes at t; split_ifs at t
    exacts [(of_decide_eq_true t).2.2.2.1.2.trans_eq (if_neg near), (of_decide_eq_true t).2.2.1.2.2.1.trans_eq (if_neg near)]
  cases shared
  · have := Single.sized_flat (List.append_eq_nil_iff.1 (List.append_eq_nil_iff.1 r).1).1; exact ⟨this.1, ⟨()⟩, nofun, this.2.2.1.2, this.2.2.2⟩
  · replace r : X.sharedFaults T.thin.unfed L once batch = [] := r; unfold Says.Further.sharedFaults at r; split at r
    · rename_i z0; obtain ⟨c, f, -⟩ := Says.Further.behind_facts r; have := Single.sized_flat c
      exact ⟨this.1, ⟨⟨.empty, f⟩⟩, fun _ _ o => absurd ((show T.spans = 0 from z0).symm.trans o) (by decide), this.2.2.1.2, this.2.2.2⟩
    replace r := (List.append_eq_nil_iff.1 (List.append_eq_nil_iff.1 r).1).2
    obtain ⟨c, m, -⟩ := packed_room _ _ r; obtain ⟨⟨s, -, -, -, z, -⟩, -⟩ := packed_sizes _ _ r
    replace s : T.spans = 32 ∨ (T.spans = 48 ∨ T.spans = 64) ∨ (64 < T.spans ∧ L.lineup.lengthy) ∧ T.spans ≤ 256 := s; have wide : 32 ≤ T.spans := by omega
    have near : L.lineup.spread = false := z.near; have long := Lineup.ok_long (Lineup.suits_ok z.1 (.inl near))
    refine ⟨c, ⟨m⟩, fun _ _ e => absurd (e ▸ wide) (by decide), (Single.member (T := T) (B := packedBatch T) ⟨by simp [Lineup.cards, near, packedBatch], by simp [near]⟩ (Single.longest_shared near s)
      (fun P m => let ⟨a, _, b⟩ := z.2.1 P m; have b : P.ends.shares := b; ⟨a, b.1.2.2.1.1, b.1.2.2.1.2.1, b.1.2.2.1.2.2.1.trans b.1.2.2.1.2.2.2.1, (z.2.2.2.2 P m).1.2⟩) fun k => ?_)⟩
    replace k : T.terms.rows = 32 * T.spans := k
    show Single.rows T L = 32 * Bridge.reach T L ∧ 0 < Bridge.reach T L ∧ Bridge.reach T L ≤ T.spans ∧ Bridge.reach T L ≤ 2 ^ 15 ∧ (Bridge.reach T L ≤ 32 ∨ 48 < Bridge.reach T L); unfold Single.rows; split <;> rename_i y
    · rw [if_pos y] at long; replace long : (if 48 < T.spans ∧ ¬(true = true ∧ T.spans = 64) then T.spans else min T.spans 32) = T.spans := long
      have : Bridge.reach T L = T.spans := by rw [Bridge.reach, if_neg (by simp [near]; omega)]; simp only [y, and_true, true_and] at long ⊢; split <;> split at long <;> omega
      simp only [true_and] at long; split at long <;> omega
    · have := few y; have := Bridge.reach_short T L y; omega
theorem unclassifiedAt {files : PublicFiles} (yes : files.Accepted) (whole : ¬files.shared) : files.classifier = none := by
  obtain ⟨⟨T, proofs, L, once, batch⟩, _ | ⟨X, a⟩, shared⟩ := files; · rfl
  cases shared; swap; · exact absurd rfl whole
  obtain ⟨_, h⟩ := Option.isSome_iff_exists.1 yes
  have r := List.isEmpty_iff.1 (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 (before_ok h).2.2.2.2).2).1
  exact of_decide_eq_true (Even.need_nil.1 (List.append_eq_nil_iff.1 (List.append_eq_nil_iff.1 r).1).2)
theorem unclassified (whole : ¬setup.shared) : setup.classifier = none := unclassifiedAt setup.accepted whole
theorem facts : setup.schedules.classes = 42 ∧ Nonempty setup.Places ∧ (setup.further.isSome → setup.shared → setup.schedules.spans ≠ 1) ∧ Single.Sized setup.schedules setup.layout :=
  let ⟨a, b, c, _, d⟩ := facts' setup; ⟨a, b, c, d⟩
theorem reaches : Single.rows setup.schedules setup.layout = 32 * Bridge.reach setup.schedules setup.layout := (facts' setup).2.2.2.1
theorem tie : tied setup.schedules setup.layout := by
  obtain ⟨⟨_, _ | _, _ | _⟩, yes, -⟩ := setup <;> obtain ⟨_, h⟩ := Option.isSome_iff_exists.1 yes <;> replace h := (Bool.and_eq_true_iff.1 (before_ok h).2.2.2.2).1
  iterate 2 exact (of_decide_eq_true h).2.1
  iterate 2 exact (of_decide_eq_true (Bool.and_eq_true_iff.1 h).1).2.1
def files (path : PublicFiles) : Single.Files := ⟨path.schedules, path.certificates, path.layout, path.oneTimeNames, path.batchNames, noPlans⟩
def _root_.KL.Final.PublicFiles.Weights.plain {path : PublicFiles} (weights : path.Weights) : (files path).Index :=
  ⟨weights.1, weights.2.1, by obtain ⟨_, _ | _, _⟩ := path; exacts [weights.2.2, weights.2.2.1]⟩
theorem relation_iff (w m p o) : setup.kernel.relation w m p o ↔ setup.ValidOutput w p o := by
  refine Single.relation_iff (files setup) (S := setup.kernel) (facts setup).2.2.2 (facts setup).1 (fun _ _ => ?_) (claim_eq _) w (Weights.plain w) rfl (p, o)
  obtain ⟨⟨files, _, _ | _⟩, _⟩ := setup
  · show (files.schedules.terms.inputs files.schedules.own _ _).isSome ↔ _; simp only [Terms.inputs, Option.isSome_ite]; rfl
  · show (files.schedules.terms.packedInputs _ _ files.schedules.own _ _).isSome ↔ _; simp only [Terms.packedInputs, Option.isSome_ite]; rfl
theorem valid_iff (w : setup.Weights) (p o) {Q} (h : setup.meaning.claim w.1 p o ↔ Q) : setup.ValidOutput w p o ↔ setup.WellFormed p o ∧ Q :=
  have k := Single.claim_iff (files setup) (facts setup).2.2.2 w.plain p o
  ⟨fun v => ⟨v.1, h.1 (claim_eq _ ▸ (k.1 v).2)⟩, fun v => k.2 ⟨⟨v.1.1, v.1.2.1⟩, by have := h.2 v.2; rwa [claim_eq] at this⟩⟩
theorem manyWithin {total} (count : setup.kernel.bounded (1 / 2 ^ 128) total) (variants) (few : ∀ prompt, (variants prompt).length ≤ 42) :
    (∀ prover, SoundAdaptiveAtEachWith (setup.system prover) setup.extractor setup.ValidOutput variants (Cards.Thin.errorAt total)) ∧
    VerdictsSoundAdaptiveAtEach setup.bitCheck variants setup.extractor setup.safeguardExtractor setup.IsReading (Cards.Thin.errorAt total) := by
  obtain ⟨m⟩ := (facts setup).2.1; obtain ⟨k, calls, slots⟩ := checked setup.accepted; replace k := k.within count
  refine ⟨fun prover => ?_, Says.reads_imp (fun u v n w x y z t => (Proof.ruled (Guarded.Vouched.verdictsAtAny setup.kernel.bareKinds id k (apart _) m few) u v n w x y z t).trans
    (Cards.Thin.many_at (show setup.schedules.pair.calls + _ + setup.schedules.slots * 34 ≤ _ by omega))) fun w s p o r => (right_iff _ w s p o r.2).1⟩
  unfold PublicFiles.system; exact Proof.picked (S := setup.kernel) k calls (apart _) m few (by exact fun π => π.1) (by exact fun π => π.2) (by exact fun _ _ _ _ => rfl) fun _ _ w e => ⟨w, e, fun m p o => (relation_iff setup w m p o).1⟩
omit setup in
theorem atCap : Cards.Thin.errorAt perCheck = errorForMany := by funext q n; simp [Cards.Thin.errorAt, errorForMany, up, div_eq_mul_inv, mul_left_comm, mul_assoc]
theorem many (prover variants) (few : ∀ prompt, (variants prompt).length ≤ 42) : SoundAdaptiveAtEachWith (setup.system prover) setup.extractor setup.ValidOutput variants errorForMany :=
  atCap ▸ (manyWithin setup (checked setup.accepted).1.count.1 variants few).1 prover
theorem binds : Binds setup.commit setup.extractor soundnessError ∧ Binds setup.commitSafeguard setup.safeguardExtractor soundnessError := by
  obtain ⟨k, calls, -⟩ := checked setup.accepted
  have yes := k.passes; let S := setup.kernel
  have a : 41 * S.code.n + 46 ≤ S.queries := le_max_right _ _; have b : 41 * S.guard.code.n + 46 ≤ S.guard.queries := le_max_right _ _; have n := S.index.length_pieces
  have wide {q} : collisionError (q + S.calls) + 1 / 2 ^ 250 ≤ soundnessError q := le_trans (add_le_add le_add_self le_rfl) (Cards.Thin.one_wider (calls.trans (by norm_num)))
  refine ⟨fun t u v w x y z k => ?_, fun t u v w x y z k => ?_⟩
  · exact ((Iop.Proof.iopCompilerBinds (one := S.spun.model) (S.model.decodes (Guarded.sides yes).1) trivial fun _ _ =>
      FewAlg.queryBound (few_le (few_commit _ (small_salted (S.model.sizes (Guarded.sides yes).1).1) rfl (Nat.zero_le _) ..)
        (show 41 * S.code.n + 46 + S.index.pieces.length ≤ S.queries + S.guard.queries + 2 * S.index.counts.sum by omega))).underRule endRule_rare t u v w x y z k).trans wide
  · exact ((Iop.Proof.iopCompilerBinds (one := S.spun.safeguard) (Guarded.index_decodes yes) trivial fun _ _ =>
      FewAlg.queryBound (few_le (few_commit _ (small_salted (S.safe.sizes (Guarded.sides yes).2).1) rfl (Nat.zero_le _) ..)
        (show 41 * S.guard.code.n + 46 + S.index.pieces.length ≤ S.queries + S.guard.queries + 2 * S.index.counts.sum by omega))).underRule endRule_rare t u v w x y z k).trans wide
theorem sound (prover) : SoundForWith (setup.system prover) setup.extractor setup.ValidOutput soundnessError := soundFor_of_each (many setup prover _ (by simp)).oneProof
theorem atClass (prover c) (zero : c % 7 = 0) : SoundAndBinding (setup.systemAtClass prover c) soundnessError :=
  (behind_sound (A := setup.system prover) (words := [c]) (model := setup.nextToken) (sound setup prover) fun w p _ yes i hi =>
    Single.Files.strictest (files setup) w.plain (words := p) zero (facts setup).2.2.2 yes i hi).2 ((binds setup).1 prover.1)
end KL.Final.Proof
