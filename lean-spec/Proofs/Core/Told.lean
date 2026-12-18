-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import KL.PickedBrought
import Proofs.Picked.Later

/-! The games after any first stage, for the extractors that also ask for the files under the digest. -/

noncomputable section
namespace Proofs.Core
open KL KL.Picked
section
open FlashProve FlashProve.Compiler VerifiableInference KL.AnyFiles MeasureTheory
open HashCore hiding Bytes
open HashCore.Game
open Keyed.Proof.Sound
open scoped ENNReal Classical
local notation "Det" => DeterministicOracleAlgorithm
variable {N O V I : Type} [DecidableEq N] {M : I → AnyFiles.Member N O V} {round total : ℝ≥0∞} {fine : (Bytes → Dig) → Prop} {more : Bytes → List Dig} {Known : I → AnyFiles.Step → Game.Log → Prop}
theorem lone_framed {S : Type} {K} {part : Committed N S} (none : part.publicFiles = []) {h H pieces c file r qs} (run : Check.Does h (loneBy K part pieces c file) r qs) (logged : Logged h H qs) :
    Framed H part.frame (digOfDigest c) := by
  obtain ⟨_, _, _, -, a, rfl⟩ := Check.does_bind.1 run
  obtain ⟨_, _, _, -, b, rfl⟩ := Check.does_bind.1 a
  obtain ⟨root, l, m⟩ := firstWith_input b (logged_append.1 (logged_append.1 logged).2).2
  exact ⟨root, l, by simpa [Committed.input, Committed.fileHashes, none] using m⟩
variable (M more) in
def MissedTold (gate : I → Det Bool) (c : Commitment × Commitment) (log : QueryLog) : AnyFiles.Sent I → List (Option (ℕ × V)) → Prop
  | .inl (i, a, b), _ => ¬((a.isSome → Told more (gate i) (M i).model.frame c.1 log ∧ ((M i).model.extractor (M i).extract c.1 log).isSome) ∧
      (b.isSome → Told more (gate i) (M i).guard.frame c.2 log ∧ ((M i).guard.extractor (M i).extract' c.2 log).isSome))
  | .inr (i, p, o, π, _), found => π.1.safeguardCommitment = c.2 ∧ ¬((Told more (gate i) (M i).model.frame c.1 log ∧ Told more (gate i) (M i).guard.frame c.2 log) ∧
      ∃ w ∈ (M i).model.extractor (M i).extract c.1 log, ∃ g ∈ (M i).guard.extractor (M i).extract' c.2 log,
      (M i).claim w p o ∧ ∀ v, some (number ((π.1.client.drop 1).take 4), v) ∈ found → (M i).IsRight w g p o v)
open Counted in
/-- As memberGame. The committer's queries also hold the frames. -/
theorem memberTold [Inhabited O] (R : Roster M round total fine more Known) {string} (rare : ∫⁻ h, (if ¬ fine (pieceOf (short (fn h))) then 1 else 0) ∂μ ≤ string) {queries fields tests t : ℕ} (narrow : ∀ x, (more x).length ≤ fields)
    (few : ∀ i c files links, Few ((M i).batch c files links) queries Any) (brief : ∀ i c a b, Few (checks M c (.inl (i, a, b))) queries Any)
    (passes : ∀ i, (∀ index, ∃ copy values, 1 ≤ copy ∧ copy ≤ (M i).model.copies ∧ (M i).model.linked index copy values) ∧ ∀ index, ∃ copy values, 1 ≤ copy ∧ copy ≤ (M i).guard.copies ∧ (M i).guard.linked index copy values)
    (gives : ∀ i σ a data copy, ((M i).tied σ false a data copy → ((M i).extract a).isSome) ∧ ((M i).tied σ true a data copy → ((M i).extract' a).isSome))
    (gate : I → Det Bool) (tested : ∀ i, Few (gate i) tests Any) (opens : ∀ i h H, Logged h H (Compiler.asks h (gate i)) → (gate i).evaluate h = true → ∀ k, Known i k H) :
    Game (8 + t) (fun h told log (x : (Commitment × Commitment) × AnyFiles.Sent I) => ((x.1.1 ∈ told ∧ x.1.2 ∈ told) ∧ (gate (who x.2)).evaluate h = true) ∧ ∃ r ∈ Check.at (endRule.on h) (checks M x.1 x.2), MissedTold M more gate x.1 log x.2 r)
      fun q n => q * round + (tests * round + (4 * round + total + 3 * (1 / 2 ^ 256))) + string + collisionErrorAt (10 + fields + t) (n + (tests + (queries + 35 + 2 ^ 32 * 34))) + 1 / 2 ^ 250 := by
  let Z := family M round fine more Known
  have short' c x : Few (checks M c x) (queries + 35 + 2 ^ 32 * 34) Any := by
    obtain ⟨i, a, b⟩ | ⟨i, p, o, π, y⟩ := x; · exact few_le (brief ..) (by omega)
    have s := R.slots i; have := Nat.clog_le_of_le_pow s; have := List.length_take_le (M i).slots y
    have rest b : Few ((M i).protocol.clientRest false p o π.1 b) 35 Any := few_le (few_rest (M i).protocol.toProtocol false p o π.1 b) (by show _ + Nat.clog 2 (M i).slots ≤ _; omega)
    have reads b file : Few ((M i).protocol.slotRead b file).run 34 Any := FewAlg.mono (a := 2 + Nat.clog 2 (M i).slots) (fun _ _ => trivial) (show FewAlg _ _ _ from few_slotRead (protocol := (M i).protocol.toProtocol) b file) (by omega)
    rw [checks]
    exact Counted.step (few ..) (fun b _ => Counted.step (rest b) (fun _ _ => Counted.mono (liftC (few_mapM (m := Det) fun file _ => reads b file)) (fun _ _ => trivial) (by omega)) (by omega)) (by omega)
  refine (game_at Z (k := 10 + fields) (t := t) (fun x => (List.length_append ..).trans_le (add_le_add le_rfl (narrow x))) (Fine := fun g => fine (pieceOf g)) rare (B := tests * round + (4 * round + total + 3 * (1 / 2 ^ 256))) (V := tests + (queries + 35 + 2 ^ 32 * 34))
    (answer := fun x : (Commitment × Commitment) × AnyFiles.Sent I => gate (who x.2) >>= fun g => (checks M x.1 x.2).run >>= fun r => pure (g, r)) (ruled := fun x => gate (who x.2) >>= fun g => (checks M x.1 x.2).run.underRule endRule >>= fun r => pure (g, r))
    (bad := fun told log x r => ((x.1.1 ∈ told ∧ x.1.2 ∈ told) ∧ r.1 = true) ∧ ∃ u ∈ r.2, MissedTold M more gate x.1 log x.2 u)
    (fun x => FewAlg.queryBound (Q := Any) (FewAlg.bind (tested _) (fun _ _ => FewAlg.bind (short' ..) (fun _ _ => trivial) (by omega)) (by omega))) (fun h x e => by simp only [evaluate_bind, evaluate_pure, evaluate_underRule, e])
    fun q h told log ⟨c, x⟩ qs H all good ok logged yes => ?_).via id (fun h told log x k => by simp only [evaluate_bind, evaluate_pure, evaluate_underRule, id]; exact k) fun _ _ => le_rfl
  simp only [evaluate_bind, evaluate_pure, asks_bind, asks_pure, List.append_nil, logged_append] at logged yes ⊢
  obtain ⟨⟨among, open'⟩, u, yes, no⟩ := yes
  have one := all c.1 among.1; have two := all c.2 among.2
  have known := opens _ h H logged.1 open'
  have told {f d} (e : Ended Z.X q h d log qs H) (k : Framed H f (digOfDigest d)) : Told more (gate (who x)) f d log :=
    let ⟨L, s, l, early⟩ := e.first; let ⟨root, n, m⟩ := k; ⟨h, L, H, good, s, l, logged.1, open', root, n, early _ m⟩
  have told₁ {f} := told (f := f) one; have told₂ {f} := told (f := f) two; clear told
  have p i := R.priced i (pieceOf (short (fn h)))
  have does := Check.does_of_at (c := checks M c x) yes
  suffices k : ¬ Z.Clean (short (fn h)) H ∧ (¬ Z.Clean (short (fn h)) H → Check.Costs h H (Z.weight (short (fn h)) H) (checks M c x) (4 * round + total + 3 * (1 / 2 ^ 256))) from
    ⟨k.1, by rw [List.map_append, List.sum_append]; exact add_le_add (atMost (tested _) (fun _ => iSup₂_le fun _ _ => Family.price_le ..) h) (k.2 k.1 logged.2)⟩
  replace logged := logged.2
  generalize Compiler.asks h (checks M c x).run = qs at does logged; clear all yes
  obtain ⟨i, a, b⟩ | ⟨i, pr, o, π, y⟩ := x
  · refine ⟨fun clean => no ?_, fun bad => ?_⟩
    · simp only [checks, Check.does_bind] at does
      obtain ⟨_, _, _, r1, ⟨_, _, _, r2, -, rfl⟩, rfl⟩ := does
      simp only [logged_append] at logged
      refine ⟨fun s => ?_, fun s => ?_⟩ <;> obtain ⟨f, rfl⟩ := Option.isSome_iff_exists.1 s
      · obtain ⟨_, _, _, r, -, rfl⟩ := Check.does_bind.1 r1; exact ⟨told₁ (lone_framed (part := (M i).model) (R.labels i (pieceOf (short (fn h))) false).2.2 r (logged_append.1 logged.1).1), (R.lone_shows i good known ok clean one (logged_append.1 logged.1).1).1 (passes i).1 (fun _ _ _ => (gives i _ _ _ _).1) r⟩
      · obtain ⟨_, _, _, r, -, rfl⟩ := Check.does_bind.1 r2; exact ⟨told₂ (lone_framed (part := (M i).guard) (R.labels i (pieceOf (short (fn h))) true).2.2 r (logged_append.1 logged.2.1).1), (R.lone_shows i good known ok clean two (logged_append.1 logged.2.1).1).2 (passes i).2 (fun _ _ _ => (gives i _ _ _ _).2) r⟩
    · have k := R.lone_costs (h := h) i good known bad
      refine (Check.costs_bind (f := fun _ => _) ?_ fun _ _ _ => Check.costs_last ?_ fun _ _ _ => le_rfl).mono (k c.1 []).2.2
      · cases a; exacts [fun _ => zero_le, Check.costs_last (k ..).1 fun _ _ _ => le_rfl]
      · cases b; exacts [fun _ => zero_le, Check.costs_last (k ..).2.1 fun _ _ _ => le_rfl]
  refine ⟨fun clean => no.2 ?_, fun bad => Check.costs_last (R.costs i good known bad _ _) fun b _ _ => (Family.weight_silent _ _ H ?_).le⟩
  · simp only [checks, Check.does_bind, Check.does_liftM] at does
    obtain ⟨⟨root, outcome⟩, _, _, r1, ⟨_, _, _, r2, ⟨rfl, rfl⟩, rfl⟩, rfl⟩ := does
    simp only [logged_append] at logged
    obtain ⟨-, lt, masks, mask, reply, verdict, holds, -, sealed⟩ := rest_sealed (protocol := (M i).protocol.toProtocol) good r2 logged.2.1
    obtain ⟨fr, z, z', ⟨mz, mz'⟩, w, ew, all⟩ := R.shows i good known one.of ok clean r1 logged.1
    have s := sealed (Fits := fun _ => True) ⟨⟨fun _ _ _ _ _ => rfl, fun _ _ _ _ _ => id⟩, trivial, R.words _ _ _ _ _ _ holds⟩
    obtain ⟨g, eg, right⟩ := all _ lt _ s pr rfl holds
    refine ⟨⟨told₁ fr.1, told₂ (no.1 ▸ fr.2)⟩, w, (one.extractor _ _ ((p i).1 false).1.1 mz.1 mz.2).trans ew, g, (two.extractor _ _ ((p i).1 true).1.1 (no.1 ▸ mz'.1) mz'.2).trans eg, right.1, fun v mem => right.2 v ?_⟩
    rw [evaluate_mapM] at mem; obtain ⟨file, mf, ef⟩ := List.mem_map.1 mem
    exact ((slot_read (protocol := (M i).protocol.toProtocol) (Check.does_of_at ef)).2 _ H good fun y hy => logged.2.2 y (by rw [asks_mapM]; exact List.mem_flatMap.2 ⟨file, mf, hy⟩)).2 _ _ s
  · rw [Check.asked_bind]
    refine silent_append.2 ⟨rest_silent (M i).protocol.toProtocol false pr _ _ b h, ?_⟩
    cases Check.at h ((M i).protocol.clientRest false pr o π.1 b); · exact silent_nil
    rw [Option.elim_some, show Check.asked h (liftM _) = _ from (Check.does_liftM.2 ⟨rfl, rfl⟩).2, asks_mapM]
    exact fun y hy => let ⟨file, _, hy⟩ := List.mem_flatMap.1 hy; slotRead_silent (M i).protocol.toProtocol b file h y hy
open Counted in
/-- As openGame, for openings that pass a gate. -/
theorem openTold (narrow : ∀ x, (more x).length ≤ 42) (part : I → Opening) (gate : I → Det Bool) (tested : ∀ i, Few (gate i) 138 Any) :
    Game 8 (fun h told log (x : Σ i, (part i).Secret × (part i).part.Randomness) => let P := part x.1; let c := ((P.part.commit P.pieces x.2.1 x.2.2).underRule endRule).evaluate h
      (gate x.1).evaluate h = true ∧ c ∈ told ∧ ¬(Told more (gate x.1) P.part.frame c log ∧ P.part.extractor P.extract c log = some x.2.1)) (broughtError 0) := by
  refine (game_at (Name := ℕ) ⟨AnyFiles.places more, 0, fun _ _ => ⟨Unit, ⊤, .reject, [], []⟩, fun _ _ _ => rfl⟩ (k := 52) (t := 0) (fun x => (List.length_append ..).trans_le (add_le_add le_rfl (narrow x)))
    (Fine := fun _ => True) (string := 0) (B := 0) (V := 138 + 2 ^ 48) (by simp)
    (answer := fun x : Σ i, (part i).Secret × (part i).part.Randomness => gate x.1 >>= fun g => (part x.1).part.commit (part x.1).pieces x.2.1 x.2.2 >>= fun c => pure (g, c))
    (ruled := fun x => gate x.1 >>= fun g => ((part x.1).part.commit (part x.1).pieces x.2.1 x.2.2).underRule endRule >>= fun c => pure (g, c))
    (bad := fun told log x r => r.1 = true ∧ r.2 ∈ told ∧ ¬(Told more (gate x.1) (part x.1).part.frame r.2 log ∧ (part x.1).part.extractor (part x.1).extract r.2 log = some x.2.1))
    (fun x => FewAlg.queryBound (Q := Any) (FewAlg.bind (tested _) (fun _ _ => FewAlg.bind ((part _).few ..) (fun _ _ => trivial) (by omega)) (by omega)))
    (fun h x e => by simp only [evaluate_bind, evaluate_pure, evaluate_underRule, e]) ?_).via id
      (fun h told log x k => by simp only [evaluate_bind, evaluate_pure, id]; exact k) fun q n => ?_
  · rintro q h c log ⟨i, w, r⟩ qs H all - - l bad
    simp only [evaluate_bind, evaluate_pure, asks_bind, logged_append] at l bad
    obtain ⟨yes, among, no⟩ := bad
    refine (no ?_).elim
    have ended := all _ among
    obtain ⟨root, m, reads⟩ := commit_opens (part i).opens.1 ended.good l.2.1
    have e : (part i).part.input h root.bytes = tagged 7 ((part i).part.frame ++ root.bytes) := by simp [Committed.input, Committed.fileHashes, (part i).opens.2]
    have n : (part i).part.frame.length + 32 * (part i).part.publicFiles.length + 32 = (unH ((part i).part.input h root.bytes)).length := by simp [e, unH_tagged, (part i).opens.2, Dig.length_bytes]
    obtain ⟨L, s, first, early⟩ := ended.first
    refine ⟨⟨h, L, H, ended.good, s, first, l.1, yes, root.bytes, root.length_bytes, e ▸ early _ m⟩, ?_⟩
    rw [ended.extractor _ _ (part i).opens.1.1 m (AnyFiles.last_mem (o := 32) (by decide) n), digAt_input _ h root.length_bytes, Dig.ofBytes_bytes, reads]
  · rw [mul_zero, zero_add, zero_add, zero_add, broughtError]
    refine le_add_right (add_le_add (le_add_left ?_) le_rfl)
    have : n + (138 + 2 ^ 48) ≤ n + 2 ^ 49 := by omega
    revert this; generalize n + (138 + _) = a, n + 2 ^ 49 = b; intro _
    rw [collisionErrorAt, collisionErrorAt]; gcongr; decide
end

open KL.Klv KL.Final FlashProve FlashProve.Compiler VerifiableInference HashCore.F128 AnyFiles Counted
open Final.Once Final.Once.Brought KL.Picked.Proof Proofs.Picked
open scoped ENNReal Classical
/-- As Wins, with the extractors of picked files. -/
def WinsTold (h : Hash) (told : List Commitment) (log : QueryLog) (m : KL.Picked.Message) : Prop := let s := m.1.1.files
  ((m.2.1.1 ∈ told ∧ m.2.1.2 ∈ told) ∧ (tie m.1.1).evaluate h = true) ∧
    s.outer.Wrong (Paths.takeBoth (s.kernel.takeOnce s.onceFrame)) s.safeguardPart m.1.1.weights m.1.1.safeguard (fun _ => s.ValidOutput) (fun _ => s.IsVerdict) (endRule.on h) m.2.1 log m.2.2
attribute [local irreducible] checks Paths.Outer.all in
theorem missedTold {h told log m} (wins : WinsTold h told log m) : let x := sent m
    ((x.1.1 ∈ told ∧ x.1.2 ∈ told) ∧ (tie (KL.Picked.who x.2).1.1.1.1).evaluate h = true) ∧ ∃ r ∈ Check.at (endRule.on h) (checks (member chair program) x.1 x.2), MissedTold (member chair program) Keyed.Brought.more (tie ·.1.1.1.1) x.1 log x.2 r := by
  obtain ⟨x, cs, ⟨seals, a, b⟩ | ⟨p, o, π, y⟩⟩ := m <;> obtain ⟨first, yes, no⟩ := wins <;> refine ⟨first, ?_⟩ <;> dsimp only at first yes no ⊢ <;> generalize endRule.on h = g at yes no ⊢
  · let q : Seat Stool := ((someSeat x, fun b => ((seals b).tag, (seals b).sealed)), someTag, [])
    have u := (lone x seals first.2 yes.1 cs.1 a).1 yes.2.1; have v := (lone x seals first.2 yes.1 cs.2 b).2 yes.2.2
    refine ⟨[], ?_, fun k => no ⟨fun s => ?_, fun s => ?_⟩⟩
    · show Check.at g (checks _ cs (.inl (q, a, b))) = _
      rw [checks, Check.at_bind, u, Option.bind_some, Check.at_bind, v]; rfl
    · obtain ⟨_, e⟩ := Option.isSome_iff_exists.1 (k.1 s).2; exact Option.isSome_iff_exists.2 ⟨_, (found (x := x.1)).1 (k.1 s).1 ((extracted q).1 e)⟩
    · obtain ⟨_, e⟩ := Option.isSome_iff_exists.1 (k.2 s).2; exact Option.isSome_iff_exists.2 ⟨_, (found (x := x.1)).2 (k.2 s).1 ((extracted q).2.1 e)⟩
  obtain ⟨l, pass, no⟩ := no
  let q := Brought.who ⟨x, π⟩
  obtain ⟨c₁, c₂⟩ := cs; cases yes
  exact ⟨l, (all x π first.2 g c₁ p o y).trans pass, rfl, fun ⟨t, w, a, g, b, valid, right⟩ => no ⟨w, (found (x := x.1)).1 t.1 ((extracted q).1 a), g, (found (x := x.1)).2 t.2 ((extracted q).2.1 b), (extracted q (c := default) (log := [])).2.2 valid, fun v m => (Final.Proof.right_iff ..).1 (right v m)⟩⟩
theorem broughtTold : Game 8 WinsTold (broughtError 0) :=
  (memberTold (t := 0) (Brought.roster (P := program) placed rfl) Final.Proof.rare (queries := Once.Proof.asked) (fields := 43) (tests := 138) narrowed (Brought.brief (P := program) placed rfl) alone
    (fun _ => ⟨fun _ => ⟨1, [], le_rfl, le_rfl, rfl⟩, fun _ => ⟨1, [], le_rfl, le_rfl, rfl⟩⟩)
    (Final.Keyed.Proof.tiedGives (S := system Brought.chair) (m := fun q => (Keyed.Brought.mode Brought.chair q.1.1, q.2.1)) (wide := fun q => Final.Proof.wide (Brought.chair q.1.1))
      fun q => Keyed.Brought.tagV ((Keyed.Brought.formed (placed · |>.toSeated) q.1.1).onceTagged _) _ ((Keyed.Brought.vouched (placed · |>.toSeated) q.1.1).onceTagged _))
    (tie ·.1.1.1.1) (fun _ => tie_few _) opensAt).via sent (fun _ _ _ _ => missedTold) fun _ _ => added

theorem commit_sizes (p : KL.Final.Picked) : let S := p.files.kernel
    41 * S.code.n + 46 + S.index.pieces.length ≤ 2 ^ 48 ∧ 41 * S.guard.code.n + 46 + S.index.pieces.length ≤ 2 ^ 48 := by
  intro S
  have : S.queries + S.guard.queries + 2 * S.index.counts.sum ≤ _ := (Final.Proof.renamed p).1.2
  have a : 41 * S.code.n + 46 ≤ S.queries := le_max_right _ _
  have b : 41 * S.guard.code.n + 46 ≤ S.guard.queries := le_max_right _ _
  have n := S.index.length_pieces
  omega
theorem later_decodes {Secret} {s : FlashProve.Iop.Scheme ℕ Secret} (k : s.Decodes) : (Proofs.Iop.later s).Decodes := fun string w r => k string w (r string)
def modelOpening (p : KL.Final.Picked) : KL.Picked.Opening := have yes := (Final.Proof.renamed p).1.1.passes
  ⟨_, weightsPart p, p.files.kernel.index.pieces, _, ⟨Final.Proof.opened (later_decodes ((loose p).decodes (Guarded.sides yes).1)) trivial, rfl⟩,
    fun _ _ => few_le (few_commit _ (small_salted ((loose p).sizes (Guarded.sides yes).1).1) rfl (Nat.zero_le _) ..) (commit_sizes p).1⟩
def safeguardOpening (p : KL.Final.Picked) : KL.Picked.Opening := have yes := (Final.Proof.renamed p).1.1.passes
  ⟨_, safeguardPart p, p.files.kernel.index.pieces, _, ⟨Final.Proof.opened (later_decodes (Guarded.index_decodes yes)) trivial, rfl⟩,
    fun _ _ => few_le (few_commit _ (small_salted (p.files.kernel.safe.sizes (Guarded.sides yes).2).1) rfl (Nat.zero_le _) ..) (commit_sizes p).2⟩

theorem opensModel : Game 8 (fun h told log (y : Σ x : KL.Final.Picked, (loose x).Weights × (weightsPart x).Randomness) =>
    let c := (((weightsPart y.1).commit y.1.files.kernel.index.pieces y.2.1 y.2.2).underRule endRule).evaluate h
    (tie y.1).evaluate h = true ∧ c ∈ told ∧ looseWeights y.1 c log ≠ some y.2.1) (broughtError 0) :=
  (openTold Bridge.Tie.spelled_few modelOpening tie tie_few).via (fun y => ⟨y.1, y.2⟩)
    (fun _ _ _ _ k => ⟨k.1, k.2.1, fun t => k.2.2 ((if_pos (Bridge.Tie.onceUnder (g := false) t.1)).trans t.2)⟩) fun _ _ => le_rfl

theorem opensSafeguard : Game 8 (fun h told log (y : Σ x : KL.Final.Picked, x.files.Safeguard × (safeguardPart x).Randomness) =>
    let c := (((safeguardPart y.1).commit y.1.files.kernel.index.pieces y.2.1 y.2.2).underRule endRule).evaluate h
    (tie y.1).evaluate h = true ∧ c ∈ told ∧ y.1.safeguard c log ≠ some y.2.1) (broughtError 0) :=
  (openTold Bridge.Tie.spelled_few safeguardOpening tie tie_few).via (fun y => ⟨y.1, y.2⟩)
    (fun _ _ _ _ k => ⟨k.1, k.2.1, fun t => k.2.2 ((if_pos (Bridge.Tie.onceUnder (g := true) t.1)).trans t.2)⟩) fun _ _ => le_rfl
end Proofs.Core
