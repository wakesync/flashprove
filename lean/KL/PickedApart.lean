-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/PickedApart.lean: where a one-time file passes, any list decoder finds what the extractor finds, but with the error of the game on brought files. After KL/AnySide, KL/PickedBrought and KL/PickedExtract. -/
import KL.PickedBrought
import KL.PickedExtract
noncomputable section
namespace KL.Picked
section
open FlashProve FlashProve.Compiler VerifiableInference KL.AnyFiles MeasureTheory
open HashCore hiding Bytes
open HashCore.Game
open scoped ENNReal Classical
local notation "Det" => DeterministicOracleAlgorithm
variable {Name Secret : Type} [DecidableEq Name] {h : Hash} {H : Game.Log}
/-- The point in the sample tells the code words near the word apart. -/
def apart (Sep : Oracle → Bytes → Prop) (a : Oracle) : Option Unit := if Sep a.tail ((a.headD []).take 32) then some () else none
theorem first_apart {Z : Family Name} {part : Committed Name Secret} {string Sep errors claim more} (k : Begun Z h H part string Sep errors claim more) (good : Game.Good Z.X H) (of : Of (fn h) H) (sample : part.Samples Sep Z.bound)
    {c : Commitment} {weights : Bytes} {r : Bytes × Bytes × Bytes} {qs : List Bytes} (r1 : Check.Does h (Paths.firstWith part more string c weights) r qs) (logged : Logged h H qs) :
    ∃ y, (y, digOfDigest c) ∈ H ∧ (Z.Clean (short (fn h)) H → apart Sep (part.openAt H (digAt y part.rootAt)) = some ()) := by
  obtain ⟨head, root', index'⟩ := r
  unfold Paths.firstWith at r1
  rw [Reading.does_whole] at r1
  rw [Reading.read_bind] at r1
  obtain ⟨options, _, lo, rfl, r1⟩ := r1
  rw [Reading.read_bind] at r1
  obtain ⟨anchor, _, la, rfl, r1⟩ := r1
  rw [Reading.read_bind] at r1
  obtain ⟨copies, _, lc, rfl, r1⟩ := r1
  rw [Reading.read_bind] at r1
  obtain ⟨index, _, li, rfl, r1⟩ := r1
  rw [Reading.lift_bind] at r1
  obtain ⟨_, r1, rfl⟩ := r1
  rw [Reading.guard_bind] at r1
  obtain ⟨⟨-, ec⟩, r1⟩ := r1
  rw [Reading.lift_bind] at r1
  obtain ⟨_, r1, rfl⟩ := r1
  rw [Reading.does_bind] at r1
  obtain ⟨_, _, q3, _, r1, r3, rfl⟩ := r1
  rw [Reading.does_pure] at r3
  obtain ⟨e, rfl, rfl⟩ := r3
  obtain ⟨rfl, rfl, rfl⟩ : head = _ ∧ root' = _ ∧ index' = _ := by simpa only [Prod.mk.injEq] using e
  rw [Reading.does_bind] at r1
  obtain ⟨tree, _, _, _, r0, r1, rfl⟩ := r1
  obtain ⟨salt, answer, -, -, ltree, lans, -, -, ea, rfl⟩ := does_unseal.1 r0
  rw [Reading.does_bind] at r1
  obtain ⟨found, _, q4, _, r1, r3, rfl⟩ := r1
  rw [Reading.does_guard] at r3
  obtain ⟨rfl, rfl, rfl⟩ := r3
  simp only [Committed.commitment, asks_bind, asks_digestOf, logged_append, logged_cons, logged_nil, evaluate_bind,
    evaluate_digestOf, and_true, List.append_nil] at logged ec ⊢
  obtain ⟨⟨-, l7⟩, -, ⟨l1, l0⟩, l4⟩ := logged
  have lsample : ((part.point tree).evaluate h ++ answer).length = 32 + part.answerLength := by
    rw [List.length_append, point_length, lans]
  have opened := openAt_seal good l1 ltree lsample

  rw [← Dig.ofBytes_bytes (fn h (part.sealInput _ _)), ← ea] at opened
  clear ea
  generalize hfh : part.fileHashes.evaluate h = fh at *
  have lf : fh.length = 32 * part.publicFiles.length := hfh ▸ fileHashes_length part
  obtain ⟨okA, okC, reg⟩ := k.regular
  obtain ⟨-, sound0⟩ := Z.start_sound good of (errors := [Z.bound])
    (claim := Sep (Compiler.oracleAt H part.anchor.2 (Dig.ofBytes tree))) (does_sampling (part := part) tree []) l0 (by simp)
    ⟨by decide, by simp, fun _ => trivial⟩ fun d L s => by
      have xt : digAt (firstInput part.sampleLabel (tree ++ part.sampleFrame)) part.pointAt = Dig.ofBytes tree := first_digAt _ [] _ _ rfl ltree
      rw [(k.point tree ltree).2 _ _ s, Committed.pointSpot, ← oracleAt_stable good s (seen_place List.mem_cons_self (extra_mem (k.point tree ltree).1)) okA, xt]
      rfl
  subst ec
  refine ⟨_, l7, fun nb => ?_⟩
  have ya : digAt (tagged 7 (part.frame ++ fh ++ anchor)) part.rootAt = Dig.ofBytes anchor := by
    rw [← List.append_nil anchor, tagged_digAt 7 _ _ _ (by simp [Committed.rootAt, lf]) la, List.append_nil]
  rw [ya, opened]
  exact if_pos (by rw [sampled, List.tail_cons, List.headD_cons, List.take_left' (point_length part tree)]; exact sound0 nb (sample _ (oracleAt_holds _ _ _)))
theorem lone_apart {N S : Type} [DecidableEq N] {Z : Family N} {part : Committed N S} {K : Option (Key N)} {pieces s : List Bytes} {Sep errors claim more} (good : Game.Good Z.X H) (drawn : (drawString pieces).evaluate h = s)
    (k : (∀ x ∈ K, x.Under H) → Begun Z h H part s Sep errors claim (rootOf K).toList) (same : Z.X = AnyFiles.places more) (none : part.publicFiles = []) (sample : part.Samples Sep Z.bound) (clean : Z.Clean (short (fn h)) H)
    {q c log all file r qs} (ended : Ended Z.X q h c log all H) (does : Check.Does h (loneBy K part pieces c file) r qs) (logged : Logged h H qs) : part.extractor (apart Sep) c log = some () := by
  rw [loneBy, Check.does_bind] at does
  obtain ⟨_, _, _, r0, does, rfl⟩ := does
  rw [Check.lift_bind, drawn] at does
  obtain ⟨_, run, rfl⟩ := does
  simp only [logged_append] at logged; obtain ⟨l0, -, l⟩ := logged
  have k := k fun x e => (Key.passed (by rwa [show K = some x from e] at r0) l0).1
  obtain ⟨y, my, shown⟩ := first_apart k good ended.of sample run l
  obtain ⟨root, n, m⟩ := firstWith_input run l
  rw [Committed.input, List.length_eq_zero_iff.1 ((fileHashes_length part).trans (by rw [none]; rfl)), List.append_nil] at m
  have := shown clean
  rwa [Committed.rootAt, ← ended.extractor part (apart Sep) k.regular.1 my (same ▸ good.inj m my ▸ last_mem (o := 32) (by decide) (by simp [unH_tagged, n, none]))] at this
variable {N O V I : Type} [DecidableEq N] {M : I → AnyFiles.Member N O V} {round total : ℝ≥0∞} {fine : (Bytes → Dig) → Prop} {more : Bytes → List Dig} {Known : I → AnyFiles.Step → Game.Log → Prop}
open Counted in
theorem memberApart [Inhabited O] (R : Roster M round total fine more Known) {string} (rare : ∫⁻ h, (if ¬ fine (pieceOf (short (fn h))) then 1 else 0) ∂μ ≤ string) {queries fields tests t : ℕ} (narrow : ∀ x, (more x).length ≤ fields)
    (brief : ∀ i c a b, Few (checks M c (.inl (i, a, b))) queries Any) (gate : I → Det Bool) (tested : ∀ i, Few (gate i) tests Any) (opens : ∀ i h H, Logged h H (Compiler.asks h (gate i)) → (gate i).evaluate h = true → ∀ k, Known i k H) :
    Game (8 + t) (fun h told log (x : (Commitment × Commitment) × I × Option Bytes × Option Bytes) => let m := M x.2.1
      ((x.1.1 ∈ told ∧ x.1.2 ∈ told) ∧ (gate x.2.1).evaluate h = true) ∧ (Check.at (endRule.on h) (checks M x.1 (.inl x.2))).isSome ∧
        ¬((x.2.2.1.isSome → m.model.extractor (apart m.Sep) x.1.1 log = some ()) ∧ (x.2.2.2.isSome → m.guard.extractor (apart m.Sep') x.1.2 log = some ())))
      fun q n => q * round + (tests * round + (4 * round + total + 3 * (1 / 2 ^ 256))) + string + collisionErrorAt (10 + fields + t) (n + (tests + queries)) + 1 / 2 ^ 250 := by
  let Z := family M round fine more Known
  refine (game_at Z (k := 10 + fields) (t := t) (fun x => (List.length_append ..).trans_le (add_le_add le_rfl (narrow x))) (Fine := fun g => fine (pieceOf g)) rare (B := tests * round + (4 * round + total + 3 * (1 / 2 ^ 256))) (V := tests + queries)
    (answer := fun x : (Commitment × Commitment) × I × Option Bytes × Option Bytes => gate x.2.1 >>= fun g => (checks M x.1 (.inl x.2)).run >>= fun r => pure (g, r)) (ruled := fun x => gate x.2.1 >>= fun g => (checks M x.1 (.inl x.2)).run.underRule endRule >>= fun r => pure (g, r))
    (bad := fun told log x r => let m := M x.2.1; ((x.1.1 ∈ told ∧ x.1.2 ∈ told) ∧ r.1 = true) ∧ r.2.isSome ∧ ¬((x.2.2.1.isSome → m.model.extractor (apart m.Sep) x.1.1 log = some ()) ∧ (x.2.2.2.isSome → m.guard.extractor (apart m.Sep') x.1.2 log = some ())))
    (fun x => FewAlg.queryBound (Q := Any) (FewAlg.bind (tested _) (fun _ _ => FewAlg.bind (brief ..) (fun _ _ => trivial) (by omega)) (by omega))) (fun h x e => by simp only [evaluate_bind, evaluate_pure, evaluate_underRule, e])
    fun q h told log z qs H all good ok logged yes => ?_).via id (fun h told log x k => by simp only [evaluate_bind, evaluate_pure, evaluate_underRule, id]; exact k) fun _ _ => le_rfl
  obtain ⟨c, i, a, b⟩ := z
  simp only [evaluate_bind, evaluate_pure, asks_bind, asks_pure, List.append_nil, logged_append] at logged yes ⊢
  obtain ⟨⟨among, open'⟩, yes, no⟩ := yes
  obtain ⟨u, yes⟩ := Option.isSome_iff_exists.1 yes
  have known := opens _ h H logged.1 open'
  have does := Check.does_of_at (c := checks M c (.inl (i, a, b))) yes
  suffices k : ¬ Z.Clean (short (fn h)) H ∧ (¬ Z.Clean (short (fn h)) H → Check.Costs h H (Z.weight (short (fn h)) H) (checks M c (.inl (i, a, b))) (4 * round + total + 3 * (1 / 2 ^ 256))) from
    ⟨k.1, by rw [List.map_append, List.sum_append]; exact add_le_add (atMost (tested _) (fun _ => iSup₂_le fun _ _ => Family.price_le ..) h) (k.2 k.1 logged.2)⟩
  replace logged := logged.2
  generalize Compiler.asks h (checks M c (.inl (i, a, b))).run = asked at does logged; clear yes
  refine ⟨fun clean => no ?_, fun bad => ?_⟩
  · simp only [checks, Check.does_bind] at does
    obtain ⟨_, _, _, r1, ⟨_, _, _, r2, -, rfl⟩, rfl⟩ := does
    simp only [logged_append] at logged
    refine ⟨fun s => ?_, fun s => ?_⟩ <;> obtain ⟨f, rfl⟩ := Option.isSome_iff_exists.1 s
    · obtain ⟨_, _, _, r, -, rfl⟩ := Check.does_bind.1 r1
      exact lone_apart («Z» := Z) good (R.string_eq i) (fun u => (dressed (R.begun good known false u)).1) rfl (R.labels i (pieceOf (short (fn h))) false).2.2 (R.samples i (pieceOf (short (fn h))) false) clean (all c.1 among.1) r (logged_append.1 logged.1).1
    · obtain ⟨_, _, _, r, -, rfl⟩ := Check.does_bind.1 r2
      exact lone_apart («Z» := Z) good (R.string_eq i) (fun u => (dressed (R.begun good known true u)).1) rfl (R.labels i (pieceOf (short (fn h))) true).2.2 (R.samples i (pieceOf (short (fn h))) true) clean (all c.2 among.2) r (logged_append.1 logged.2.1).1
  have k := R.lone_costs (h := h) i good known bad
  refine (Check.costs_bind (f := fun _ => _) ?_ fun _ _ _ => Check.costs_last ?_ fun _ _ _ => le_rfl).mono (k c.1 []).2.2
  · cases a; exacts [fun _ => zero_le, Check.costs_last (k ..).1 fun _ _ _ => le_rfl]
  · cases b; exacts [fun _ => zero_le, Check.costs_last (k ..).2.1 fun _ _ _ => le_rfl]
end
open KL.Klv KL.Final FlashProve FlashProve.Compiler VerifiableInference HashCore.F128 AnyFiles Counted
open Final.Once Final.Once.Brought
open scoped ENNReal Classical
/-- **A list decoder**: for a row of a word it gives a code word near the row that fits the answers at the points, if there is one, and else zero. -/
structure Decoder where
  row : Code → (f ans z : List ℕ → ZMod p128) → ℕ → ℕ → ZMod p128
  finds : ∀ C f ans z r, if ∃ w, rowF Word.point w f ans z r C then rowF Word.point (row C f ans z r) f ans z r C else row C f ans z r = 0
theorem someDecoder : Nonempty Decoder := ⟨fun C f ans z r => if h : ∃ w, rowF Word.point w f ans z r C then h.choose else 0, fun _ _ _ _ _ => by split <;> rename_i h; exacts [h.choose_spec, rfl]⟩
/-- The entries that the decoder gives, row by row, for the sample and word of a reading. -/
def Decoder.entries (D : Decoder) (S : System p128) (a : Oracle) : List ℕ → ZMod p128 :=
  S.payload (clip [S.code.len - 1, S.rows - 1] fun l => D.row S.code (oracleLeaf S.code.n S.rows a.tail) (readLeaf [1, S.rows - 1] ((a.headD []).drop 32)) (samplePoints p128 ((a.headD []).take 32)) (l.getD 1 0) (l.headD 0))
/-- One-time files pass at brought files that tie (Wrong, with extractors that find nothing, says that one is given and that all pass), and an extracted secret isn't what reading and decoder give. -/
def Differs (D : Decoder) (h : Hash) (told : List Commitment) (log : QueryLog) (m : Brings × (Commitment × Commitment) × (Bool → Paths.Indexed Tag) × Option Bytes × Option Bytes) : Prop := let s := m.1.1.files; let c := m.2.1; let x := m.2.2; let S := s.kernel
  ((c.1 ∈ told ∧ c.2 ∈ told) ∧ (tie m.1.1).evaluate h = true) ∧ s.outer.Wrong (Paths.takeBoth (S.takeOnce s.onceFrame)) s.safeguardPart (fun _ _ => none (α := s.Weights)) (fun _ _ => none (α := s.Safeguard)) (fun _ _ _ _ => True) (fun _ _ _ _ _ _ => True) (endRule.on h) c log (.inl x) ∧
    ¬((x.2.1.isSome → ∀ w ∈ s.extractor c.1 log, ∃ a ∈ (Looks.reading s.protocols.model c.1).run (preimage log), w.1 = D.entries S.model a) ∧
      (x.2.2.isSome → ∀ g ∈ s.safeguardExtractor c.2 log, ∃ a ∈ (Looks.reading s.safeguardPart c.2).run (preimage log), g.1 = clip S.toPair.bare (D.entries S.safe a)))
namespace Proof
theorem decoded (D : Decoder) {S : System p128} (yes : S.accepts) (pt : S.pt = Word.point) {a : Oracle} (sep : apart S.scheme.Separates a = some ()) :
    S.payload (valueF S.pt (oracleLeaf S.code.n S.rows a.tail) (readLeaf [1, S.rows - 1] ((a.headD []).drop 32)) (samplePoints p128 ((a.headD []).take 32)) S.rows S.code) = D.entries S a := by
  obtain ⟨hj, ht, h0, rest⟩ := of_decide_eq_true yes
  exact anyDecoder { S with Format := fun _ => True } (CodesKit.johnson_iff.1 (hj false : S.code.johnson)).1 ⟨rest.2.1.2, h0⟩ _ _ _ _ (fun r _ => by have := D.finds S.code (oracleLeaf S.code.n S.rows a.tail) (readLeaf [1, S.rows - 1] ((a.headD []).drop 32)) (samplePoints p128 ((a.headD []).take 32)) r; rw [← pt] at this; exact this) (Option.ite_none_right_eq_some.1 sep).1 ⟨_, clip_clip .., trivial⟩ (dif_pos ⟨clip_clip .., trivial⟩)
theorem reads (D : Decoder) (q : Seat Stool) (c log) : let M := member chair program q; let s := q.1.1.1.1.files; let S := s.kernel
    (M.model.extractor (apart M.Sep) c log = some () → ∀ w ∈ s.extractor c log, ∃ a ∈ (Looks.reading s.protocols.model c).run (preimage log), w.1 = D.entries S.model a) ∧
    (M.guard.extractor (apart M.Sep') c log = some () → ∀ g ∈ s.safeguardExtractor c log, ∃ a ∈ (Looks.reading s.safeguardPart c).run (preimage log), g.1 = clip S.toPair.bare (D.entries S.safe a)) := by
  intro M s S
  have yes := Guarded.sides (Final.Proof.renamed q.1.1.1.1).1.1.passes
  have u : M.model.extractor (apart M.Sep) = s.protocols.model.extractor (apart S.model.scheme.Separates) := by computes
  have v : M.guard.extractor (apart M.Sep') = s.safeguardPart.extractor (apart S.safe.scheme.Separates) := by computes
  have u' : s.extractor = s.protocols.model.extractor S.model.scheme.extract := by computes
  have v' : s.safeguardExtractor = s.safeguardPart.extractor S.indexScheme.extract := by computes
  rw [u, v, u', v']; simp only [(extractor_reads ..).1]
  constructor <;> intro sep w m <;> obtain ⟨a, e, sep⟩ := Option.bind_eq_some_iff.1 sep <;> rw [e, Option.bind_some] at m <;> obtain ⟨_, ⟨⟩⟩ := Option.dite_none_right_eq_some.1 m
  exacts [⟨a, e, decoded D yes.1 rfl sep⟩, ⟨a, e, congrArg (clip S.toPair.bare) (decoded D yes.2 rfl sep)⟩]
end Proof
attribute [local irreducible] checks in
open Picked.Proof in
/-- **Any list decoder serves**, wherever a one-time file passes. -/
theorem decoderGame (D : Decoder) (t : ℕ) : Game (8 + t) (Differs D) (broughtError t) := by
  refine (memberApart (t := t) (Brought.roster (P := program) placed rfl) Final.Proof.rare (queries := Once.Proof.asked) (fields := 43) (tests := 138) narrowed alone (tie ·.1.1.1.1) (fun _ => tie_few _) opensAt).via
    (fun m => (m.2.1, ((someSeat m.1, fun b => ((m.2.2.1 b).tag, (m.2.2.1 b).sealed)), someTag, []), m.2.2.2)) ?_ fun q n => le_trans (by unfold collisionErrorAt; gcongr <;> omega) added
  rintro h told log ⟨x, cs, seals, a, b⟩ ⟨first, ⟨yes, -⟩, no⟩
  dsimp only at first yes no ⊢
  have u := (lone x seals first.2 yes.1 cs.1 a).1 yes.2.1; have v := (lone x seals first.2 yes.1 cs.2 b).2 yes.2.2
  let q : Seat Stool := ((someSeat x, fun b => ((seals b).tag, (seals b).sealed)), someTag, [])
  refine ⟨first, ?_, fun k => no ⟨fun s => (reads D q cs.1 log).1 (k.1 s), fun s => (reads D q cs.2 log).2 (k.2 s)⟩⟩
  show (Check.at (endRule.on h) (checks _ cs (.inl (q, a, b)))).isSome = true
  rw [checks, Check.at_bind, u, Option.bind_some, Check.at_bind, v]; rfl
end KL.Picked
