-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Earlier.Page.PublishedGamesTwins
import Proofs.Bridge.Names
import Proofs.Bridge.Unlogged
import Proofs.Family.Expand
import Proofs.Family.PublishedGamesSlots
import Proofs.Family.PublishedTwins
import Proofs.Bridge.ProgramCalls
import Proofs.Bridge.Stated.Programs
/-! The page's theorems on the Lean verifier program. -/
noncomputable section
open scoped Classical
set_option maxRecDepth 20000
open Statements Statements.Surface Statements.Bridge Proofs.Calls

theorem Statements.Bridge.ite_iff {α} {a b : Prop} {_ : Decidable a} {_ : Decidable b} (e : a ↔ b) {x y : α} : (if a then x else y) = if b then x else y := if_congr e rfl rfl
attribute [local irreducible] Statements.explicitSlotVerifier Statements.explicitVerifier Statements.publishedProtocols flashProveCachingVerifier KL.Klv.verifyHeld KL.Klv.verifyKept fileDigest concreteHash in
theorem Bridge.verifierProgramDecidesAsExplicit : delta% New.verifierProgramDecidesAsExplicit := fun files n i => by
  obtain ⟨read, back, k⟩ := programCalls files n.old i
  refine ⟨read, back.new, fun build => ⟨fun x => ⟨lineFor x, in_line x⟩, fun keys cache ⟨first, a, b⟩ logging printed => ?_⟩⟩
  obtain ⟨one, two⟩ := k first a build keys cache b ⟨logging, printed⟩
  refine ⟨fun layout C C' π lines bySlot second written D D' is file no => ?_, fun written is given no g C string yes => ?_⟩
  · obtain ⟨x, y⟩ := one layout C ⟨π.weights, π.safeguard, C', π.batch, []⟩ lines bySlot
    cases second
    · obtain ⟨rfl, e⟩ : written = cache ∧ (D, D') = (C, C') := is
      exact (x file (apart no)).trans (ite_iff (by rw [eq_true e]; rfl))
    · obtain ⟨batch, slotString, is⟩ := is
      exact (y D D' batch slotString written is file (apart no)).trans (ite_iff .rfl)
  · have fin {f f'} (z) := two g.flag C string f f' z
    obtain rfl | ⟨own, common, rfl, parts⟩ := is
    · obtain _ | ⟨a, _ | _⟩ := no
      have := fin (f' := []) (.inl ⟨apart a, yes⟩); cases g
      exacts [⟨this.1, accepts_of .weights this.2⟩, ⟨this.1, accepts_of .safeguard this.2⟩]
    · obtain _ | ⟨a, _ | ⟨b, _ | _⟩⟩ := no
      have := fin (.inr ⟨own, common, parts, apart a, apart b, yes⟩); cases g
      exacts [⟨this.1, accepts_of .weights this.2⟩, ⟨this.1, accepts_of .safeguard this.2⟩]

attribute [local irreducible] Statements.sameWeightsVerifier KL.Bond.onKept KL.Bond.sealing KL.Hash.blake Readable.Room.written Published.rooms in
theorem Bridge.verifierProgramComparesAsExplicit : delta% New.verifierProgramComparesAsExplicit := fun files n _ => by
  obtain ⟨f, a, b⟩ := leanProgramComparesAlike files n.old
  refine ⟨f, fun C M r π part => a false C M r ⟨π.weights, π.safeguard, M, π.batch, part.1⟩ part.2, fun keys _ ⟨x, u, first, v, w⟩ log C M r π part => ?_⟩
  exact (b x u first v keys _ w log C ⟨π.weights, π.safeguard, M, π.batch, part.1⟩ r part.2).trans (by rw [(Bridge.unlogged files n.old log).2]; rfl)

theorem Statements.Bridge.seed_eq (l : Bytes) (k : ℕ) : Nat.ofDigits (2 ^ 32) ((List.range k).map fun i => number ((l.drop (4 * i)).take 4)) = number (l.take (4 * k)) := by
  have app (a b : Bytes) : number (a ++ b) = number a + 256 ^ a.length * number b := by simp only [number, List.map_append, Nat.ofDigits_append, List.length_map]
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.range_succ, List.map_append, Nat.ofDigits_append, ih, Nat.mul_succ, List.take_add, app, List.map_singleton, Nat.ofDigits_singleton, List.length_map, List.length_range, List.length_take]
    by_cases c : 4 * k ≤ l.length
    · rw [Nat.min_eq_left c, ← pow_mul, show (256 : ℕ) = 2 ^ 8 from rfl, ← pow_mul]; congr 3; omega
    · rw [List.drop_of_length_le (by omega)]; simp [number]

theorem Statements.Bridge.asks_iff (B : ClientBatch) (r x) : (∃ s, requestIn (KL.Entry.asked B.sent r) = some (x, s)) ↔ x ∈ (B.request r).map (·.1) := by
  have k := asked_eq B r
  rcases e : B.request r with _ | ⟨y, c, o⟩ <;> rw [e] at k
  · simp only [requestIn, k]; simp
  · rw [k.2, show (⟨_, _, _⟩ : KL.Klv.Asked) = lineFor (y, c, o) from rfl, in_line]; simp [eq_comm]

theorem Bridge.exitCodeTellsPass : delta% New.exitCodeTellsPass := fun files n build => by
  refine ⟨fun r => ⟨fun c lt on => ?_, fun sent x m => ?_⟩, fun sent records bySlot answers => ?_, (Proved.exitCodeTellsPass build ⟨none, default, .empty, [], []⟩ []).2.2.2.2⟩
  · let n := scoreNumbers c r.reply.length
    let B : ClientBatch := ⟨none, default, .empty, [], [⟨r.number, n.1, n.2.1, n.2.2, .empty, 0, .empty⟩]⟩
    obtain ⟨c', e⟩ := Option.isSome_iff_exists.1 (List.find?_isSome (xs := List.range 42) (p := fun c => r.listed.testBit c ∧ scoreNumbers c r.reply.length = (n.1, n.2.1, n.2.2)) |>.2 ⟨c, List.mem_range.2 lt, decide_eq_true ⟨on, rfl⟩⟩)
    refine ⟨B.sent, _, (asks_iff B r _).2 (Option.map_eq_some_iff.2 ⟨(⟨(recordPrompt r c').tail, r.reply, c', 0⟩, ByteArray.empty.toList, ByteArray.empty.toList), ?_, rfl⟩)⟩
    simp only [ClientBatch.request, B, List.find?_singleton, decide_true, if_true, bind, Option.bind_some, e]; rfl
  rotate_left
  · rcases bySlot with _ | ⟨y, l⟩
    · let B : ClientBatch := ⟨none, default, .empty, records, sent⟩
      obtain ⟨a, b, c, d, -⟩ := Proved.exitCodeTellsPass build B answers
      refine ⟨a, b.trans (by rw [List.map_const']; simp [B]), fun z => ⟨rfl, fun r m x u => c z r m x ((asks_iff B r x).1 u)⟩, fun z _ all => d z fun r m => ?_⟩
      obtain ⟨u, v, x, w, y⟩ := all r m
      exact ⟨u, v, x, (asks_iff B r x).1 w, y⟩
    · have yes : KL.Entry.AllYes (records.map (KL.Entry.asked sent)) ((y :: l).map fun x => ⟨x.slot, x.bits, x.opening.toByteArray⟩) (answers.splitAt records.length) ↔ answers = .replicate (records.length + (y :: l).length) true := by
        unfold KL.Entry.AllYes
        rw [and_iff_left (.inr (by simp)), List.splitAt_eq, List.map_const', List.map_const', List.length_map, List.length_map, Prod.mk.injEq]
        refine ⟨fun ⟨a, b⟩ => by rw [← List.take_append_drop records.length answers, a, b, List.replicate_append_replicate], ?_⟩
        rintro rfl; simp
      show KL.Entry.exit _ _ _ _ ∈ _ ∧ (KL.Entry.exit _ _ _ _ ≠ 1 ↔ _) ∧ (KL.Entry.exit _ _ _ _ = 0 → _) ∧ _
      refine ⟨?_, ?_, fun z => ?_, fun _ => nofun⟩ <;> unfold KL.Entry.exit at * <;> rw [if_neg (c := _ ∧ _) (fun k => by simpa using k.1.2)] at *
      · split <;> simp
      · split <;> rename_i k
        exacts [iff_of_true (by decide) ⟨by simp, yes.1 k⟩, iff_of_false (by decide) fun z => k (yes.2 z.2)]
      · split at z <;> cases z
  · let B : ClientBatch := ⟨none, default, .empty, [], sent⟩
    replace m := (asks_iff B r x).1 m
    obtain ⟨lt, out, words, -⟩ := request_of m
    have is : x.prompt = r.words ++ r.temperature :: r.prompt := (List.cons.inj words).2
    have eight : r.words.length = 8 := by simp [KL.Entry.Own.words]
    refine ⟨?_, out, fun some => ⟨x.decoded.score, Proofs.Tie.carries_iff.2 ⟨⟨some, lt, by simp [is, eight]; omega, ?_⟩, ?_⟩⟩⟩
    · replace m := Option.map_eq_some_iff.1 m
      obtain ⟨⟨x, _, _⟩, m, rfl⟩ := m
      simp only [ClientBatch.request, bind, pure, Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at m
      obtain ⟨_, -, _, f, rfl, -⟩ := m
      have := List.find?_some f; exact (of_decide_eq_true this).1
    · rw [is, List.take_left' eight, words_eq]
      refine List.forall_mem_map.2 fun i _ => (Nat.ofDigits_lt_base_pow_length (by decide) (List.forall_mem_map.2 fun b _ => b.toNat_lt)).trans_le ?_
      exact (Nat.pow_le_pow_right (by decide) ((List.length_map _).trans_le (List.length_take_le ..))).trans (by decide)
    · have seed : x.decoded.seed = number (r.seed.toList.take 32) := by
        show Nat.ofDigits _ (x.prompt.take 8) = _
        rw [is, List.take_left' eight, words_eq]; exact seed_eq _ 8
      have nine : x.prompt.drop 8 = r.temperature :: r.prompt := by rw [is, List.drop_left' eight]
      have heat : x.decoded.temperature = r.temperature := by
        show x.prompt.getD 8 0 = _
        rw [List.getD_eq_getElem?_getD, ← List.head?_drop, nine]; rfl
      have text : x.decoded.prompt = r.prompt := by
        show x.prompt.drop (8 + 1) = _
        rw [← List.drop_drop, nine]; rfl
      rw [← seed, ← heat, ← text, ← out]; rfl
