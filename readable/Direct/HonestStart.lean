-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The start of a proof, for the honest prover. -/
import Direct.HonestStackTest
import Direct.HonestPath
import Prover.Texts
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical
attribute [-instance] Readable.Direct.decoded Readable.Direct.strict
namespace Readable.Direct
open KL Finset
attribute [local irreducible] prime
variable [Setting] {A : Aim} {o o' o'' : Oracles.V} {s s' s'' : State} {L L' L'' : Ledger} {sheet : Sheet} {i : ℕ} {z : Stack.V}
local notation "c" => cardCount
variable {x : Oracle.V} {w : Rows}
/-- A word that the prover keeps, with right answers. -/
structure Ledger.Keeps (L : Ledger) (x : Oracle.V) : Prop where
  (known : L.Known x) (cards : c ∣ x.code.length ∧ c ∣ x.code.randomness)
  fine : ∀ h (D : Decoding) μ, L.Allows h D μ → x.Fine ∧ x.Answered
theorem Ledger.Keeps.took {δ : [Decoding] → _} (h : L.Keeps x) (a : Took o o' s s' L L' @δ) : L'.Keeps x :=
  ⟨(a.after.grown a.sure).keeps h.known, h.cards, fun g D μ u => h.fine g D μ (a.after.allows g D μ u).1⟩
/-- Nothing was sent or written. -/
structure Ledger.Fresh (L : Ledger) : Prop where
  (going : ¬L.ended) (masked : L.masked = fun _ => none) (barred : ∀ x, ¬L.barred x) (written : L.mind.get "written" = 0) (secret : L.mind.get "secret" = 0)
  rows : ∀ id, ∀ w ∈ L.words id, L.mind.rows id = w.value ∧ w.id = id ∧ id ≠ indexWord ∧ ∀ h h' : Hid, h.leaves = h'.leaves → w.load h = w.load h'
  own : L.own = {}
/-- The prover holds the kept rows. -/
theorem Ledger.fresh_start {Q : Play} {path valid} (h : ∀ w ∈ Q.kept, w.id ≠ indexWord ∧ ∀ h h' : Hid, h.leaves = h'.leaves → w.load h = w.load h') :
    Fresh { path, valid, mind := .start Q.keptAt, words := Q.keptAt } := ⟨id, rfl, nofun, by simp [Mind.start], by simp [Mind.start], fun i w m =>
  let ⟨a, b⟩ := of_keptAt m; ⟨by simp [Mind.start, Mind.rows, show Q.keptAt i = some w from m], b, b ▸ h w a⟩, rfl⟩
theorem kept_answers {id n rows source} (C : KL.Code) (_ : rows ≠ 0) (h y) :
    (keptRows id n rows C.len 0 C.skip source).answers h y = answersF C rows y (h.leaves source) := by
  rw [answersF_eq]; refine clip_congr fun l m => sum_congr rfl fun e a => ?_
  obtain ⟨i, -, r, hr, rfl⟩ := m.two
  simp [beyond, Rows.value, keptRows, clip_in _ (In.pair (Nat.le_sub_one_of_lt (mem_range.1 a)) (show r ≤ rows - 1 from hr))]
namespace Ledger.Fresh
variable (fresh : L.Fresh)
include fresh
theorem think {f} (same : ∀ name ∈ ["secret", "written", "rows"], (f L.mind).get name = L.mind.get name) : (L.think f).Fresh :=
  { fresh with written := (same _ (by simp)).trans fresh.written, secret := (same _ (by simp)).trans fresh.secret
               rows := fun i w m => (fresh.rows i w m).imp_left (congrFun (same "rows" (by simp)) i).trans }
theorem index (v) : (L.think (·.index v)).Fresh := { fresh with
  written := (Mind.get_set_ne (by decide)).trans fresh.written, secret := (Mind.get_set_ne (by decide)).trans fresh.secret
  rows := fun i w m => (fresh.rows i w m).imp_left ((congrFun Mind.get_set i).trans (Function.update_of_ne (fresh.rows i w m).2.2.1 ..)).trans }
theorem settled {id} (m : w ∈ L.words id) (pos : w.rows ≠ 0) : L.Settled w.value :=
  .rows m (fun h h' e => (fresh.rows id w m).2.2.2 h h' e.leaves) (Nat.pos_of_ne_zero pos)
variable {tails source : ℕ} (m : keptRows x.word.id x.code.n x.rows (x.code.randomness + x.code.length) tails x.code.padStart source ∈ L.words x.word.id)
  (pos : x.rows ≠ 0)
include m pos
theorem keeps (le : tails ≤ x.code.randomness) (two : x.code.points = 2) (cards : c ∣ x.code.length ∧ c ∣ x.code.randomness) (fine : ∀ D : Decoding, ¬D.lucky → x.Fine)
    (answers : ∀ h, L.path h → ∀ w ∈ L.words x.word.id, clip [1, x.rows - 1] x.answers = w.answers h x.points) : L.Keeps x :=
  have r := fresh.rows _ _ m; have k : L.Knows x := (if_neg r.2.2.1).mpr ⟨_, m, rfl, rfl, rfl, rfl, two.symm, rfl, rfl, le⟩
  ⟨⟨pos, k, r.1 ▸ fresh.settled m pos⟩, cards, fun h D μ u => ⟨fine D u.plain, fun p a row b => by
    rw [k.value u, r.1, ← clip_in x.answers.entry (In.pair (Nat.le_of_lt_succ (two ▸ a)) (Nat.le_sub_one_of_lt b)), answers h u.path _ m]
    exact Rows.answers_at rfl _ _ (a.trans_eq two) b⟩⟩
theorem copies {n} (e : tails = x.code.randomness) (pad : x.code.padStart ≤ x.code.randomness)
    (m' : keptRows KL.copy n x.rows (x.code.randomness + x.code.length) tails x.code.padStart source ∈ L.words KL.copy) : L.Copies x :=
  ⟨_, m', ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, fresh.settled m' pos, pad, fun h D μ u i a row b => by
    rw [Oracle.V.value, u.rows x (.inl (Option.isSome_of_mem m)), (fresh.rows _ _ m).1]; simp [Rows.value, keptRows, clip, e]⟩
end Ledger.Fresh
theorem keeps_index {v errors} (id : x.word.id = indexWord) (pos : x.rows ≠ 0) (code : x.code.randomness = 0 ∧ x.code.padStart = 0 ∧ x.code.points = 2 ∧ x.code.n ≤ 2 ^ 35)
    (cards : c ∣ x.code.length) (fine : ∀ D : Decoding, ¬D.lucky → x.Fine) (word : x.word.word = coded x.code.n x.code.length x.rows (Setting.start 0) v errors)
    (none : ∀ l, In l [x.code.n - 1, x.rows - 1] → errors l = 0)
    (answers : x.answers.entry = coded 2 x.code.length x.rows x.points v 0) (rows : L.mind.rows indexWord = fun _ => v) : L.Keeps x := by
  have len : x.code.decoded.len = x.code.length := by rw [← zero_add x.code.length, ← code.1]; rfl
  have k : L.Knows x := (if_pos id).mpr fun h _ => ⟨fun _ _ => by rw [rows], fun i a row b => by
    rw [Oracle.V.rowsWord, word, rows, len, coded, clip_in _ (In.pair (by omega) (by omega)), none _ (In.pair (by omega) (by omega)), Setting.dom.2, domLeaf,
      List.headD_cons,
      clip_in _ (.cons (show i ≤ _ by omega) .nil)]; simp [evalF]⟩
  refine ⟨⟨pos, k, id ▸ rows ▸ .const v⟩, ⟨cards, code.1 ▸ dvd_zero _⟩, fun h D μ u => ⟨fine D u.plain, fun p a row b => ?_⟩⟩
  rw [k.value u, id, rows, answers, len, code.2.1, coded, clip_in _ (In.pair (by omega) (by omega))]; simp [pastF]
/-- A stack at the start. -/
def Ledger.Stands (L : Ledger) (z : Stack.V) : Prop := (Stack.idle.V z ∧ z.blocks = [] ∧ z.onFold = none) ∧ (z.oracle.rows ≠ 0 →
  L.Keeps z.oracle ∧ z.oracle.code.points = 2 ∧ c * z.limbs * z.width ∣ z.oracle.code.length ∧ z.width = 2 ^ log2 z.width)
def _root_.Readable.Frame.kept (f : Frame) (id tails source : ℕ) : Rows :=
  keptRows id f.n (f.cards * f.rows.sum) (f.randomness + f.length) tails (padStartOf f.randomness) source
theorem wp_stands [Judge] {word : WordV} {answers points : LeafV} {randomness length width} (shape : answers.shape = [2, word.rows])
    (keeps : ∀ t, let x : Oracle.V := ⟨{ n := word.n, t, randomness, padStart := padStartOf randomness, length }, word.rows, word, answers, points⟩
      word.rows ≠ 0 → c ∣ length ∧ c ∣ randomness → (∀ D : Decoding, ¬D.lucky → x.Fine) → L.Keeps x) :
    wp (newStack.V word answers points randomness length width) s fun z s' => s' = s ∧ L.Stands z ∧ ∃ t, z = { (default : Stack.V) with
      width, oracle := ⟨{ n := word.n, t, randomness, padStart := padStartOf randomness, length }, word.rows, word, answers, points⟩ } := by
  let _ : Decoding := ⟨0, ⊤, False⟩
  refine wp_mono (wp_newStack shape nofun) ?_
  rintro _ _ ⟨rfl, ⟨a, b, -⟩, f, t, rfl⟩
  exact ⟨rfl, ⟨⟨rfl, rfl, rfl⟩, fun r => let ⟨_, d, e, g, i⟩ := (f 0 none ‹_›).oracle r; ⟨keeps t r ⟨(dvd_mul_of_dvd_left (dvd_mul_right ..) _).trans e, g⟩
    fun _ n => ⟨a, b, (n · |>.elim), (n · |>.elim)⟩, d, e, i⟩⟩, t, rfl⟩
theorem wp_keptStack [Judge] {f : Frame} {word width tails source} (fresh : L.Fresh) (m : f.kept word tails source ∈ L.words word) (le : tails ≤ f.randomness)
    (answers : ∀ h, L.path h → clip [1, f.cards * f.rows.sum - 1] (Setting.start (word + 1)) = (f.kept word tails source).answers h (Setting.start (word + 2))) :
    wp (f.stackV word width) s fun z s' => s' = s ∧ L.Stands z ∧ z.width = width ∧ z.oracle.word.id = word ∧ z.oracle.rows = f.cards * f.rows.sum ∧
      ∃ t, z.oracle.code = { n := f.n, t, randomness := f.randomness, padStart := padStartOf f.randomness, length := f.length } :=
  wp_mono (wp_stands rfl fun _ pos cards fine => fresh.keeps m pos le rfl cards fine fun h p _ e => by cases m.symm.trans e; exact answers h p)
    (by rintro _ _ ⟨a, b, t, rfl⟩; exact ⟨a, b, rfl, rfl, rfl, t, rfl⟩)
/-- **The start**, with these stacks. -/
theorem sure_start {stack : Array Stack.V} (fresh : L.Fresh) (some : ∃ h, L.path h) (empty : s.known = 0 ∧ s.terms = 0 ∧ s.pending = [])
    (sizes : 0 < c ∧ Setting.parameters.folds ∈ [1, 2]) (each : ∀ z ∈ stack, L.Stands z)
    (e : o = ⟨stack, #[], #[], none, none, [], [], [], [], [], [], [], [], [], none, false, []⟩) :
    o.Sure s L ∧ ∀ h (D : Decoding) μ, L.Allows h D μ → o.Holds μ s 0 := by
  simp only [Ledger.Stands, Stack.idle.V, decide_eq_true_eq, List.isEmpty_iff, Option.isNone_iff_eq_none] at each
  rw [e]
  refine ⟨⟨⟨fresh.going, by simp [Ledger.masks, fresh.masked], fun i w m h h' u _ => (fresh.rows i w m).2.2.2 h h' u.leaves,
    by simp [Ledger.Solved, Ledger.masksLate, Ledger.late, fresh.own]⟩, some, fun h D μ u => ⟨?_, ?_⟩,
    fun i w m => (fresh.rows i w m).imp_right And.left, fun _ _ _ _ => by simp [Mind.secret, fresh.secret],
    fun k l m => ?_, fun _ _ _ m => (fresh.barred _ m).elim, by simp, by simp [Oracles.V.pools],
    ⟨by simp, fun z m r => ((each z m).2 r).1.known⟩, by simp, by simp, nofun⟩, fun h D μ u => ⟨?_, by simp, fun z m => ⟨by simp [each z m], by simp [each z m],
      fun _ _ _ => ⟨u.good .., by simp⟩⟩, by simp⟩⟩
  · constructor
    case state => exact ⟨fun k => by rw [empty.2.1]; exact ⟨Lin.zero, by simp⟩, sizes⟩
    case opened => exact (u.plain · |>.elim)
    case stack => exact ⟨fun z m => ⟨⟨fun r => let ⟨a, b, d, e⟩ := (each z m).2 r; ⟨(a.fine h D μ u).1, b, d, a.cards.2, e⟩, by simp [each z m], by simp [each z m],
      (u.plain · |>.elim), (u.plain · |>.elim), by simp [each z m], by simp [each z m]⟩, by simpa using (each z m).1.1.2.2.2.2⟩, by simp⟩
    case named => exact ⟨by simp, fun z m => by simp [each z m]⟩
    all_goals simp [empty]
  · exact ⟨⟨by simp, by simp, by simp, fun z m p a row b => (((each z m).2 (by omega)).1.fine h D μ u).2 p a row b⟩, by simp, by simp, by simp,
      fun z m => by simp [each z m], by simp⟩
  · obtain ⟨h, -⟩ := some; simpa [fresh.written] using m h
  · simpa [State.worth, empty, Oracles.V.worth, ← Array.sum_toList] using List.sum_eq_zero (List.forall_mem_map.2 fun z m => by simp [Stack.V.worth, each z (Array.mem_toList_iff.1 m)])
end Readable.Direct
