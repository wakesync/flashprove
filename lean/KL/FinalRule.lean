-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalRule.lean: what a pass of klv rule says of the true gaps. Gaps are in 2^-10 nats, in the committer's scale. -/
import KL.FinalRoomsMore
import KL.RuleSums
namespace KL.Final
open KL.Klv KL.Ends FlashProve FlashProve.Compiler VerifiableInference
open Quick.Run (L)
open scoped ENNReal Classical
/-- A line of the client's record. -/
structure Line extends Entry.Own where
  score : Option (ℕ × ℕ × ℕ)
  pending : Bool
/-- The record, the options of klv rule, and the names that it gives to prompts. -/
structure Record where
  lines : List Line
  (salt : String) (lineAlarm : Bool) (edge : ℕ)
  label : List ℕ → List ℕ
namespace Line
variable (line : Line)
def promptAt (scoreClass : ℕ) : List Token := scoreClass :: line.words ++ line.temperature :: line.prompt
def asked : Request := request (line.promptAt 0) line.reply
abbrev Past (edge : ℕ) : Prop := line.beyond.isSome ∨ edge + 1 < line.prompt.length + line.reply.length
variable (gap : Line → ℕ → ℤ)
/-- The sum of the reply's gaps, each counted up to 2.75 nats. -/
def lost : ℤ := ∑ t ∈ line.asked.judged, min (gap line t) Request.clip
/-- Over 1/16 nat a token and 8 nats more. -/
abbrev Loose : Prop := 64 * (line.reply.length + 128) < line.lost gap
end Line
def tokensIn (lines : List Line) : ℕ := (lines.map (·.reply.length)).sum
def lostIn (gap : Line → ℕ → ℤ) (lines : List Line) : ℤ := (lines.map (·.lost gap)).sum
namespace Record
variable (record : Record)
def read (line : Line) : Reading.Request :=
  { Entry.seen line.toOwn ([], line.reply, .empty) false with score := line.score, pending := line.pending, beyond := if line.Past record.edge then some record.edge else none, prompt := record.label line.prompt }
/-- **klv rule passes**, as KL/Main's ruling decides. -/
def Passes : Prop := let rows := record.lines.map record.read
  (Reading.group rows record.salt record.lineAlarm).2 ∧ ∀ row ∈ rows, row.unlisted → (Reading.reply row).1 = "exact"
/-- Each score is that of a class at which the client's own request was accepted. -/
def Backed (Accepted : List Token → List Token → Prop) : Prop := ∀ line ∈ record.lines, ∀ score ∈ line.score, ∃ scoreClass,
  let claimed := request (line.promptAt scoreClass) line.reply; score = (claimed.G, claimed.K, claimed.E) ∧ Accepted (line.promptAt scoreClass) line.reply
/-- All lines but probes. -/
def counted : List Line := record.lines.filter (!·.probe)
/-- Those at this temperature that the lot picks. -/
def picked (temperature : ℕ) : List Line := let lot := Reading.picks (Reading.rowsOf (record.lines.map record.read)) record.salt
  ((record.lines.zipIdx 1).filter fun (line, number) => !line.probe ∧ line.temperature = temperature ∧ number ∈ lot).map (·.1)
end Record
/-- What holds of 30 or more picked replies. -/
structure NearPicks (gap : Line → ℕ → ℤ) (picks : List Line) : Prop where
  lengths : 64 * picks.length ≤ tokensIn picks ∧ tokensIn picks ≤ 1024 * picks.length
  /-- 31/1024 nat for each token and 128 more a reply, beside a few tokens of which nothing is said. -/
  total : lostIn gap picks ≤ 31 * (tokensIn picks + 128 * picks.length) + 2688 * (min (tokensIn picks / 20) (1024 + tokensIn picks / 250) : ℕ)
  /-- So 0.223 nat a token; in a large group 0.102. -/
  mean : lostIn gap picks ≤ 228 * tokensIn picks ∧ lostIn gap picks ≤ 104 * tokensIn picks + 2688 * 1024
  /-- Reply by reply, each counted up to 1/8 nat a token, over up to twice its tokens. -/
  each : (picks.map fun line => min ((line.lost gap : ℚ) / (line.reply.length + min line.reply.length 128 : ℕ)) 128).sum ≤ 31 * picks.length
  loose : (picks.filter (·.Loose gap)).length ≤ 1 + picks.length / 100
  /-- A fifth have no gap over 2.75 nats. -/
  far : 5 * (picks.filter fun line => ∃ t ∈ line.asked.judged, Request.clip < gap line t).length ≤ 4 * picks.length
/-- **What a pass says of the true gaps.** -/
structure NearGroup (record : Record) (gap : Line → ℕ → ℤ) : Prop where
  proved : ∀ line ∈ record.lines, (∃ score ∈ line.score, line.lost gap ≤ score.1) ∧ (∀ t, 0 ≤ gap line t) ∧ (line.Past record.edge → line.lost gap = 0)
  seeds : ((record.counted.filter (·.temperature ≠ 0)).map (number <| L ·.seed)).Nodup
  /-- A fifth of a nat a token, and 8 nats a reply. -/
  total : 5 * lostIn gap record.counted ≤ 1024 * (tokensIn record.counted + 40 * record.counted.length)
  loose : let loose := record.counted.filter (·.Loose gap); 20 * tokensIn loose ≤ tokensIn record.counted ∧ loose.length ≤ 3 + 64 * record.counted.length / 1000
  /-- Few finished replies end on a token half a nat off. -/
  endings : let ended := record.counted.filter fun line => (line.ending = "finished" ∧ !line.cut) ∧ line.temperature ∈ [0, 256]
    (ended.filter fun line => 512 ≤ gap line (line.asked.length - 2)).length ≤ 3 + 24 * ended.length / 1000
  picks : (∃ temperature ∈ [0, 256], 30 ≤ (record.picked temperature).length) ∧ ∀ temperature ∈ [0, 256], 30 ≤ (record.picked temperature).length → NearPicks gap (record.picked temperature)
/-- The files take the line's request, and these are its gaps under the weights' function. -/
def PublicFiles.Gaps (files : PublicFiles) (weights : files.Weights) (line : Line) (gap : ℕ → ℤ) : Prop :=
  files.WellFormed (line.promptAt 0) line.reply ∧ ∃ function ∈ weights.function, gap = line.asked.gaps (function.sampler weights.tensors)
/-- All lines have gaps, and the group is near, wherever they are read. -/
def Record.Near (record : Record) (Gaps : Line → (ℕ → ℤ) → Prop) : Prop := (∀ line ∈ record.lines, ∃ gap, Gaps line gap) ∧ ∀ gap : Line → ℕ → ℤ, (∀ line ∈ record.lines, Gaps line (gap line)) → NearGroup record gap

namespace Ruled
open Reading
theorem atClass (x : Line) (c) : request (x.promptAt c) x.reply = { x.asked with scoreClass := c } ∧ x.asked.length = x.asked.promptLength + x.reply.length := ⟨rfl, by simp [Line.asked, request, Request.length]⟩
variable {R : Record} (yes : R.Passes)
def rowAt (R : Record) (y : Line × ℕ) : Reading.Row := Reading.row (R.read y.1) y.2
theorem kinds (y) : ((rowAt R y).kind = 0 ↔ y.1.temperature = 0) ∧ ((rowAt R y).kind = 1 ↔ y.1.temperature = 256) ∧ ((rowAt R y).kind ≠ 2 ↔ y.1.temperature ∈ [0, 256]) := by
  have : (rowAt R y).kind = if y.1.temperature == 0 then 0 else if y.1.temperature == 256 then 1 else 2 := rfl
  rw [this]; split_ifs <;> simp_all
include yes
theorem rows_eq : (∀ x ∈ R.lines, x.score.isSome) ∧ rowsOf (R.lines.map R.read) = ((R.lines.zipIdx 1).filter (!·.1.probe)).map (rowAt R) := by
  have e : rowsOf (R.lines.map R.read) = ((R.lines.zipIdx 1).filter fun y => !y.1.probe ∨ y.1.score.isNone).map (rowAt R) := by rw [rowsOf, List.zipIdx_map, List.map_map, List.filter_map]; rfl
  have some y (m : y ∈ R.lines.zipIdx 1) : y.1.score.isSome := by_contra fun n =>
    n ((row_priced (R.read y.1) y.2).2 ((group_asks yes.1).1 _ (e ▸ List.mem_map_of_mem (List.mem_filter.2 ⟨m, by simp_all⟩)))).1
  refine ⟨fun x m => ?_, e.trans (congrArg _ (List.filter_congr fun y m => by have := some y m; cases h : y.1.score <;> simp_all))⟩
  rw [← List.zipIdx_map_fst 1 R.lines] at m; obtain ⟨y, n, rfl⟩ := List.mem_map.1 m; exact some y n
theorem nearGroup {gap : Line → ℕ → ℤ} (true : ∀ x ∈ R.lines, (∀ t, 0 ≤ gap x t) ∧ 0 < x.asked.promptLength ∧ ∃ c, let r := request (x.promptAt c) x.reply; x.score = some (r.G, r.K, r.E) ∧ r.ScoredBy (gap x)) : NearGroup R gap := by
  have k := group_asks yes.1; obtain ⟨some, e⟩ := rows_eq yes; rw [e] at k
  have within {y} {p} (m : y ∈ (R.lines.zipIdx 1).filter p) : y.1 ∈ R.lines := List.fst_mem_of_mem_zipIdx (List.mem_filter.1 m).1
  have low x (m : x ∈ R.lines) t (i : t ∈ x.asked.judged) : min (gap x t) Request.clip ≤ x.lost gap := Finset.single_le_sum (f := fun t => min (gap x t) Request.clip) (fun t _ => le_min ((true x m).1 t) (by decide)) i
  have c : R.counted = ((R.lines.zipIdx 1).filter (!·.1.probe)).map (·.1) := (congrArg (List.filter _) (List.zipIdx_map_fst 1 R.lines).symm).trans List.filter_map
  have p T j (h : ∀ y, (rowAt R y).kind = j ↔ y.1.temperature = T) : R.picked T = (((R.lines.zipIdx 1).filter (!·.1.probe)).filter ((fun x => decide (x.kind = j ∧ x.number ∈ picks (rowsOf (R.lines.map R.read)) R.salt)) ∘ rowAt R)).map (·.1) := by
    rw [List.filter_filter]; exact congrArg _ (List.filter_congr fun y _ => by simp only [Function.comp, h, show (rowAt R y).number = y.2 from rfl]; cases y.1.probe <;> simp)
  rw [e] at p; replace within := fun y m => @within y (!·.1.probe) m; dsimp only at k; generalize (R.lines.zipIdx 1).filter (!·.1.probe) = l at k c p within; generalize picks (l.map (rowAt R)) R.salt = lot at k p
  obtain ⟨pos, seeds, few, rare, sure, one, all⟩ := k; simp only [List.filter_map, List.length_map] at seeds rare one all
  have bounds y (m : y ∈ l) : (rowAt R y).Bounds (y.1.lost gap) := by
    have a := pos _ (List.mem_map_of_mem m); have q := (row_priced (R.read y.1) y.2).2 a; obtain ⟨-, -, c, s, t, -⟩ := true _ (within y m)
    have g : (rowAt R y).g = _ := congrArg (fun u : Option (ℕ × ℕ × ℕ) => (u.getD (0, 0, 0)).1) s; replace t : y.1.lost gap ≤ _ := t
    refine ⟨⟨a, ?_, q.2.1⟩, t.trans ?_, fun n => t.trans (by exact_mod_cast g.symm.trans_le (q.2.2 n))⟩
    · simp only [rowAt, Reading.row]; split; swap; · omega
      cases h : List.find? _ _; · decide
      have := List.mem_of_find?_eq_some h; simp at this ⊢; omega
    · have : (request (y.1.promptAt c) y.1.reply).G ≤ (y.1.asked.length - y.1.asked.promptLength) * 2816 := min_le_left ..
      have := (atClass y.1 0).2; have : (rowAt R y).n = y.1.reply.length := rfl; omega
  have words (l : List (Line × ℕ)) : tokensIn (l.map (·.1)) = sum (l.map (rowAt R)) (·.n) ∧ lostIn gap (l.map (·.1)) = (l.map (·.1.lost gap)).sum := by simp only [tokensIn, lostIn, sum, List.map_map]; exact ⟨rfl, rfl⟩
  have picks (q : _ → Bool) (r : Read ((l.filter q).map (rowAt R))) : NearPicks gap ((l.filter q).map (·.1)) := by
    replace within := fun y m => within y (List.mem_filter (p := q).1 m).1; have s := summed fun y m => bounds y (List.mem_filter (p := q).1 m).1
    generalize l.filter q = l at *; obtain ⟨a, b, d, f, g, h⟩ := r; obtain ⟨⟨i, -⟩, -, j, s⟩ := s; have w := words l; simp only [List.length_map] at *
    refine ⟨by rw [List.length_map]; omega, by rw [List.length_map]; omega, by omega, ?_, by rw [List.filter_map, List.length_map, List.length_map]; exact i.trans g, ?_⟩
    · rw [List.map_map, List.length_map]; replace h : (sum (l.map (rowAt R)) capped : ℚ) ≤ 31 * 1024 * l.length := by exact_mod_cast h
      exact le_of_mul_le_mul_left ((s.trans h).trans_eq (by ring)) (by norm_num : (0 : ℚ) < 1024)
    rw [List.filter_map, List.length_map, List.length_map, ← List.countP_eq_length_filter]; rw [List.countP_map] at f
    refine le_trans (Nat.mul_le_mul_left _ (List.countP_mono_left fun y m z => ?_)) f
    obtain ⟨t, u, v⟩ := of_decide_eq_true z; obtain ⟨-, -, c, s, -, k, -⟩ := true _ (within y m)
    exact decide_eq_true (((Finset.card_pos.2 ⟨t, Finset.mem_filter.2 ⟨u, v⟩⟩).trans_le k).trans_eq (congrArg (Option.getD · (0, 0, 0) |>.2.1) s).symm)
  have s := summed bounds; have w := words l; have p0 := p 0 0 fun y => (kinds y).1; have p1 := p 256 1 fun y => (kinds y).2.1
  refine ⟨fun x m => ⟨let ⟨_, s, t⟩ := (true x m).2.2; ⟨_, s, t.1⟩, (true x m).1, fun far => ?_⟩, ?_, by rw [c, List.length_map]; omega, ?_, ?_, ?_⟩
  · have u : (R.read x).unlisted := decide_eq_true ⟨some x m, congrArg Option.isSome (if_pos far)⟩
    have z := exact_zero u (yes.2 _ (List.mem_map_of_mem m) u); obtain ⟨g, -, c, s, t, -⟩ := true x m; rw [show (R.read x).score = _ from s] at z
    exact le_antisymm (t.trans_eq (congrArg Nat.cast z)) (Finset.sum_nonneg fun t _ => le_min (g t) (by decide))
  · simp only [List.map_map, Function.comp_def, ne_eq, (kinds _).1] at seeds; simp only [c, List.filter_map, List.map_map, Function.comp_def]; exact seeds
  · rw [c, List.filter_map, List.length_map]; dsimp only; rw [List.length_map, (words _).1, sum, List.map_map]; exact ⟨le_trans (Nat.mul_le_mul_left _ s.1.2) (w.1 ▸ few), s.1.1.trans rare⟩
  · have ends y : (rowAt R y).ended = decide (y.1.ending = "finished" ∧ !y.1.cut) := by by_cases h : y.1.ending = "finished" <;> simp [rowAt, Reading.row, Record.read, Entry.seen, h]
    simp only [doubtful, List.filter_map, List.length_map, List.countP_map, decide_eq_false_iff_not, not_lt, Function.comp_def, ends, (kinds _).2.2, decide_eq_true_eq] at sure
    simp only [c, List.filter_map, List.length_map, Function.comp_def]; rw [← List.countP_eq_length_filter]
    refine le_trans (List.countP_mono_left fun y m z => ?_) sure
    obtain ⟨m, u⟩ := List.mem_filter.1 m; obtain ⟨-, n, c, s, t, -, v⟩ := true _ (within y m); replace z := of_decide_eq_true z
    have b : 0 < y.1.reply.length := (bounds y m).1.2.2; have := (atClass y.1 0).2
    have := (low _ (within y m) (y.1.asked.length - 2) (Finset.mem_Ico.2 (by omega))).trans t
    have d : (rowAt R y).doubted = ((rowAt R y).ended && !((y.1.score.getD (0, 0, 0)).2.2 == 1 || (y.1.score.getD (0, 0, 0)).1 == 0)) := rfl
    rw [d, ends, s]; simp only [Option.getD_some, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', Bool.or_eq_false_iff, beq_eq_false_iff_ne]
    exact ⟨by simpa using (of_decide_eq_true u).1, fun e => (v e).not_ge z, fun e => by rw [e] at this; unfold Request.clip at this; omega⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left, forall_eq_or_imp, forall_eq, p0, p1, List.length_map] at one all ⊢
  exact ⟨one, fun n => picks _ (all.1 n), fun n => picks _ (all.2 n)⟩
omit yes in
theorem wellFormed {files : PublicFiles} {x : Line} {c d} (lt : d < 42) (h : files.WellFormed (x.promptAt c) x.reply) : files.WellFormed (x.promptAt d) x.reply := ⟨lt, h.2⟩
/-- Where accepted requests are valid at all places that take them, and some place does. -/
theorem near {ι : Type} {at' : ι → Σ s : Setup, s.Weights} {Accepted} (backed : R.Backed Accepted) (valid : ∀ p o, Accepted p o → (∃ i, (at' i).1.WellFormed p o) ∧ ∀ i, (at' i).1.WellFormed p o → (at' i).1.ValidOutput (at' i).2 p o) :
    R.Near fun x gap => ∃ i, (at' i).1.Gaps (at' i).2 x gap := by
  have one x m := (Option.isSome_iff_exists.1 ((rows_eq yes).1 x m)).elim fun s e => (backed x m s e).imp fun c k => And.intro (e.trans (congrArg some k.1)) (valid _ _ k.2)
  refine ⟨fun x m => let ⟨_, _, ⟨i, a⟩, b⟩ := one x m; let ⟨_, P, k, _⟩ := b i a; ⟨_, i, wellFormed (by decide) a, P, k, rfl⟩, fun gap all => nearGroup yes fun x m => ?_⟩
  obtain ⟨c, s, ⟨_, a⟩, b⟩ := one x m; obtain ⟨i, fit, P, k, e⟩ := all x m; obtain ⟨-, _, k', t⟩ := b i (wellFormed a.1 fit); cases Option.mem_unique k k'
  have v : P.ends.vocabulary = (at' i).1.schedules.terms.vocabulary := congrArg (·.vocabulary) ((Proof.facts (at' i).1).2.2.2.2.2 P (List.mem_of_getElem? k)); have V := fit.2.2
  rw [e]; refine ⟨fun t => (P.exact _ _ _ _ _ (v ▸ Request.token_lt ?_ V.2.2.2.1 _)).1, V.1, c, s, t⟩
  exact Nat.zero_lt_of_lt (V.2.2.2.1 _ (List.getElem_mem (V.1.trans V.2.1)))
theorem someLine {Accepted} (backed : R.Backed Accepted) : ∃ p o, Accepted p o := by
  obtain ⟨_, -, n⟩ := (group_asks yes.1).2.2.2.2.2.1; obtain ⟨y, m⟩ := List.exists_mem_of_length_pos (Nat.lt_of_lt_of_le (by decide) n)
  obtain ⟨y, m, -⟩ := List.mem_map.1 ((rows_eq yes).2 ▸ (List.mem_filter.1 m).1); replace m := List.fst_mem_of_mem_zipIdx (List.mem_filter.1 m).1
  obtain ⟨s, e⟩ := Option.isSome_iff_exists.1 ((rows_eq yes).1 _ m); obtain ⟨_, -, k⟩ := backed _ m s e; exact ⟨_, _, k⟩
end Ruled
/-- The score that klv pair prints beside a yes is of this form. -/
theorem printedScore_isBacked (line : Line) (sent) : let client := Entry.client sent line.toOwn; client.1 ≠ [] → ∃ scoreClass, let claimed := request (line.promptAt scoreClass) line.reply
    (client.1, client.2.1) = (line.promptAt scoreClass, line.reply) ∧ (Entry.seen line.toOwn client true).score = some (claimed.G, claimed.K, claimed.E) := fun n => by
  obtain ⟨a, b⟩ := Entry.client_own sent line.toOwn; obtain ⟨c, -, b⟩ := b.resolve_left n
  exact ⟨c, Prod.ext b a, by simp only [Entry.seen, a, b]; rfl⟩
/-- Some record passes: 30 greedy replies of 64 tokens at class 2. -/
theorem someRecordPasses : Record.Passes ⟨(List.range 30).map fun i => { number := i, temperature := 0, seed := .empty, prompt := [i], reply := .replicate 64 0, score := some (8 * 192, 0, 1), pending := false }, "", true, 2 ^ 18, id⟩ := by
  unfold Record.Passes; dsimp only; refine ⟨?_, by decide +kernel⟩
  generalize e : List.map (β := Reading.Request) _ _ = rs; have n : (Reading.rowsOf rs).length = 30 := by subst e; decide +kernel
  have all i : i ∈ Reading.picks (Reading.fresh (Reading.rowsOf rs) []) "" ↔ i ∈ (Reading.fresh (Reading.rowsOf rs) []).map (·.number) := by
    have k : ∀ x ∈ Reading.fresh (Reading.rowsOf rs) [], x.kind ≠ 2 ∧ ∀ y ∈ Reading.fresh (Reading.rowsOf rs) [], y.r.prompt = x.r.prompt → y.number = x.number := by subst e; decide +kernel
    rw [Reading.mem_picks, List.mem_map]; exact exists_congr fun x => and_congr_right fun m => and_iff_left ⟨(k x m).1, fun y u _ v => by rw [(k x m).2 y u v]⟩
  have l : Reading.pooled "" true 31 (Reading.rowsOf rs) = (.passed, false) := by
    unfold Reading.pooled; dsimp only; rw [if_neg, if_neg, if_neg, if_pos] <;> (try simp only [Reading.line, all]) <;> subst e <;> decide +kernel
  rw [Reading.group, n, l]; subst e; decide +kernel
/-- Seeds of up to 32 bytes, which klv takes, are those of the noise. -/
theorem Line.asked_seed (line : Line) (short : line.seed.size ≤ 32) : line.asked.seed = number (L line.seed) := by
  have k (n) (l : Bytes) : ((List.range n).map fun i => number ((l.drop (4 * i)).take 4)).foldr (fun word rest => word + 2 ^ 32 * rest) 0 = number (l.take (4 * n)) := by
    induction n generalizing l with
    | zero => rfl
    | succ n ih =>
      rw [List.range_succ_eq_map, List.map_cons, List.map_map, List.foldr_cons, show 4 * (n + 1) = 4 * n + 1 + 1 + 1 + 1 by omega]
      simp only [Function.comp_def, Nat.succ_eq_add_one, show ∀ i, 4 * (i + 1) = 4 + 4 * i from fun _ => by omega, ← List.drop_drop, ih]
      rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, l⟩⟩⟩⟩ <;> simp [number]; ring
  refine (congrArg (List.foldr _ 0) (List.take_left' (by simp [Entry.Own.words]))).trans ((k 8 _).trans (congrArg _ (List.take_of_length_le ((Quick.Run.L_length _).trans_le short))))
/-- **The lot picks a reply to each prompt** at temperature 0 or 1, and one only, short of a collision; names of prompts are as they must be. -/
theorem lotPicksOne (record : Record) (passes : record.Passes) (names : ∀ line ∈ record.lines, ∀ other ∈ record.lines, record.label line.prompt = record.label other.prompt → line.prompt = other.prompt) :
    let picked := record.picked 0 ++ record.picked 256; (∀ line ∈ record.counted, line.temperature ∈ [0, 256] → ∃ other ∈ picked, other.prompt = line.prompt) ∧
    (Set.InjOn (Reading.lotOf record.salt) (.Icc 1 record.lines.length) → (picked.map (·.prompt)).Nodup) := by
  unfold Record.picked; rw [(Ruled.rows_eq passes).2]; generalize e : record.lines.zipIdx 1 = l
  have apart : (l.map (·.2)).Nodup := by rw [← e, List.zipIdx_map_snd]; exact List.nodup_range' ..
  have picks y (m : y ∈ l) : y.2 ∈ Reading.picks ((l.filter (!·.1.probe)).map (Ruled.rowAt record)) record.salt ↔ !y.1.probe ∧ y.1.temperature ∈ [0, 256] ∧
      ∀ z ∈ l, !z.1.probe → z.1.temperature ∈ [0, 256] → record.label z.1.prompt = record.label y.1.prompt → Reading.lotOf record.salt y.2 ≤ Reading.lotOf record.salt z.2 := by
    simp only [Reading.mem_picks, List.forall_mem_map]; simp only [List.mem_map, exists_exists_and_eq_and, List.mem_filter, (Ruled.kinds _).2.2, and_imp]
    exact ⟨fun ⟨x, a, b, c⟩ => by cases List.inj_on_of_nodup_map apart a.1 m b; exact ⟨a.2, c⟩, fun c => ⟨y, ⟨m, c.1⟩, rfl, c.2⟩⟩
  generalize Reading.picks _ _ = lot, Reading.lotOf _ = f at *
  refine ⟨fun x m t => ?_, fun inj => ?_⟩
  · obtain ⟨m, p⟩ := List.mem_filter.1 m; obtain ⟨x, n, rfl⟩ := List.mem_map.1 (List.zipIdx_map_fst 1 record.lines ▸ m); rw [e] at n
    obtain ⟨y, ⟨a, b, c, d⟩, least⟩ := Set.exists_min_image {z | z ∈ l ∧ (!z.1.probe) ∧ z.1.temperature ∈ [0, 256] ∧ record.label z.1.prompt = record.label x.1.prompt} (f ·.2) ((List.finite_toSet l).subset fun _ => And.left) ⟨x, n, p, t, rfl⟩
    have := (picks y a).2 ⟨b, c, fun z i j k u => least z ⟨i, j, k, u.trans d⟩⟩
    refine ⟨y.1, ?_, names _ (List.fst_mem_of_mem_zipIdx (e ▸ a)) _ m d⟩
    exact List.mem_append.2 ((List.mem_pair.1 c).imp (List.mem_map_of_mem <| List.mem_filter.2 ⟨a, decide_eq_true ⟨b, ·, this⟩⟩) (List.mem_map_of_mem <| List.mem_filter.2 ⟨a, decide_eq_true ⟨b, ·, this⟩⟩))
  rw [← List.map_append, List.map_map]
  refine .map_on (fun x a y b same => ?_) (List.nodup_append.2 ⟨apart.of_map.filter _, apart.of_map.filter _, by rintro x a _ b rfl; have := (of_decide_eq_true (List.mem_filter.1 a).2).2.1.symm.trans (of_decide_eq_true (List.mem_filter.1 b).2).2.1; cases this⟩)
  have k {x : Line × ℕ} {p q : Prop} (a : x ∈ l ∧ p ∧ x.1.temperature = 0 ∧ x.2 ∈ lot ∨ x ∈ l ∧ q ∧ x.1.temperature = 256 ∧ x.2 ∈ lot) : x ∈ l ∧ x.2 ∈ lot := by tauto
  simp only [List.mem_append, List.mem_filter, decide_eq_true_eq] at a b
  have u := (picks x (k a).1).1 (k a).2; have v := (picks y (k b).1).1 (k b).2
  have range {x} (m : x ∈ l) : x.2 ∈ Set.Icc 1 record.lines.length := by have := List.mem_zipIdx (e ▸ m : (x.1, x.2) ∈ _); exact ⟨this.1, by omega⟩
  exact List.inj_on_of_nodup_map apart (k a).1 (k b).1 (inj (range (k a).1) (range (k b).1) (le_antisymm (u.2.2 y (k b).1 v.1 v.2.1 (congrArg _ same.symm)) (v.2.2 x (k a).1 u.1 u.2.1 (congrArg _ same))))
end KL.Final
