-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import KL.FinalSetsMany
import Proofs.Extra.DecodingRules
import Proofs.Goals.ExtraGroups
import Proofs.Groups.Rule

/-! The gaps of a group that passes. -/

namespace Proofs.Groups
open KL.Final KL.Final.Ruled KL.Reading
open KL.Eval (Run Scored Score vec_get)
open Statements (sampleOf recordRequest gapsOf lossOf outputTokens ShowsMetScore IsStandard numbersOfScore aggregateScoreTest)

variable (run : Run)

/-- The page's gaps, at the positions that the implementation counts. -/
noncomputable def gaps (r : Line) (t : ℕ) : ℤ := run.gap (recordRequest r ⟨none, none, false⟩) (t - (r.prompt.length - 1))

theorem gapsOf_eq (r : Line) : gapsOf run r = (List.range' (r.prompt.length - 1) r.reply.length).map (gaps run r) := by
  rw [List.range'_eq_map_range, List.map_map]; exact List.map_congr_left fun j _ => by simp [gaps]

theorem judged_eq {r : Line} (some : r.prompt ≠ []) : r.asked.judged = (List.range' (r.prompt.length - 1) r.reply.length).toFinset := by
  have := List.length_pos_iff.2 some
  ext t; simp only [KL.Ends.Request.judged, asked_eq, Finset.mem_Ico, List.mem_toFinset, List.mem_range'_1]; omega

theorem loss_one {r : Line} (some : r.prompt ≠ []) : lossOf run [r] = r.lost (gaps run) := by
  rw [Line.lost, judged_eq some, List.sum_toFinset _ (List.nodup_range' ..)]
  simp only [lossOf, List.flatMap_cons, List.flatMap_nil, List.append_nil, gapsOf_eq, List.map_map]; rfl

theorem loss_cons (r S) : lossOf run (r :: S) = lossOf run [r] + lossOf run S := by simp [lossOf]

theorem loss_eq {S : List Line} (some : ∀ r ∈ S, r.prompt ≠ []) : lossOf run S = lostIn (gaps run) S := by
  induction S with
  | nil => rfl
  | cons r S ih => rw [loss_cons, loss_one _ (some r (.head _)), ih fun r m => some r (.tail _ m)]; rfl

theorem tokens_one (r : Line) : outputTokens [r] = r.reply.length := rfl

variable {run} {R : Record}

theorem code (s : Score) (ha : s.sum_level ∈ none :: [0, 4, 8, 16, 32, 64].map some) (hb : s.outlier_level ∈ [none, some 0, some 1]) :
    ∃ c, ∀ prompt output : List ℕ, let q := KL.Ends.request (c :: prompt) output; (q.G, q.K, q.E) = numbersOfScore s output.length := by
  obtain ⟨a, b, e⟩ := s
  have l (c) (prompt output : List ℕ) : (KL.Ends.request (c :: prompt) output).replyLength = output.length := by simp [KL.Ends.request, KL.Ends.Request.replyLength, KL.Ends.Request.length]
  obtain ⟨i, hi, rfl⟩ : ∃ i < 7, a = [0, 4, 8, 16, 32, 64][i]? := by dsimp only at ha; clear hb; revert a; decide
  obtain ⟨j, hj, rfl⟩ : ∃ j < 3, b = [0, 1][j]? := by dsimp only at hb; clear ha; revert b; decide
  refine ⟨i + 7 * j + 21 * e.toNat, fun p o => ?_⟩
  have := e.toNat_le
  have k : (KL.Ends.request ((i + 7 * j + 21 * e.toNat) :: p) o).scoreClass = i + 7 * j + 21 * e.toNat := rfl
  simp only [KL.Ends.Request.G, KL.Ends.Request.K, KL.Ends.Request.E, l, k, numbersOfScore, show (i + 7 * j + 21 * e.toNat) % 7 = i by omega,
    show (i + 7 * j + 21 * e.toNat) / 7 % 3 = j by omega, show (i + 7 * j + 21 * e.toNat) / 21 % 2 = e.toNat by omega]
  refine Prod.ext ?_ (Prod.ext ?_ rfl)
  · interval_cases i <;> simp [KL.Ends.Request.clip, mul_comm] <;> omega
  · interval_cases j <;> simp

theorem shows {D run r s} (standard : IsStandard D) (h : ShowsMetScore D run r s) : (∀ t, 0 ≤ gaps run r t) ∧ ∃ c,
    let q := KL.Ends.request (r.promptAt c) r.reply; r.score = some (q.G, q.K, q.E) ∧ q.ScoredBy (gaps run r) := by
  obtain ⟨score, ⟨full, small⟩, lists, meets⟩ := h
  refine ⟨fun t => (Decoding.gap_spec _ _ _ (Decoding.token_le (fun x m => small x (List.mem_append_right _ m)) _)).1, ?_⟩
  obtain ⟨c, same⟩ := code s (standard.2.1 lists.1) (standard.2.2 lists.2.1)
  have eq := same (r.words ++ r.temperature :: r.prompt) r.reply
  have sum := Decoding.sum_le standard meets
  obtain ⟨-, count, last⟩ := meets
  have J : r.asked.judged = (Finset.range r.reply.length).map (addLeftEmbedding (r.prompt.length - 1)) := by
    have := List.length_pos_iff.2 full
    rw [Finset.range_eq_Ico, Finset.map_add_left_Ico]; simp only [KL.Ends.Request.judged, asked_eq]; congr 1; omega
  have g j : gaps run r (addLeftEmbedding (r.prompt.length - 1) j) = run.gap (recordRequest r s) j := by simp [gaps]; rfl
  simp only [Prod.ext_iff] at eq
  refine ⟨c, score.trans (congrArg _ (Prod.ext eq.1 (Prod.ext eq.2.1 eq.2.2)).symm), ?_, ?_, fun e => ?_⟩
  · show ∑ t ∈ r.asked.judged, _ ≤ _
    rw [J, Finset.sum_map]; simp only [g]; exact sum.trans_eq (congrArg _ eq.1.symm)
  · show (r.asked.judged.filter _).card ≤ _
    rw [J, Finset.filter_map, Finset.card_map]
    refine le_of_le_of_eq ?_ eq.2.1.symm
    have all := (Finset.card_filter_le (Finset.range r.reply.length) fun j => (2816 : ℤ) < run.gap (recordRequest r s) j).trans_eq (Finset.card_range _)
    simp only [standard.1, vec_get] at count
    simp only [Function.comp_def, g, numbersOfScore]
    cases k : s.outlier_level
    exacts [all, le_min all (count _ k)]
  · have := last (by have := eq.2.2.symm.trans e; revert this; simp only [numbersOfScore, recordRequest]; cases s.end_bit <;> simp)
    simp only [standard.1, vec_get] at this
    show gaps run r (r.asked.length - 2) < 512
    rw [(asked_eq r).2, gaps, show r.prompt.length + r.reply.length - 2 - (r.prompt.length - 1) = r.reply.length - 1 by have := List.length_pos_iff.2 full; omega]
    exact this

variable (R) in
/-- The exceptional records: those that the rule counts as open. -/
def isOpen (r : Line) : Bool := (row (R.read r) 0).a = 6

theorem sums_eq (l : List (Line × ℕ)) : let S := l.map (·.1); let rows := l.map (rowAt R)
    opened rows = S.countP (isOpen R) ∧ openWords rows = outputTokens (S.filter (isOpen R)) ∧ sum rows (·.n) = outputTokens S ∧
      sum rows (fun x => price x.n x.a) = (S.map fun r => price r.reply.length (row (R.read r) 0).a).sum := by
  simp only [opened, openWords, sum, outputTokens, List.countP_map, List.filter_map, List.map_map]
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem outside {S : List Line} (bound : ∀ r ∈ S, !isOpen R r → lossOf run [r] ≤ 4 * price r.reply.length (row (R.read r) 0).a) :
    lossOf run (S.filter (!isOpen R ·)) + 128 * outputTokens (S.filter (isOpen R)) ≤
      4 * ((S.map fun r => price r.reply.length (row (R.read r) 0).a).sum : ℕ) := by
  induction S with
  | nil => exact le_rfl
  | cons r S ih =>
    obtain ⟨here, rest⟩ := List.forall_mem_cons.1 bound
    have := ih rest
    have more l : outputTokens (r :: l) = r.reply.length + outputTokens l := rfl
    rw [List.map_cons, List.sum_cons]
    cases e : isOpen R r
    · rw [List.filter_cons_of_pos (by simp [e]), List.filter_cons_of_neg (by simp [e]), loss_cons]
      have := here (by simp [e]); omega
    · rw [List.filter_cons_of_neg (by simp [e]), List.filter_cons_of_pos e, more, of_decide_eq_true e]
      have : 128 * r.reply.length ≤ 4 * price r.reply.length 6 := by unfold price; omega
      omega

theorem rule_iff (R : KL.Final.Record) : aggregateScoreTest R ↔ R.Passes := by
  unfold aggregateScoreTest KL.Final.Record.Passes
  generalize R.lines.map R.read = rows
  simp only [List.partition_eq_filter_filter]
  by_cases h : ∀ row ∈ rows, row.unlisted → (KL.Reading.reply row).1 = "exact"
  · rw [List.filter_eq_nil_iff.2 fun r m => by simpa using h r m, List.filter_eq_self.2 fun r m => by simpa [imp_iff_not_or] using h r m]
    simpa using fun _ => h
  · have : rows.filter (fun r => decide (r.unlisted ∧ (KL.Reading.reply r).1 ≠ "exact")) ≠ [] := fun e => h fun r m => by simpa using List.filter_eq_nil_iff.1 e r m
    refine iff_of_false (fun k => ?_) fun k => h k.2
    split at k
    · cases k
    · next no => exact no ⟨by simpa using this, .inl k⟩

theorem _root_.Proved.passingGroupsHaveSmallGaps : delta% Statements.Goal.passingGroupsHaveSmallGaps := by
  intro R passes D standard run valid
  replace passes := (rule_iff R).1 passes
  obtain ⟨scored, rows⟩ := rows_eq passes
  replace valid r m := valid r m (scored r m)
  have some r (m : r ∈ R.lines) : r.prompt ≠ [] := (valid r m).elim fun _ h => h.2.1.1
  have near : NearGroup R (gaps run) := nearGroup passes fun r m => (valid r m).elim fun c h =>
    ⟨(shows standard h).1, (asked_eq r).1 ▸ List.length_pos_iff.2 h.2.1.1, (shows standard h).2⟩
  obtain ⟨pos, -, few, rare, -, -, read⟩ := group_asks passes.1
  rw [rows] at pos few rare read
  have counted : R.lines.filter (!·.probe) = ((R.lines.zipIdx 1).filter (!·.1.probe)).map (·.1) :=
    (congrArg (List.filter _) (List.zipIdx_map_fst 1 R.lines).symm).trans List.filter_map
  have within {r} (m : r ∈ R.lines.filter (!·.probe)) := (List.mem_filter.1 m).1
  replace pos r (m : r ∈ R.lines.filter (!·.probe)) : 0 < (row (R.read r) 0).a := by
    obtain ⟨y, listed, rfl⟩ := List.mem_map.1 (counted ▸ m); exact pos (rowAt R y) (List.mem_map_of_mem listed)
  have shown r (m : r ∈ R.lines) : lossOf run [r] ≤ (r.score.getD (0, 0, 0)).1 := by
    obtain ⟨s, e, le⟩ := (near.proved r m).1
    rwa [loss_one _ (some r m), Option.mem_def.1 e]
  simp only [sums_eq, ← counted, List.length_map] at few rare
  have open_eq r (m : r ∈ R.lines.filter (!·.probe)) : decide (64 * (outputTokens [r] + 128) < (r.score.getD 0).1) = isOpen R r := by
    obtain ⟨c, e, -⟩ := valid r (within m)
    have le : (r.score.getD 0).1 ≤ 2816 * r.reply.length := by
      rw [e]; simp only [Option.getD_some, numbersOfScore]; cases c.sum_level; exacts [le_rfl, min_le_left ..]
    have iff : _ ↔ min (2816 * r.reply.length) (64 * (r.reply.length + 128)) < (r.score.getD 0).1 := (row_proved (pos r m)).1
    exact decide_eq_decide.2 (.trans (by rw [tokens_one]; omega) iff.symm)
  dsimp only
  refine ⟨fun r m => ⟨scored r m, fun h => (loss_one _ (some r m)).trans ((near.proved r m).2.2 h)⟩,
    fun r m => (row_proved (pos r m)).2.imp_right (·.1), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have d (l : List UInt8) : Nat.ofDigits 256 (l.map (·.toNat)) = FlashProve.Compiler.number l := by induction l <;> simp [Nat.ofDigits_cons, FlashProve.Compiler.number] at * <;> simp [*]
    simp only [toList_eq, d]; exact near.seeds
  · rw [loss_eq _ fun r m => some r (within m)]; exact near.total
  · intro r m (one : r.reply.length = 1)
    obtain ⟨m, finished⟩ := List.mem_filter.1 m
    obtain zero | last := (row_proved (pos r m)).2.2.2 (of_decide_eq_true finished) one
    · have := shown r (within m); rw [show (r.score.getD (0, 0, 0)).1 = 0 from zero] at this; omega
    obtain ⟨c, h⟩ := valid r (within m)
    obtain ⟨-, _, e, -, -, lt⟩ := shows standard h
    replace lt : gaps run r (r.asked.length - 2) < 512 := lt ((congrArg (fun s => (s.getD (0, 0, 0)).2.2) e).symm.trans last)
    rw [(asked_eq r).2, one] at lt
    simp only [lossOf, List.flatMap_cons, List.flatMap_nil, gapsOf_eq, one, List.range'_one, List.map_cons, List.map_nil, List.append_nil, List.sum_cons, List.sum_nil, add_zero]
    exact min_lt_of_left_lt lt
  · have := near.endings
    dsimp only at this
    rw [← List.countP_eq_length_filter] at this
    rw [List.filter_filter (l := List.filter _ _), List.filter_congr (q := fun r => (r.ending = "finished" ∧ !r.cut) ∧ r.temperature ∈ [0, 256]) fun r _ => by
      rw [Bool.eq_iff_iff]; simp only [Bool.and_eq_true, decide_eq_true_eq]; tauto]
    refine (List.countP_mono_left fun r m far => ?_).trans this
    have := List.length_pos_iff.2 (some r (within (List.mem_filter.1 m).1))
    simp only [gapsOf_eq, List.getLast?_map, List.getLast?_range'] at far
    split_ifs at far; · cases far
    rw [(asked_eq r).2, show r.prompt.length + r.reply.length - 2 = r.prompt.length - 1 + r.reply.length - 1 by omega]
    exact far
  · rw [List.countP_congr (q := isOpen R) fun r m => by rw [open_eq r m]]
    rw [counted] at rare ⊢; rwa [List.length_map]
  · rw [List.filter_congr open_eq]; omega
  · obtain ⟨τ, m, many⟩ := near.picks.1
    exact List.ne_nil_of_mem (List.mem_filter.2 ⟨List.mem_map_of_mem m, by simpa [sample_eq passes m]⟩)
  simp only [List.forall_mem_filter, List.forall_mem_map]
  intro τ m many
  rw [sample_eq passes m] at many ⊢
  replace many := of_decide_eq_true many
  have close := near.picks.2 τ m many
  obtain ⟨j, kind, same⟩ : ∃ j ∈ [0, 1], ∀ y, (rowAt R y).kind = j ↔ y.1.temperature = τ := by
    obtain rfl | rfl := List.mem_pair.1 m
    exacts [⟨0, by simp, fun y => (kinds y).1⟩, ⟨1, by simp, fun y => (kinds y).2.1⟩]
  have picked : R.picked τ = (((R.lines.zipIdx 1).filter (!·.1.probe)).filter
      ((fun x => decide (x.kind = j ∧ x.number ∈ picks (rowsOf (R.lines.map R.read)) R.salt)) ∘ rowAt R)).map (·.1) := by
    rw [List.filter_filter]
    exact congrArg _ (List.filter_congr fun y _ => by simp only [Function.comp, same, show (rowAt R y).number = y.2 from rfl]; cases y.1.probe <;> simp)
  rw [rows] at picked
  have among {r} (m : r ∈ R.picked τ) : r ∈ R.lines.filter (!·.probe) := by
    rw [picked] at m; rw [counted]; exact (List.filter_sublist.map _).subset m
  have length := congrArg List.length picked
  replace read := read j kind
  rw [List.length_map] at length
  simp only [Read, List.filter_map, sums_eq, List.length_map, ← picked, ← length] at read
  obtain ⟨-, price, words, -, count, -⟩ := read many
  have total := outside (run := run) (R := R) (S := R.picked τ) fun r m closed => (shown r (within (among m))).trans
    (by exact_mod_cast ((row_priced (R.read r) 0).2 (pos r (among m))).2.2 (by simpa [isOpen] using closed))
  rw [List.countP_congr (p := fun r => 64 * (outputTokens [r] + 128) < (r.score.getD 0).1) (q := isOpen R) fun r m => by rw [open_eq r (among m)],
    List.filter_congr fun r m => open_eq r (among m), List.filter_congr fun r m => congrArg not (open_eq r (among m))]
  refine ⟨close.lengths.1, close.lengths.2, ?_, ?_, count, words, by omega, le_of_eq_of_le ?_ close.each⟩
  · rw [loss_eq _ fun r m => some r (within (among m))]; exact close.mean.1
  · have far := close.far
    rw [← List.countP_eq_length_filter] at far
    have := List.length_eq_countP_add_countP (l := R.picked τ) fun r => (gapsOf run r).all (· ≤ 2816)
    rw [List.countP_congr (q := fun r => ¬ (gapsOf run r).all (· ≤ 2816)) fun r m => by
      simp [judged_eq (some r (within (among m))), gapsOf_eq, KL.Ends.Request.clip, and_assoc]] at far
    omega
  · exact congrArg _ (List.map_congr_left fun r m => by rw [loss_one _ (some r (within (among m))), tokens_one])

theorem _root_.Proved.someGroupPassesTheTest : delta% Statements.Goal.someGroupPassesTheTest := by
  let D : Scored := ⟨2816, 128, 1024, 512, 0, [some 8], [some 0]⟩
  have standard : IsStandard D := by simp [IsStandard, D]
  refine ⟨_, D, ⟨30, 0, 0, 0, 0, 0, 0, 0, 0⟩, (rule_iff _).2 someRecordPasses, by simp, standard, fun _ _ => rfl,
    List.forall_mem_map.2 fun i m => ⟨rfl, rfl, by simp [numbersOfScore], ⟨nofun, ?_⟩, by simp [Scored.Permits, recordRequest, D], ?_⟩⟩
  · show ∀ a ∈ [i] ++ List.replicate 64 0, a < 30
    simpa using m
  · exact Proved.flatLogitsPassAll D standard _ (fun _ _ => rfl) _ rfl nofun

end Proofs.Groups
