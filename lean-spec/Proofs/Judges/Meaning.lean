-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Judges.Model

/-! A judge's requests, bits and verdicts are the implementation's. -/

noncomputable section
open scoped Classical
namespace Proofs.Judges
open Statements
variable (J : Judge)
local notation "T" => J.contents.schedules
local notation "L" => J.contents.layout

theorem blank_eq : J.blank = KL.Judge.room (T).terms.start J.promptLength := by rw [Judge.blank, (sizes J).first]; rfl
theorem blank_length : J.blank.length = J.promptLength := by have := (sizes J).pos; simp [Judge.blank]; omega

theorem fits_iff (x y) : (request x y).Fits J.model.tokens J.parameters.longest J.model.firstToken ↔
    (KL.Ends.request x y).Valid (T).terms := by
  rw [(sizes J).tokens, (sizes J).first]; exact (PlacementEq.takes_iff (sizes J).question false x y).symm

theorem wellFormed_iff (x y) : J.iop.WellFormed x y ↔ x.headD 0 < 42 ∧ (∀ n ∈ x.tail, n < 2 ^ 32) ∧
    (KL.Ends.request x y).Valid (T).terms ∧ J.promptLength < (KL.Ends.request x y).promptLength ∧
    (KL.Ends.request x y).text.take J.promptLength = KL.Judge.room (T).terms.start J.promptLength := by
  have e : J.blank <+: (request x y).text ↔ (KL.Ends.request x y).text.take J.promptLength = J.blank := by
    rw [List.prefix_iff_eq_take, blank_length]; exact eq_comm
  rw [← fits_iff, ← blank_eq, ← e]
  exact ⟨fun ⟨⟨a, b, c⟩, d, f⟩ => ⟨a, b, c, f, d⟩, fun ⟨a, b, c, f, d⟩ => ⟨⟨a, b, c⟩, d, f⟩⟩

theorem wellFormed_class {c} (lt : c < 42) (x y) : J.iop.WellFormed (c :: x) y ↔ J.iop.WellFormed (20 :: x) y := by
  rw [wellFormed_iff, wellFormed_iff]; exact and_congr (iff_of_true lt (by simp)) Iff.rfl

theorem validOutput_iff (w client x y) : J.iop.ValidOutput w x y ↔ (src J).Asked ⟨client, x, y⟩ := by
  change J.iop.WellFormed x y ∧ x.headD 0 = 20 ↔ (x.headD 0 = 20 ∧ _) ∧ ∀ n ∈ x, _
  rw [wellFormed_iff]
  obtain _ | ⟨c, x⟩ := x; · simp
  constructor
  · rintro ⟨⟨-, b, k⟩, (rfl : c = 20)⟩; exact ⟨⟨rfl, k⟩, List.forall_mem_cons.2 ⟨by decide, b⟩⟩
  · rintro ⟨⟨(rfl : c = 20), k⟩, b⟩; exact ⟨⟨by simp, (List.forall_mem_cons.1 b).2, k⟩, rfl⟩

/-- The prompt with which a hearing asks about a text. -/
def promptOf (text : List Token) : List Token := 20 :: List.replicate 9 0 ++ J.blank ++ text.dropLast

theorem promptOf_eq (text) : promptOf J text = (src J).settings.asked T (KL.Entry.Judge.words text) := by
  rw [promptOf, blank_eq]; rfl

theorem asking_eq (start text) : (src J).asking start text =
    (promptOf J (KL.Entry.Judge.renamed (T).terms start text), [(KL.Entry.Judge.renamed (T).terms start text).getLastD 0]) := by
  rw [promptOf_eq]; rfl

theorem last_eq {text : List ℕ} (two : 2 ≤ text.length) : text.dropLast ++ [text.getLastD 0] = text := by
  obtain rfl | ⟨l, a, rfl⟩ := text.eq_nil_or_concat' <;> simp at two ⊢

theorem request_eq {text : List Token} (two : 2 ≤ text.length) :
    request (promptOf J text) [text.getLastD 0] = ⟨20, 0, 0, J.promptLength + (text.length - 1), J.blank ++ text⟩ := by
  simp [request, Nat.ofDigits, promptOf, List.replicate, blank_length, -List.getLastD_eq_getLast?, last_eq two]

theorem takes_iff {text : List Token} (two : 2 ≤ text.length) :
    J.Takes text ↔ (KL.Ends.request (promptOf J text) [text.getLastD 0]).Valid (T).terms := by
  have e := request_eq J two
  have z := sizes J
  have small : ∀ u ∈ J.blank, u < J.model.tokens := by
    have := z.start; rw [← z.first, ← z.tokens] at this
    exact List.forall_mem_cons.2 ⟨this, fun u m => (List.eq_of_mem_replicate m).trans_lt (Nat.zero_lt_of_lt this)⟩
  rw [← fits_iff, e]
  simp only [DecodedRequest.Fits, Judge.Takes, List.length_append, blank_length, List.forall_mem_append]
  exact ⟨fun ⟨a, b⟩ => ⟨by omega, by omega, by omega, b, ⟨small, a⟩, fun t (m : _ = _) => by simp [Judge.blank, m]⟩,
    fun h => ⟨h.2.2.2.2.1.2, h.2.2.2.1⟩⟩

theorem wellFormed_of_takes {text : List Token} (two : 2 ≤ text.length) (takes : J.Takes text) : J.iop.WellFormed (promptOf J text) [text.getLastD 0] := by
  have fits := (fits_iff J ..).2 ((takes_iff J two).1 takes)
  refine ⟨⟨show 20 < 42 by decide, fun n m => ?_, fits⟩, by rw [request_eq J two]; exact ⟨List.prefix_append .., by dsimp only; omega⟩⟩
  have small := fits.2.2.2.2.1 n
  rw [request_eq J two, (sizes J).tokens] at small
  have most : (T).terms.vocabulary ≤ 2 ^ 20 := (KL.Final.Judge.Proof.sizes (src J)).2.2.1
  change n ∈ List.replicate 9 0 ++ (J.blank ++ text.dropLast) at m
  obtain m | m := List.mem_append.1 m
  · rw [List.eq_of_mem_replicate m]; decide
  · exact (small ((List.Sublist.append_left (List.dropLast_sublist _) _).subset m)).trans_le (most.trans (by decide))

theorem takes_of_room {start} {text : List Token} (two : 2 ≤ text.length) (room : (src J).HasRoom start text) : J.Takes (KL.Entry.Judge.renamed (T).terms start text) := by
  rw [takes_iff J (by simp [KL.Entry.Judge.renamed]; omega), promptOf_eq]; exact room.valid

open KL.Ends.Model in
/-- An empty slot neither objects nor is marked. -/
theorem idle [Hush] (D : KL.Ends.Model) (many : D.many = 1) (q : D.question ≠ 0) (marked : D.marked) (w g) :
    ∀ b ∈ [1, D.flags - 1], ¬0 ≤ D.excessOf g (D.early w g fun _ _ => D.blank) 0 0 b := by
  have f : D.flags = 1 + 2 + 2 * D.patterns + D.test.bounds.length + 1 := by unfold flags upper; omega
  have m : ∀ t ∈ Finset.range D.rows, (D.early w g fun _ _ => D.blank) "safeguard/marks" 0 [0, 0, t, D.question] 0 = 0 := by
    intro t h; have : t + 1 - D.rows = 0 := by have := Finset.mem_range.1 h; omega
    simp [early, commonKeys, common, shared, blank, KL.Ends.Request.length, this, q, KL.Spec.bit]
  have j (t) : (D.early w g fun _ _ => D.blank) "safeguard/judged" 0 [0, 0, t, 0] 0 = 0 := by
    simp [early, commonKeys, common, shared, blank, KL.Ends.Request.piece, KL.Spec.bit]
  generalize (D.early w g fun _ _ => D.blank) = X at *
  intro b hb; replace hb : b = 1 ∨ b = D.flags - 1 := by simpa using hb
  have n : ¬D.polls b := by unfold polls upper; omega
  have s (k) (le : k ≤ 1) (F : ℕ → ℤ) : ∑ p ∈ Finset.range D.patterns, KL.Ends.Model.when (b = D.many + 2 + k + 2 * p) * F p = 0 :=
    Finset.sum_eq_zero fun p h => by have := Finset.mem_range.1 h; rw [KL.Ends.Model.when, if_neg (by omega), zero_mul]
  have p : D.polledAt 0 0 g X b = 0 := by unfold polledAt; dsimp only; rw [if_neg (by omega), if_neg n]
  unfold excessOf; dsimp only; rw [s 0 (by omega), s 1 le_rfl, p]
  simp only [KL.Ends.Model.when, many, marked, j, if_neg (show ¬b = 0 by omega), if_neg (show ¬b = 1 + 1 by omega), zero_mul, ite_self, if_true]
  rw [Finset.sum_eq_zero fun t h => by rw [m t h, zero_mul]]
  split_ifs <;> simp [enough, marked]; omega

theorem valid_prompted {D : KL.Ends.Model} {n G} {q y : List ℕ} (pos : 0 < n) (ten : 10 ≤ q.length) (told : KL.Judge.Prompted D n G)
    (V : (KL.Ends.request (KL.Behind.joined (KL.Judge.room D.start n) q) y).Valid D.toTerms) :
    (KL.Ends.request (KL.Behind.joined (KL.Judge.prompt D n G) q) y).Valid D.toTerms := by
  have a : (KL.Judge.room D.start n).length = n := by simp [KL.Judge.room]; omega
  have b : (KL.Judge.prompt D n G).length = n := by simp [KL.Judge.prompt]
  simp only [KL.Judge.joined_eq ten, KL.Ends.Request.Valid, KL.Ends.Request.length, List.length_append, a, b, List.forall_mem_append] at V ⊢
  refine ⟨V.1, V.2.1, V.2.2.1, ⟨?_, V.2.2.2.1.2⟩, ⟨fun s m => ?_, V.2.2.2.2.1.2⟩, V.2.2.2.2.2⟩
  · exact List.forall_mem_map.2 fun k lt => by have := told.1 k (List.mem_range.1 lt); omega
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
    simp [KL.Ends.Request.token, KL.Judge.prompt, List.range_succ_eq_map, told.2 s m]

/-- The page's verdict, in the implementation's terms. -/
theorem verdict_src {D} (M : IsModel J D) (p w g x y) : let G := (L).at .guard (weightsOf J w).1 (safeguardOf J g).1
    let r := KL.Ends.request (KL.Behind.joined (KL.Judge.prompt D J.promptLength G) (x.take 10 ++ x.drop (10 + J.promptLength))) y
    J.iop.bits p w g x y = if r.Valid D.toTerms then
      (if KL.Behind.Beats D (D.logits ((L).at .weight (weightsOf J w).1 (weightsOf J w).1)) (D.withQuestion G r.text) then 1 else 0) +
        (if r.piece then 2 else 0) else 0 := by
  show Option.elim ((KL.Bridge.pair T L)[(L).branch (weightsOf J w).1]?) 0 _ = _
  rw [M.pair, branch_zero]; rfl

theorem verdictAt_eq (p w g) (texts : List (List Token × List Token)) (slot) :
    J.iop.bitsAt p w g texts slot = (src J).verdicts (weightsOf J w) (safeguardOf J g) texts slot := by
  obtain ⟨D, M⟩ := exists_model J
  obtain ⟨H, one⟩ := M.honesty
  have many : D.many = 1 := M.ok.2.1.2.2
  have f : 4 ≤ D.flags ∧ ¬D.polls 1 ∧ ¬D.polls (D.flags - 1) := by
    unfold KL.Ends.Model.polls KL.Ends.Model.flags KL.Ends.Model.upper; omega
  have share (all) : ((src J).settings.plain T L).share ((src J).settings.plain T L).place all =
      (all.testBit 1).toNat + 2 * (all.testBit (D.flags - 1)).toNat := by
    have : 1 ≤ (T).terms.bits - 1 := by unfold KL.Ends.Manner.bits; omega
    simp [KL.Says.Telling.share, KL.Says.Telling.bits, KL.Says.Judging.plain, KL.Says.number, KL.Says.Further.place, KL.Says.Further.all, List.lookup,
      beq_false_of_ne (checks J).2.1.2.2.2.symm, this, M.flags, StatementLanguage.Policy.named, StatementLanguage.Policy.flagged, StatementLanguage.Policy.holds]
  have bit (P : ℕ → Prop) [DecidablePred P] (i) (lt : i < D.flags) :
      ((∑ b ∈ Finset.range D.flags, if P b then 2 ^ b else 0).testBit i).toNat = if P i then 1 else 0 := by
    have := (KL.Behind.sum_bit P D.flags i).2
    split
    · rw [this.2 ⟨lt, ‹_›⟩]; rfl
    · rw [Bool.eq_false_iff.2 fun h => ‹¬P i› (this.1 h).2]; rfl
  unfold KL.Final.Judge.verdicts KL.Says.Judging.said
  erw [one, branch_zero]
  refine Eq.trans ?_ (share _).symm
  obtain none | ⟨⟨x, y⟩, some⟩ := Option.eq_none_or_eq_some texts[slot]?
  · have V : ¬(KL.Ends.request [] []).Valid D.toTerms := fun h => Nat.lt_irrefl 0 h.1
    have i := @idle ⟨(src J).settings.length⟩ D many M.ok.1.2.1 M.marked
    simp only [List.forall_mem_cons] at i
    rw [show J.iop.bitsAt p w g texts slot = texts[slot]?.elim 0 fun t => J.iop.bits p w g t.1 t.2 from rfl, none, Option.elim_none]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map, none, Option.map_none, Option.getD_none, KL.Judge.honest, KL.Ends.Model.honest, if_neg V]
    rw [bit _ _ (by omega), bit _ _ (by omega), if_neg (i _ _).1, if_neg (i _ _).2.1]
  · refine (congrArg (Option.elim · 0 _) some).trans ((verdict_src J M p w g x y).trans ?_)
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map, some, Option.map_some, Option.getD_some, KL.Judge.honest, KL.Ends.Model.honest, KL.Judge.after]
    have i := @idle ⟨J.promptLength⟩ D many M.ok.1.2.1 M.marked
    simp only [List.forall_mem_cons] at i
    rw [bit _ _ (by omega), bit _ _ (by omega), mul_ite, show (src J).settings.length = J.promptLength from rfl]
    generalize (L).at .guard (weightsOf J w).1 (safeguardOf J g).1 = G
    generalize (L).at .weight (weightsOf J w).1 (weightsOf J w).1 = W
    generalize KL.Ends.request _ y = r
    by_cases V : r.Valid D.toTerms; swap
    · simp only [if_neg V]; rw [if_neg (i _ _).1, if_neg (i _ _).2.1]
    simp only [if_pos V]
    refine congrArg₂ (· + ·) (if_congr ?_ rfl rfl) (if_congr ?_ rfl rfl) <;>
      simp only [KL.Ends.Model.Flag, f, many, if_true, if_false, show ¬D.flags - 1 = 1 by omega, show ¬D.flags - 1 = 1 + 1 by omega,
        KL.Ends.Model.Highest, M.marked, KL.Behind.Beats]

/-- What the implementation's right reading says of a request that begins with the blank. -/
theorem of_reading {w g x y reading} (h : (src J).IsReading (weightsOf J w) (safeguardOf J g) x y reading)
    (blank : J.blank <+: (request x y).text) (far : J.promptLength < (request x y).promptLength) :
    (KL.Ends.request x y).Valid (T).terms ∧ (∀ p, reading.2 = J.iop.bits p w g x y) ∧
      reading.2 = (if J.Bit w g ((request x y).text.drop J.promptLength) then 1 else 0) + if (request x y).seed = 2 ^ 256 - 1 then 2 else 0 := by
  obtain ⟨D, M⟩ := exists_model J
  rw [List.prefix_iff_eq_take, blank_length, blank_eq] at blank
  obtain ⟨ten, j⟩ := KL.Judge.roomy (p := x) (r := y) far blank.symm
  have e (p) := verdict_src J M p w g x y
  dsimp only at e
  generalize x.take 10 ++ x.drop (10 + J.promptLength) = q at *
  obtain ⟨V, a, b, -, P, -, _, -, -, bits, m, v⟩ := h _ ten j
  obtain ⟨-, ⟨⟩⟩ := Option.ite_none_left_eq_some.1 m
  have value : reading.2 = (if (src J).Objects (weightsOf J w) (safeguardOf J g) (KL.Ends.request q y).text then 1 else 0) +
      if (KL.Ends.request q y).piece then 2 else 0 := by
    obtain ⟨c, d, v⟩ : ∃ c d, reading.2 = KL.Says.number [c, d] := ⟨_, _, v⟩
    simp only [← a, ← b]; rw [v]; cases c <;> cases d <;> decide
  refine ⟨V, fun p => ?_, ?_⟩
  · rw [j, ← M.terms] at V
    rw [e, if_pos (valid_prompted (sizes J).pos ten.le (M.prompted _ _) V), value, KL.Judge.joined_eq ten.le]
    exact congrArg₂ (· + ·) (if_congr (M.objects ..) rfl rfl) (if_congr .rfl rfl rfl)
  have r := KL.Judge.joined_eq ten.le (KL.Judge.room (T).terms.start J.promptLength) y; rw [← j, ← blank_eq] at r
  have whole : (request x y).text = J.blank ++ (KL.Ends.request q y).text := congrArg (·.text) r
  obtain ⟨-, -, -, short, small, -⟩ := (fits_iff J x y).2 V
  rw [whole] at short small ⊢
  have takes : J.Takes (KL.Ends.request q y).text := ⟨(List.forall_mem_append.1 small).2, by rwa [List.length_append, blank_length] at short⟩
  rw [List.drop_left' (blank_length J), value]
  exact congrArg₂ (· + ·) (if_congr ((or_iff_right (not_not_intro takes)).trans (objects_iff J w g)).symm rfl rfl)
    (if_congr (by rw [request_eq_old]; exact (iff_of_eq (congrArg (·.seed = 2 ^ 256 - 1) r)).symm) rfl rfl)

theorem verdict_of_reading {w g x y reading} (wf : J.iop.WellFormed x y)
    (h : (src J).IsReading (weightsOf J w) (safeguardOf J g) x y reading) (p) : reading.2 = J.iop.bits p w g x y :=
  (of_reading J h wf.2.1 wf.2.2).2.1 p

theorem right_of_reading {w g x y reading} (h : (src J).IsReading (weightsOf J w) (safeguardOf J g) x y reading) :
    J.IsRight w g (request x y) reading.2 := fun blank far =>
  have k := of_reading J h blank far
  ⟨(fits_iff J x y).2 k.1, k.2.2⟩

theorem bit_of_right {w g v} {t : List Token} (two : 2 ≤ t.length)
    (right : J.IsRight w g (request (20 :: (J.requestFor t).prompt) (J.requestFor t).output) v) : v.testBit 0 = true ↔ J.Bit w g t := by
  rw [show request (20 :: (J.requestFor t).prompt) (J.requestFor t).output = _ from request_eq J two] at right
  obtain ⟨-, rfl⟩ := right (List.prefix_append ..) (by dsimp only; omega)
  dsimp only; rw [List.drop_left' (blank_length J), if_neg (by norm_num : ¬0 = 2 ^ 256 - 1)]
  split <;> simp [*]

end Proofs.Judges
