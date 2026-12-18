-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/Complete.lean. -/
import KL.CompleteStart
set_option linter.unusedSectionVars false
namespace KL
open Finset Function FlashProve FlashProve.Compiler
open scoped ENNReal NNRat
open VerifiableInference
section
variable {p : ℕ} [Big p] {S : System p} {H : Plans} {W : Witness S} {data ω σ σ' : Leaves (ZMod p)} {ρ : Coins (ZMod p)} {rand : ℕ → List ℕ → List ℕ → ZMod p} {b : Bool}
  {w : S.Weights} {fin : Mind} {plan : Plan}

theorem cp_lookup_same {β : Type} {l : List (ℕ × β)} (h : (l.map (·.1)).Nodup) {i a b} (x : (i, a) ∈ l) (y : (i, b) ∈ l) : a = b :=
  Option.some.inj ((lookup_of_mem h x).symm.trans (lookup_of_mem h y))
theorem Plan.cp_mem_hopes {d} : d ∈ plan.hopes ↔ .hope d ∈ plan.acts := by
  refine List.mem_filterMap.trans ⟨fun ⟨a, x, y⟩ => ?_, fun x => ⟨_, x, rfl⟩⟩
  cases a <;> cases y; exact x
theorem Plan.cp_mem_randoms {q} : q ∈ plan.randoms ↔ .own q.1 (.random q.2.1 q.2.2) ∈ plan.acts := by
  refine List.mem_filterMap.trans ⟨fun ⟨a, x, y⟩ => ?_, fun x => ⟨_, x, rfl⟩⟩
  split at y <;> cases y; exact x
/-- What the kernel's yes says of one plan. -/
theorem Plans.cp_last_of (yes : S.accepts) (plans : H.accepts S.toPrograms) (b second : Bool) {d} (hd : d < S.batch.rules.length) :
    (second → (H.plan b second d).hopes = []) ∧ (H.plan b false d).sameMask (H.plan b second d) ∧ ∃ fin, H.last S.toPrograms b second d = some fin ∧ fin.left = [] ∧
      fin.z = S.last b (Plans.moves S.toPrograms b second) ∧ fin.z.final (S.cfg b) ∧ (∀ c ∈ fin.z.checks, c ∈ (fin.holds (!c.shared (S.cfg b))).claims) ∧
      (¬b → let t := S.offline second; fin.made.lookup t.ans = some (S.answering t.z)) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, all⟩ := of_decide_eq_true plans
  obtain ⟨a1, a2, a3⟩ := (all b).2 d hd second
  obtain ⟨fin, e, a3⟩ := (Option.any_eq_true _ _).mp a3
  obtain ⟨a3, -, a4⟩ := of_decide_eq_true a3
  obtain ⟨done, a3⟩ := of_decide_eq_true a3
  rw [List.isEmpty_iff] at done
  have ran : run (S.cfg b) (Plans.moves S.toPrograms b second) (S.start b) = some fin.z := (Mind.cp_run_below e).2.1.symm.trans (by rw [done]; rfl)
  refine ⟨a1, a2, fin, e, done, by rw [Programs.last, ran]; rfl, ?_, a3, a4⟩
  obtain ⟨more, rules, ends⟩ : ∃ more rules, S.ends b (Plans.moves S.toPrograms b second) more rules := by
    obtain ⟨-, -, x, -, y⟩ := (of_decide_eq_true yes).2.2.2.2.2 second
    cases b; exacts [⟨_, _, (of_decide_eq_true x).1⟩, ⟨_, _, y⟩]
  rw [Programs.ends, ran] at ends
  exact (of_decide_eq_true ends).1

theorem System.cp_beside_at (based : (S.cfg b).book.Based S.toGround σ data) (hw : σ wts = w.1) {i} (hi : i ∉ (S.cfg b).own) :
    (if i ∈ wts :: (S.cfg b).book.base ++ (S.cfg b).own then σ i else ω i) = S.beside b data w ω i := by
  simp only [System.beside, List.mem_append, List.mem_cons, hi, or_false]
  by_cases x : i = wts
  · simp [x, hw]
  · by_cases y : i ∈ (S.part b).book.base
    · rw [if_pos (.inr y), if_neg x, if_pos y, based.2 i y]
    · rw [if_neg x, if_neg y]; exact if_neg (not_or.2 ⟨x, y⟩)
/-- If the hopes come true the shared checks pass. -/
theorem System.cp_pass {slots size owed} (c : CpCore S.toGround (S.cfg b) data ω σ rand ρ slots size fin) (t : CpTruth S.toGround (S.cfg b) ω σ ρ fin fin owed plan)
    (final : fin.z.final (S.cfg b)) (all : ∀ c ∈ fin.z.checks, c ∈ (fin.holds (!c.shared (S.cfg b))).claims) (hw : σ wts = w.1)
    (met : ∀ P : Props, P.sub owed → (∀ i ∈ P.ids, i ∉ (S.cfg b).own) → P.Holds S.toGround (S.beside b data w ω) 0 0) (hoped : S.hoped plan σ) :
    allPass (S.cfg b) fin.z σ ρ := by
  have g : CpGood S.toGround (S.cfg b) ω σ fin owed plan false := ⟨fun d hd => hoped d (Plan.cp_mem_hopes.2 hd), fun P sub a => ?_, nofun⟩
  · refine List.all_eq_true.2 fun k hk => ?_
    obtain ⟨hk, shared⟩ := List.mem_filter.1 hk
    rw [cp_visible_sees.check_shared (mine := σ) final hk shared, show withOwn (S.cfg b) σ σ = σ from funext fun _ => ite_self _]
    exact (t.holds (fun _ _ => rfl) g).1 k (by simpa [shared] using all k hk)
  · have a i hi e : False := nomatch (a i hi e).1
    exact (P.congr fun i hi => System.cp_beside_at c.sure.based hw (a i hi)).2 (met P sub a)

variable (S w) in
/-- The index holds two points and the copy's answers. -/
def System.CpIndex (τ : List ℕ → ZMod p) (index : Bytes) : Prop :=
  ∃ x, index = writeLeaf [1] x ++ writeLeaf [1, S.rows - 1] (answersF S.code S.rows x (S.rowsOf τ w.1))
theorem System.CpIndex.seen {τ index} (h : S.CpIndex w τ index) (mode) : S.seenBatch mode index =
    S.seen true (S.batchData mode) (readLeaf [1] index) (answersF S.code S.rows (readLeaf [1] index) (S.rowsOf τ w.1)) := by
  obtain ⟨x, rfl⟩ := h
  rw [System.seenBatch, List.drop_left' (i := 32) (writeLeaf_length [1] _), readLeaf_writeLeaf, readLeaf_append, clip_answersF]
  refine congrArg _ (clip_congr fun l hl => ?_)
  obtain ⟨i, hi, j, -, rfl⟩ := hl.two
  rw [List.headD_cons, clip_in _ (In.single hi)]

variable (yes : S.accepts) (plans : H.accepts S.toPrograms) (one : S.OneSetting) (total : S.Total H W)
include yes plans
theorem System.cp_sees_once (drawn point) : Sees (S.start false).shown (S.startOnce H w drawn point) (S.seen false S.onceData (samplePoints p point)
    (answersF S.code S.rows (samplePoints p point) (S.rowsOf (S.tailOf H drawn 0) w.1))) := fun i hi => by
  obtain ⟨a, e⟩ := System.cp_shown_start yes hi
  have ne j hj : i ≠ j := ne_of_mem_of_not_mem a ((of_decide_eq_true plans).2.2.2.1 j hj)
  have : i ≠ given ∧ i ≠ givenVal ∧ i ≠ wts ∧ i ≠ copy := by simp only [given, givenVal, wts, copy]; omega
  simp only [System.startOnce, this, ne tail₀ (by simp), ne tail₁ (by simp), ne copyVal (by simp), if_false]
theorem System.cp_sees_batch (mode drawn index) : Sees (S.start true).shown (S.startBatch H mode w drawn index) (S.seenBatch mode index) := fun i hi => by
  obtain ⟨-, e⟩ := System.cp_shown_start yes hi
  have : i ≠ given ∧ i ≠ givenVal ∧ i ≠ wts := by simp only [given, givenVal, wts]; omega
  simp only [System.startBatch, this, if_false]
theorem System.cp_core_once (drawn point second) : let σ := S.startOnce H w drawn point
    CpCore S.toGround (S.cfg false) S.onceData ω σ (tapeLeaf drawn) 0 H.slots H.size (Plans.start S.toPrograms false second) ∧
    (∀ fin owed plan, CpTruth S.toGround (S.cfg false) ω σ 0 (Plans.start S.toPrograms false second) fin owed plan) ∧
    CpWords σ (S.start false) [(given, ⟨(S.codeAt false).n, 16 * S.rows⟩, column S.rows (S.wordOf (S.tailOf H drawn 0) w.1 false))] :=
  System.cp_start_core yes plans second (System.cp_sees_once yes plans drawn point) (clip_clip _ _) rfl rfl rfl (clip_clip _ _)
    ((show _ = S.seen false S.onceData 0 0 mask from rfl).trans
      (System.cp_seen_zero fun e => absurd (System.cp_shown_start yes e).2 (by decide))) (fun _ _ => clip_clip _ _) fun _ => ⟨rfl, rfl, rfl, rfl⟩
theorem System.cp_core_batch {mode drawn index} (second) (true' : S.CpIndex w (S.tailOf H drawn 1) index)
    (tape : ∀ slot shape, clip shape (rand slot shape) = rand slot shape := by exact fun _ _ => clip_clip _ _) : let σ := S.startBatch H mode w drawn index
    CpCore S.toGround (S.cfg true) (S.batchData mode) ω σ rand 0 H.slots H.size (Plans.start S.toPrograms true second) ∧
    (∀ fin owed plan, CpTruth S.toGround (S.cfg true) ω σ 0 (Plans.start S.toPrograms true second) fin owed plan) ∧
    CpWords σ (S.start true) [(given, ⟨(S.codeAt true).n, 16 * S.rows⟩, column S.rows (S.wordOf (S.tailOf H drawn 1) w.1))] :=
  have zero {i} (hi : ¬(i = 0 ∨ i = 2 ∨ i = 3 ∨ 8 ≤ i)) : S.seenBatch mode index i = 0 := System.cp_seen_zero fun e => hi (System.cp_shown_start yes e).2
  System.cp_start_core yes plans second (true'.seen mode ▸ System.cp_sees_batch yes plans mode drawn index) (clip_clip _ _) rfl rfl rfl
    (by rw [show S.startBatch H mode w drawn index copy = 0 from zero (i := copy) (by decide), cp_clip_zero]) (zero (i := mask) (by decide)) tape nofun

include one total
theorem System.cp_ends_once (drawn point second) : let plan := H.plan false second (W.branch w)
    CpEnds S.toGround (S.cfg false) (W.once w) (tapeLeaf drawn) (fun z σ ρ => (S.hoped plan σ → allPass (S.cfg false) z σ ρ) ∧
      S.CpIndex w (S.tailOf H drawn 1) (S.index (S.offline second) (visible z σ))) plan.acts (S.offline second).moves (S.start false) (S.startOnce H w drawn point) 0 := by
  obtain ⟨-, -, fin, e, -, last, final, all, ans⟩ := Plans.cp_last_of yes plans false second (total w).1
  obtain ⟨c, t, -⟩ := System.cp_core_once (ω := W.once w) (w := w) yes plans drawn point second
  refine (c.ends one.1 e (List.Subset.refl _) (t _ _ _)).mono ?_
  rintro _ σ ρ ⟨rfl, old, c, t⟩
  refine ⟨System.cp_pass c t final all (old _ (List.mem_append_left _ (Programs.low yes false (by decide)).1)) fun P sub _ => (total w).2.1.sub sub, σ (S.offline second).z, ?_⟩
  obtain ⟨-, -, -, x, y⟩ := of_decide_eq_true ((of_decide_eq_true yes).2.2.2.2.2 second).2.2.1
  rw [System.index, cp_visible_sees _ (last ▸ y), cp_visible_sees _ (last ▸ x), (c.made _ (mem_of_lookup (ans nofun))).2.2.2,
    S.answering_val ((of_decide_eq_true yes).2.2.2.2.1.2.trans_lt (of_decide_eq_true yes).2.1), old copyVal (List.mem_append_right _ (by simp [Plans.start]))]
  rfl

theorem System.cp_ends_batch {mode drawn index requests} (tape second) (admits : W.admits mode requests ∨ requests = []) (true' : S.CpIndex w (S.tailOf H drawn 1) index) :
    let plan := H.plan true second (W.side mode w (System.texts requests))
    CpEnds S.toGround (S.cfg true) (W.batch mode w (System.texts requests)) (tapeLeaf tape) (fun z σ ρ => S.hoped plan σ → allPass (S.cfg true) z σ ρ ∧
      ∀ slot, ∀ text ∈ (System.texts requests)[slot]?, S.relation w mode text.1 text.2 → S.holds mode (second, visible z σ, ρ) slot (S.maskOf H W mode w tape (System.texts requests) slot text) text.1 text.2)
      plan.acts (S.online second) (S.start true) (S.startBatch H mode w drawn index) 0 := by
  obtain ⟨-, same, fin, e, -, last, final, all, -⟩ := Plans.cp_last_of yes plans true second (W.side_lt mode w (System.texts requests) (total w).1)
  obtain ⟨c, t, -⟩ := System.cp_core_batch (ω := W.batch mode w (System.texts requests)) (rand := tapeLeaf tape) (mode := mode) yes plans second true'
  obtain ⟨few, shared, own⟩ := (total w).2.2 mode requests admits
  obtain ⟨below, -, made, hopes⟩ := Mind.cp_run_below e
  refine (c.ends (one.2 mode) e (List.Subset.refl _) (t _ _ _)).mono ?_
  rintro _ σ ρ ⟨rfl, old, c, t⟩ hoped
  have low := Programs.low yes true (i := wts) (by decide)
  have hw : σ wts = w.1 := old _ (List.mem_append_left _ low.1)
  refine ⟨System.cp_pass c t final all hw shared hoped, fun slot text ht rel => ?_⟩
  have hs : slot < S.slots := by have := (List.getElem?_eq_some_iff.1 ht).1; simp [System.texts] at this; omega
  obtain ⟨mine, hm⟩ := Option.isSome_iff_exists.1 (rel.2.2 slot hs)
  refine decide_eq_true ⟨rel.2.1, ?_⟩
  rw [hm, Option.any_some, show S.last true (S.online second) = fin.z from last.symm]
  refine List.all_eq_true.2 fun k hk => ?_
  obtain ⟨hk, apart⟩ := List.mem_filter.1 hk
  rw [cp_visible_sees.check final hk]
  generalize hμ : update mine mask _ = μ
  have n : fin.CpNear (S.cfg true) σ (withOwn (S.cfg true) σ μ) := fun _ hi => if_neg hi.2
  have at' {i} (a : i ∈ (S.cfg true).own) (b : i ≠ mask) (τ) : withOwn (S.cfg true) σ μ i = withOwn (S.cfg true) τ mine i := by
    rw [withOwn, withOwn, if_pos a, if_pos a, ← hμ, update_of_ne b]
  refine (t.holds n ⟨fun d hd => ?_, fun P sub a => ?_, fun _ reads fixed closed => ?_⟩).1 k (all k hk)
  · exact (d.congr fun i hi => if_neg (hopes d hd i hi)).2 (hoped d (Plan.cp_mem_hopes.2 hd))
  · refine (P.congr fun i hi => ?_).2 ((own slot text ht rel mine hm).sub sub)
    by_cases x : i ∈ (S.cfg true).own
    · rw [if_pos (List.mem_append_right _ x), at' x (a i hi x).2]
    · exact (System.cp_beside_at (c.near n).sure.based ((if_neg low.2).trans hw) x).trans (if_neg x).symm
  · obtain ⟨s1, s2, s3⟩ := of_decide_eq_true same
    have shape : S.maskShape = _ := cp_lookup_same c.sure.apart (below.2.1 (by simp [Plans.start, Programs.start])) fixed
    rw [withOwn, if_pos (by simp [Programs.cfg]), show μ mask = _ from hμ ▸ update_self .., System.maskOf, readLeaf_writeLeaf, hm, s1, s2, shape]
    refine (clip_clip _ _).trans (bodyVal_congr closed (fun i hi => ?_) (.refl _ _))
    by_cases x : i ∈ (S.cfg true).own
    · exact (at' x (reads i hi).1 _).symm
    rw [withOwn, withOwn, if_neg x, if_neg x, s3 i (s2 ▸ hi)]
    cases y : List.lookup i (H.plan true second (W.side mode w (System.texts requests))).randoms with
    | some q => exact (c.made _ ((made (i, _)).2 (.inr (Plan.cp_mem_randoms.1 (mem_of_lookup y))))).2.2.2.symm
    | none =>
      rcases (reads i hi).2 with u | ⟨s, shape, u⟩
      · exact (c.sure.based.2 i ((List.mem_append.1 u).resolve_right x)).symm
      · simpa using List.lookup_eq_none_iff.1 y (i, s, shape) (Plan.cp_mem_randoms.2 (((made _).1 u).resolve_left List.not_mem_nil))
end

variable {p : ℕ} [Big p] (S : System p) (H : Plans) (W : Witness S) (T : ServiceTypes) (proof : T.Package → ProofFiles) (first : S.Mode) {ε : ℝ≥0∞}
/-- An attempt is dropped only if a hope fails. -/
theorem System.rare_of_hopes (yes : S.accepts) (plans : H.accepts S.toPrograms) (one : S.OneSetting) (total : S.Total H W)
    (rare : S.Rare H W T proof first true ε) : S.Rare H W T proof first false ε := by
  refine ⟨fun w coins => le_trans (ENNReal.tsum_le_tsum fun drawn => mul_le_mul_right (add_le_add_left ?_ _) _) (rare.1 w coins),
    fun before admits kept => le_trans (ENNReal.tsum_le_tsum fun tape => mul_le_mul_right ?_ _) (rare.2 before admits kept)⟩
  · exact CpEnds.dropped ((System.cp_ends_once yes plans one total drawn _ false).mono fun _ _ _ e => e.1)
  · obtain ⟨w, string, batch, coins, drawn⟩ := before
    have key (index index' : Bytes) (e : index' = index) (true' : S.CpIndex w (S.tailOf H drawn 1) index) :
        (S.attemptBatch H W false batch.mode w drawn tape (System.texts (batch.members.map (·.1))) index false).dropped ≤
        (S.attemptBatch H W true batch.mode w drawn tape (System.texts (batch.members.map (·.1))) index' false).dropped :=
      e.symm ▸ CpEnds.dropped (System.cp_ends_batch yes plans one total tape false (admits.imp_right (congrArg _)) true')
    rw [System.texts, List.map_map] at key
    let index (hoping : Bool) := ((S.attemptOnce H W hoping w drawn false (digestBytes (coins 0).1)).play (coins 0).2
      [(given, ⟨(S.codeAt false).n, 16 * S.rows⟩, column S.rows (S.wordOf (S.tailOf H drawn 0) w.1 false))] [] []).result.1
    refine key (index false) (index true) (congrArg Prod.fst (cp_play_result ..)) ?_
    obtain ⟨z, σ, ρ, e, r, -⟩ := (System.cp_ends_once (w := w) yes plans one total drawn (digestBytes (coins 0).1) false).play
      (result := fun σ _ => (S.index (S.offline false) σ, fun _ : ℕ => ([] : Bytes))) (keeps := allPass (S.cfg false)) (coins 0).2
      [(given, ⟨(S.codeAt false).n, 16 * S.rows⟩, column S.rows (S.wordOf (S.tailOf H drawn 0) w.1 false))] [] []
    exact Eq.mpr (congrArg _ (congrArg Prod.fst r)) e.2
/-- Completeness at all coins: a first attempt is accepted or dropped, a second is accepted. -/
theorem System.complete (yes : S.accepts) (plans : H.accepts S.toPrograms) (one : S.OneSetting) (total : S.Total H W) (w : S.Weights) :
    (S.laws H W T proof first false).honest.Complete w w () W.admits fun _ _ _ => True := by
  intro mode drawn tape requests admits committers prover
  have er := (System.cp_sizes yes).2.2.2.2
  have len (x : List ℕ → ZMod p) : (writeLeaf [1, S.rows - 1] x).length = 32 * S.rows := by rw [writeLeaf_length]; simp [er]; omega
  have drop {b second : Bool} {σ n} {K A : Prop} (lt : n < S.batch.rules.length) (h : S.hoped (H.plan b second n) σ → K) (a : K → A) : ¬second ∧ ¬K ∨ A := by
    by_cases k : K
    · exact .inr (a k)
    · exact .inl ⟨fun s => k (h fun d hd => absurd ((Plans.cp_last_of yes plans b second lt).1 s ▸ hd) List.not_mem_nil), k⟩
  have key (property : System.Outcome p → Prop) (hp : ∀ out, (∀ slot, ∀ text ∈ (System.texts requests)[slot]?, S.relation w mode text.1 text.2 →
      S.holds mode out slot (S.maskOf H W mode w tape (System.texts requests) slot text) text.1 text.2) → property out) : Iop.Protocol.AcceptsBatch _ committers prover property := by
    refine fun string _ => ⟨le_rfl, le_rfl, fun point second _ => ⟨len _, ?_⟩⟩
    obtain ⟨-, -, fin, e, done, -, final, -⟩ := Plans.cp_last_of yes plans false second (total w).1
    obtain ⟨c, -, words⟩ := System.cp_core_once (ω := W.once w) (w := w) yes plans drawn point second
    have seen := System.cp_visible_start (System.cp_sees_once (w := w) yes plans drawn point)
    rw [← clip_answersF, ← readLeaf_writeLeaf] at seen
    refine Eq.mp (congrArg (Iop.Verifier.Accepts (Name := ℕ) _ _ · _ _) (congrArg (verifier _ _ _ _ _ · _) seen)) (c.accepts one.1 e done final words
      ((System.cp_ends_once yes plans one total drawn point second).mono fun z σ ρ h => drop (total w).1 h.1 fun k => ⟨k, rfl, ?_, rfl, rfl, fun _ again => ⟨rfl, ?_⟩, nofun⟩))
    · exact List.length_append.trans (congrArg₂ _ (writeLeaf_length _ _) (len _))
    obtain ⟨-, -, fin, e, done, -, final, -⟩ := Plans.cp_last_of yes plans true again (W.side_lt mode w (System.texts requests) (total w).1)
    obtain ⟨c, -, words⟩ := System.cp_core_batch (ω := W.batch mode w (System.texts requests)) (rand := tapeLeaf tape) (mode := mode) yes plans again h.2
    have seen := System.cp_visible_start (System.cp_sees_batch (w := w) yes plans mode drawn (S.index (S.offline second) (visible z σ)))
    cases again <;> exact Eq.mp (congrArg (Iop.Verifier.Accepts (Name := ℕ) _ _ · _ _) (congrArg (verifier _ _ _ _ _ · _) seen)) (c.accepts (one.2 mode) e done final words
      ((System.cp_ends_batch yes plans one total tape _ (.inl admits) h.2).mono fun z σ ρ h => drop (W.side_lt _ _ _ (total w).1) h fun k => ⟨k.1, hp _ k.2⟩))
  refine ⟨rfl, fun _ _ => rfl, key _ fun _ _ => trivial, fun i request hi rel => ?_⟩
  have text : (System.texts requests)[i]? = some (request.prompt, request.output) := by simp [System.texts, hi]
  have entry : prover.entry i = ⟨S.maskOf H W mode w tape (System.texts requests) i (request.prompt, request.output), List.replicate 20 0, [], request.prompt, request.output⟩ :=
    congrArg (fun text => (⟨S.maskOf H W mode w tape (System.texts requests) i text, List.replicate 20 0, [], text.1, text.2⟩ : Sealed)) (List.getD_eq_getElem?_getD.trans (congrArg (Option.getD · ([], [])) text))
  refine ⟨congrArg (·.prompt) entry, congrArg (·.output) entry, (List.getElem?_eq_some_iff.1 hi).1.trans_le ((total w).2.2 mode requests (.inl admits)).1, key _ fun out h => ?_⟩
  change (prover.entry i).masks.length = _ ∧ S.holds mode out i (prover.entry i).masks (prover.entry i).prompt (prover.entry i).output
  rw [entry]
  exact ⟨writeLeaf_length _ _, h i _ text rel⟩
end KL
