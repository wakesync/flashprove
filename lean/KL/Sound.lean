-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/Sound.lean. -/
import KL.Enforce
import KL.Start
set_option linter.unusedSectionVars false
namespace KL
open Finset Function FlashProve FlashProve.Compiler
open scoped ENNReal NNRat
open VerifiableInference
variable {p : ℕ} [Big p] (S : System p)
namespace System
/-- What word, answers and points give as weights. -/
noncomputable def load (word : Oracle) (ans z : List ℕ → ZMod p) (b : Bool := true) := S.payload (valueF S.pt (oracleLeaf (S.codeAt b).n S.rows word) ans z S.rows (S.codeAt b))
/-- All leaves at the start. -/
noncomputable def fullOn (b : Bool) (z ans : List ℕ → ZMod p) (word other : Oracle) (τ : Leaves (ZMod p)) : Leaves (ZMod p) := fun i =>
  if i = given then oracleLeaf (S.codeAt b).n S.rows word else if i = givenVal then valueF S.pt (oracleLeaf (S.codeAt b).n S.rows word) ans z S.rows (S.codeAt b)
  else if i = wts then S.load word ans z b else if i = copy then oracleLeaf (S.codeAt true).n S.rows other else τ i
/-- The one-time proof at a tree of the index that has these errors. -/
noncomputable def proofNear (t : Tie) (E : List ℕ → ZMod p) (point answer : Bytes) : Iop.Verifier ℕ Bytes := verifier (S.cfg false) S.toGround (fun σ _ => S.index t σ) t.moves (S.start false)
  (update (S.seen false S.onceData (samplePoints p point) (readLeaf [1, S.rows - 1] answer)) indexErrors E) 0
/-- The index's points single out rows near the copy, and those that fit its answers carry the weights. -/
def Fixes (index : Bytes) (word : Oracle) (w : List ℕ → ZMod p) : Prop :=
  outsideF S.pt (oracleLeaf (S.codeAt true).n S.rows word) (readLeaf [1] index) S.rows (S.codeAt true) ∧ ∃ g, S.payload g = w ∧ ∀ r < S.rows, ∀ u,
    rowF S.pt u (oracleLeaf (S.codeAt true).n S.rows word) (readLeaf [1, S.rows - 1] (index.drop 32)) (readLeaf [1] index) r (S.codeAt true) → (S.codeAt true).alike u fun c => g [c, r]

variable {S} (yes : S.accepts) (far : Certified S.toGround S.certs)
theorem fullOn_high {b z ans word other τ i} (h : i ∈ [dom, givenAns, givenZ] ∨ 8 ≤ i) : S.fullOn b z ans word other τ i = τ i := by
  replace h : i = 0 ∨ i = 2 ∨ i = 3 ∨ 8 ≤ i := by simpa [or_assoc] using h
  rw [fullOn, if_neg (by unfold given; omega), if_neg (by unfold givenVal; omega), if_neg (by unfold wts; omega), if_neg (by unfold copy; omega)]
include yes in
theorem full_sees {b z ans word other τ} : Sees (S.start b).shown (S.fullOn b z ans word other τ) τ := by
  refine fun i hi => (fullOn_high ?_).symm
  rcases List.mem_append.1 hi with hi | hi; swap; · exact .inr ((Programs.apart yes b).1 i hi).1
  exact (List.mem_append.1 hi).imp_right fun m => le_trans (by decide) (Programs.lent_big m).1
include yes in
theorem full_mask {b data z ans word other τ} (held : S.Holding b data z ans τ) : S.fullOn b z ans word other τ mask = 0 := (held.1 mask fun m => absurd (Programs.lent_big m).1 (by decide)).trans
  ((if_neg fun h => absurd ((Programs.apart yes b).1 _ h).1 (by decide)).trans ((S.beyond_eq ..).trans (if_neg fun h => absurd h.1 (by decide))))
theorem full_lucky {data z ans word other τ} (held : S.Holding false data z ans τ) (granted : ∀ f ∈ S.granted, f.Says S.toGround τ 0) (apart : outsideF S.pt (oracleLeaf S.code.n S.rows word) z S.rows S.code) :
    ∀ f ∈ (S.start false).lucky, f.Says S.toGround (S.fullOn false z ans word other τ) 0 := List.forall_mem_cons.2 ⟨by
      have : S.fullOn false z ans word other τ givenZ = z := held.1 givenZ fun m => absurd (Programs.lent_big m).1 (by decide)
      rw [Fact.Says, this]; exact apart,
    fun f m => (f.congr (fun i n => fullOn_high (.inr (le_trans (by decide) (Programs.lent_big ((Programs.granted_ids f m).1 n)).1))) fun _ _ => rfl).2 (granted f m)⟩
include yes far in
theorem enforce {α : Type} {out : Leaves (ZMod p) → Coins (ZMod p) → α} {claim : α → Prop} {b data z ans word other ms more rules clients τ₀} (held : S.Holding b data z ans τ₀)
    (one : (S.part b).book.OneSetting S.toGround data) (many : clients.length ≤ (S.cfg b).clients) (hz : clip [1] z = z) (ha : clip [1, S.rows - 1] ans = ans)
    (lucky : ∀ f ∈ (S.start b).lucky, f.Says S.toGround (S.fullOn b z ans word other τ₀) 0) (ends : S.ends b ms more rules)
    (fin : ∀ σ τ ρ, Good S.toGround (S.cfg b) (S.last b ms) data σ ρ clients → Sees (S.last b ms).shown σ τ → (∀ i < 7, σ i = S.fullOn b z ans word other τ₀ i) →
      (∀ mine ∈ clients, (∀ c ∈ (S.last b ms).checks, ¬ c.shared (S.cfg b) → c.check (withOwn (S.cfg b) τ mine) ρ) →
        more.Holds S.toGround (withOwn (S.cfg b) σ mine) ρ (S.last b ms).now ∧
          (rules → ∃ R ∈ (S.part b).rules, R.Holds S.toGround (withOwn (S.cfg b) σ mine) 0 0)) → claim (out τ ρ)) :
    (verifier (S.cfg b) S.toGround out ms (S.start b) τ₀ 0).Enforces claim [(given, word)] ((S.tossesOf b ms).map (up ·.2)) := by
  have see := full_sees yes (b := b) (z := z) (ans := ans) (word := word) (other := other) (τ := τ₀)
  have hm := full_mask yes (word := word) (other := other) held
  have all : Holders (S.cfg b) clients := ⟨_, [], (List.append_nil _).symm, many, Nat.zero_le _, fun _ _ => nofun, nofun⟩
  refine KL.enforce one S.prime far all ms (((Option.any_eq_true _ _).1 ends).elim fun _ h => (of_decide_eq_true h.2).2.2 p _ _ _ _ _ S.prime one far all) ⟨System.start_held yes held see rfl rfl hz ha ⟨clip_clip _ _, clip_clip _ _⟩
    (hm ▸ funext fun _ => ite_self _), List.forall_mem_nil _, lucky, fun _ _ => List.forall_mem_map.2 fun _ _ h => ⟨_, List.mem_singleton_self _, h⟩⟩ see
    (List.forall_mem_singleton.2 ⟨word, rfl, fun a c h => ?_⟩) fun y σ τ ρ run final t see kept shared => ?_
  · obtain ⟨rfl, rfl⟩ : (S.codeAt b).n - 1 = a ∧ S.rows - 1 = c := by
      simpa using show some [(S.codeAt b).n - 1, S.rows - 1] = some [a, c] from lookup_of_mem (Programs.tidy yes b).apart h
    rfl
  · obtain rfl : S.last b ms = y := by rw [Programs.last, run]; rfl
    refine fin σ τ ρ t see (fun i hi => kept i (Programs.low yes b hi).1) fun mine hm own => ?_
    obtain ⟨g, hg, h⟩ := t.goal final see hm shared own
    rw [Programs.ends, run] at ends
    obtain ⟨a, c⟩ := (of_decide_eq_true ends).2.1 g hg
    exact ⟨h.sub a, fun r => (c r).imp fun R hR => ⟨hR.1, (Props.holds_nameless (((of_decide_eq_true yes).2.2.2.2.2 b).2.1 R hR.1)).1 (h.sub hR.2)⟩⟩

theorem row_clip {u f ans z r C} : rowF S.pt u f ans (clip [1] z) r C ↔ rowF S.pt u f ans z r C := by
  simp only [CodesKit.row_iff]
  exact and_congr_left' (forall₂_congr fun j hj => by rw [clip_in _ (In.single (Nat.le_of_lt_succ hj))])

include yes far in
/-- A one-time proof ties the copy to what is decoded, and its rules force the format. -/
theorem once_held (one : S.OneSetting) (forcing : S.Forcing) {t : Tie} {rules : Bool} (ties : S.ties t rules) {word point} (answer other) {τ₀}
    (held : S.Holding false S.onceData (samplePoints p point) (readLeaf [1, S.rows - 1] answer) τ₀) (granted : ∀ f ∈ S.granted, f.Says S.toGround τ₀ 0)
    (apart : outsideF S.pt (oracleLeaf S.code.n S.rows word) (samplePoints p point) S.rows S.code) {claim : Bytes → Prop}
    (h : ∀ index, let w := S.load word (readLeaf [1, S.rows - 1] answer) (samplePoints p point) false; (rules → S.Format w) → S.Fixes index other w → claim index) :
    (verifier (S.cfg false) S.toGround (fun σ _ => S.index t σ) t.moves (S.start false) τ₀ 0).Enforces claim [(given, word)] ((S.tossesOf false t.moves).map (up ·.2)) := by
  obtain ⟨ends, pinned, outside, ha, hz⟩ := of_decide_eq_true ties
  obtain ⟨hj, ht, h0, -, ⟨-, hs⟩, -⟩ := of_decide_eq_true yes
  refine enforce yes far (other := other) (clients := [0]) held one.1 le_rfl (clip_clip _ _) (clip_clip _ _) (full_lucky held granted apart) ends
    fun σ τ ρ good see kept goal => ?_
  obtain ⟨more, rule⟩ := goal 0 (by simp) fun c _ a => absurd (decide_eq_true fun _ _ => List.not_mem_nil) a
  have hw : σ wts = S.load word _ _ false := kept wts (by decide)
  have hc : σ copy = oracleLeaf _ _ other := kept copy (by decide)
  rw [show withOwn (S.cfg false) σ 0 = σ from rfl] at more rule
  refine h _ (fun r => (rule r).elim fun R a => hw ▸ forcing.1 σ good.based.2 R a.1 a.2) ?_
  have past := System.holds_past.1 (more.1 _ (List.mem_cons_self ..))
  have ev := RulesKit.holds_answered (by simp [Var.past]) (by dsimp only; omega) (more.1 _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
  have pinned := good.lucky _ pinned
  have outside := good.lucky _ outside
  rw [Fixes, index, readLeaf_append, List.drop_left' (i := 32) (writeLeaf_length ..), readLeaf_writeLeaf, see _ ha, see _ hz, ← hc]
  simp only [outsideF, row_clip]
  refine ⟨outside, σ t.rows, by rw [← past, hw]; exact clip_clip _ _, fun r hr u hu => pinned r hr _ u hu fun j hj => ?_⟩
  rw [clip_in _ (In.pair (by omega) (by omega)), ev j hj r (by dsimp only; omega), Nat.sub_add_cancel (by omega)]; rfl

include yes far in
theorem once_enforces (one : S.OneSetting) (forcing : S.Forcing) {t : Tie} {rules : Bool} (ties : S.ties t rules) {word point} (answer other)
    (apart : outsideF S.pt (oracleLeaf S.code.n S.rows word) (samplePoints p point) S.rows S.code) {claim : Bytes → Prop}
    (h : ∀ index, let w := S.load word (readLeaf [1, S.rows - 1] answer) (samplePoints p point) false; (rules → S.Format w) → S.Fixes index other w → claim index) :
    (S.proofOnce t point answer).Enforces claim [(given, word)] ((S.tossesOf false t.moves).map (up ·.2)) :=
  once_held yes far one forcing ties answer other (holding yes) (granted_plain yes fun _ _ => rfl).2 apart h
include yes far in
/-- The same at a tree of the index whose word is near. -/
theorem once_enforces_near (one : S.OneSetting) (forcing : S.Forcing) {t : Tie} {rules : Bool} (ties : S.ties t rules) {word point} (answer other) {q E} (has : S.near false = some q)
    (shape : clip [q.2.n - 1, q.1 - 1] E = E) (near : Public.Near S.pt E S.points q.1 q.2)
    (apart : outsideF S.pt (oracleLeaf S.code.n S.rows word) (samplePoints p point) S.rows S.code) {claim : Bytes → Prop}
    (h : ∀ index, let w := S.load word (readLeaf [1, S.rows - 1] answer) (samplePoints p point) false; (rules → S.Format w) → S.Fixes index other w → claim index) :
    (S.proofNear t E point answer).Enforces claim [(given, word)] ((S.tossesOf false t.moves).map (up ·.2)) := by
  have e : S.lent false = [(indexZ, [1]), (indexErrors, [q.2.n - 1, q.1 - 1]), (indexNought, [q.2.len - 1, q.1 - 1])] := by rw [Programs.lent, has]; rfl
  have k {i} (m : i ∈ [indexZ, indexErrors, indexNought]) := seen_lent (data := S.onceData) (z := samplePoints p point) (ans := readLeaf [1, S.rows - 1] answer) yes (show i ∈ (S.lent false).map (·.1) by rw [e]; exact m)
  refine once_held yes far one forcing ties answer other ⟨fun i m => update_of_ne (by rintro rfl; exact m (by rw [e]; simp)) .., fun x m => ?_⟩
    (Programs.granted_says (fun _ => (update_of_ne (by decide) ..).trans ((k (by decide)).trans (if_neg (by decide)))) fun x m => ?_) apart h
  · by_cases u : x.1 = indexErrors; swap; · rw [update_of_ne u]; exact (holding yes).2 x m
    rw [e] at m; simp only [List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with rfl | rfl | rfl; exacts [absurd u (show indexZ ≠ indexErrors by decide), by rw [update_self]; exact shape, absurd u (show indexNought ≠ indexErrors by decide)]
  · cases has.symm.trans m; rw [update_self, update_of_ne (by decide), k (by decide), if_pos rfl]; exact near

include yes in
theorem Fixes.load {index word w} (h : S.Fixes index word w) (good : ∀ j < S.rows, ∃ u,
    rowF S.pt u (oracleLeaf (S.codeAt true).n S.rows word) (readLeaf [1, S.rows - 1] (index.drop 32)) (readLeaf [1] index) (0 + j) (S.codeAt true)) :
    S.load word (readLeaf [1, S.rows - 1] (index.drop 32)) (readLeaf [1] index) = w := by
  obtain ⟨hj, ht, h0, -, ⟨-, hs⟩, -⟩ := of_decide_eq_true yes
  obtain ⟨-, g, rfl, h⟩ := h
  refine S.payload_congr ht h0 fun c hc le r hr => ?_
  obtain ⟨u, hu⟩ := good r hr
  exact h r hr _ (value_row (CodesKit.johnson_iff.1 (hj true)).1 hr (Nat.zero_add r ▸ hu)) c hc (hs.trans le)

include yes far in
/-- The batch's proof gives every client's claim of the weights that the copy fixes. -/
theorem batch_enforces (one : S.OneSetting) (forcing : S.Forcing) (mode : S.Mode) (second : Bool) (index : Bytes) (word : Oracle) (entries : ℕ → Sealed)
    {claim : Outcome p → Prop} (h : ∀ outcome, (∀ w : S.Weights, S.Fixes index word w.1 → ∀ slot < S.slots, ∀ prompt : List Token, prompt.tail = (entries slot).prompt →
      S.holds mode outcome slot (entries slot).masks prompt (entries slot).output → S.claim mode w.1 prompt (entries slot).output) → claim outcome) :
    (verifier (S.cfg true) S.toGround (fun σ ρ => (second, σ, ρ)) (S.online second) (S.start true) (S.seenBatch mode index) 0).Enforces claim
      [(given, word)] ((S.tossesOf true (S.online second)).map (up ·.2)) := by
  by_cases some : ∃ w : S.Weights, S.Fixes index word w.1
  swap; · exact enforces_always (fun _ => h _ fun w a => absurd ⟨w, a⟩ some) _ _ _
  obtain ⟨w₀, fixes⟩ := some
  let client (q : ℕ × ℕ) : Leaves (ZMod p) :=
    update ((S.input mode q.1 (q.2 :: (entries q.1).prompt) (entries q.1).output).getD 0) mask (readLeaf S.maskShape (entries q.1).masks)
  refine enforce yes far (other := []) (clients := (List.range S.slots ×ˢ List.range S.classes).map client) (holding yes) (one.2 mode) (by simp [Programs.cfg, List.length_product])
    (clip_clip _ _) (clip_clip _ _) (List.forall_mem_cons.2 ⟨fixes.1, List.forall_mem_singleton.2 fun good => ?_⟩) ((of_decide_eq_true yes).2.2.2.2.2 second).2.2.2.2
    fun σ τ ρ t see kept goal => h _ fun w fixes slot hs prompt tail holds => ?_
  · exact (congrArg S.Format (fixes.load yes good)).mpr w₀.2.2
  obtain ⟨formed, pass⟩ := of_decide_eq_true holds
  obtain ⟨mine, input, passes⟩ := (Option.any_eq_true _ _).1 pass
  obtain ⟨ne, cls, -⟩ := of_decide_eq_true formed
  obtain ⟨k, rest, rfl⟩ := List.exists_cons_of_ne_nil ne
  obtain rfl : rest = _ := tail
  obtain ⟨more, rule⟩ := goal (update mine mask (readLeaf S.maskShape (entries slot).masks))
    (List.mem_map.2 ⟨(slot, k), List.pair_mem_product.2 ⟨List.mem_range.2 hs, List.mem_range.2 cls⟩, by simp only [client, input, Option.getD_some]⟩)
    fun c a b => List.all_eq_true.1 passes c (List.mem_filter.2 ⟨a, by simpa using b⟩)
  have low i (hi : i < 7) mine : withOwn (S.cfg true) σ mine i = _ := (if_neg (Programs.low yes true hi).2).trans (kept i hi)
  have good := more.2 _ (List.mem_singleton_self _)
  simp only [Debt.Holds, Programs.word, low given (by decide), low givenAns (by decide), low givenZ (by decide)] at good
  have hw mine := (low wts (by decide) mine).trans (fixes.load yes good)
  obtain ⟨R, a, b⟩ := rule rfl
  refine hw _ ▸ forcing.2 mode slot _ _ mine _ hs input (t.toSure.withOwn _).based.2 (fun q hq => ?_) ((hw _).symm ▸ w.2.2) R a b
  have := (Programs.apart yes true).2.1 q hq
  exact (if_pos (List.mem_cons_of_mem _ (List.mem_map_of_mem hq))).trans (update_of_ne (by unfold mask; omega) _ _)
end System

variable (T : ServiceTypes) (proof : T.Package → ProofFiles)
/-- Round-by-round knowledge soundness of every accepted schedule. -/
theorem System.roundByRound (yes : S.accepts) (one : S.OneSetting) (forcing : S.Forcing) (far : Certified S.toGround S.certs) (mode : S.Mode) :
    Nonempty ((Iop.Family.at (T := S.types T proof) S.family mode).RoundByRound
      ((Iop.Family.at (T := S.types T proof) S.family mode).replyGoal fun w => S.claim mode w.1) S.errors) := by
  refine ⟨⟨fun _ => True, fun _ data word w => S.Fixes data.1 word w.1, fun _ _ _ _ => True, chance_never fun _ h => h trivial,
    ⟨fun word _ => sample_outside S.distinct ((of_decide_eq_true yes).1 false) _ _, nofun⟩, fun _ _ => ?_, nofun, fun _ _ options data _ word _ entries _ _ =>
      System.batch_enforces yes far one forcing mode _ data.1 word entries fun _ h w _ fixes _ => h w fixes⟩⟩
  refine ⟨fun word point answer => S.Format (S.load word (readLeaf [1, S.rows - 1] answer) (samplePoints p point) false),
    fun word point answer copies second _ _ apart _ _ => ?_⟩
  intro Tied
  have tied index (format : S.Format (S.load word (readLeaf [1, S.rows - 1] answer) (samplePoints p point) false))
      (fixes : S.Fixes index (copies 1) (S.load word (readLeaf [1, S.rows - 1] answer) (samplePoints p point) false)) : Tied index := fun _ n _ a b _ => by
    obtain rfl : n = 1 := le_antisymm b a
    exact ⟨⟨_, clip_clip _ _, format⟩, dif_pos _, fixes⟩
  obtain ⟨-, -, offline, link, -⟩ := (of_decide_eq_true yes).2.2.2.2.2 second
  exact ⟨System.once_enforces yes far one forcing offline answer (copies 1) apart fun index a b => ⟨a rfl, tied index (a rfl) b⟩,
    System.once_enforces yes far one forcing link answer (copies 1) apart fun index _ b a => tied index a b⟩
theorem System.decodes (yes : S.accepts) : S.scheme.Decodes := S.decodes' yes
end KL
