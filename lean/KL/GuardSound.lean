-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/GuardSound.lean: round-by-round soundness with a safeguard, for replies and for verdicts. -/
import KL.Guard
import KL.Sound
set_option linter.unusedSectionVars false
namespace KL
open Finset Function FlashProve FlashProve.Compiler VerifiableInference
open scoped ENNReal NNRat
theorem worse_works (l t) : (worse l t).map (·.1) = l.map (·.1) := List.ext_getElem (by simp [worse]; omega) fun _ _ _ => by simp [worse]
theorem worse_le {l t : List (ℕ × ℚ≥0)} (h : t.length = l.length) : List.Forall₂ (·.2 ≤ ·.2) l (worse l t) ∧ List.Forall₂ (·.2 ≤ ·.2) t (worse l t) := by
  simp +contextual [worse, List.rightpad, h, List.forall₂_iff_get]
theorem worses_le {ts : List (List (ℕ × ℚ≥0))} : ∀ {l}, (∀ t ∈ ts, t.length = l.length) → ∀ t ∈ l :: ts, List.Forall₂ (·.2 ≤ ·.2) t (ts.foldl worse l) := by
  induction ts with
  | nil => exact fun _ => List.forall_mem_singleton.2 (List.forall₂_same.2 fun _ _ => le_rfl)
  | cons u ts ih =>
    intro l h
    have k := worse_le (h u (.head _)); have ih := List.forall_mem_cons.1 (ih fun t m => (h t (.tail _ m)).trans k.1.length_eq)
    have up {t} (a : List.Forall₂ (·.2 ≤ ·.2) t (worse l u)) : List.Forall₂ (fun x y : ℕ × ℚ≥0 => x.2 ≤ y.2) t (ts.foldl worse (worse l u)) :=
      List.forall₂_iff_get.2 ⟨a.length_eq.trans ih.1.length_eq, fun i x y => (a.get x (a.length_eq ▸ x)).trans (ih.1.get _ y)⟩
    exact List.forall_mem_cons.2 ⟨up k.1, List.forall_mem_cons.2 ⟨up k.2, ih.2⟩⟩
theorem enforces_more {α : Type} {claim : α → Prop} (v : Iop.Verifier ℕ α) : ∀ {o e e'}, List.Forall₂ (· ≤ ·) e e' → v.Enforces claim o e → v.Enforces claim o e' := by
  induction v with
  | accept | reject => exact fun _ => id
  | message _ _ ih | query _ _ _ ih => exact fun le h x y => ih _ le (h x y)
  | oracle _ _ _ ih => exact fun le h x y => ih le (h x y)
  | toss _ _ ih => exact fun le h => (chance_le_of_imp fun _ _ => mt (ih _ (by rcases le with _ | ⟨_, t⟩; exacts [.nil, t]))).trans (le_trans h (by rcases le with _ | ⟨t, _⟩; exacts [le_rfl, t]))
namespace Pair
theorem dues_works (S : Pair) (b) : (S.dues b).map (·.1) = (S.draws b).map (·.1) := by
  unfold dues; split; rfl
  exact List.foldlRecOn (motive := fun l : List (ℕ × ℚ≥0) => l.map (·.1) = (S.draws b).map (·.1)) _ _ (by simp) fun l h t _ => (worse_works l t).trans h
variable {S : Pair} (yes : S.passes)
theorem begin_ids (S : Pair) : S.begin.ids = [8, 9, 10, 11, 12, 0, 1, 2, 3, 4, 5, 6, 7] ++ (S.batch.book.base ++ S.batch.own.map (·.1)) := by
  simp [State.ids, begin, Programs.start, Programs.part, Part.book]
include yes
theorem big {i} (h : i ∈ S.batch.book.base ++ S.batch.own.map (·.1)) : 13 ≤ i := by
  have := fun a => (List.nodup_append.1 (S.begin_ids ▸ (of_decide_eq_true yes).2.2.1)).2.2 i a i h rfl
  simp only [List.mem_cons, List.not_mem_nil, or_false, imp_false, not_or] at this
  omega
theorem low {i} (h : i < 13 ∧ i ≠ 7) : i ∈ S.begin.ids ∧ i ∉ S.config.own :=
  ⟨by simp only [begin_ids, List.mem_append, List.mem_cons]; omega, fun a => (List.mem_cons.1 a).elim h.2 fun a => h.1.not_ge (big yes (List.mem_append_right _ a))⟩
theorem based : S.begin.clean S.config S.batch.book.base := fun i hi => ⟨by simp [begin_ids, hi], fun a => (List.mem_cons.1 a).elim
  (fun e => absurd (big yes (List.mem_append_left _ hi)) (by rw [e]; decide))
  fun a => (List.nodup_append.1 (List.nodup_append.1 (S.begin_ids ▸ (of_decide_eq_true yes).2.2.1)).2.1).2.2 i hi i a rfl⟩
theorem tidy : Tidy S.config S.begin := by
  have low {is : List ℕ} (h : ∀ i ∈ is, i < 13 ∧ i ≠ 7) : S.begin.clean S.config is := fun i hi => low yes (h i hi)
  refine ⟨(of_decide_eq_true yes).2.2.1, fun i hi => ?_, List.forall_mem_append.2 ⟨low (is := [dom, wts]) (by decide), based yes⟩,
    List.forall_mem_append (l₁ := [_, _, _, _, _]).2 ⟨low (is := [guardAns, guardZ, dom, givenAns, givenZ]) (by decide), based yes⟩, low (is := [given, guardWord]) (by decide),
    low (is := [wts, givenVal, guardWts, guardVal]) (by decide),
    fun c m i a => low (is := [guardWts]) (by decide) i ((of_decide_eq_true (of_decide_eq_true yes).2.2.2.1.2).2.2.2.2.2.2.2 c m a), ?_, List.forall_mem_map.2 fun _ _ => by simp [Props.ids]⟩
  · rcases List.mem_cons.1 hi with e | e <;> simp [begin_ids, e, -List.mem_map]
  · obtain ⟨-, -, -, -, told, ⟨reads, -⟩, -⟩ := of_decide_eq_true (of_decide_eq_true yes).2.2.2.1.2
    have told f m : S.begin.clean S.config (Fact.ids f) ∧ ∀ k ∈ f.names, k.1 < 0 := ⟨fun i a => based yes i ((told f m).1 a), by simp [(told f m).2]⟩
    simp only [begin, Programs.start, if_true, List.cons_append, List.nil_append, List.forall_mem_cons]
    exact ⟨⟨low (is := [11, 8, 9, 10]) (by decide), nofun⟩, ⟨low (is := [4, 1, 2, 3]) (by decide), nofun⟩, ⟨low (is := [8, 10]) (by decide), nofun⟩,
      ⟨low (is := [1, 3]) (by decide), nofun⟩, ⟨low (is := [5, 1, 2, 3]) (by decide), nofun⟩,
      ⟨List.forall_mem_append.2 ⟨low (is := [8, 9, 10, 12]) (by decide), fun i a => based yes i (reads a)⟩, nofun⟩, fun f m => told f (List.mem_of_mem_filter m)⟩
theorem ran (b) : run S.config (S.online b) S.begin = some (S.final b) ∧ (S.final b).final S.config ∧
    ∀ g ∈ (S.final b).goals, [.good S.word 0 S.rows, .good S.other 0 S.guard.rows] ⊆ g.debts ∧ ∃ R ∈ S.batch.rules, R.sub g := by
  obtain ⟨z, e, h⟩ := (Option.any_eq_true _ _).1 ((of_decide_eq_true yes).2.2.2.2 b).1
  rw [final, e]; exact ⟨rfl, of_decide_eq_true h⟩
/-- A start whose live claims are false, and a schedule that gives the same verifier at no larger errors. -/
theorem true_start {p : ℕ} [Big p] (σ : Leaves (ZMod p)) (b) : ∃ ms live sides y, let z := { S.begin with live, sides }
    (∀ c ∈ live, S.begin.clean S.config (ids c.terms) ∧ ¬ c.Holds σ 0 0) ∧ (∀ s ∈ sides, s = ⟨{}, [{}]⟩) ∧ run S.config ms z = some y ∧ S.met y ∧ y.checks = (S.final b).checks ∧
    opsOf S.config ms z = opsOf S.config (S.online b) S.begin ∧ List.Forall₂ (·.2 ≤ ·.2) (tosses S.config ms z) (S.dues b) ∧ Argues S.config ms z := by
  obtain ⟨arg, all⟩ := of_decide_eq_true ((of_decide_eq_true yes).2.2.2.2 b).2
  by_cases e : S.index.picks = []
  · exact ⟨_, S.begin.live, S.begin.sides, _, by simp [begin, Index.choices, e], List.forall_mem_map.2 fun _ _ => rfl, (ran yes b).1, decide_eq_true (ran yes b).2, rfl, rfl,
      by rw [dues, if_pos e]; exact List.forall₂_same.2 fun _ _ => le_rfl, arg⟩
  obtain ⟨d, lt, no⟩ : ∃ d, ∃ h : d < S.index.choices.length, ¬ S.index.choices[d].Holds σ 0 0 := by
    by_contra! h
    replace h c (m : c ∈ S.index.choices) := (List.forall_mem_iff_forall_getElem.2 h c m) _ ok_zero 0 (.refl _ _)
    simp only [Index.choices, if_neg e, List.forall_mem_map, cube_nil, List.forall_mem_append, List.forall_mem_singleton, sumT_cons, sumT_neg] at h
    have : sumT σ (fun _ => 0) S.index.picks.flatten 0 = 0 := by
      have := h.1; generalize S.index.picks = l at this; induction l <;> simp_all
    simpa [this, Term.val, sumOver] using h.2
  obtain ⟨y, a, c⟩ := (Option.any_eq_true _ _).1 (all d lt).2.1
  refine ⟨_, (S.solo d).live, _, y, fun c m => ?_, by simp, a, (of_decide_eq_true c).1, (of_decide_eq_true c).2, (all d lt).2.2.1, ?_, (all d lt).1⟩
  · obtain ⟨j, _, rfl⟩ := List.mem_mapIdx.1 m
    split
    · subst j; exact ⟨(tidy yes).live _ (List.getElem_mem _), no⟩
    · exact ⟨nofun, fun h => by simpa [Term.val, sumOver] using h _ ok_zero 0 (.refl _ _)⟩
  · rw [dues, if_neg e]
    exact worses_le (List.forall_mem_map.2 fun j m => by simpa using (all j (List.mem_range.1 m)).2.2.2) _ (.tail _ (List.mem_map.2 ⟨d, List.mem_range.2 lt, rfl⟩))
end Pair

namespace Guarded
variable {p : ℕ} [Big p] {S : Guarded p} (yes : S.passes) {mode : S.Mode} {index index' : Bytes} {σ : Leaves (ZMod p)}
include yes
theorem sides : S.model.accepts ∧ S.safe.accepts := ⟨(of_decide_eq_true yes).1 false, (of_decide_eq_true yes).1 true⟩
theorem seen_base {i} (hi : i ∈ S.batch.book.base) : S.seenBoth mode index index' i = S.batchData mode i := by
  have := Pair.big yes (List.mem_append_left _ hi)
  simp (disch := omega) only [seenBoth, System.seenBatch, System.seen, guardAns, guardZ, dom, givenAns, givenZ, if_neg]
  exact if_pos hi
theorem told_at {ρ} (base : ∀ i ∈ S.batch.book.base, σ i = S.batchData mode i) {f} (m : f ∈ S.index.sure ++ S.index.far) (h : f.Says S.toGround (S.batchData mode) 0) : f.Says S.toGround σ ρ :=
  have k := (of_decide_eq_true (of_decide_eq_true yes).2.2.2.1.2).2.2.2.2.1 f m
  (f.congr (fun i a => base i (k.1 a)) (by simp [k.2])).2 h
omit yes in
theorem Carries.here {data ρ now} (h : S.Carries data (σ guardWts)) (base : ∀ i ∈ S.index.reads, σ i = data i) : S.index.here.Holds S.toGround σ ρ now :=
  ⟨List.forall_mem_map.2 fun c m => (Claim.holds_reid _ _).2 ((c.holds_congr fun i a => by
    by_cases e : i = wts; · subst e; exact (update_self wts _ data).symm
    rw [update_of_ne e, ← base i (List.mem_filter.2 ⟨List.mem_flatMap.2 ⟨c, m, a⟩, decide_eq_true e⟩)]; simp [reidBy, List.lookup, beq_false_of_ne e]).2 fun e he r _ => h c m e he r nofun), nofun⟩
/-- The start, at leaves that extend what the verifier sees. -/
theorem begin_sure {ρ} (see : Sees S.begin.shown σ (S.seenBoth mode index index'))
    (value : σ givenVal = valueF S.pt (σ given) (σ givenAns) (σ givenZ) S.rows (S.codeAt true)) (load : σ wts = S.model.payload (σ givenVal))
    (value' : σ guardVal = valueF S.pt (σ guardWord) (σ guardAns) (σ guardZ) S.guard.rows (S.guard.codeAt true)) (load' : σ guardWts = S.safe.payload (σ guardVal))
    (words : ∀ i ∈ [given, copy], clip [(S.codeAt true).n - 1, S.rows - 1] (σ i) = σ i) (word : clip [(S.guard.codeAt true).n - 1, S.guard.rows - 1] (σ guardWord) = σ guardWord) :
    Sure S.toGround S.config S.begin (S.batchData mode) σ ρ := by
  have at' (i) (hi : i ∈ [guardAns, guardZ, dom, givenAns, givenZ]) := (see i (List.mem_append_left S.batch.book.base hi)).symm
  have base i (hi : i ∈ S.batch.book.base) := (see i (List.mem_append_right [_, _, _, _, _] hi)).symm.trans (seen_base yes hi)
  refine ⟨Pair.tidy yes, ⟨at' _ (by decide), base⟩,
    ⟨List.forall_mem_cons.2 ⟨(System.holds_past (S := S.model)).2 (by rw [load]; exact clip_clip _ _), List.forall_mem_singleton.2 ((Claim.holds_reid _ _).2
      ((System.holds_past (S := S.safe)).2 (show clip _ (σ guardWts) = S.safe.payload (σ guardVal) by rw [load']; exact clip_clip _ _)))⟩, List.forall_mem_nil _⟩,
    List.forall_mem_cons.2 ⟨value', List.forall_mem_singleton.2 value⟩, ?_, S.prime, nofun⟩
  refine List.forall_mem_append.2 ⟨?_, List.forall_mem_append.2 ⟨List.forall_mem_append.2 ⟨?_, fun q hq a => absurd (List.mem_map_of_mem hq) a⟩,
    fun q hq _ a => absurd (List.mem_cons_of_mem _ (List.mem_map_of_mem hq)) a⟩⟩ <;> simp only [Programs.lent_batch, List.append_nil, List.forall_mem_cons]
  · rw [word, load', value', at' guardAns (by decide), at' guardZ (by decide)]
    exact ⟨fun _ _ => rfl, fun _ _ => clip_clip _ _, fun _ _ => clip_clip _ _, fun _ _ => clip_clip _ _, fun _ _ => clip_clip _ _, nofun⟩
  · rw [words given (by decide), words copy (by decide), load, value, at' givenAns (by decide), at' givenZ (by decide), at' dom (by decide)]
    exact ⟨fun _ _ => clip_clip _ _, fun _ _ => rfl, fun _ _ => clip_clip _ _, fun _ _ => clip_clip _ _, fun _ _ => clip_clip _ _, fun _ _ => clip_clip _ _, fun _ _ => rfl,
      fun _ a => absurd List.mem_cons_self a, nofun⟩
omit yes in
variable (S mode index index') in
/-- Six leaves that the verifier doesn't see, beside those that it does. -/
def startWith (a b c a' b' c' : List ℕ → ZMod p) : Leaves (ZMod p) := fun i => if i = given then a else if i = givenVal then b else if i = wts then c
  else if i = guardWord then a' else if i = guardVal then b' else if i = guardWts then c' else S.seenBoth mode index index' i
theorem start_sees (a b c a' b' c') : Sees S.begin.shown (S.startWith mode index index' a b c a' b' c') (S.seenBoth mode index index') := by
  refine List.forall_mem_append (l₁ := [_, _, _, _, _]).2 ⟨by simp only [List.forall_mem_cons]; exact ⟨rfl, rfl, rfl, rfl, rfl, nofun⟩, fun i hi => ?_⟩
  have := Pair.big yes (List.mem_append_left _ hi)
  simp (disch := omega) only [startWith, given, givenVal, wts, guardWord, guardVal, guardWts, if_neg]
theorem start_copy (a b c a' b' c') : S.startWith mode index index' a b c a' b' c' copy = 0 :=
  if_neg fun h => absurd (Pair.big yes (List.mem_append_left _ h)) (by decide)

/-- The batch's proof gives every client's claim and, beside it, the bit check's. -/
theorem batch_enforces (far : S.Grounded) (one : S.Settled) (forcing : S.Forces) (mode : S.Mode) (second : Bool) (index index' : Bytes) (word word' : Oracle)
    (entries : ℕ → Sealed) {claim : System.Outcome p → Prop}
    (h : ∀ outcome, (∀ (w : S.model.Weights) (s : S.safe.Weights), S.model.Fixes index word w.1 → S.safe.Fixes index' word' s.1 → ∀ slot < S.slots,
      ∀ prompt : List Token, prompt.tail = (entries slot).prompt → S.client mode outcome slot (entries slot).masks prompt (entries slot).output →
        S.claim mode w.1 prompt (entries slot).output ∧
        ∀ v ∈ S.read mode outcome slot (entries slot).verdictMasks, S.IsRight mode w.1 s.1 prompt (entries slot).output v) → claim outcome) :
    (S.proofBatch mode second index index').Enforces claim [(given, word), (guardWord, word')] ((S.dues second).map (up ·.2)) := by
  by_cases some : ∃ (w : S.model.Weights) (s : S.safe.Weights), S.model.Fixes index word w.1 ∧ S.safe.Fixes index' word' s.1
  swap; · exact enforces_always (fun _ => h _ fun w s a b => absurd ⟨w, s, a, b⟩ some) _ _ _
  obtain ⟨w₀, s₀, fixes, fixes'⟩ := some
  let client (q : ℕ × ℕ) : Leaves (ZMod p) :=
    update ((S.input mode q.1 (q.2 :: (entries q.1).prompt) (entries q.1).output).getD 0) mask (readLeaf S.maskShape (entries q.1).masks)
  let read (q : ℕ × ℕ) : Leaves (ZMod p) := update (S.reading mode q.1 q.2) mask (readLeaf S.maskShape (entries q.1).verdictMasks)
  have see := start_sees yes (mode := mode) (index := index) (index' := index') (oracleLeaf (S.codeAt true).n S.rows word)
    (S.model.load word (readLeaf [1, S.rows - 1] (index.drop 32)) (readLeaf [1] index)) (oracleLeaf (S.guard.codeAt true).n S.guard.rows word')
    (S.safe.load word' (readLeaf [1, S.guard.rows - 1] (index'.drop 32)) (readLeaf [1] index'))
    (b := valueF S.pt (oracleLeaf (S.codeAt true).n S.rows word) (readLeaf [1, S.rows - 1] (index.drop 32)) (readLeaf [1] index) S.rows (S.codeAt true))
    (b' := valueF S.pt (oracleLeaf (S.guard.codeAt true).n S.guard.rows word') (readLeaf [1, S.guard.rows - 1] (index'.drop 32)) (readLeaf [1] index') S.guard.rows (S.guard.codeAt true))
  have hush i (a : i ∈ S.mute.1 ∨ i ∈ S.mute.2) {mine : Leaves (ZMod p)} (e : mine i = 0) {x} : i ∈ S.config.own ∧ update mine mask x i = 0 :=
    have own := far.2.1.1 i (List.mem_append.2 a)
    ⟨List.mem_cons_of_mem _ own, (update_of_ne (by have := Pair.big yes (List.mem_append_right _ own); unfold mask; omega) _ _).trans e⟩
  have base i (hi : i ∈ S.batch.book.base) := (see i (List.mem_append_right [_, _, _, _, _] hi)).symm.trans (seen_base yes hi)
  have told := far.2.1.2 mode
  have sure := begin_sure (ρ := 0) yes see rfl rfl rfl rfl (List.forall_mem_cons.2 ⟨clip_clip _ _, List.forall_mem_singleton.2 (by rw [start_copy yes]; exact funext fun _ => ite_self _)⟩) (clip_clip _ _)
  generalize hσ : S.startWith _ _ _ _ _ _ _ _ _ = σ₀ at sure
  obtain ⟨ms, live, starts, last, dead, blank, ran, met, checks, ops, le, arg⟩ := Pair.true_start yes σ₀ second
  subst hσ
  rw [proofBatch, verifier_ops, ← ops, ← verifier_ops]
  refine enforces_more _ (List.forall₂_map_left_iff.2 (List.forall₂_map_right_iff.2 (le.imp fun _ _ => up_mono))) ?_
  have all : Holders S.config ((List.range S.slots ×ˢ List.range S.classes).map client ++ (List.range S.slots ×ˢ List.range S.verdicts).map read) :=
    ⟨_, _, rfl, by simp [Pair.config, Programs.cfg, List.length_product], by simp [Pair.config, List.length_product],
      List.forall_mem_map.2 fun q _ i a => hush i (.inl a) (by cases e : S.input mode q.1 _ _; exacts [rfl, far.2.2.1 _ _ _ _ _ e i a]),
      List.forall_mem_map.2 fun q _ i a => hush i (.inr a) (far.2.2.2 _ _ _ i a)⟩
  refine KL.enforce (one.1.2 mode) S.prime far.1 all _ (arg p _ _ _ _ _ S.prime (one.1.2 mode) far.1 all) ⟨{ sure with live := fun c m => (dead c m).1, sides := fun s m => by simp [blank s m, Props.ids] }, fun c m => (dead c m).2,
      List.forall_mem_cons.2 ⟨fixes'.1, List.forall_mem_cons.2 ⟨fixes.1, List.forall_mem_cons.2 ⟨fun good => (congrArg S.Format (fixes.load (sides yes).1 good)).mpr w₀.2.2,
        List.forall_mem_cons.2 ⟨fun τ _ _ same _ good => ?_, fun f m => have m := List.mem_of_mem_filter m; told_at yes base m (told.1 f m)⟩⟩⟩⟩,
      fun _ _ s m => blank s m ▸ fun h => ⟨_, List.mem_singleton_self _, h⟩⟩ see
    (List.forall_mem_cons.2 ⟨⟨word, rfl, fun a c h => ?_⟩, List.forall_mem_singleton.2 ⟨word', rfl, fun a c h => ?_⟩⟩)
    fun y σ τ ρ run final t see kept shared => h _ fun w s fixes fixes' slot hs prompt tail holds => ?_
  · have good := good.2 _ List.mem_cons_self
    have low i (m : i ∈ [guardWord, guardAns, guardZ, guardWts]) := same i (List.mem_append_left _ m)
    simp (disch := decide) only [Debt.Holds, Pair.other, low] at good
    exact Carries.here (told.2 _ ((congrArg S.Shaped ((low guardWts (by decide)).trans (fixes'.load (sides yes).2 good))).mpr s₀.2.2))
      fun i m => (same i (List.mem_append_right _ m)).trans (base i ((of_decide_eq_true (of_decide_eq_true yes).2.2.2.1.2).2.2.2.2.2.1.1 m))
  · obtain ⟨rfl, rfl⟩ : (S.codeAt true).n - 1 = a ∧ S.rows - 1 = c := by
      simpa using show some [(S.codeAt true).n - 1, S.rows - 1] = some [a, c] from lookup_of_mem (Pair.tidy yes).apart h
    rfl
  · obtain ⟨rfl, rfl⟩ : (S.guard.codeAt true).n - 1 = a ∧ S.guard.rows - 1 = c := by
      simpa using show some [(S.guard.codeAt true).n - 1, S.guard.rows - 1] = some [a, c] from lookup_of_mem (Pair.tidy yes).apart h
    rfl
  obtain rfl : last = y := Option.some.inj (ran.symm.trans run)
  have low i (hi : i < 13 ∧ i ≠ 7) mine : withOwn S.config σ mine i = _ := (if_neg (Pair.low yes hi).2).trans (kept i (Pair.low yes hi).1)
  have goal {mine masks} (hm : update mine mask (readLeaf S.maskShape masks) ∈ (List.range S.slots ×ˢ List.range S.classes).map client ++
      (List.range S.slots ×ˢ List.range S.verdicts).map read) (pass : S.ownPass (second, τ, ρ) mine masks) : let μ := withOwn S.config σ (update mine mask (readLeaf S.maskShape masks))
      μ wts = w.1 ∧ μ guardWts = s.1 ∧ (∀ q ∈ S.batch.own, μ q.1 = mine q.1) ∧ ∃ R ∈ S.batch.rules, R.Holds S.toGround μ 0 0 := by
    obtain ⟨g, hg, k⟩ := t.goal final see hm shared fun c a b => List.all_eq_true.1 pass c (List.mem_filter.2 ⟨checks ▸ a, by simpa using b⟩)
    obtain ⟨a, R, b, c⟩ := (of_decide_eq_true met).2 g hg
    have good := k.2 _ (a List.mem_cons_self)
    have good' := k.2 _ (a (List.mem_cons_of_mem _ List.mem_cons_self))
    simp (disch := decide) only [Debt.Holds, Programs.word, Pair.other, low] at good good'
    refine ⟨(low wts (by decide) _).trans (fixes.load (sides yes).1 good), (low guardWts (by decide) _).trans (fixes'.load (sides yes).2 good'), fun q hq => ?_,
      R, b, (Props.holds_nameless ((of_decide_eq_true yes).2.2.2.1.1 R b)).1 (k.sub c)⟩
    have := Pair.big yes (List.mem_append_right _ (List.mem_map_of_mem hq))
    exact (if_pos (List.mem_cons_of_mem _ (List.mem_map_of_mem hq))).trans (update_of_ne (by unfold mask; omega) _ _)
  obtain ⟨formed, pass⟩ := of_decide_eq_true holds
  obtain ⟨mine, input, passes⟩ := (Option.any_eq_true _ _).1 pass
  obtain ⟨ne, cls, -⟩ := of_decide_eq_true formed
  obtain ⟨k, rest, rfl⟩ := List.exists_cons_of_ne_nil ne
  obtain rfl : rest = _ := tail
  obtain ⟨hw, hg, own, rule⟩ := goal (List.mem_append_left _ (List.mem_map.2 ⟨(slot, k), List.pair_mem_product.2 ⟨List.mem_range.2 hs, List.mem_range.2 cls⟩,
    by simp only [client, input, Option.getD_some]⟩)) passes
  have base := fun m => (t.toSure.withOwn m).based.2
  refine ⟨rule.elim fun R a => hw ▸ forcing.1.2 mode slot _ _ mine _ hs input (base _) own (hw.symm ▸ w.2.2) R a.1 a.2, fun v hv => ?_⟩
  have pass' := List.find?_some hv
  have lt := List.mem_of_find?_eq_some hv
  obtain ⟨-, -, own', rule'⟩ := goal (List.mem_append_right _ (List.mem_map_of_mem (a := (slot, v)) (List.pair_mem_product.2 ⟨List.mem_range.2 hs, lt⟩))) pass'
  exact hw ▸ hg ▸ forcing.2.2 mode slot _ _ mine _ _ _ hs (List.mem_range.1 lt) input (base _) (fun i hi => (if_neg hi).trans (if_neg hi).symm) (fun q hq => ⟨own q hq, own' q hq⟩)
    (hw.symm ▸ w.2.2) (hg.symm ▸ s.2.2) rule rule'
end Guarded

variable {p : ℕ} [Big p]
/-- The one-time proofs of a system tie its copy, under any name. -/
theorem System.ties_copy {S : System p} (yes : S.accepts) (one : S.OneSetting) (forcing : S.Forcing) (far : Certified S.toGround S.certs) (name string) :
    ({ S.scheme with copy := (name, S.scheme.copy.2) } : Iop.Scheme ℕ S.Weights).Ties string S.errors.model fun decoded data word => ∃ w ∈ decoded, S.Fixes data.1 word w.1 := by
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

namespace Guarded
variable (S : Guarded p) (T : ServiceTypes) (proof : T.Package → ProofFiles)
noncomputable abbrev iop (mode : S.Mode) := Iop.Family.at (T := S.kinds T proof) S.bitChecked mode
end Guarded
end KL
