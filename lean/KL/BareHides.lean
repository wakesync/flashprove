-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/BareHides.lean: the parts of leaves without salt cannot be guessed. -/
import KL.Bare
import KL.BareKit
import KL.Hides
set_option linter.unusedSectionVars false
noncomputable section
namespace KL
open Finset Function FlashProve FlashProve.Compiler VerifiableInference
open scoped ENNReal NNRat Classical

variable {p : ℕ} [Big p]
theorem tossed_made {G : Ground p} {tosses i} (ms : List Move) (h : i ∈ drawn ms) : ∃ m ∈ madeIn ms, m.1 = i ∧ ∃ x, (tossed G tosses ms).leaves i = m.2.2.val G.gen x := by
  induction ms using List.reverseRecOn with
  | nil => cases h
  | append_singleton ms m ih =>
    rw [tossed_snoc, madeIn, List.flatMap_append]
    rw [drawn_snoc, List.mem_append] at h
    by_cases new : i ∈ drawn [m]
    · cases m <;> try cases new
      rename_i made _
      cases e : made.lookup i with
      | none => obtain ⟨a, b, m⟩ : ∃ a b, (i, a, b) ∈ made := by simpa [drawn] using new
                simpa using List.lookup_eq_none_iff.1 e _ m
      | some q => exact ⟨(i, q), List.mem_append_right _ (by simpa using mem_of_lookup e), rfl, _, make_lookup e⟩
    · obtain ⟨q, hq, e, x, v⟩ := ih (h.resolve_right new)
      refine ⟨q, List.mem_append_left _ hq, e, x, Eq.trans ?_ v⟩
      cases m <;> try rfl
      exact make_old (by simpa [drawn] using new)
theorem oracles_of (σ : Leaves (ZMod p)) : ∀ ms, (movesOf σ ms).filterMap oracleOf = (commits ms).map fun q => (q.1, ⟨q.2.1, width q.1 * q.2.2⟩)
  | [] => rfl
  | m :: ms => by cases m <;> first | exact oracles_of σ ms | exact congrArg (_ :: ·) (oracles_of σ ms)
/-- Element u of the last k. -/
def lastAt (p k : ℕ) (b : Bytes) (u : ℕ) : ZMod p := elemAt p b (b.length / 16 - k + u)
theorem lastAt_part {rows c m k u : ℕ} (h : u < k) (wide : k ≤ m) (up : m * (c + 1) ≤ rows) (w : List ℕ → ZMod p) (a : ℕ) :
    lastAt p k (((column (rows - 1 + 1) w a).drop (16 * (m * c))).take (16 * m)) u = w [a, m * (c + 1) - k + u] := by
  rw [Nat.mul_succ] at up ⊢
  rw [lastAt, List.length_take, List.length_drop, column_length (Nat.succ_pos _), min_eq_left (by omega), elemAt_part (by omega) (by omega)]
  congr 3; omega
variable (S : System p) (H : Plans) (W : Witness S) (T : ServiceTypes) (proof : T.Package → ProofFiles) (first : S.Mode) {k : ℕ}
theorem System.part_eq {α : Type} {play : Iop.Play ℕ α} {i a c b work cells marked} (h : play.part ⟨fun i => treeOf (S.cards.getD i 0), work, cells, marked⟩ (i, a, c) = some b) : ∃ w ∈ play.sent[i]?, a < w.2.1.symbols ∧ c < S.parts i ∧
    b = ((w.2.2 a).drop (w.2.1.symbolLength / S.parts i * c)).take (w.2.1.symbolLength / S.parts i) := by
  obtain ⟨w, e, h⟩ := Option.bind_eq_some_iff.1 h
  refine ⟨w, e, ?_⟩
  simp only [Programs.parts] at h ⊢
  generalize S.cards.getD i 0 = n at h
  unfold ruleOf at h
  split at h <;> rename_i g <;> split at g <;> cases g <;> simp_all [guard, Option.bind_eq_some_iff]
  all_goals simpa [h.1.2] using h.2.symm
/-- The word of a part, and its rows. -/
def System.Spot (x : ℕ × ℕ × ℕ) (f rows : ℕ) : Prop := ∃ n, (commits (S.online false))[x.1]? = some (f, n, rows) ∧ x.2.1 < n ∧ x.2.2 < S.parts x.1
/-- The first of the last k rows of a part. -/
def System.base (k : ℕ) (x : ℕ × ℕ × ℕ) (rows : ℕ) : ℕ := rows / S.parts x.1 * (x.2.2 + 1) - k
/-- What the seeds say of a part, and that it is opened if its point shows. -/
def System.Veiled (k : ℕ) (all : List (Showing p)) (s : Tape p H.view.items.length H.size) (x : ℕ × ℕ × ℕ) (b : Bytes) (Opens : Prop) : Prop := ∃ f rows, S.Spot x f rows ∧
  (width f = 16 → (∀ u < k, ∀ q, Hid H.view.items (H.roomy S.toPrograms ·) f (S.base k x rows + u) q → rowAt s q.1 q.2.1 q.2.2.1 q.2.2.2 (S.pt x.2.1) = lastAt p k b u) ∧
    (S.pt x.2.1 ∈ pointsOf all f → Opens)) ∧
  (width f ≠ 16 → (∀ j lo T, H.view.items[j]? = some (.rows f lo rows T) → H.roomy S.toPrograms (.rows f lo rows T) → wordsAt f lo s j T rows x.2.1 = b) ∧
    (Bin.point x.2.1 ∈ pointsE all f → Opens) ∧ ∀ r < 16, .ofB (Fold.pt x.2.1 r) ∈ pointsF all f → Opens)
theorem ext_off (gen n x b) {a} (ha : a ≤ n - 1) : Bin.ext (p := p) ((Made.ext n).val gen x) [a] ≠ .ofB b := fun e => by
  have := congrArg (·.toNat) ((Ef.co_of _ le_rfl).symm.trans (congrArg (·.co extTop) ((Bin.of_words _).symm.trans e)))
  have low := Big.low (p := p)
  have top : extWord (x a) extTop = 2 ^ 63 + x a / 2 ^ (64 * extTop) % 2 ^ 63 := if_pos rfl
  change (UInt64.ofNat (clip [n - 1, extTop] _ [a, extTop] : ZMod p).val).toNat = 0 at this
  rw [clip_in _ (In.pair ha le_rfl), UInt64.toNat_ofNat'] at this
  change ((extWord (x a) extTop : ℕ) : ZMod p).val % _ = 0 at this
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt (b := p) (by omega)] at this
  omega
theorem ext_away (gen n x a i r) : Bin.ext (p := p) ((Made.ext n).val gen x) [a] ≠ .ofB (Fold.pt i r) := fun e => by
  refine ext_off _ _ _ _ (by_contra fun ha => ?_) e
  have := congrArg (·.c0) ((Bin.of_words _).symm.trans e)
  change HashCore.Bf.ofNat (clip [n - 1, extTop] _ [a, 0] : ZMod p).val = Fold.pt i r at this
  rw [clip, if_neg fun c => ha (List.forall₂_cons.1 c).1, ZMod.val_zero] at this
  exact Fold.pt_ne i r this.symm
section
variable {S H} {z : State} (shut : H.shutBy S.toPrograms z k)
include shut
theorem System.veiled (away : S.Away) {α : Type} {play : Iop.Play ℕ α} {σ cfg tosses z₀ more} (seen) {s : Tape p H.view.items.length H.size} {a a' : ℕ}
    (names : play.sent.map (fun w => (w.1, w.2.1)) = play.moves.filterMap oracleOf) (moves : play.moves = movesOf (visible z σ) (S.online false))
    (pub : Pub cfg S.toGround tosses z₀ z (S.online false) σ) (sent : Sent z σ (play.sent.reverse ++ more))
    (spare : ∀ (j : ℕ) (item : Item), H.view.items[j]? = some item → item.Spare S.toGround z (fun _ => if H.roomy S.toPrograms item then {a, a'} else ∅) σ (tapeLeaf s j)) {work cells marked} :
    ∀ x b, x.2.1 ∈ ({a, a'} : Finset ℕ) → play.part ⟨fun i => treeOf (S.cards.getD i 0), work, cells, marked⟩ x = some b →
      S.Veiled H k (showings S.toGround (S.pub true tosses seen) H.view (S.online false)) s x b (play.Opens x) := fun (i, place, part) b mem h => by
  obtain ⟨w, e, lt, low, rfl⟩ := S.part_eq h
  rw [moves, oracles_of] at names
  obtain ⟨apart, each⟩ := of_decide_eq_true shut
  have := congrArg (·[i]?) names
  simp only [List.getElem?_map, show play.sent[i]? = some w from e, Option.map_some] at this
  obtain ⟨⟨f, n, rows⟩, at', g⟩ := Option.map_eq_some_iff.1 this.symm
  obtain ⟨f, size, symbols⟩ := w
  cases g
  obtain ⟨sentf, fixed, small, veils⟩ := each (_, i) (List.mem_zipIdx_iff_getElem?.2 at') (Nat.zero_lt_of_lt low)
  obtain ⟨answers, rest⟩ := of_decide_eq_true veils
  dsimp only at lt mem low answers rest ⊢
  have pos := Nat.zero_lt_of_lt low
  have col : symbols place = columnAt (width f) (rows - 1 + 1) (σ f) place := by
    obtain ⟨-, word, found, col⟩ := sent f sentf
    have nodup : (play.sent.reverse.map (·.1)).Nodup := by
      have := congrArg (List.map (·.1)) names
      rw [List.map_map, List.map_map] at this
      rw [List.map_reverse, List.nodup_reverse]
      exact (show play.sent.map (·.1) = _ from this) ▸ apart
    have := lookup_of_mem nodup (List.mem_reverse.2 (List.mem_of_getElem? e))
    obtain rfl : (⟨n, _⟩, symbols) = word := by
      refine Option.some.inj (Eq.trans ?_ found)
      rw [List.lookup_append]
      exact (congrArg (Option.or · _) (by convert this)).symm
    exact col _ _ fixed place (by omega)
  have opens (v) (hv : v ∈ showings S.toGround (S.pub true tosses seen) H.view (S.online false)) (same' : v.f = f) (j) (hj : j ∈ List.range (v.count - 1 + 1))
      (at'' : width f = 16 ∧ v.x [j] = S.pt place ∨ width f ≠ 16 ∧ (v.y j = Bin.point place ∨ ∃ r < 16, if v.ans then ∃ a, v.four a = .ofB (Fold.pt place r) else ∃ r' < 16, Fold.pt (v.place j) r' = Fold.pt place r)) : play.Opens (i, place, part) := by
    refine ⟨_, e, ?_⟩
    rcases List.mem_append.1 hv with hv | hv
    · obtain ⟨v, hv', rfl⟩ := List.mem_map.1 hv
      obtain ⟨drawn, far⟩ := answers v hv' same'
      obtain ⟨⟨id, l, made⟩, hm, same, x, val⟩ := tossed_made (G := S.toGround) (tosses := tosses) _ drawn
      have := far _ hm same
      replace val : S.pub true tosses seen v.2.2 = _ := (if_pos drawn).trans val
      cases made <;> simp only [decide_eq_true_eq, Bool.false_eq_true] at this
      · refine absurd ((at''.resolve_right (·.1 this.1)).2.symm.trans ((congrFun val _).trans (clip_in _ (In.single ?_)))) (away _ hm _ rfl _ (by omega) _ (coinOf_ne _).1)
        have := List.mem_range.1 hj; subst same'; dsimp only at *; omega
      · rcases (at''.resolve_left (this.1 ·.1)).2 with c | ⟨r, -, a, c⟩
        exacts [absurd ((congrArg (Bin.ext · [_]) val).symm.trans (c.trans (Bin.point_word _).choose_spec)) (ext_off _ _ _ _ (by subst same'; dsimp only at this; omega)), absurd ((congrArg (Bin.ext · [a]) val).symm.trans c) (ext_away _ _ _ _ _ _)]
      · refine absurd ((at''.resolve_right (·.1 this.1)).2.symm.trans ((congrFun val _).trans ((clip_in _ (In.single ?_)).trans (if_neg this.2.1)))) (away _ hm _ (if_neg this.2.1) _ (by omega) _ (coinOf_ne _).1)
        have := List.mem_range.1 hj; subst same'; dsimp only at *; omega
    · obtain ⟨u, hu, g⟩ := List.mem_filterMap.1 hv
      cases u <;> cases g
      rename_i id g M s i' r _
      obtain rfl : g = f := same'
      obtain ⟨-, shown, drawn, shape, -⟩ := pub.did _ hu
      have top := (List.cons.inj (fixed_unique pub.apart shape fixed)).1
      have lt' : _ < 2 ^ 31 := (placeOf_lt (M := S.pub true tosses seen M) i'.top.succ_pos j).trans_le (by omega)
      have := at''.elim (fun c => S.distinct (lt'.trans (by omega)) (show place < _ by omega) ((clip_in (fun l => S.pt (l.headD 0)) (In.single (Nat.le_sub_one_of_lt (lt'.trans (by omega))))).symm.trans c.2))
        fun c => c.2.elim (Bin.point_inj (lt'.trans (by omega)) (show place < _ by omega)) fun ⟨_, hr, _, hr', c⟩ => (Fold.pt_inj lt' (by omega) hr' hr c).1
      rw [moves]
      refine ⟨_, _, _, List.mem_flatMap.2 ⟨_, hu, List.mem_singleton_self _⟩, List.mem_singleton_self _, List.mem_dedup.2 (List.mem_map.2 ⟨j, hj, Eq.trans ?_ this⟩)⟩
      rw [visible, if_pos shown, (pub.draws M drawn).2, System.pub, if_pos (show M ∈ KL.drawn (S.firstMoves true) from drawn)]
      rfl
  refine ⟨f, rows, ⟨n, at', lt, low⟩, fun wide => ⟨fun u hu q ⟨lo, hq, ok, hr, row⟩ => ?_, fun shows => ?_⟩, fun thin => ⟨fun j lo T hq ok => ?_, fun shows => ?_, fun r hr shows => ?_⟩⟩
  · obtain ⟨⟨m, rfl⟩, many, -⟩ := (if_pos wide).mp rest
    rw [System.base] at row
    rw [Nat.mul_div_cancel_left _ pos] at many row
    have up : m * (part + 1) ≤ S.parts i * m := by nlinarith
    have point : domLeaf S.toGround [place] = S.pt place := clip_in _ (In.single (by omega))
    rw [col, wide, mul_left_comm, Nat.mul_div_cancel_left _ pos, mul_assoc, show columnAt 16 = column (p := p) from rfl, lastAt_part hu many up, ← row, ← point]
    exact ((if_neg (not_not.2 wide)).mp (spare _ _ hq place (by rwa [if_pos ok]) _ _ fixed (by omega) _ hr)).symm
  rotate_left
  · obtain ⟨one, many, -⟩ := (if_neg thin).mp rest
    obtain rfl : part = 0 := by omega
    rw [one, Nat.div_one, mul_zero, List.drop_zero, col, List.take_of_length_le (by rw [Nat.sub_add_cancel (by omega), columnAt_length (by omega)])]
    refine writeAt_congr fun l hl => ?_
    obtain _ | ⟨hr, _ | _⟩ := hl
    exact ((if_pos thin).mp (spare _ _ hq place (by rwa [if_pos ok]) _ _ fixed (by omega) _ (hr.trans_lt (by omega)))).symm
  all_goals
    obtain ⟨v, hv, shows⟩ := List.mem_flatMap.1 shows
    split at shows
    swap; · cases shows
  swap
  · split at shows <;> rename_i same' kind
    · obtain ⟨a, -, c⟩ := List.mem_map.1 shows
      exact opens v hv same' 0 (List.mem_range.2 (Nat.succ_pos _)) (.inr ⟨thin, .inr ⟨r, hr, (if_pos kind).mpr ⟨a, c⟩⟩⟩)
    · obtain ⟨j, hj, c⟩ := List.mem_flatMap.1 shows
      obtain ⟨r', hr', c⟩ := List.mem_map.1 c
      exact opens v hv same' j hj (.inr ⟨thin, .inr ⟨r, hr, (if_neg kind).mpr ⟨r', List.mem_range.1 hr', Ef.ofB_injective c⟩⟩⟩)
  all_goals
    obtain ⟨j, hj, c⟩ := List.mem_map.1 shows
    exact opens v hv ‹_› j hj (by first | exact .inl ⟨wide, c⟩ | exact .inr ⟨thin, .inl c⟩)
omit shut in
theorem System.Spot.eq {x f rows f' rows'} (a : S.Spot x f rows) (b : S.Spot x f' rows') : f = f' ∧ rows = rows' := by
  obtain ⟨_, e, -⟩ := a
  obtain ⟨_, e', -⟩ := b
  cases e.symm.trans e'
  exact ⟨rfl, rfl⟩
theorem System.Spot.veils {x f rows} (a : S.Spot x f rows) : x.2.1 < 2 ^ 31 ∧
    H.veils (drawn (S.online false)) (madeIn (S.online false)) (H.view.items.filter (H.roomy S.toPrograms)) k (S.parts x.1) f rows := by
  obtain ⟨n, e, lt, low⟩ := a
  obtain ⟨-, -, small, all⟩ := (of_decide_eq_true shut).2 (_, _) (List.mem_zipIdx_iff_getElem?.2 e) (Nat.zero_lt_of_lt low)
  exact ⟨lt.trans_le small, all⟩
theorem System.Spot.hid {x f rows} (a : S.Spot x f rows) (wide : width f = 16) (u : Fin k) : ∃ q, Hid H.view.items (H.roomy S.toPrograms ·) f (S.base k x rows + u) q := by
  obtain ⟨item, mem, g⟩ := List.any_eq_true.1 (((if_pos wide).mp (of_decide_eq_true (a.veils shut).2).2).2.2 _ a.choose_spec.2.2 u u.2)
  cases item
  case value | entry | residue | pair | told => cases g
  obtain ⟨rfl, h1, h2⟩ := of_decide_eq_true g
  obtain ⟨j, hj⟩ := List.getElem?_of_mem (List.mem_filter.1 mem).1
  exact ⟨(j, _, _, _), _, hj, (List.mem_filter.1 mem).2, Nat.sub_lt_left_of_lt_add h1 h2, Nat.add_sub_cancel' h1⟩
theorem System.Spot.words {x f rows} (a : S.Spot x f rows) (thin : width f ≠ 16) : S.parts x.1 = 1 ∧ 2 * k < rows ∧ H.size ≤ 2 ^ 64 ∧
    (H.view.answers.filter (·.2.1 = f)).length ≤ 1 ∧ ∃ j lo T : ℕ, H.view.items[j]? = some (.rows f lo rows T) ∧
      H.roomy S.toPrograms (.rows f lo rows T) ∧ ((T + 2) * rows ≤ H.size ∧ T + 2 ≤ 2 ^ 32) ∧ (lo = 1 → rows = 16) := by
  obtain ⟨one, many, top, same, g⟩ := (if_neg thin).mp (of_decide_eq_true (a.veils shut).2).2
  obtain ⟨item, mem, g⟩ := List.any_eq_true.1 g
  cases item
  case value | entry | residue | pair | told => cases g
  obtain ⟨e, rfl, room⟩ := of_decide_eq_true g
  obtain ⟨j, hj⟩ := List.getElem?_of_mem (List.mem_filter.1 mem).1
  exact ⟨one, many, top, same, j, _, _, e ▸ hj, e ▸ (List.mem_filter.1 mem).2, room⟩
theorem System.Spot.tree {x y f rows rows'} (a : S.Spot x f rows) (b : S.Spot y f rows') : x.1 = y.1 ∧ rows = rows' := by
  obtain ⟨n, e, -⟩ := a
  obtain ⟨_, e', -⟩ := b
  have tree : x.1 = y.1 := (List.getElem?_inj (by simpa using (List.getElem?_eq_some_iff.1 e).1) (of_decide_eq_true shut).1).1 (by simp only [List.getElem?_map, e, e', Option.map_some])
  cases e.symm.trans (tree ▸ e')
  exact ⟨tree, rfl⟩
theorem System.Spot.apart {x y f rows rows'} (a : S.Spot x f rows) (b : S.Spot y f rows') (wide : width f = 16) (ne : x ≠ y)
    (same : y.2.1 = x.2.1) : S.base k y rows' + k ≤ S.base k x rows ∨ S.base k x rows + k ≤ S.base k y rows' := by
  obtain ⟨tree, rfl⟩ := a.tree shut b
  have many : k ≤ rows / S.parts x.1 := ((if_pos wide).mp (of_decide_eq_true (a.veils shut).2).2).2.1
  have key {a b} (h : a < b) : rows / S.parts x.1 * (a + 1) - k + k ≤ rows / S.parts x.1 * (b + 1) - k := by
    have := Nat.mul_le_mul_left (rows / S.parts x.1) h
    simp only [Nat.mul_succ] at this ⊢; omega
  rw [System.base, System.base, ← tree]
  rcases lt_trichotomy y.2.2 x.2.2 with h | h | h
  exacts [.inl (key h), absurd (Prod.ext tree (Prod.ext same h).symm) ne, .inr (key h)]
omit shut in
theorem pull_back {Ω A : Type} {law : PMF Ω} {law' : PMF A} {seeds : Ω → A} (even : law.map seeds = law') {E : Set Ω} {ε}
    (h : ∀ t ∈ E, ∃ E', (∀ t ∈ E, seeds t ∈ E') ∧ eventProbability law' E' ≤ ε) : eventProbability law E ≤ ε := by
  rcases E.eq_empty_or_nonempty with rfl | ⟨t, m⟩
  · simp [eventProbability]
  obtain ⟨E', sub, le⟩ := h t m
  rw [← even, eventProbability, PMF.toOuterMeasure_map_apply] at le
  exact ((PMF.toOuterMeasure law).mono sub).trans le
/-- **Parts that end with k rows with two points to spare are guessed with chance p ^ -k.** -/
theorem System.veiled_shut {Ω View : Type} {law : PMF Ω} {kept : Ω → Prop} {view : Ω → View} {part : Ω → ℕ × ℕ × ℕ → Option Bytes} {Opens : Ω → ℕ × ℕ × ℕ → Prop}
    (all : ∀ a a' : ℕ, ∃ seeds : Ω → Tape p H.view.items.length H.size, law.map seeds = PMF.uniformOfFintype _ ∧ ∃ pub, ∃ V : _ → View, let all := showings S.toGround pub H.view (S.online false)
      (∀ s s', (∀ (j : ℕ) item σ, H.view.items[j]? = some item → (item.Fits z all σ (tapeLeaf s j) ↔ item.Fits z all σ (tapeLeaf s' j))) → V s = V s') ∧
      ∀ t, kept t → view t = V (seeds t) ∧ ∀ x b, x.2.1 ∈ ({a, a'} : Finset ℕ) → part t x = some b → S.Veiled H k all (seeds t) x b (Opens t x)) :
    Unguessable law kept view part Opens (1 / p ^ k) := by
  have room {f n} (le : n ≤ H.view.weight f * (H.view.answers.filter (·.2.1 = f)).length + asked (S.online false) f + 1) (lo cnt T) (ok : H.roomy S.toPrograms (.rows f lo cnt T)) :
      n + 1 ≤ T ∧ T * cnt ≤ H.size := (of_decide_eq_true ok).imp_left fun h => (Nat.succ_le_succ le).trans (h.trans (H.view.reach_le ..))
  have rows {all s x b O f n} (v : S.Veiled H k all s x b O) (a : S.Spot x f n) (wide : width f = 16) (u : Fin k) {q} (h : Hid H.view.items (H.roomy S.toPrograms ·) f (S.base k x n + u) q) :
      rowAt s q.1 q.2.1 q.2.2.1 q.2.2.2 (S.pt x.2.1) = lastAt p k b u := by
    obtain ⟨_, _, a', val, -⟩ := v
    obtain ⟨rfl, rfl⟩ := a.eq a'
    exact (val wide).1 u u.2 _ h
  have words {all s x b O f n} (v : S.Veiled H k all s x b O) (a : S.Spot x f n) (thin : width f ≠ 16) {j lo T : ℕ} (e : H.view.items[j]? = some (.rows f lo n T))
      (ok : H.roomy S.toPrograms (.rows f lo n T)) : wordsAt f lo s j T n x.2.1 = b := by
    obtain ⟨_, _, a', -, val⟩ := v
    obtain ⟨rfl, rfl⟩ := a.eq a'
    exact (val thin).1 _ _ _ e ok
  have lt {j : ℕ} {item} (e : H.view.items[j]? = some item) := (List.getElem?_eq_some_iff.1 e).1
  refine ⟨fun x b => ?_, fun x y ne => ?_, fun x guess => ?_⟩
  · obtain ⟨seeds, even, pub, V, -, core⟩ := all x.2.1 x.2.1
    replace core t (m : t ∈ {t | kept t ∧ part t x = some b}) := (core t m.1).2 x _ (mem_insert_self _ _) m.2
    refine pull_back even fun t m => ?_
    obtain ⟨f, n, spot, -⟩ := core t m
    by_cases wide : width f = 16
    · choose q hid using spot.hid shut wide
      exact ⟨_, by exact fun t m u => rows (core t m) spot wide u (hid u), guess_rows (P := ∅) (x := S.pt x.2.1) (room (Nat.zero_le _)) hid (fun _ u => lastAt p k b u) fun _ _ _ _ _ => rfl⟩
    · obtain ⟨-, many, top, -, j, lo, T, e, ok, fit, kind⟩ := spot.words shut wide
      have := (room (Nat.zero_le _) _ _ _ ok).1
      exact ⟨_, fun t m => words (core t m) spot wide e ok, guess_words (m := T + 2) (Q := ∅) (iteInduction (motive := id) (fun c => ⟨kind c, (spot.veils shut).1, by rw [sum_empty]; omega, nofun⟩)
        fun _ => ⟨nofun, by rw [sum_empty]; omega⟩) (lt e) fit top many (fun _ => b) fun _ _ _ => rfl⟩
  · obtain ⟨seeds, even, pub, V, -, core⟩ := all x.2.1 y.2.1
    replace core t (m : t ∈ {t | kept t ∧ part t x ≠ none ∧ part t x = part t y}) := (Option.ne_none_iff_exists'.1 m.2.1).imp fun b e =>
      And.intro ((core t m.1).2 x b (mem_insert_self _ _) e) ((core t m.1).2 y b (by simp) (m.2.2.symm.trans e))
    refine pull_back even fun t m => ?_
    obtain ⟨-, ⟨f, n, spot, -⟩, f', n', other, -⟩ := core t m
    clear m
    generalize {t | kept t ∧ part t x ≠ none ∧ part t x = part t y} = A at core ⊢
    wlog order : width f' = 16 → width f = 16 generalizing x y f n f' n'
    · exact this y x ne.symm _ _ other _ _ spot (fun t m => (core t m).imp fun _ => And.symm) fun c => absurd (fun _ => c) order
    by_cases wide' : width f' = 16
    · have wide := order wide'
      choose q hid using spot.hid shut wide
      choose q' hid' using other.hid shut wide'
      refine ⟨_, by exact fun t m u => let ⟨_, a, b⟩ := core t m; (rows a spot wide u (hid u)).trans (rows b other wide' u (hid' u)).symm, guess_rows (P := {S.pt y.2.1}) (x := S.pt x.2.1) (room (Nat.le_add_left _ _)) hid
        (fun s u => rowAt s (q' u).1 (q' u).2.1 (q' u).2.2.1 (q' u).2.2.2 (S.pt y.2.1)) fun D φ zero h s => funext fun u => ?_⟩
      obtain ⟨lo, hq, -, hr, row⟩ := hid' u
      rw [(h s _).2 _ _ _ _ hq _ hr _ fun _ => by simp, add_eq_left, row]
      simp only [ite_eq_right_iff]
      rintro ⟨rfl, -, same⟩
      have := spot.apart shut other wide ne (S.distinct ((other.veils shut).1.trans (by omega)) ((spot.veils shut).1.trans (by omega)) same)
      exact zero _ (by omega)
    obtain ⟨one', -, -, -, j', lo', T', e', ok', -⟩ := other.words shut wide'
    by_cases wide : width f = 16
    · choose q hid using spot.hid shut wide
      refine ⟨_, by exact fun t m u => let ⟨_, a, b⟩ := core t m; (rows a spot wide u (hid u)).trans (congrArg (lastAt p k · u) (words b other wide' e' ok')).symm,
        guess_rows (P := ∅) (x := S.pt x.2.1) (room (Nat.zero_le _)) hid (fun s u => lastAt p k (wordsAt f' lo' s j' T' n' y.2.1) u) fun D φ _ h s => ?_⟩
      simp only [wordsAt, wordRow, (h s j').1 _ (by rintro _ _ _ ⟨⟩; exact wide' wide) e']
    obtain ⟨one, many, top, -, j, lo, T, e, ok, fit, kind⟩ := spot.words shut wide
    have room := (room (Nat.le_add_left 1 _) _ _ _ ok).1
    have apart (c : j' = j) : y.2.1 ≠ x.2.1 := fun d => by
      subst c
      cases e.symm.trans e'
      have := spot.choose_spec.2.2; have := other.choose_spec.2.2
      exact ne (Prod.ext (spot.tree shut other).1 (Prod.ext d.symm (by omega)))
    refine ⟨_, fun t m => let ⟨_, a, b⟩ := core t m; (words a spot wide e ok).trans (words b other wide' e' ok').symm,
      guess_words (m := T + 2) (Q := ((range n).filter fun _ => j' = j).image (spotOf lo y.2.1)) (iteInduction (motive := id) (fun c => ⟨kind c, (spot.veils shut).1, ?_, fun r hr m => ?_⟩) fun c => ⟨fun m => ?_, ?_⟩)
        (lt e) fit top many (wordsAt f' lo' · j' T' n' y.2.1) fun φ h s => ?_⟩
    · have := (Fold.cost_words ((range n).filter fun _ => j' = j) (Fold.pt y.2.1)).trans (card_filter_le _ _)
      rw [card_range] at this
      have h16 := kind c
      unfold spotOf; simp only [if_pos c]
      exact (Nat.add_le_add_right this _).trans (by omega)
    · obtain ⟨i, hi, g⟩ := mem_image.1 m
      rw [spotOf, if_pos c] at g
      exact apart (mem_filter.1 hi).2 (Fold.pt_inj (other.veils shut).1 (spot.veils shut).1 (kind c ▸ mem_range.1 (mem_filter.1 hi).1) hr (Ef.ofB_injective g)).1
    · obtain ⟨i, hi, g⟩ := mem_image.1 m
      rw [spotOf, if_neg c] at g
      exact apart (mem_filter.1 hi).2 (Bin.point_inj ((other.veils shut).1.trans (by omega)) ((spot.veils shut).1.trans (by omega)) g)
    · refine (sum_le_sum_of_subset fun a ha => ?_).trans_lt ((Bin.cost_points {y.2.1} id).trans_lt (by rw [card_singleton]; omega))
      obtain ⟨_, -, rfl⟩ := mem_image.1 ha
      simp [spotOf, c]
    by_cases c : j' = j
    · subst c
      cases e.symm.trans e'
      refine writeAt_congr fun l hl => ?_
      obtain _ | ⟨hr, _ | _⟩ := hl
      rw [List.headD_cons, (h s).2.1 _ hr _ (mem_image_of_mem _ (mem_filter.2 ⟨mem_range.2 (by omega), rfl⟩))]
    · simp only [wordsAt, wordRow, (h s).1 _ c]
  · obtain ⟨seeds, even, pub, V, same, core⟩ := all x.2.1 x.2.1
    replace core t (m : t ∈ {t | kept t ∧ ¬ Opens t x ∧ part t x = some (guess (view t))}) := (core t m.1).2 x (guess (V (seeds t))) (mem_insert_self _ _) ((core t m.1).1 ▸ m.2.2)
    refine pull_back even fun t m => ?_
    obtain ⟨f, n, spot, opens, opens'⟩ := core t m
    have few := (points_length (G := S.toGround) (k := 0) pub H.view (S.online false) f).trans_le (Nat.le_succ _)
    by_cases wide : width f = 16
    · choose q hid using spot.hid shut wide
      let all := showings S.toGround pub H.view (S.online false); let P := pointsOf (if H.view.skip f = 0 then all else all.filter (!·.ans)) f
      have skip {v} (hv : v ∈ all) (e : v.f = f) : v.skip = if v.ans then H.view.skip f else 0 :=
        (showings_skip hv).1.trans (by rw [e, show (if f ∈ [given, copy] then 0 else H.view.skip f) = H.view.skip f from ite_eq_right_iff.2 fun x => (if_pos x).symm])
      have mem {l : List (Showing p)} {v} (hv : v ∈ l) (e : v.f = f) (a) (ha : a < v.count - 1 + 1) : v.x [a] ∈ (pointsOf l f).toFinset :=
        List.mem_toFinset.2 (List.mem_flatMap.2 ⟨v, hv, by rw [if_pos e]; exact List.mem_map_of_mem (List.mem_range.2 ha)⟩)
      refine ⟨_, by exact fun t m u => rows (core t m) spot wide u (hid u), guess_past (n := H.view.skip f) (P := P.toFinset) (x := S.pt x.2.1) (fun lo cnt T ok => ?_) hid
        (fun s u => lastAt p k (guess (V s)) u) fun D φ _ h stays s => ?_⟩
      · have card := List.toFinset_card_le P
        by_cases z : H.view.skip f = 0
        · simp only [P, if_pos z] at card ⊢
          exact (room (card.trans few) _ _ _ ok).imp_left (⟨·, z ▸ Nat.zero_le _⟩)
        simp only [P, all, if_neg z, asked_length] at card ⊢
        have := (KL.View.reach_room ((Nat.add_assoc ..).symm.trans_le (of_decide_eq_true ok).1)).resolve_left z
        exact ⟨by omega, (of_decide_eq_true ok).2⟩
      rw [same _ s fun j item σ e => h.fits stays wide (fun c => m.2.1 ((opens wide).2 ?_)) (fun v hv g => ?_) e z σ s]
      · obtain ⟨v, hv, c⟩ := List.mem_flatMap.1 (List.mem_toFinset.1 c)
        exact List.mem_flatMap.2 ⟨v, by split at hv; exacts [hv, List.mem_of_mem_filter hv], c⟩
      by_cases z : H.view.skip f = 0
      · exact .inl ⟨by rw [skip hv g, z, ite_self], by simpa only [P, if_pos z] using mem hv g⟩
      by_cases a : v.ans
      · exact .inr ⟨(skip hv g).trans (if_pos a), z⟩
      · exact .inl ⟨(skip hv g).trans (if_neg a), by simpa only [P, if_neg z] using mem (List.mem_filter.2 ⟨hv, by simpa using a⟩) g⟩
    · obtain ⟨-, many, top, points, j, lo, T, e, ok, fit, kind⟩ := spot.words shut wide
      have room := (room few _ _ _ ok).1
      let all := showings S.toGround pub H.view (S.online false); let k := H.view.skip f
      have skip {v} (hv : v ∈ all) (e : v.f = f) (a : v.ans) : v.skip = k :=
        (showings_skip hv).1.trans (by rw [e, if_pos a]; exact ite_eq_right_iff.2 fun x => (if_pos x).symm)
      refine ⟨_, fun t m => words (core t m) spot wide e ok, guess_words (m := if k = 0 then T + 2 else k) (Q := (pointsAt lo (if k ≠ 0 then all.filter (!·.ans) else all) f).toFinset)
        (iteInduction (motive := id) (fun c => ?_) fun c => ?_) (lt e) fit top many (fun s => guess (V s))
        fun φ h s => congrArg guess (same _ s fun _ _ σ c => h.fits wide (fun v hv g => ?_) e c z σ s)⟩
      · rw [pointsAt, if_pos c]
        refine ⟨kind c, (spot.veils shut).1, (Nat.add_le_add_right (pointsF_cost ..) _).trans ?_, fun r hr g => m.2.1 ((opens' wide).2.2 r hr ?_)⟩
        · by_cases z : k = 0
          · simp only [z, ne_eq, not_true, if_false, if_true, all]; omega
          have := (KL.View.reach_room ((Nat.add_assoc ..).symm.trans_le (of_decide_eq_true ok).1)).resolve_left z
          rw [if_pos z, if_neg z, asked_length]; omega
        · replace g := List.mem_toFinset.1 g
          split at g; exacts [pointsF_part g, g]
      rotate_left
      · by_cases z : k ≠ 0
        · rw [if_pos z, if_neg z]
          by_cases a : v.ans; exacts [.inr ⟨a, skip hv g a⟩, .inl ⟨List.mem_filter.2 ⟨hv, by simpa using a⟩, (absurd · a)⟩]
        · exact .inl ⟨by rwa [if_neg z], fun a => (skip hv g a).trans (not_not.1 z)⟩
      · rw [pointsAt, if_neg c]
        refine ⟨fun g => m.2.1 ((opens' wide).2.1 ?_), ?_⟩
        · replace g := List.mem_toFinset.1 g
          split at g; exacts [pointsE_part g, g]
        by_cases z : k = 0
        · rw [if_neg (not_not.2 z), if_pos z]
          exact ((pointsE_cost _ _ wide fun _ _ _ => points).trans room).trans_lt (by omega)
        have := (KL.View.reach_room ((Nat.add_assoc ..).symm.trans_le (of_decide_eq_true ok).1)).resolve_left z
        rw [if_pos z, if_neg z]
        exact (asked_cost _ _ _ _ wide).trans_lt (by rw [asked_length]; omega)
end
theorem System.shut_online (yes : S.accepts) (plans : H.accepts S.toPrograms) (away : S.Away) (shut : H.shut S.toPrograms k) (before : Iop.Before (S.honestTypes H T proof) S.Weights)
    (branch : W.branch before.secrets < S.batch.rules.length) (tosses : Tosses) : let honest := (S.laws H W T proof first false).honest
    Unguessable (honest.tape before.batch.mode) (fun tape => (honest.play before tape tosses).kept) (honest.view before · tosses)
      (fun tape => (honest.play before tape tosses).part (S.batchLayout false)) (fun tape => (honest.play before tape tosses).Opens) (1 / p ^ k) := by
  intro honest
  refine System.veiled_shut shut fun a a' => ?_
  let index := (((honest.offline before.batch.mode before.secrets before.string before.coins before.randomness).map (·.data 1)).getD 0 ([], [])).1
  let seen := S.seenBatch before.batch.mode index
  let table := column S.rows (S.wordOf (S.tailOf H before.randomness 1) before.secrets.1)
  obtain ⟨seeds, even, core⟩ := S.batch_core' H W yes plans before.secrets branch tosses before.batch.mode before.randomness
    (before.batch.members.map fun member => (member.1.prompt, member.1.output)) index _ (fun _ _ _ => rfl)
    (fun item _ => if H.roomy S.toPrograms item then {a, a'} else ∅) fun f lo cnt T hi => by
      split
      next h => exact (Nat.add_le_add_left card_le_two _).trans (of_decide_eq_true h).1
      exact (Nat.le_add_right _ _).trans (H.budget plans true hi)
  refine ⟨seeds, even, S.pub true tosses seen, fun s => let σ := S.solved true H.view tosses seen table s
    (1, ([0, 0], movesOf σ (S.firstMoves true), false, σ, (S.toss true tosses).coins), honest.told before 0), fun s s' fits => ?_, fun t kept => ?_⟩
  · beta_reduce
    rw [System.solved, System.solved, show S.Consistent true H.view tosses seen table s = S.Consistent true H.view tosses seen table s' from funext fun σ => propext
      ⟨fun c => { c with items := fun j item e => (fits j item σ e).1 (c.items j item e) }, fun c => { c with items := fun j item e => (fits j item σ e).2 (c.items j item e) }⟩]
  obtain ⟨σ, ⟨c, moves, result, -⟩, spare, pub, more, sent⟩ := core t kept
  refine ⟨?_, System.veiled shut away seen (play_sent _ _ _ _ _ rfl) moves pub sent spare⟩
  beta_reduce
  rw [show S.solved true H.view tosses _ _ _ = _ from S.solved_eq H ((of_decide_eq_true plans).2.2.2.2.2.2.2.2.2 true).1 c]
  exact congrArg₂ (fun m r => (1, (([0, 0] : Bytes), m, r), honest.told before 0)) moves result
theorem System.guess_online (yes : S.accepts) (plans : H.accepts S.toPrograms) (before : Iop.Before (S.honestTypes H T proof) S.Weights)
    (branch : W.branch before.secrets < S.batch.rules.length) (tosses : Tosses) : let honest := (S.laws H W T proof first false).honest
    Unguessable (honest.tape before.batch.mode) (fun tape => (honest.play before tape tosses).kept) (honest.view before · tosses)
      (fun tape => (honest.play before tape tosses).part (S.batchLayout false)) (fun tape => (honest.play before tape tosses).Opens) (S.guess H) := by
  intro honest
  have one (E) : eventProbability (honest.tape before.batch.mode) E ≤ 1 :=
    ((PMF.toOuterMeasure _).mono (Set.subset_univ E)).trans_eq ((PMF.toOuterMeasure_apply_eq_one_iff _ _).2 (Set.subset_univ _))
  unfold System.guess
  split_ifs with salted away
  · have none (tape x) : (honest.play before tape tosses).part (S.batchLayout false) x = none := Option.eq_none_iff_forall_ne_some.2 fun _ h => by
      obtain ⟨-, -, -, low, -⟩ := S.part_eq h
      simp [Programs.parts, salted] at low
    constructor <;> intros <;> simp [none, eventProbability]
  · by_cases e : H.hidden S.toPrograms = 0
    · rw [e, pow_zero, div_one]; exact ⟨fun _ _ => one _, fun _ _ _ => one _, fun _ _ => one _⟩
    · exact S.shut_online H W T proof first yes plans away (Nat.findGreatest_of_ne_zero rfl e) before branch tosses
  · exact ⟨fun _ _ => one _, fun _ _ _ => one _, fun _ _ => one _⟩
end KL
