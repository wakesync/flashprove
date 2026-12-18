-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- One-time proofs, links and batches hide. -/
import Direct.HonestPlanVeils
import KL.FastView
namespace Readable.Direct
open KL Function Finset Rig
local notation "F" => ZMod prime

/-- The copy shows by the tie's answers alone, and the first word has no further answers. -/
def PlanTied (ms : List Move) (covers : List (ℕ × Covered)) (ans z : ℕ) : Prop :=
  (∀ q ∈ answersIn covers, q.2.1 ≠ KL.given ∧ (q.2.1 = copy → q = (ans, copy, z))) ∧ ∀ q ∈ queried ms, q.2.1 ≠ copy
instance (ms covers ans z) : Decidable (PlanTied ms covers ans z) := by unfold PlanTied; infer_instance
def onceView (rows tail : ℕ) (ms : List Move) (covers : List (ℕ × Covered)) : View :=
  viewOf ((givenAns, .answers KL.given givenZ) :: covers) [.rows KL.given 0 rows tail, .rows copy 0 rows tail] ms
/-- **Room in a one-time proof**, with so many places to spare on the first word and on the copy. -/
def onceRoom (view : View) (ms : List Move) (skip spare served : ℕ) : Bool := view.items.length ≤ 2 ^ 44 ∧
  view.roomy (queried ms) (givenZ :: drawn ms) (drawn ms) (fun f => if f = KL.given then spare else if f = copy then served else 0) ∧
  (skip = 0 ∨ view.items.all fun
    | .rows f _ _ T => f ∈ [KL.given, copy] → view.weight f * (view.answers.filter (·.2.1 = f)).length + skip ≤ T ∧ asked ms f + (if f = KL.given then spare else served) ≤ skip
    | _ => true)
/-- **Room in a batch**: also three covered rows with two places to spare in each leaf without salt. -/
def batchRoom (view : View) (ms : List Move) (parts : ℕ → ℕ) : Bool :=
  let H : Plans := ⟨fun _ => [], fun _ => [], [], [], view, view, 0, 2 ^ 64, 0, 0, 0⟩; let qs := queried ms; let ds := drawn ms; let made := madeIn ms
  let good := view.items.filter fun | .rows f _ cnt T => view.points qs f + 2 ≤ view.reach f T ∧ T * cnt ≤ 2 ^ 64 | _ => false
  view.items.length ≤ 2 ^ 44 ∧ view.roomy qs ds ds (fun _ => 0) ∧ ((commits ms).map (·.1)).Nodup ∧
  ∀ q ∈ (commits ms).zipIdx, 0 < parts q.2 → q.1.2.1 ≤ 2 ^ 31 ∧ H.veils ds made good 3 (parts q.2) q.1.1 q.1.2.2

theorem run_oracles {cfg y} : ∀ {ms : List Move} {z}, run cfg ms z = some y → z.oracles ⊆ y.oracles ∧
    ∀ f n r, .commit f n r ∈ ms → f ∈ y.oracles ∧ (f, [n - 1, r - 1]) ∈ y.fixed
  | [], _, h => by cases h; exact ⟨fun _ => id, nofun⟩
  | m :: ms, z, h => by
    obtain ⟨x, a, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨u, v⟩ := run_oracles h; have s := step_cases a
    refine ⟨List.Subset.trans (by cases s <;> simp) u, fun f n r e => (List.mem_cons.1 e).elim (fun e => ?_) (v f n r)⟩
    subst e; cases s; exact ⟨u (.head _), (run_fixing h).1 (.head _)⟩
theorem mem_queried {ms id f M s i r} (h : Move.query id f M s i r ∈ ms) : (id, f, s.top + 1) ∈ queried ms := List.mem_filterMap.2 ⟨_, h, rfl⟩
theorem encoded_clip {n len rows} (x w : List ℕ → F) : encoded n len rows x (clip [len - 1, rows - 1] w) = encoded n len rows x w := clip_congr fun l m => by
  obtain ⟨i, -, j, hj, rfl⟩ := m.two
  exact sum_congr rfl fun c hc => congrArg (· * _) (clip_in _ (In.pair (Nat.le_sub_one_of_lt (mem_range.1 hc)) hj))
variable {ms : List Move} {covers : List (ℕ × Covered)} {wit : List (ℕ × List ℕ)} {vow : Props} {revealed : List ℕ} {c} {h : KL.Mind} {slots : ℕ} {valid serves}

section
variable {S : Programs} (size : 0 < S.tail ∧ S.tail < S.code.len ∧ 0 < S.rows ∧ ∀ b, 0 < (S.codeAt b).n)
local notation "rig" => onceRig S ms covers wit vow
include size
open Classical in
/-- The rows of the first word and of the copy. -/
theorem once_rows (σ : Leaves F) (n) : ∀ q ∈ [(KL.given, tail₀), (copy, tail₁)],
    (keptRows q.1 n S.rows S.code.len S.tail S.code.skip wts).value ((rig).hid σ) = joined S.tail S.code.len S.rows (σ q.2) (σ wts) := fun q m => clip_congr fun l hl => by
  obtain ⟨a, ha, r, hr, rfl⟩ := hl.two
  change a ≤ S.code.len - 1 at ha; change r ≤ S.rows - 1 at hr
  refine if_ctx_congr ⟨And.left, fun x => ⟨x, .inr (Nat.zero_le _)⟩⟩ (fun (x : a < S.tail) => ?_) fun (x : ¬a < S.tail) => clip_in (σ wts) (In.pair (show a - S.tail ≤ S.code.len - S.tail - 1 by omega) hr)
  have lt : r < S.rows := by omega
  have : a * S.rows + r < S.tail * S.rows := by have := Nat.mul_le_mul_right S.rows (Nat.succ_le_of_lt x); rw [Nat.succ_mul] at this; omega
  have e : (rig).tails.lookup (tailSlot q.1) = some (q.2, S.tail, S.rows) := by rcases m with _ | ⟨_, _ | ⟨_, ⟨⟩⟩⟩ <;> rfl
  change (rig).number σ (tailSlot q.1) (a * S.rows + r) = _
  rw [add_comm] at this ⊢
  simp [number, e, Option.filter, this, Nat.add_mul_div_right _ _ size.2.2.1, Nat.div_eq_of_lt lt, Nat.mod_eq_of_lt lt]
theorem once_view {rule} : (rig).view rule c = { onceView S.rows S.tail ms covers with solve := [.made givenZ ((rig).ruling rule)], maskCheck := c } := by
  simp [view, firstItems, onceRig, keptRows, size.1, onceView]
variable (ok : (onceRig S ms covers wit vow).Ok)
include ok
theorem once_lent : (rig).Lent S.code.skip := by
  have := ok.tidy.apart
  refine ⟨by simp [onceRig, keptRows], by simp [onceRig, keptRows, Plans.start, Programs.start], ?_, ⟨?_, ?_, fun x => ?_⟩, ?_, fun _ => .head _⟩
  · simp +contextual [onceRig, keptRows, Plans.start, Programs.start, size, width, copy]
  · simp [onceRig, Plans.start, Programs.start, State.ids]
  · simp [onceRig, Programs.start]
  · simp only [onceRig, Plans.start, Programs.start, State.ids, List.map_append, List.nodup_append] at this
    exact this.1.2.2 givenAns (List.mem_append_left _ (by simp)) _ x rfl
  · simp [onceRig, Plans.start]
variable (cov : Covering ms ((givenAns, .answers KL.given givenZ) :: covers)
  [(KL.given, (S.codeAt false).n, S.rows, S.tail), (copy, (S.codeAt true).n, S.rows, S.tail)] revealed) 
  (T : Strategy (onceRig S ms covers wit vow).P valid serves)
include cov
theorem once_determined {H : Plans} (e : H.viewOnce = (rig).view T.rule c)
    (room : onceRoom (onceView S.rows S.tail ms covers) ms S.code.skip H.spare (H.opens * H.serves)) : H.determined S false ∧ H.padded S := by
  obtain ⟨-, a, b⟩ := of_decide_eq_true room
  obtain ⟨-, (d : drawn (S.offline false).moves = drawn ms), (q : queried (S.offline false).moves = queried ms), -⟩ := left_eq ok
  refine ⟨decide_eq_true ⟨.inr ?_, ?_⟩, ?_⟩
  · simp only [Plans.viewOf, e, Bool.false_eq_true, if_false]
    refine fixes ok (once_lent size ok) cov T (fun i m x => ?_) (fun id m => List.mem_append_right _ (List.mem_filterMap.2 ⟨_, m, rfl⟩)) rfl nofun
    simp only [onceRig, Programs.start, Plans.moves, d, List.mem_append, List.mem_cons, List.not_mem_nil, Bool.false_eq_true, if_false] at m x ⊢
    clear * - m x; tauto
  · simp only [Plans.viewOf, Plans.moves, e, once_view size, asked, d, q, Bool.false_eq_true, if_false]; exact of_decide_eq_true a
  · simp only [Plans.padded, e, once_view size, asked, q]; exact decide_eq_true b
theorem once_veils (tied : PlanTied ms covers (S.offline false).ans (S.offline false).z) (W : (rig).Walked T.say h) (room : 2 ^ 44 + ((rig).view T.rule c).items.length ≤ slots) :
    h.Veils (Plans.start S false false) S false (S.cfg false) ((rig).view T.rule c) slots (2 ^ 64) := by
  intro p _ G ω σ₀ σ tosses pub extra e _ priv b run timed _ known few pad
  obtain rfl : prime = p := ok.prime.symm.trans e
  have coded {f v τ s} (x : Coded G h σ f (v, S.code.len, [⟨S.rows, S.tail, τ, wts⟩])) (m : (f, τ) ∈ [(KL.given, tail₀), (copy, tail₁)])
      (fx : (f, [(S.codeAt s).n - 1, S.rows - 1]) ∈ (S.start false).fixed) t : let w := keptRows f (S.codeAt s).n S.rows S.code.len S.tail S.code.skip wts
      σ t f = w.word ((rig).hid (σ t)) G ∧ σ t v = w.value ((rig).hid (σ t)) := by
    obtain ⟨-, a, y, x⟩ := x
    have v := (x t).1.trans ((stacked_one size.2.2.1 _).trans (once_rows (ms := ms) (covers := covers) (wit := wit) (vow := vow) size _ (S.codeAt s).n _ m).symm)
    obtain rfl := (List.cons.inj (fixed_unique b.apart y ((run t).first.2 fx))).1
    exact ⟨by rw [(x t).2, Nat.sub_add_cancel (size.2.2.2 s), v]; rfl, v⟩
  have first := coded (s := false) (b.given nofun) (.head _) (by simp [Programs.start]); have second := coded (s := true) (b.copy nofun) (.tail _ (.head _)) (by simp [Programs.start])
  have kept t : ∀ w ∈ (rig).P.kept, σ t w.id = w.word ((rig).hid (σ t)) G ∧ ∀ id z, (id, .answers w.id z) ∈ (rig).P.covers → σ t id = w.answers ((rig).hid (σ t)) (σ t z) := by
    refine List.forall_mem_cons.2 ⟨⟨(first t).1, fun id z m => ?_⟩, List.forall_mem_singleton.2 ⟨(second t).1, fun id z m => ?_⟩⟩
    · rcases List.mem_cons.1 m with m | m; swap; · exact ((tied.1 _ (mem_answers.2 m)).1 rfl).elim
      cases m; rw [(b.ans nofun).2 t, answersF_eq, (first t).2]; rfl
    · obtain ⟨-, -, _, -, x | ⟨s, x, -⟩⟩ := cov.2.2.1 _ (mem_answers.2 m); · cases x
      cases (tied.1 _ (mem_answers.2 ((List.mem_cons.1 m).resolve_left nofun))).2 rfl
      obtain ⟨u, v, x⟩ := List.append_of_mem (mem_sends.1 (mem_of_lookup x))
      obtain ⟨-, _, _, -, -, y⟩ := priv.made (_, S.answering (S.offline false).z) (W.made.2 u _ v x (by simp [owns, Move.takes, onceRig]; rfl))
      rw [show σ t _ = _ from y t, S.answering_val (b.ans nofun).1, answersF_eq, (second t).2]; rfl
  obtain ⟨⟨L, a⟩, made⟩ := seeded ok (once_lent size ok) cov W priv rfl room b.dom run timed known kept
  obtain ⟨seeds, even, apart, both, fits⟩ := a.seeds (extra := extra) (fun f lo cnt T m => by rw [points_length]; exact (few f lo cnt T m).trans (View.reach_le ..))
    fun f lo cnt T m => padded_showings (few f lo cnt T m) (pad f lo cnt T m)
  let slot (j : Fin ((rig).view T.rule c).items.length) : Fin slots := ⟨min 1 (tailSlot (itemKey ((rig).view T.rule c).items[j])), by omega⟩
  have at' j f (m : f ∈ [KL.given, copy]) (e : ((rig).view T.rule c).items[j] = .rows f 0 S.rows S.tail) : KeptAt _ j (slot j) :=
    ⟨f, m, by simp only [slot, e]; rcases m with _ | ⟨_, _ | ⟨_, ⟨⟩⟩⟩ <;> rfl, _, _, _, e⟩
  have old i (m : i ∈ [tail₀, tail₁, copyVal]) t := (priv.first i (List.mem_append_right _ m)).2 t
  refine ⟨seeds, slot, even, fun j q m e t => ?_, fun j e => apart _ _ (at' j _ (.head _) e),
    fun i j x y => both _ _ _ _ (at' i _ (.head _) x) (at' j _ (.tail _ (.head _)) y) (by rintro rfl; cases x.symm.trans y), fits, fun t id how m _ => made t id how m, fun _ t u hu e => ?_⟩
  · simp only [slot, e]
    obtain ⟨-, _, _, -, -, x⟩ := priv.made _ (W.made.1 (.head _)); obtain ⟨-, _, _, -, -, y⟩ := priv.made _ (W.made.1 (.tail _ (.head _)))
    rcases m with _ | ⟨_, _ | ⟨_, ⟨⟩⟩⟩
    exacts [(old _ (.head _) t).symm.trans (x t), (old _ (.tail _ (.head _)) t).symm.trans (y t)]
  · rcases List.mem_append.1 hu with hq | hq
    · obtain ⟨q, m, rfl⟩ := List.mem_map.1 hq
      obtain ⟨id, _, z⟩ := q; cases e
      have new : (veilsIn (rig).P.covers).lookup copy = none := Option.eq_none_iff_forall_ne_some.2 fun v e => by
        obtain ⟨⟨_, n, r⟩, y, ⟨⟩⟩ := List.mem_map.1 (cov.2.2.2.2.1 _ (mem_of_lookup e))
        exact ((news ok).2 _ (mem_commits.1 y)).1 _ (.head _) ((once_lent size ok).old.1 (.tail _ (.head _)))
      have two : ((rig).view T.rule c).extra copy = 0 :=
        (congrArg (·.getD 0) (lookup_map (fun f (v : Veil) => v.points - if width f = 16 then 2 else 1) _ _)).trans (by rw [new]; rfl)
      refine (fun drew : σ t z = pub z => ?_) <| known t z ((List.mem_cons.1 (cov.2.2.1 _ m).2.1).elim (fun x => List.mem_append_left _ (by simp [show z = _ from x, Plans.start, Programs.start]))
        fun x => List.mem_append_right _ ((left_eq ok).2.1.symm ▸ x :)) (.inr ?_)
      · simp only [View.weight, two]
        rw [← old _ (.tail _ (.tail _ (.head _))), (second t).2, ← drew]; exact (kept t _ (.tail _ (.head _))).2 _ _ (mem_answers.1 m)
      rintro rfl
      obtain ⟨y, u, v⟩ := List.mem_flatMap.1 ((List.mem_cons.1 (cov.2.2.1 _ m).2.1).resolve_left nofun)
      exact ((news ok).2 y u).1 _ (drawn_news y (by simpa [drawn] using v)) (start_ids ok (once_lent size ok).old.2.1)
    · obtain ⟨y, m, x⟩ := List.mem_filterMap.1 hq
      cases y <;> cases x
      exact (tied.2 _ (mem_queried ((left_eq ok).2.2.2.2 _ _ _ _ _ _ m)) e).elim
end

variable {S : Pair} {mine maskKen maskOf} (size : ∀ O ∈ [S.word, S.other], 0 < O.code.n ∧ 0 < O.rows)
local notation "rig" => batchRig S ms covers wit vow mine maskKen maskOf
/-- The rows of both copies. -/
theorem batch_rows (σ : Leaves F) : ∀ q ∈ [(S.word, givenVal), (S.other, guardVal)],
    (keptRows q.1.f q.1.code.n q.1.rows q.1.code.len 0 q.1.code.skip q.2).value ((rig).hid σ) = clip [q.1.code.len - 1, q.1.rows - 1] (σ q.2) := fun q m => clip_congr fun l hl => by
  obtain ⟨a, -, r, -, rfl⟩ := hl.two
  refine (if_neg fun x => Nat.not_lt_zero _ x.1).trans ?_
  rcases m with _ | ⟨_, _ | ⟨_, ⟨⟩⟩⟩ <;> exact clip_in _ hl
variable (ok : (batchRig S ms covers wit vow mine maskKen maskOf).Ok)
include size ok
theorem batch_lent : (rig).Lent 0 := by
  have := ok.tidy.apart
  have a := size _ (.head _); have b := size _ (.tail _ (.head _))
  refine ⟨show [KL.given, guardWord].Nodup by decide, fun _ => id, List.forall_mem_cons.2 ⟨⟨?_, a.1, a.2, rfl, rfl, rfl, rfl, fun _ _ e => by simp only [keptRows, e], rfl, fun _ => ?_⟩,
    List.forall_mem_singleton.2 ⟨.head _, b.1, b.2, rfl, rfl, rfl, rfl, fun _ _ e => by simp only [keptRows, e], rfl, nofun⟩⟩, ⟨?_, ?_, fun x => ?_⟩, nofun, nofun⟩
  iterate 4 simp [batchRig, PairPlans.begin, Pair.begin, Programs.start, State.ids, keptRows, Programs.word]
  simp only [batchRig, PairPlans.begin, Pair.begin, Programs.start, State.ids, List.map_append, List.nodup_append] at this
  exact this.2.1.1.2.2 givenAns (List.mem_append_left _ (by simp)) _ x rfl
variable (cov : Covering ms covers [(KL.given, (S.codeAt true).n, S.rows, 0), (guardWord, (S.guard.codeAt true).n, S.guard.rows, 0)] revealed) 
  (T : Strategy (batchRig S ms covers wit vow mine maskKen maskOf).P valid serves)
include cov
theorem batch_follows {H : PairPlans} (e : H.view = (rig).view T.rule c) (wide : H.size = 2 ^ 64) (room : batchRoom (viewOf covers [] ms) ms S.parts) :
    H.follows S ∧ H.shut S 3 := by
  obtain ⟨-, a, b, g⟩ := of_decide_eq_true room
  obtain ⟨sub, (d : drawn (S.online false) = drawn ms), (q : queried (S.online false) = queried ms), ⟨(u : commits (S.online false) = commits ms), (v : madeIn (S.online false) = madeIn ms)⟩, -⟩ := left_eq ok
  refine ⟨decide_eq_true ⟨.inr ?_, ?_⟩, decide_eq_true ⟨u ▸ b, fun x m pos => ?_⟩⟩
  · rw [e]
    exact fixes ok (batch_lent size ok) cov T (fun i m _ => List.mem_append_left _ (List.mem_append_left _ (d ▸ m))) (fun id m => List.mem_append_right _ (List.mem_filterMap.2 ⟨_, m, rfl⟩)) rfl
      fun _ _ _ _ _ _ _ m x => List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem (f := (·.1)) (List.mem_filter.2 ⟨mem_queried (sub m), decide_eq_true x⟩)))
  · simp only [e, asked, d, q]
    refine (of_decide_eq_true a).imp (fun k x m => List.mem_append_right _ (k x m)) fun k => List.all_eq_true.2 fun x m => ?_
    have := List.all_eq_true.1 k x m
    cases x <;> first | exact this | exact decide_eq_true (List.mem_append_right _ (of_decide_eq_true this))
  · obtain ⟨y, z⟩ := (run_oracles ok.ran).2 _ _ _ (mem_commits.1 (List.fst_mem_of_mem_zipIdx m))
    refine ⟨y, z, (g x (u ▸ m) pos).imp_right fun k => ?_⟩
    have : Plans.roomy S.toPrograms H.toPlans = fun | .rows f _ cnt T => decide (H.view.points (queried ms) f + 2 ≤ H.view.reach f T ∧ T * cnt ≤ 2 ^ 64) | _ => false :=
      funext fun x => by cases x <;> first | rfl | exact decide_eq_decide.2 (by rw [asked, q, wide]; rfl)
    simp only [Plans.veils, this, e, wide, d, v] at k ⊢; exact k
theorem batch_veils (W : (rig).Walked T.say h) (room : 2 ^ 44 + ((rig).view T.rule c).items.length ≤ slots) :
    h.Veils (PairPlans.begin S false) S.toPrograms true S.config ((rig).view T.rule c) slots (2 ^ 64) [(S.word, givenVal), (S.other, guardVal)] := by
  intro p _ G ω σ₀ σ tosses pub extra e coded priv b run timed _ known few pad
  obtain rfl : prime = p := ok.prime.symm.trans e
  have kp := batch_lent size ok
  have bare w (m : w ∈ (rig).P.kept) : ¬0 < w.tails := (show w.tails = 0 from (kp.each w m).2.2.2.2.2.2.2.2.1).not_gt
  have old i (m : i ∈ [KL.given, givenVal, guardWord, guardVal]) t := (priv.first i (by
    revert i; simp [KL.Mind.ids, PairPlans.begin, Pair.begin, Programs.start, State.ids])).2 t
  obtain ⟨⟨L, a⟩, made⟩ := seeded ok kp cov W priv rfl room b.dom run timed known fun t w m => ⟨by
    have k (q : Word × ℕ) m := (encoded_clip (n := (Prod.fst q).code.n) ..).symm.trans (congrArg (encoded _ _ _ (domLeaf G))
      (batch_rows (S := S) (ms := ms) (covers := covers) (wit := wit) (vow := vow) (mine := mine) (maskKen := maskKen) (maskOf := maskOf) (σ t) q m).symm)
    rcases m with _ | ⟨_, _ | ⟨_, ⟨⟩⟩⟩
    exacts [(old KL.given (by simp) t).trans ((coded _ (.head _) t).trans (old givenVal (by simp) t ▸ k _ (.head _))),
      (old guardWord (by simp) t).trans ((coded _ (.tail _ (.head _)) t).trans (old guardVal (by simp) t ▸ k _ (.tail _ (.head _))))], fun id z x => by
    obtain ⟨-, -, o, y, -⟩ := cov.2.2.1 _ (mem_answers.2 x)
    exact ((mem_veiled (R := rig)).1 (mem_of_lookup y)).elim (fun ⟨u, v, pos, _⟩ => absurd pos (bare u v)) fun y => absurd rfl ((ok.unspecial _ _ _ y).2 w m)⟩
  obtain ⟨seeds, even, -, -, fits⟩ := a.seeds (extra := extra) (fun f lo cnt T m => by rw [points_length]; exact (few f lo cnt T m).trans (View.reach_le ..))
    fun f lo cnt T m => padded_showings (few f lo cnt T m) (pad f lo cnt T m)
  have none (j : Fin _) f (m : f ∈ [KL.given, copy]) {lo cnt U} (e : ((rig).view T.rule c).items[j] = .rows f lo cnt U) : False :=
    (mem_items.1 (e ▸ List.getElem_mem j.2 :)).elim (fun ⟨u, v, pos, _⟩ => bare u v pos) fun ⟨y, u, v⟩ => ((news ok).2 y u).1 _ (key_news v) (kp.old.1 m)
  exact ⟨seeds, fun _ => ⟨0, by omega⟩, even, fun j q m e => (none j _ (List.mem_map_of_mem (f := (·.1)) m) e).elim, fun j e => (none j _ (.head _) e).elim,
    fun i _ e => (none i _ (.head _) e).elim, fits, fun t id how m _ => made t id how m, nofun⟩
end Readable.Direct
