-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/KitsOnce.lean: a one-time proof or a link on a master whose tail is given; tails that cover opened places. -/
import KL.KitsLinks
set_option autoImplicit false
set_option linter.ambiguousOpen false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unnecessarySeqFocus false
noncomputable section
open scoped ENNReal Classical
namespace KL
open Finset Function FlashProve FlashProve.Compiler FlashProve.Compiler.Ride VerifiableInference Counted
open FlashProve.Compiler.Kits (Aside toil Off)
section
variable {cfg : Config} {α : Type} {z : State} {ms : List Move} {P : Iop.Prover ℕ α} {cards work : ℕ → ℕ}
theorem queried_drawn : ∀ (ms : List Move) {z last dr}, run cfg ms z = some last → (∀ M t n, .oneHot M t n ∈ z.sure → M ∈ dr) → z.ids.Nodup → (z.shown ⊆ last.shown ∧ z.fixed ⊆ last.fixed ∧ last.ids.Nodup) ∧
    ∀ id f M s i r, .query id f M s i r ∈ ms → M ∈ last.shown ∧ M ∈ dr ++ drawn ms ∧ (f, [i.top, r.top]) ∈ last.fixed
  | [], _, _, _, e, _, apart => by cases e; exact ⟨⟨fun _ => id, fun _ => id, apart⟩, nofun⟩
  | m :: ms, z, last, dr, e, hot, apart => by
    obtain ⟨z', hs, e⟩ := Option.bind_eq_some_iff.1 e
    have s := step_cases hs; obtain ⟨n1, n2, n3⟩ := s.news
    refine (queried_drawn ms (dr := dr ++ drawn [m]) e (fun M t n hM => ?_) (n1 ▸ n2.append apart n3)).elim fun ⟨a, b, c⟩ d => ?_; swap
    · refine ⟨⟨List.Subset.trans s.shown a, List.Subset.trans s.fixed_sub b, c⟩, fun id f M u i r q => ?_⟩
      obtain rfl | q := List.mem_cons.1 q; swap; · simpa [drawn] using d _ _ _ _ _ _ q
      cases s; exact ⟨a (.tail _ ‹M ∈ z.shown›), List.mem_append_left _ (hot _ _ _ ‹_›), b (.tail _ (mem_of_lookup ‹_›))⟩
    rw [List.mem_append]
    cases s <;> try exact .inl (hot _ _ _ hM)
    case draw =>
      refine (List.mem_append.1 hM).symm.imp (hot _ _ _) fun a => forall_drawFacts (P := fun f => f = .oneHot M t n → _) ?_ (fun _ _ _ _ _ e => by cases e) _ a rfl
      rintro ⟨i, l, q⟩ hq _ a rfl
      obtain rfl : M = i := by cases q <;> simp [Made.facts] at a <;> exact a.1
      simpa [drawn] using ⟨l, q, hq⟩
    case ghost => exact .inl ((List.mem_cons.1 hM).elim (fun e => by subst e; cases ‹ghostLeaf _ = _›) (hot _ _ _))
theorem Follows.aside (h : Follows cfg z ms P) : ∀ {i j k found}, Aside (P.dress (treed cards work) i j k found) := by
  induction h with
  | done => exact trivial
  | skip _ _ _ ih | message _ _ ih | answer _ _ _ ih => exact ih
  | oracle _ long _ ih =>
    refine ⟨⟨fun _ _ _ => by erw [long]; exact Even.mul_right (by unfold width; split <;> decide) _, fun _ _ (e : ruleOf _ = _) => ?_⟩, ih⟩
    unfold ruleOf at e; split at e <;> cases e; decide
  | toss _ _ ih =>
    intro i j k found
    unfold Iop.Prover.dress; dsimp only; split
    exacts [fun _ => ih _, fun _ _ => ih _]
theorem Follows.toil (h : Follows cfg z ms P) (τ given) : ∀ {i j k found} moves sent, (∀ x, work (j + x) = ((tosses cfg ms z).map (·.1)).getD x 0) →
    toil ((P.dress (treed cards work) i j k found).play τ given moves sent).moves ≤ toil moves + effort ms := by
  induction h with
  | done => exact fun _ _ _ => Nat.le_add_right ..
  | @skip _ _ m _ _ h quiet _ ih =>
    refine fun _ _ w => (ih _ _ fun x => (w x).trans ?_).trans (Nat.add_le_add_left (Nat.le_add_left _ _) _)
    conv_lhs => unfold tosses
    rw [h]
    cases m <;> first | rfl | cases quiet
  | message h _ ih | answer h _ _ ih | oracle h _ _ ih => exact fun _ _ w => (ih _ _ fun x => (w x).trans (by (conv_lhs => unfold tosses); rw [h]; rfl)).trans (by simp [Kits.toil, effort])
  | @toss _ _ bits counts made watch ms P h _ ih =>
    intro i j k found _ _ w
    unfold tosses at w
    rw [h] at w
    have : (treed cards work).work j = bits := w 0
    unfold Iop.Prover.dress; dsimp only; rw [this]
    split <;> refine (ih _ _ _ fun x => (congrArg work (by omega)).trans (w (x + 1))).trans ?_ <;> simp [Kits.toil, effort, Move.effort] <;> omega
end
variable {p : ℕ} [Big p] {N : ℕ}
/-- The tail of a master, as long as any tape's slot. -/
abbrev Slot (p N : ℕ) : Type := Fin N → ZMod p × HashCore.Bf
def Slot.tape {slots size : ℕ} (t : Slot p N) : Tape p slots size := fun _ i => if h : i.1 < N then t ⟨i, h⟩ else 0
def Slot.leaf (t : Slot p N) (T rows : ℕ) : List ℕ → ZMod p := clip [T - 1, rows - 1] fun l => if h : flat [T - 1, rows - 1] l < N then (t ⟨_, h⟩).1 else 0
theorem Slot.uniform {slots size : ℕ} (le : size ≤ N) : ((PMF.uniformOfFintype (Slot p N)).bind fun t => (PMF.uniformOfFintype (Tape p slots size)).map (renew t.tape)) = PMF.uniformOfFintype _ := by
  let f (x : Tape p slots size × Slot p N) : Tape p slots size × Slot p N := (renew x.2.tape x.1, fun i => if h : 0 < slots ∧ i.1 < size then x.1 ⟨0, h.1⟩ ⟨i, h.2⟩ else x.2 i)
  have back : Involutive f := fun x => Prod.ext (funext₂ fun s i => by
      have := i.2.trans_le le; have := s.pos; simp only [f, renew, Slot.tape]; split; swap; · rfl
      obtain ⟨_, _⟩ := s; simp_all [Slot.tape]) (funext fun i => by simp only [f, renew, Slot.tape]; split <;> simp [Slot.tape])
  refine .trans ?_ (uniform_fst back.toPerm)
  rw [uniform_pair, PMF.map_bind]; simp only [PMF.map_comp]
  exact PMF.bind_comm ..
/-- What must be added to a tail under other rows to keep the values at the points X, and those past k columns at the points Z. -/
def Slot.shift (T k len rows : ℕ) (X Z : Finset (ZMod p)) (w v : List ℕ → ZMod p) : Equiv.Perm (Slot p N) := Equiv.piCongrRight fun i => (Equiv.addRight (Classical.epsilon (fun u =>
  let f x := ∑ c ∈ range (len - T), (w [c, i % rows] - v [c, i % rows]) * x ^ (T + c); (∀ x ∈ X, evalF u T x = f x) ∧ ∀ x ∈ Z, pastF u k T x = f x) (i / rows))).prodCongr (.refl _)
theorem Slot.kept {T k len rows X Z} {w v : List ℕ → ZMod p} (t : Slot p N) (few : k = 0 ∧ #(X ∪ Z) ≤ T ∨ #X ≤ k ∧ #Z + k ≤ T) (short : T < len) (room : T * rows ≤ N) {r j x} (hr : r < rows)
    (m : j = 0 ∧ x ∈ X ∨ j = k ∧ x ∈ Z) : pastF (fun c => joined T len rows (t.leaf T rows) w [c, r]) j len x = pastF (fun c => joined T len rows ((shift T k len rows X Z w v t).leaf T rows) v [c, r]) j len x := by
  have le : j ≤ T := by omega
  have some : 0 < rows := by omega
  refine (past_joined short le hr ..).trans (Eq.trans ?_ (past_joined short le hr ..).symm)
  have both := Classical.epsilon_spec (pad_reaches T k X Z few (len - T) fun c => w [c, r] - v [c, r])
  have := m.elim (fun m => m.1 ▸ (CodesKit.pastF_zero ..).trans (both.1 _ m.2)) fun m => m.1 ▸ both.2 _ m.2
  simp only [sub_mul, sum_sub_distrib] at this
  rw [← sub_eq_iff_eq_add, add_sub_assoc]; erw [← this]
  simp only [pastF, ← sum_add_distrib]
  refine sum_congr rfl fun c hc => ?_
  have lt : j + c < T := by have := mem_range.1 hc; omega
  generalize j + c = c at lt
  have e : flat [T - 1, rows - 1] [c, r] = c * rows + r := by simp [flat, volume, Nat.sub_add_cancel some]
  have big : c * rows + r < N := by nlinarith
  simp only [Slot.leaf, clip_in _ (In.pair (show c ≤ T - 1 by omega) (show r ≤ rows - 1 by omega)), e, dif_pos big, ← add_mul]
  simp [shift, sub_mul, pastF, Nat.mod_eq_of_lt hr, show (c * rows + r) / rows = c by rw [mul_comm, Nat.mul_add_div some, Nat.div_eq_of_lt hr, add_zero]]
def marked (k : UInt8) (y : Held ℕ) : Held ℕ := { y with attempts second := ([k, second.toUInt8], (y.attempts second).2) }
namespace System
variable (S : System p) (H : Plans) (W : Witness S)
def askedOnce (τ : Tosses) : List (List ℕ) := (S.firstMoves false).flatMap fun
  | .query _ f M s i _ => if f = given then [(placesOf ((S.toss false τ).leaves M) (s.top + 1) (i.top + 1)).filter (· < S.code.n)] else [] | _ => []
theorem mem_askedOnce {τ place} : place ∈ (S.askedOnce τ).flatten ↔ place ∈ S.openedOnce τ ∧ place < S.code.n := by
  simp only [askedOnce, openedOnce, List.mem_toFinset]
  generalize (S.toss false τ).leaves = π
  induction S.firstMoves false with
  | nil => simp
  | cons m ms ih =>
    simp only [List.flatMap_cons, List.flatten_append, List.mem_append, ih, or_and_right]
    refine or_congr_left ?_
    cases m <;> (try dsimp only) <;> (try split) <;> simp [placesOf]
variable {S H} (yes : S.accepts) (plans : H.accepts S.toPrograms)
include yes plans
theorem tail_eq (t : Slot p N) : S.tailOf H t.tape 0 = t.leaf S.tail S.rows := by
  obtain ⟨tail, two, room, -⟩ := of_decide_eq_true plans; have rows := (of_decide_eq_true yes).2.2.1
  refine clip_congr fun l m => ?_
  rw [dif_pos ⟨by omega, (flat_lt m).trans_le (by simpa [volume, Nat.sub_add_cancel tail, Nat.sub_add_cancel rows] using room)⟩, Slot.tape]; split <;> rfl
variable (name a b c) (k : UInt8) (w : S.Weights) (d : S.Drawn H) (s : List Bytes)
omit plans
theorem dressedOnce (z) : Iop.Proof.Dressed (S.labelled a b c) z ((S.holder H W name a b c w d).held s z) (Iop.Scheme.Prover.held (scheme := S.renamed name)
    ⟨w, S.tailOf H d 0, fun _ _ => column S.rows (S.wordOf (S.tailOf H d 1) w.1), fun _ => S.attemptOnce H W false w d⟩ s z.point) :=
  ⟨rfl, fun _ => rfl, rfl, rfl, rfl, ⟨_, rfl, .self⟩, show dom ≠ given by decide, (S.once_follows _ _ yes _ d false _).avoids ⟨List.mem_cons_self, show dom ∉ [given] by decide⟩, by rintro _ _ ⟨⟩; exact fun _ _ => Cell.place.inj⟩
theorem neatOnce {n trees once} (le : spokenIn (S.offline false).moves ≤ n) (wide : n ≤ trees) (cheap : S.proverSizes.start ≤ once) : let P := (S.renamed name).dress (S.labelled a b c)
    (∀ shape ∈ [P.anchor.2, P.copy.2], Off shape ∧ ¬shape.InFours ∧ ∀ leaves, Few (shape.build leaves) once Any) ∧ ∃ shapes, FitTable shapes trees (2 ^ 35) ∧ ∀ z, let y := (S.holder H W name a b c w d).attempts s [] z
    Neat (y false).2 none [P.anchor, (P.sealName, P.sealShape)] shapes (2 * n + 1) once ∧ ∀ second, Aside (y second).2 ∧ Runs (y second).2 once := by
  have f second z := S.once_follows H W yes w d second z
  simp only [Programs.proverSizes] at cheap
  have runs second z : Runs ((S.holder H W name a b c w d).attempts s [] z second).2 once := fun _ _ _ => few_le (((f second z).runs (work := (S.layoutOf false (S.offline second).moves).work) fun x => by rw [Nat.zero_add]; rfl).answer _ _ _) (by cases second <;> omega)
  refine ⟨List.forall_mem_cons.2 ⟨⟨by rintro _ _ ⟨⟩; decide, (nomatch ·.1), fun _ => few_le (build_few (small_salted (S.sizes yes).1) rfl _) (show (S.codeAt false).n * 41 ≤ _ by omega)⟩,
    List.forall_mem_singleton.2 ⟨by rintro _ _ ⟨⟩; decide, (nomatch ·.1), fun _ => few_le (build_few (small_salted (S.sizes yes true).1) rfl _) (show (S.codeAt true).n * 41 ≤ _ by omega)⟩⟩,
    _, shapes_fit (le.trans wide) (Programs.runs yes false).1, fun z => ⟨⟨⟨List.forall_mem_singleton.2 ⟨_, rfl, List.forall_mem_singleton.2 Nat.one_pos⟩, (f ..).regular (fun j => (S.low' _ _ j).1) (S.trees_start yes false rfl fun id ne =>
      List.lookup_eq_none_iff.2 (List.forall_mem_singleton.2 (bne_iff_ne.2 ne)))⟩, ?_, (f ..).even (cards := fun _ => 0), (f ..).sends, fun τ given => ?_, runs _ _⟩, fun _ => ⟨(f ..).aside (cards := fun _ => 0), runs _ _⟩⟩⟩
  · have := tidy_dress (cards := fun _ => 0) (work := (S.layoutOf false (S.offline false).moves).work) none (S.attemptOnce H W false w d false z) nofun 0 0 0 true
    exact ⟨nofun, this⟩
  exact ((f false z).play' (cards := fun _ => 0) τ given ..).imp (·.trans (by simp; omega)) (·.trans (by simp; omega))
include plans
theorem openedBy (branch : W.branch w < S.batch.rules.length) (light : S.works false (S.offline false).moves 32) {once} (cheap : S.proverSizes.start ≤ once) (z) : let play := ((S.holder H W name a b c w d).held s z).play z.tosses
    (∀ position, play.part position = none) ∧ (play.result.2 → play.result.1.1.length = 32 + 32 * S.rows ∧ toil play.moves ≤ once ∧ ∀ move ∈ play.moves, match move with
    | .answer names places _ _ => given ∈ names → places ∈ S.askedOnce z.tosses
    | .work bits => bits ≤ 32
    | _ => True) := by
  have alike := (dressedOnce W yes name a b c w d s z).play z.tosses
  refine ⟨fun _ => (congrFun (Iop.Proof.leaves_alike alike).1 _).trans (Option.bind_eq_none_iff.2 fun _ _ => rfl), fun kept => ?_⟩
  obtain ⟨_, -, core⟩ := S.once_core' H W yes plans w branch z.tosses (digestBytes z.point) (fun _ => ∅) fun _ => Nat.zero_le _
  obtain ⟨σ, -, fits, moves, result, -⟩ := core d ((congrArg (·.2) alike.2.1).symm.trans kept)
  have rows := (of_decide_eq_true yes).2.2.1
  refine ⟨?_, ((S.once_follows H W yes w d false _).toil (cards := fun _ => 0) _ _ _ _ fun x => by rw [Nat.zero_add]; rfl).trans (by simp only [Programs.proverSizes] at cheap; simp [toil]; omega), fun move m => ?_⟩
  · rw [alike.2.1]; erw [result]; simp [index, writeLeaf_length, volume, Nat.sub_add_cancel rows]; omega
  rw [alike.1] at m
  obtain rfl | m := List.mem_cons.1 m; · exact fun e => absurd (List.mem_singleton.1 e) (show given ≠ dom by decide)
  replace m := mem_dressed m
  cases move
  case work => obtain ⟨j, rfl⟩ := m; exact (S.low' _ _ j).2 _ light
  case answer names places _ found =>
    erw [moves] at m
    obtain ⟨q, u, v⟩ := List.mem_flatMap.1 m
    cases q <;> simp only [Move.seen, List.mem_singleton, List.not_mem_nil, reduceCtorEq, Iop.Move.answer.injEq] at v
    obtain ⟨rfl, rfl, -⟩ := v
    intro e; obtain rfl := (List.mem_singleton.1 e).symm
    obtain ⟨last, ran⟩ := Option.isSome_iff_exists.1 (Programs.runs yes false).1
    obtain ⟨⟨-, first, apart⟩, all⟩ := queried_drawn _ (dr := []) ran (by simp [Programs.start]) ((of_decide_eq_true yes).2.2.2.2.2 false).1
    obtain ⟨x, y, v⟩ := all _ _ _ _ _ _ u
    have hz : S.lastState false = last := by rw [System.lastState, Programs.last]; erw [ran]; rfl
    refine List.mem_flatMap.2 ⟨_, u, Eq.mpr (congrArg (_ ∈ ·) (if_pos rfl)) (List.mem_singleton.2 ?_)⟩
    rw [visible, if_pos (hz ▸ x), fits.known _ (List.mem_append_left _ (List.mem_append_right _ y)), System.pub, if_pos (show _ ∈ drawn (S.firstMoves false) from y)]
    refine (List.filter_eq_self.2 fun x m => decide_eq_true ?_).symm
    obtain ⟨y, -, rfl⟩ := List.mem_map.1 (List.mem_dedup.1 m)
    exact (placeOf_lt (Nat.succ_pos _) _).trans_eq ((congrArg (·.headD 0 + 1) (fixed_unique apart v (first (show (given, [(S.codeAt false).n - 1, S.rows - 1]) ∈ _ by simp [Programs.start])))).trans (Nat.sub_add_cancel (S.positive yes false).1))
  all_goals trivial
omit yes plans in
variable (S H) in
def lawOnce (z : SetupCoins) (seen : ℕ → Bytes) (answer : Bytes) : PMF (Offline ℕ) := (S.simulateLink H.viewOnce H.size (z.point, z.tosses) answer seen).map fun l =>
  { Iop.Proof.dressOffline S.schemeLayout z (l.headD ⟨[], [], [], [], fun _ _ => []⟩) with options := [k, 0] }
theorem besideOnce (branch : W.branch w < S.batch.rules.length) (only : ∀ q ∈ H.viewOnce.answers, q.2.1 = given → q.1 = givenAns) (z : SetupCoins) {places : Finset ℕ} (few : #places ≤ H.opens * H.serves) :
    ∃ sim : S.Drawn H → Offline ℕ, S.lawOnce H k z (fun place => if place ∈ (S.askedOnce z.tosses).flatten then column S.rows (S.wordOf (S.tailOf H d 0) w.1 false) place else []) (S.scheme.answer s w (S.tailOf H d 0) (digestBytes z.point)) =
      (PMF.uniformOfFintype _).map sim ∧ ∀ o, let y := marked k ((S.holder H W name a b c w (renew d o)).held s z); (y.play z.tosses).result.2 → (sim o).at (Rider.only places) = (y.offline z.tosses).at (Rider.only places) := by
  obtain ⟨sim, e, same⟩ := S.link_view H W yes plans only w branch name s (z.point, z.tosses) d _ (Rider.only places) (fun n => by unfold Rider.only; split; exacts [by simp, few])
    fun place m => if_congr (S.mem_askedOnce.trans (and_iff_right m)) rfl rfl
  refine ⟨_, (congrArg (PMF.map _) e).trans (PMF.map_comp ..), fun o kept => ?_⟩
  have dressed := dressedOnce W yes name a b c w (renew d o) s z
  exact (congrArg (fun u => { Iop.Proof.dressOffline S.schemeLayout z u with options := [k, 0] }) (same o ((congrArg (·.2) (dressed.play _).2.1).symm.trans kept))).trans
    (congrArg (fun u : Offline ℕ => Offline.at { u with options := [k, 0] } (Rider.only places)) (dressed.offline _).symm)
end System
end KL
