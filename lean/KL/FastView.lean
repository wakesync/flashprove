-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FastView.lean: the fast check of views and of all plans; its yes is the kernel's. -/
import KL.FastPlanOk
import KL.GuardTail
import KL.GuardLink
import ThirdParty.Lean.Grouped
set_option linter.unusedSectionVars false
namespace KL

structure Found where
  whole : Std.HashSet ℕ
  parts : Std.HashMap ℕ (List (ℕ × ℕ))
namespace Found
variable (cfg : Config) (ms : List Move) (x : Swift) (K : Found)
def part (q : ℕ × ℕ × ℕ) : Found := { K with parts := K.parts.insert q.1 (q.2 :: K.parts.getD q.1 []) }
def of (L : Known) : Found := L.parts.foldl part ⟨setOf L.whole, {}⟩
def reads (ts : List Term) : Bool := ts.all (·.fs.all fun f => f.1.ids.all fun i => K.whole.contains i || (f.1 = .leaf i ∧ width i = 16) ∧ ∃ a ∈ f.2.getLast?, ∃ q ∈ K.parts.getD i [], q.1 ≤ a.c ∧ a.most < q.2)
def fill (id : ℕ) : Found := if (∃ q ∈ K.parts.getD id [], q.2 = 1 ∧ 2 ≤ q.1 ∧ K.whole.contains (q.1 - 2)) ∨ x.shown.contains id ∧ x.fixed[id]?.any fun s => (if width id = 16 then s.getLast? else s.head?).any fun top => let l := K.parts.getD id []; (List.range (top + 1)).all fun r => l.any fun q => q.1 ≤ r ∧ r < q.2
  then { K with whole := K.whole.insert id } else K
def pass : Move → Found
  | .define id _ body => if x.shown.contains id ∧ K.reads body then { K with whole := K.whole.insert id } else K
  | .send id _ | .query id .. => K.fill x id
  | .ghost (.is id g) => if x.shown.contains id ∧ g.ids.all K.whole.contains then { K with whole := K.whole.insert id } else K
  | _ => K
def step : Solve → Option Found
  | .sweep => some (ms.foldl (pass x) (K.fill x givenAns))
  | .check c why ps lo => match c.terms with
    | ⟨a, [], [(.leaf id, args)]⟩ :: rest => if (x.shown.contains id ∧ c.pending = []) ∧ reduces x.now (x.checks.filter (·.shared cfg)) c why ∧ (a = 1 ∨ a = -1) ∧ ps.Nodup ∧ K.reads rest then
        if args = ps.map var ∧ x.fixed[id]? = some (tops ps) then some { K with whole := K.whole.insert id } else ps.getLast?.bind fun v =>
        if args = ps.dropLast.map var ++ [shift lo v] ∧ x.fixed[id]?.any fun s => (s ≠ [] ∧ width id = 16) ∧ s.dropLast = tops ps.dropLast then some (K.part (id, lo, lo + v.top + 1)) else none else none
    | _ => none
  | .made id how => if how.bare ∧ how.reads.all K.whole.contains then some { K with whole := K.whole.insert id } else none
def solves (ys : List Solve) (L : Known) : Bool := (ys.foldlM (step cfg ms x) (of L)).any fun K => x.shown.toList.all K.whole.contains
def Is (L : Known) : Prop := (∀ i, K.whole.contains i ↔ i ∈ L.whole) ∧ ∀ i q, q ∈ K.parts.getD i [] ↔ (i, q) ∈ L.parts
variable {cfg ms x K} {L : Known} {z : State}
theorem Is.part (k : K.Is L) (q) : (K.part q).Is { L with parts := q :: L.parts } := ⟨k.1, fun i u => by
  rw [Found.part, Std.HashMap.getD_insert, List.mem_cons, ← k.2]; split <;> simp_all [Prod.ext_iff, @eq_comm _ i]⟩
theorem Is.more (k : K.Is L) (i) : Is { K with whole := K.whole.insert i } { L with whole := i :: L.whole } := ⟨fun j => by simp [← k.1, @eq_comm _ j], k.2⟩
theorem of_is (L : Known) : (of L).Is L := by
  have (l : List _) {K : Found} {L} (k : K.Is L) : (l.foldl part K).Is { L with parts := l.reverse ++ L.parts } := by
    induction l generalizing K L with
    | nil => exact k
    | cons q l ih => simpa using ih (k.part q)
  simpa [Is, of] using this L.parts (K := ⟨setOf L.whole, {}⟩) (L := ⟨L.whole, []⟩) ⟨fun _ => mem_setOf, by simp⟩
theorem Is.reads (k : K.Is L) (ts) : K.reads ts ↔ L.reads ts := by
  simp only [Found.reads, Known.reads, List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq, k.1, k.2, Prod.exists]
  simp only [and_left_comm (b := _ = _), exists_and_left, exists_eq_left]
theorem Is.step (k : K.Is L) (ok : x.Ok z) {y K'} (e : K.step cfg ms x y = some K') : ∃ L', L.step cfg ms z y = some L' ∧ K'.Is L' := by
  cases y <;> simp only [Found.step, Known.step, ok.fixed, ok.shown, ok.now, ok.checks, k.reads, Option.some.injEq] at e ⊢
  · have fill {K L} (k : Is K L) (i) : (K.fill x i).Is (L.fill z i) := by
      unfold Found.fill Known.fill
      refine (iteInduction (motive := (Is · _)) (fun a => (if_pos ?_).symm ▸ k.more _) fun a => (if_neg ?_).symm ▸ k) <;> simpa [ok.fixed, ← ok.shown, ← k.1, k.2, Nat.lt_succ_iff, Option.any_eq_true] using a
    refine ⟨_, rfl, e ▸ List.foldl_rel (fill k _) fun m _ K L k => ?_⟩
    cases m <;> first | exact k | exact fill k _ | skip
    case ghost f _ =>
      cases f <;> try exact k
      simp only [Found.pass, Known.pass, ok.shown, List.all_eq_true, k.1, List.subset_def]; split; exacts [k.more _, k]
    simp only [Found.pass, Known.pass, ok.shown, k.reads]; split; exacts [k.more _, k]
  · split at e; swap; · cases e
    simp only [*]
    obtain ⟨y, e⟩ := Option.ite_none_right_eq_some.1 e
    rw [if_pos ⟨y.1, entails_of y.2.1, y.2.2⟩]
    split_ifs at e ⊢
    · cases e; exact ⟨_, rfl, k.more _⟩
    · simp only [Option.bind_eq_some_iff, Option.ite_none_right_eq_some, Option.some.injEq] at e ⊢
      obtain ⟨v, a, d, rfl⟩ := e; exact ⟨_, ⟨v, a, d, rfl⟩, k.part _⟩
  · obtain ⟨⟨a, b⟩, ⟨⟩⟩ := Option.ite_none_right_eq_some.1 e
    exact ⟨_, if_pos ⟨a, fun i m => (k.1 i).1 (List.all_eq_true.1 b i m)⟩, k.more _⟩
theorem solves_ok (ok : x.Ok z) {ys} (e : solves cfg ms x ys L) : (ys.foldlM (Known.step cfg ms z) L).any (z.shown ⊆ ·.whole) := by
  unfold solves at e
  have k := of_is L
  generalize of L = K at k e
  induction ys generalizing K L with
  | nil => exact decide_eq_true fun i a => (k.1 i).1 (List.all_eq_true.1 e i (Std.HashSet.mem_toList.2 ((ok.shown i).2 a)))
  | cons y ys ih =>
    cases a : K.step cfg ms x y with
    | none => simp [a] at e
    | some K' => obtain ⟨L', c, d⟩ := k.step ok a; simpa [c] using ih K' d (by simpa [a] using e)
end Found

def Look.covered (h : Look) (S : Programs) (batch : Bool) (view : View) : Bool :=
  h.hides S batch { view with items := [] } ∧ (view.items.mapM (h.cover S batch)).any fun covers => covers.all (fun a => a.2 ≤ a.1) ∧ apart (covers.map (·.1))
theorem Look.covered_ok {h : Look} {S batch view} (e : h.covered S batch view) : h.hides S batch view := by
  simp only [covered, hides, decide_eq_true_eq, Option.any_eq_true, List.all_eq_true] at e ⊢
  obtain ⟨⟨a, _, -, -, -, m⟩, c, u, v, w⟩ := e
  exact ⟨a, c, u, v, apart_ok w, m⟩
/-- The last round and the checks. -/
def Swift.ends (x : Swift) : State := ⟨x.now, [], [], [], {}, [], [], [], x.lanes.map (·.side)⟩
theorem Swift.Ok.ends {x : Swift} {z} (ok : x.Ok z) : x.ends.now = z.now ∧ x.ends.checks = z.checks := ⟨ok.now, by rw [State.checks, State.checks, ← ok.sides]; rfl⟩
def View.points (view : View) (qs : List (ℕ × ℕ × ℕ)) (f : ℕ) : ℕ := view.weight f * (view.answers.filter (·.2.1 = f)).length + ((qs.filter (·.2.1 = f)).map (·.2.2)).sum

theorem sorted_at {α : Type} (key : α → ℕ) (l : List α) (f) : (sorted key l).getD f [] = l.filter (key · = f) := by
  induction l with
  | nil => simp [sorted]
  | cons a l ih =>
    rw [sorted, List.foldr_cons, ← sorted, Std.HashMap.getD_alter, List.filter_cons, ← ih]
    by_cases e : key a = f <;> simp [e, Std.HashMap.getD_eq_getD_getElem?]
def Item.word : Item → ℕ | .rows f .. => f | _ => 0
def View.parts (view : View) (qs : List (ℕ × ℕ × ℕ)) : List (ℕ × ℕ × ℕ) := view.items.flatMap (Item.parts (view.answers ++ qs))
def View.partsBy (view : View) (qs : List (ℕ × ℕ × ℕ)) : List (ℕ × ℕ × ℕ) := let m := sorted (·.2.1) (view.answers ++ qs); view.items.flatMap fun i => i.parts (m.getD i.word [])
@[csimp] theorem View.parts_eq : @View.parts = @View.partsBy := funext₂ fun view qs => List.flatMap_congr fun i _ => by cases i <;> simp [Item.parts, Item.word, sorted_at]
/-- Points and coins of all items; more gives the points to spare. -/
def View.roomy (view : View) (qs : List (ℕ × ℕ × ℕ)) (zs ds : List ℕ) (more : ℕ → ℕ) : Bool :=
  (∀ q ∈ view.answers, q.2.2 ∈ zs) ∧ view.items.all fun | .rows f _ _ T => view.points qs f + more f ≤ view.reach f T | .residue _ _ q _ => q ∈ ds | _ => true
def pointsBy (view : View) (a q : Std.HashMap ℕ (List (ℕ × ℕ × ℕ))) (f : ℕ) : ℕ := view.weight f * (a.getD f []).length + ((q.getD f []).map (·.2.2)).sum
theorem pointsBy_eq (view : View) (qs) : pointsBy view (sorted (·.2.1) view.answers) (sorted (·.2.1) qs) = view.points qs := funext fun f => by simp only [pointsBy, sorted_at, View.points]
def reachBy (view : View) (a : Std.HashMap ℕ (List (ℕ × ℕ × ℕ))) (f T : ℕ) : ℕ := padRoom (view.skip f) (view.weight f * (a.getD f []).length) T
theorem reachBy_eq (view : View) : reachBy view (sorted (·.2.1) view.answers) = view.reach := funext₂ fun f T => by simp only [reachBy, sorted_at, View.reach]
def View.roomyBy (view : View) (qs : List (ℕ × ℕ × ℕ)) (zs ds : List ℕ) (more : ℕ → ℕ) : Bool := let a := sorted (·.2.1) view.answers; let b := sorted (·.2.1) qs; let s := setOf zs
  (∀ q ∈ view.answers, s.contains q.2.2) ∧ view.items.all fun | .rows f _ _ T => pointsBy view a b f + more f ≤ reachBy view a f T | .residue _ _ q _ => q ∈ ds | _ => true
@[csimp] theorem View.roomy_eq : @View.roomy = @View.roomyBy := by funext view qs zs ds more; simp only [roomy, roomyBy, pointsBy_eq, reachBy_eq, mem_setOf]

/-- A plan as written, with the tails of its hopes. -/
structure Draft where
  cues : List Cue := []
  maskParams : List Var := []
  maskBody : List Term := []
  tails : List Hope := []
namespace Draft
variable (D : Draft) (cfg : Config)
def plan (h : Mind) : Plan := ⟨expand cfg D.cues h.left h.z, D.maskParams, D.maskBody⟩
def raw : Plan := ⟨D.cues.map (·.at fun _ _ => none), D.maskParams, D.maskBody⟩
def check (first : Draft) (second : Bool) (certs : List TailCert) (owed : Props) (slots size : ℕ) (h : Mind) (test : Brain → Bool) : Bool :=
  let J := Job.of cfg owed D.maskParams D.maskBody slots size D.tails
  ((second → D.raw.hopes = [] ∧ first.raw.sameMask D.raw) ∧ ∀ t ∈ D.tails, t.fresh certs h.ids) ∧ (Brain.run J D.cues 0 (.of h)).toOption.any fun b => b.complete J ∧ test b
variable {cfg} {D : Bool → Draft} {h : Bool → Mind}
theorem check_ok {second certs owed slots size test} (e : (D second).check cfg (D false) second certs owed slots size (h second) test)
    (start : ∀ s ∈ (h second).z.sides, s.todo.ids ⊆ (h second).z.ids) : let plan := (D second).plan cfg (h second)
    ((second → plan.hopes = []) ∧ ((D false).plan cfg (h false)).sameMask plan) ∧ ((∀ t ∈ (D second).tails, t.fresh certs (h second).ids) ∧ tailed cfg owed plan slots size (D second).tails plan.acts (h second)) ∧
    ∃ g b, plan.acts.foldlM (fun h a => h.step cfg owed plan slots size a) (h second) = some g ∧ g.complete cfg ∧ run cfg (h second).left (h second).z = some g.z ∧ b.Ok g ∧ test b := by
  intro plan
  simp only [check, decide_eq_true_eq, Option.any_eq_true] at e
  obtain ⟨⟨a, c⟩, b, r, done, t⟩ := e
  obtain ⟨g, r1, r2, r3, r4⟩ := (Brain.of_ok start).run (plan := plan) (b' := b) (n := 0) (by unfold Except.toOption at r; split at r <;> cases r; assumption) done
  have same s : ((D s).plan cfg (h s)).randoms = (D s).raw.randoms := expand_same _ (fun _ d i _ c => by simp only [Cue.at]; rcases c d i with _ | ⟨_ | _, _⟩ <;> rfl) ..
  refine ⟨⟨fun s => (expand_same _ (fun _ _ _ _ _ => rfl) ..).trans (a s).1, ?_⟩, ⟨c, r4⟩, g, b, r1, r3, (Mind.cp_run_below r1).2.1.symm.trans ?_, r2, t⟩
  · cases second
    · simp [Plan.sameMask, plan]
    · simp only [Plan.sameMask, same, plan]; exact (a rfl).2
  · rw [List.isEmpty_iff.1 (of_decide_eq_true r3).1]; rfl
end Draft
/-- All branches and attempts, side by side. -/
def everyPlan (n : ℕ) (f : Bool → ℕ → Bool) : Bool := 0 < n && (([false, true] ×ˢ List.range n).map fun q => Task.spawn (fun _ => f q.1 q.2) .dedicated).all (·.get)
theorem everyPlan_ok {n f} (e : everyPlan n f) : 0 < n ∧ ∀ s, ∀ d < n, f s d := by simpa [everyPlan, Task.spawn] using e

namespace Plans
variable (S : Programs) (H : Plans) (certs : List TailCert) (batch : Bool) (D : Bool → ℕ → Draft)
def seen (x : Swift) : Bool := let ms := moves S batch false; let view := H.viewOf batch; let qs := queried ms; let ds := drawn ms
  Found.solves (S.cfg batch) ms x view.solve ⟨[dom, givenZ] ++ (S.lent batch).map (·.1) ++ (S.part batch).book.base ++ ds ++ (if batch then givenAns :: (qs.filter (·.2.1 = given)).map (·.1) else []) ++
      view.items.filterMap fun | .value id => some id | _ => none, view.parts qs⟩ ∧ view.roomy qs (givenZ :: ds) ds fun f => if f = given then H.spare else if f = copy then H.opens * H.serves else 0
def fast (more : Swift → Bool) : Bool := everyPlan S.batch.rules.length fun second d =>
  (D second d).check (S.cfg batch) (D false d) second certs (H.owed S batch d) H.slots H.size (start S batch second) fun b =>
    (¬second → b.look.covered S batch (H.viewOf batch) ∧ (d = 0 → H.seen S batch b.x ∧ more b.x)) ∧
    (¬batch → let t := S.offline second; b.made[t.ans]? = some (S.answering t.z))
def sane : Bool := 0 < S.tail ∧ 2 ≤ H.slots ∧ S.tail * S.rows ≤ H.size ∧ (∀ i ∈ [tail₀, tail₁, copyVal], i ∉ (S.start false).ids) ∧
  S.once.rules.length = S.batch.rules.length ∧ [.rows given 0 S.rows S.tail, .rows copy 0 S.rows S.tail] ⊆ H.viewOnce.items ∧
  ((givenAns, given, givenZ) ∈ H.viewOnce.answers ∧ H.padded S) ∧ asked (S.online false) given ≤ H.opens
/-- **The fast check of the honest side.** -/
def swift (D : Bool → Bool → ℕ → Draft) (more : Swift → Bool) : Bool :=
  H.sane S ∧ H.fast S certs false (D false) (fun _ => true) ∧ H.fast S certs true (D true) fun x => H.view.maskedBySteps (S.cfg true) x.ends S.maskShape ∧ more x
variable {S H certs} {tails : Tails} {D : Bool → Bool → ℕ → Draft} {more}
theorem swift_ok (e : H.swift S certs D more) (plans : ∀ b s, ∀ d < S.batch.rules.length, H.plan b s d = (D b s d).plan (S.cfg b) (start S b s))
    (hopes : ∀ b d, (tails b).getD d [] = (D b false d).tails) : H.accepts S ∧ H.tailed S certs tails ∧ ∃ x, x.Ok (S.last true (S.online false)) ∧ more x := by
  obtain ⟨sane, e⟩ := of_decide_eq_true e
  have key b more (e : H.fast S certs b (D b) more) := And.imp_right (fun a s d lt => Draft.check_ok (D := (D b · d)) (h := start S b) (a s d lt) (S.start_ok b).sides) (everyPlan_ok e)
  have view b more (e : H.fast S certs b (D b) more) : ∃ x, x.Ok (S.last b (moves S b false)) ∧ H.seen S b x ∧ more x := by
    obtain ⟨-, -, g, x, -, -, r, k, t⟩ := (key b more e).2 false 0 (key b more e).1
    exact ⟨_, by rw [Programs.last, show run _ (moves S b false) (S.start b) = _ from r]; exact k.x, ((of_decide_eq_true t).1 nofun).2 rfl⟩
  have each b : ∃ more, H.fast S certs b (D b) more := by cases b; exacts [⟨_, e.1⟩, ⟨_, e.2⟩]
  obtain ⟨x, k, -, y⟩ := view _ _ e.2
  replace k : x.Ok (S.last true (S.online false)) := k
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := of_decide_eq_true sane
  refine ⟨decide_eq_true ⟨h1, h2, h3, h4, h5, h6, h7, h8, View.masked_of (by simpa only [View.maskedBySteps, k.ends] using (of_decide_eq_true y).1), fun b => (each b).elim fun more e => ⟨?_, fun d lt s => ?_⟩⟩,
    decide_eq_true fun b d lt => (each b).elim fun more e => by simpa only [plans b _ d lt, hopes] using ((key b more e).2 false d lt).2.1, x, k, (of_decide_eq_true y).2⟩
  · obtain ⟨x, k, y, -⟩ := view b more e
    exact decide_eq_true ((of_decide_eq_true y).imp (.inl <| Found.solves_ok k ·) of_decide_eq_true)
  · obtain ⟨a, -, g, x, r, c, -, k, t⟩ := (key b more e).2 s d lt
    simp only [last, plans b _ d lt, r, Option.any_some, decide_eq_true_eq, ← k.look, ← k.made] at t ⊢
    exact ⟨a.1, a.2, c, fun n => .inl (Look.covered_ok (t.1 n).1), t.2⟩
end Plans

/-- The check on trees without salt, from the last state. -/
def Plans.shutAt (S : Programs) (H : Plans) (k : ℕ) (x : Swift) : Bool := let ms := S.online false; let made := sorted (·.1) (madeIn ms); let ds := setOf (drawn ms)
  let a := sorted (·.2.1) H.view.answers; let b := sorted (·.2.1) (queried ms); let oracles := setOf x.oracles; let cards := S.cards.toArray
  let good := sorted Item.word (H.view.items.filter fun | .rows f _ cnt T => pointsBy H.view a b f + 2 ≤ reachBy H.view a f T ∧ T * cnt ≤ H.size | _ => false)
  apart ((commits ms).map (·.1)) ∧ ∀ q ∈ (commits ms).zipIdx, let (f, n, rows) := q.1; let c := Programs.parts { S with cards := [cards.getD q.2 0] } 0; let own := a.getD f []
    0 < c → oracles.contains f ∧ x.fixed[f]? = some [n - 1, rows - 1] ∧ n ≤ 2 ^ 31 ∧
      Plans.veils { H with view := { H.view with answers := own } } ((own.map (·.2.2)).filter ds.contains) (own.flatMap fun u => made.getD u.2.2 []) (good.getD f []) k c f rows
theorem Plans.veils_own {H : Plans} {ds made good k c f rows} (e : let own := H.view.answers.filter (·.2.1 = f)
    Plans.veils { H with view := { H.view with answers := own } } ((own.map (·.2.2)).filter (setOf ds).contains) (own.flatMap fun u => made.filter (·.1 = u.2.2)) (good.filter (Item.word · = f)) k c f rows) : H.veils ds made good k c f rows := by
  have any {P : Item → Bool} (h : (good.filter (Item.word · = f)).any P) : good.any P := let ⟨i, m, h⟩ := List.any_eq_true.1 h; List.any_eq_true.2 ⟨i, List.mem_of_mem_filter m, h⟩
  have own {a} (m : a ∈ H.view.answers) (g : a.2.1 = f) : a ∈ H.view.answers.filter (·.2.1 = f) := List.mem_filter.2 ⟨m, decide_eq_true g⟩
  obtain ⟨h1, h2⟩ := of_decide_eq_true e
  refine decide_eq_true ⟨fun a m g => (h1 a (own m g) g).imp (fun h => mem_setOf.1 (List.mem_filter.1 h).2) fun h u n w => h u (List.mem_flatMap.2 ⟨a, own m g, List.mem_filter.2 ⟨n, decide_eq_true w⟩⟩) w, ?_⟩
  split_ifs at h2 ⊢
  exacts [⟨h2.1, h2.2.1, fun a b u v => any (h2.2.2 a b u v)⟩, ⟨h2.1, h2.2.1, h2.2.2.1, by simpa using h2.2.2.2.1, any h2.2.2.2.2⟩]
theorem Plans.shutAt_by {S : Programs} {H : Plans} {k x z} (e : H.shutAt S k x) (ok : x.Ok z) : H.shutBy S z k := by
  simp only [shutAt, pointsBy_eq, reachBy_eq, sorted_at, decide_eq_true_eq, mem_setOf] at e
  refine decide_eq_true (e.imp apart_ok fun h q a b => ?_)
  have c : Programs.parts { S with cards := [S.cards.toArray.getD q.2 0] } 0 = S.parts q.2 := by simp [Programs.parts]
  have := h q a
  rw [c] at this
  exact (this b).imp (ok.oracles ▸ id) (.imp (fun c => mem_of_lookup ((ok.fixed _).symm.trans c)) (.imp_right veils_own))

def abreast (f g : Unit → Bool) : Bool := ([f, g].map (Task.spawn · .dedicated)).all (·.get)
theorem abreast_eq (f g) : abreast f g = (f () && g ()) := by simp [abreast, Task.spawn]
namespace PairPlans
variable (S : Pair) (H : PairPlans) (certs : List TailCert)
def idle : Draft := { cues := [.act (.next false 0), .act (.next false 0), .act (.next false 0), .act (.know true .seal)] }
def seen (x : Swift) : Bool := let ms := S.online false; let qs := queried ms; let ds := S.begin.shown ++ drawn ms
  Found.solves S.config ms x H.view.solve ⟨ds ++ (qs.filter (·.2.1 ∈ S.begin.oracles)).map (·.1) ++ H.view.items.filterMap fun | .value id => some id | _ => none,
    H.view.parts qs⟩ ∧ H.view.roomy qs ds ds fun _ => 0
/-- **The fast check of the honest side**, with the one-time drafts by side. -/
def swift (once : Bool → Bool → ℕ → Draft) (D : Bool → ℕ → Draft) (k : ℕ) : Bool :=
  abreast (fun _ => ∀ g, (H.side S g).swift (S.side g) certs (fun b s d => if b then idle else once g s d) fun _ => true) fun _ => (S.once.rules.length = S.batch.rules.length ∧
    (∀ f ∈ S.begin.oracles, asked (S.online false) f ≤ H.opens) ∧ S.verdicts ≤ 2 ^ 127 ∧ S.told ∈ S.batch.own.map (·.1)) ∧
  everyPlan S.batch.rules.length fun second d => (D second d).check S.config (D false d) second certs (H.owed S.toPrograms true d) H.slots H.size (begin S second) fun b =>
    let z := b.x.ends; let c := H.pin second
    (∀ i ∈ S.told :: S.index.made.map Prod.fst, i ∉ ids (D second d).maskBody) ∧ (c.1.pins S.told ∧ c.1.pending = [] ∧ (∀ k ∈ names c.1.terms, k.1 < z.now) ∧ reduces z.now (z.checks.filter (!·.shared S.config)) c.1 c.2) ∧
    (¬second → b.look.covered S.toPrograms true H.view ∧ (d = 0 → H.seen S b.x ∧ H.view.maskedBySteps S.config z S.maskShape ∧ H.shutAt S.toPrograms k b.x))
variable {S H certs} {tails : PairTails} {once D k}
theorem swift_ok (e : H.swift S certs once D k) (first : ∀ g s d, (H.side S g).plan false s d = (once g s d).plan ((S.side g).cfg false) (Plans.start (S.side g) false s))
    (plans : ∀ s d, H.plan true s d = (D s d).plan S.config (begin S s)) (hopes₀ : ∀ g d, (tails.side g false).getD d [] = (once g false d).tails)
    (hopes : ∀ d, (tails.tails true).getD d [] = (D false d).tails) : H.passes S ∧ H.hopeful S certs tails ∧ H.shut S k := by
  obtain ⟨sides, ⟨h1, h2, h3, h4⟩, e⟩ := (Bool.and_eq_true_iff.1 ((abreast_eq ..).symm.trans e)).imp of_decide_eq_true of_decide_eq_true
  replace sides g := Plans.swift_ok (tails := tails.side g) (sides g) (fun b s d lt => by
    cases b; · exact first g s d
    exact (List.getD_replicate _ (by simpa [Pair.side, Programs.alone] using lt)).trans rfl) fun b d => by cases b; exacts [hopes₀ g d, rfl]
  obtain ⟨pos, key⟩ := And.imp_right (fun a s d lt => Draft.check_ok (D := (D · d)) (h := begin S) (a s d lt) (by simp +contextual [begin, Pair.begin, Programs.start, Props.ids])) (everyPlan_ok e)
  have last {s} {g : Mind} (r : run S.config (begin S s).left (begin S s).z = some g.z) : S.final s = g.z := by rw [Pair.final, show run _ (S.online s) S.begin = _ from r]; rfl
  obtain ⟨-, -, g, x, -, -, r, ok, t⟩ := key false 0 pos
  obtain ⟨seen, masked, shut⟩ := ((of_decide_eq_true t).2.2 nofun).2 rfl
  replace ok := last r ▸ ok.x
  refine ⟨decide_eq_true ⟨fun g => (sides g).1, h1, h2, View.masked_of (by simpa only [View.maskedBySteps, ok.ends] using masked), ⟨h3, h4, fun s => ?_⟩,
    decide_eq_true ((of_decide_eq_true seen).imp (.inl <| Found.solves_ok ok ·) of_decide_eq_true), fun d lt => ⟨?_, fun s => ?_⟩⟩,
    decide_eq_true ⟨fun g => (sides g).2.1, fun d lt => by simpa only [plans, hopes] using (key false d lt).2.1⟩, Plans.shutAt_by shut ok⟩
  · obtain ⟨-, -, g, x, -, -, r, k, t⟩ := key s 0 pos
    have := (of_decide_eq_true t).2.1.imp_right (And.imp_right (And.imp_right entails_of))
    simpa only [last r, k.x.ends] using this
  · obtain ⟨-, -, g, x, -, -, -, -, t⟩ := key false d lt
    exact plans false d ▸ (of_decide_eq_true t).1
  · obtain ⟨a, -, g, x, r, c, -, k, t⟩ := key s d lt
    simp only [final, plans, r, Option.any_some, decide_eq_true_eq, ← k.look] at t ⊢
    exact ⟨a.1, a.2, c, fun n => .inl (Look.covered_ok (t.2.2 n).1)⟩
/-- The links ask for their own plans only. -/
def linked (S : Pair) (H : PairPlans) (L : PairLinks) (certs : List TailCert) (once : Bool → Bool → ℕ → Draft) : Bool := ∀ g : Bool,
  ((H.atLink S L).side S.atLink g).swift (S.atLink.side g) certs (fun b s d => if b then idle else once g s d) (fun _ => true) ∧
  asked ((S.side g).link false).moves given ≤ L.opens ∧ ∀ q ∈ (if g then L.guard else L.model).view.answers, q.2.1 = given → q.1 = givenAns
theorem linked_ok {L tails'} (e : linked S H L certs once) (yes : H.passes S) (ok : H.hopeful S certs tails) (same : tails'.tails true = tails.tails true)
    (first : ∀ g s d, ((H.atLink S L).side S.atLink g).plan false s d = (once g s d).plan ((S.atLink.side g).cfg false) (Plans.start (S.atLink.side g) false s))
    (hopes₀ : ∀ g d, (tails'.side g false).getD d [] = (once g false d).tails) : L.passes S H ∧ (H.atLink S L).hopeful S.atLink certs tails' := by
  replace e := of_decide_eq_true e
  have sides g := Plans.swift_ok (tails := tails'.side g) (e g).1 (fun b s d lt => by
    cases b; · exact first g s d
    exact (List.getD_replicate _ (by simpa [Pair.side, Programs.alone] using lt)).trans rfl) fun b d => by cases b; exacts [hopes₀ g d, rfl]
  obtain ⟨-, a, b⟩ := of_decide_eq_true yes
  exact ⟨decide_eq_true ⟨decide_eq_true ⟨fun g => (sides g).1, (List.length_map _).trans a, b⟩, fun g => (e g).2⟩, decide_eq_true ⟨fun g => (sides g).2.1, same ▸ (of_decide_eq_true ok).2⟩⟩
end PairPlans
end KL
