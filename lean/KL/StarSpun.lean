-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/StarSpun.lean: systems with a string, roots, bonds and twins as parts of KL/Star; its premises hold. -/
import KL.StarTop
import KL.RideLinkKit
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
noncomputable section
open scoped ENNReal Classical
namespace FlashProve.Compiler.Star
variable {Report : Type}
/-- Other secrets for the simulator's provers. -/
abbrev Node.blanked (A : Node Report) (b : A.Secrets) : Node Report := { A with honest := { A.honest with blank := b } }
abbrev blanked (S : Star Report) (z : S.Secrets) : Star Report := { S with node i := (S.node i).blanked (z.x i) }
abbrev standing (S : Star Report) (z : S.Secrets) : (S.blanked z).Secrets := { z with }
def Program.Asks {I A B} (P : Program I A B) (start turn : ℕ) : Prop := P.start.QueryBound start ∧ ∀ σ, (∀ m r a, (P.batch σ m r a).QueryBound turn) ∧ ∀ t a b, (P.part σ t a b).QueryBound 0
end FlashProve.Compiler.Star
namespace KL
open Finset Function FlashProve FlashProve.Compiler FlashProve.Compiler.Ride VerifiableInference Counted
variable {p : ℕ} [Big p]
def Spun.node (S : Spun p) (H : PairPlans) (W : S.Witnesses) (L : PairLinks) (first : S.Mode) (budget : LinkBudget) : Star.Node ℕ := let trees := max S.forest S.atLink.forest
  ⟨S.dressedTypes H, _, _, S.Secrets, _, S.firstAt H, S.dressed H W first trees, S.later H W L first trees, budget, fun x batch => let corrupted := batch.members.zipIdx.filter (·.1.2)
    ((corrupted.map fun member => decide (S.relation x.1 batch.mode member.1.1.prompt member.1.1.output), corrupted.map (·.2)), S.reports W x batch.mode (batch.members.map (·.1))), W.admits⟩
theorem CpEnds.always {α : Type} {G : Ground p} {cfg ω rand Q keeps layout} {result : _ → _ → α} {as ms z σ ρ} (e : CpEnds G cfg ω rand Q as ms z σ ρ) : ∀ i j k found,
    ((prover cfg G ω rand result keeps as ms z σ ρ).dress layout i j k found).Always fun r => ∃ z σ ρ, Q z σ ρ ∧ r.1 = result (visible z σ) ρ := by
  induction as generalizing ms z σ ρ with
  | nil => exact fun _ _ _ _ => ⟨z, σ, ρ, e, rfl⟩
  | cons a as ih =>
    intro i j k found
    cases a
    case next =>
      rcases ms with _ | ⟨m, ms⟩; · exact ih e ..
      cases m
      case draw =>
        unfold prover; dsimp only; unfold Iop.Prover.dress; dsimp only
        split <;> cases layout.cells j
        exacts [fun _ _ => ih (e _) .., fun _ _ => ih (e _) .., fun _ _ _ => ih (e _) .., fun _ _ _ => ih (e _) ..]
      all_goals exact ih (e []) ..
    all_goals exact ih e ..
/-- The tree opens to this word. -/
def Shows (side : Star.Side) (w : ℕ × Iop.Size × (ℕ → Bytes)) : Prop := ∀ place < w.2.1.symbols, w.2.2 place = ((side.tree.opening [place]).drop 32).take w.2.1.symbolLength
theorem System.shows {S : System p} {H W} (yes : S.accepts) (plans : H.accepts S.toPrograms) (one : S.OneSetting) (total : S.Total H W) (w drawn) {A} {part : Committed ℕ A} {q : part.Prover} {s σ} {layout : Bool → _} (h name) (full : Salts.Full σ 32)
    (form : part.copies = 1 ∧ part.copy.2 = Iop.Size.tree ⟨(S.codeAt true).n, 16 * S.rows⟩ (.salted 2 false, false) ∧ (q.copy s 1 = fun i => ([], column S.rows (S.wordOf (S.tailOf H drawn 1) w.1) i)) ∧
      ∀ root point second, (q.attempts s root point second).2 = .answer [dom] [0] false ((S.attemptOnce H W false w drawn second point).dress (layout second) 0 0 0 true)) :
    let side := (Star.sideOf ((part.salted.release s (q.salted σ)).evaluate h)).evaluate h
    Shows side (name, ⟨(S.codeAt true).n, 16 * S.rows⟩, column S.rows (S.wordOf (S.tailOf H drawn 1) w.1)) ∧ S.CpIndex w (S.tailOf H drawn 1) side.data.1 := by
  obtain ⟨a, b, c, d⟩ := form
  simp only [Star.sideOf, evaluate_bind, evaluate_pure, Star.release_tree h part.salted a]
  refine ⟨fun place lt => ?_, ?_⟩
  · have long := (S.salted_word yes 2 (S.wordOf (S.tailOf H drawn 1) w.1)).2.2.2.2.2 place lt
    have salt : (σ (1, 1, place)).length = 32 := (full _).trans (by simp [zeroSalts, littleEndian])
    have plain {n l r} : ¬TreeShape.InFours ⟨n, l, r, false⟩ := fun c => Bool.false_ne_true c.1
    simp only [Committed.Prover.salted, b, c, TreeShape.build, Iop.Size.tree, plain, if_false, evaluate_bind, evaluate_pure, List.head?_cons, Option.map_some, Option.getD_some, List.flatMap_singleton, TreeShape.salted, LeafRule.saltLength]
    rw [List.take_of_length_le salt.le, List.append_assoc, List.drop_left' salt]; exact (List.take_left' long).symm
  have all root point second t trees : S.CpIndex w (S.tailOf H drawn 1) ((((q.salted σ).attempts s root point second).2.run t trees []).evaluate h).2.1.1 := by
    refine Strategy.Always.run (property := fun r : (Bytes × (ℕ → Bytes)) × Bool => S.CpIndex w (S.tailOf H drawn 1) r.1.1) h ((Strategy.always_salted ..).2 ?_) ..
    rw [d]
    exact Iop.Proof.always_mono (fun r ⟨_, _, _, k, e⟩ => e ▸ k.2) _ ((System.cp_ends_once (w := w) yes plans one total drawn point second).always ..)
  simp only [Committed.release, Attempts.write, evaluate_bind, evaluate_pure]
  split <;> simp only [evaluate_bind, evaluate_pure] <;> exact all ..
theorem mem_dressed {L} : ∀ {ms : List (Iop.Move ℕ)} {i j k m}, m ∈ Iop.Proof.dressMoves L ms i j k → match m with
    | .answer names places _ found => .answer names places found ∈ ms | .work bits => ∃ j, bits = L.work j | _ => True
  | x :: ms, i, j, k, m, u => by
    have ih {i j k} (u : m ∈ Iop.Proof.dressMoves L ms i j k) : match (generalizing := false) m with | .answer names places _ found => .answer names places found ∈ x :: ms | .work bits => ∃ j, bits = L.work j | _ => True := by
      have := mem_dressed u; cases m <;> first | exact .tail _ this | exact this
    cases x <;> simp only [Iop.Proof.dressMoves, List.mem_cons, List.mem_append] at u
    case toss =>
      obtain u | rfl | u := u
      · split at u; · cases u
        cases List.mem_singleton.1 u; exact ⟨_, rfl⟩
      · cases L.cells j <;> trivial
      · exact ih u
    all_goals obtain rfl | u := u; exacts [by first | trivial | exact .head _, ih u]
namespace Ridden
variable {Secrets Both : Type} (D : Ridden p Secrets Both)
/-- The root alone. -/
def stock (blank : Secrets) : Star.Stock := ⟨ℕ, D.A.Weights, Secrets, D.A.Drawn D.plans, D.rider.part, D.rider.draw, D.B.forest, 2 ^ 35, D.rider.committer, blank⟩
def copyAt (c : Bool) : ℕ × Iop.Size := bif c then (guardWord, ⟨(D.B.guard.codeAt true).n, 16 * D.B.guard.rows⟩) else (given, ⟨(D.B.codeAt true).n, 16 * D.B.rows⟩)
abbrev words (z : Secrets × Both × D.A.Drawn D.plans) (s) := (D.B.at (D.rider.pick s)).copies D.H ((D.W z.1).load _ (D.mix z.1)) (D.join z.2.1 z.2.2)
/-- The batch alone. -/
def bond (some : Secrets × Both) : Star.Bond where
  Name := ℕ
  Data := Secrets × Both × D.A.Drawn D.plans
  Tape := D.B.Reel D.H
  Outcome := System.Outcome p
  data := ⟨some.1, some.2, fun _ _ => 0⟩
  front := D.front
  copy c := ((D.copyAt c).1, (D.copyAt c).2.tree (.salted 2 false, false))
  configuration := D.B.describe D.mode
  label := "batch"
  head := []
  text := D.rider.text
  trees := D.B.forest
  leaves := 2 ^ 35
  masks z := D.rider.masks z.1
  attempts z t s := D.rider.attempts z.1 (z.2.1, fun _ => []) z.2.2 t (D.rider.pick s)
  word z s c := ((D.words z s).map (·.2.2)).getD c.toNat fun _ => []
  asked τ c := (D.B.online false).flatMap fun
    | .query _ f M s i _ => if f = (D.copyAt c).1 then [(placesOf ((D.B.toss true τ).leaves M) (s.top + 1) (i.top + 1)).filter (· < (D.copyAt c).2.symbols)] else [] | _ => []
/-- The same at one secret. -/
def only (x : Secrets) : Ridden p Unit Both := { D with once _ := D.once x, root _ := D.root x, W _ := D.W x, mix _ := D.mix x }
variable {D} {Shared : Secrets → List Bytes → Both → ℕ × Iop.Size × (ℕ → Bytes) → Bytes → Prop} {certs tails ε moves asks}
theorem Fits.only {V} (f : D.Fits Shared V certs tails ε moves asks) (x) : (D.only x).Fits (fun _ => Shared x) V certs tails ε moves asks :=
  ⟨f.passes, fun _ => f.meets x, ⟨f.side.1, f.side.2.1, f.side.2.2.1, fun _ => f.side.2.2.2.1 x, f.side.2.2.2.2⟩, fun _ => f.drops x, f.sizes, fun _ => f.shares x⟩
variable (D Shared certs tails ε moves asks) in
def Each : Prop := ∀ x, ∃ V, (D.only x).Fits (fun _ => Shared x) V certs tails ε moves asks
theorem mem_asked {some τ c place} : place ∈ ((D.bond some).asked τ c).flatten ↔ place ∈ D.B.openedOf τ (D.copyAt c).1 ∧ place < (D.copyAt c).2.symbols := by
  simp only [bond, Guarded.openedOf, List.mem_toFinset]
  generalize (D.B.toss true τ).leaves = π
  induction D.B.online false with
  | nil => simp
  | cons m ms ih =>
    simp only [List.flatMap_cons, List.flatten_append, List.mem_append, ih, or_and_right]
    refine or_congr_left ?_
    cases m <;> (try dsimp only) <;> (try split) <;> simp [placesOf]
variable (f : D.Each Shared certs tails ε moves asks)
include f
def stockGood (blank) : (D.stock blank).Good (D.plans.opens * D.plans.serves) ε ⟨2 * moves + 1, 4 * moves + 2, moves, 1, asks, 0⟩ :=
  have yes : D.A.accepts := let ⟨_, f⟩ := f blank; f.side.1
  have sizes : spokenIn (D.A.offline false).moves ≤ D.B.widest ∧ 2 * D.B.widest ≤ moves ∧ D.A.proverSizes.start ≤ asks := let ⟨_, f⟩ := f blank; ⟨f.sizes.1, f.sizes.2.1, f.sizes.2.2.1⟩
  have dressed x d c : Iop.Proof.Dressed D.layout c ((D.rider.committer x d).held [] c) (Iop.Scheme.Prover.held (scheme := D.A.renamed D.name)
      ⟨D.root x, D.A.tailOf D.plans d 0, fun _ _ => D.word x d, fun _ => D.A.attemptOnce D.plans (D.once x) false (D.root x) d⟩ [] c.point) := let ⟨_, f⟩ := f x; dressed f () d [] c
  { draw _ := trivial
    plain := ⟨nofun, nofun, rfl, rfl⟩
    table := ⟨Nat.le_add_left _ _, show 2 ≤ 2 ^ 35 by norm_num, (D.A.sizes yes).1, (D.A.sizes yes true).1⟩
    small x d c := have k := D.A.named_small D.plans (D.once x) D.name _ _ _ yes (D.root x) d [] c (show _ ≤ moves by omega)
      ⟨k.1, k.2.1, k.2.2.1, k.2.2.2.2.2 1 le_rfl le_rfl, _, shapes_fit (sizes.1.trans ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))) (Programs.runs yes false).1, (D.A.once_follows _ _ yes _ d false _).sends⟩
    even x d _ _ _ := (D.A.once_follows _ _ yes _ d ..).even (cards := fun _ => 0)
    asks x d σ := have k := Counted.mono (Spun.few_release D.rider.part.salted (small_salted (D.A.sizes yes).1) (small_salted (D.A.sizes yes true).1) ⟨rfl, rfl, rfl, rfl⟩ [] ((D.rider.committer x d).salted σ)
        fun _ point => ⟨Spun.runs_once _ _ _ yes _ _ point false _, Spun.runs_once _ _ _ yes _ _ point true _⟩) (fun _ => id) sizes.2.2
      ⟨Counted.mono k (fun _ _ => trivial) le_rfl, Counted.step k (fun _ u => Counted.step (a := 2) (P := Any) (Counted.step (u 1) (fun _ _ => done trivial) le_rfl) (fun _ _ => done trivial) (by simp)) (Nat.le_add_right ..)⟩
    offline c := (D.A.simulateOnce D.plans.viewOnce D.plans.size (c.point, c.tosses)).map fun l => Iop.Proof.dressOffline D.layout c (l.headD ⟨[], [], [], [], fun _ _ => []⟩)
    hides x c places few := by
      obtain ⟨_, f⟩ := f x
      obtain ⟨sim, e, k⟩ := System.once_view (D.once x) yes f.side.2.1 (D.root x) (f.side.2.2.2.1 () _).1 D.name [] (c.point, c.tosses) (Rider.only places) fun n => by
        unfold Rider.only; split; exacts [by simp, few]
      erw [e, PMF.map_comp, PMF.map_comp]
      refine dominated_seeds ((PMF.map_id _).trans (law_uniform (D.A.Drawn D.plans))) fun t kept => ?_
      erw [(dressed x t c).offline]
      exact congrArg (Iop.Proof.dressOffline _ c) (k t ((congrArg (·.2) ((dressed x t c).play _).2.1).symm.trans kept))
    salted x d c _ := (congrFun (Iop.Proof.leaves_alike ((dressed x d c).play _)).1 _).trans (Option.bind_eq_none_iff.2 fun _ _ => rfl)
    drops x c := let ⟨_, f⟩ := f x; Iop.Proof.tsum_at (law_uniform (D.A.Drawn D.plans)) (fun d => (dressed x d c).dropped) (f.drops () c.point) }
theorem made (blank x h) : ∀ b ∈ (((D.stock blank).make x).run h).support, Shows b.2.2 (D.name, ⟨(D.A.codeAt true).n, 16 * D.A.rows⟩, D.word x b.1) ∧ D.A.CpIndex (D.root x) (D.A.tailOf D.plans b.1 1) b.2.2.data.1 := fun b m => by
  obtain ⟨_, f⟩ := f x
  obtain ⟨d, u, v⟩ := mem_bind m; obtain ⟨a, w, rfl⟩ := mem_map_run v
  rw [Ride.run_step, PMF.mem_support_pure_iff] at w
  simp only [w, Star.Stock.release, evaluate_bind, evaluate_pure]
  exact System.shows f.side.1 f.side.2.1 f.side.2.2.1 (f.side.2.2.2.1 ()) _ _ h _ (salts_full (x := D.rider.draw) (fun _ => trivial) u) ⟨rfl, rfl, rfl, fun _ _ _ => rfl⟩
omit f in
theorem played (some τ s side z t) : let play := (D.tries z.1 z.2.1 z.2.2 t (D.rider.pick s) (side false).data.1 (side true).data.1 false).play τ (D.words z s) [] []
    ((D.bond some).play τ s side z t).Alike ⟨[] ++ Iop.Proof.dressMoves (D.B.batchLayout false) play.moves 0 0 0, (play.result, play.kept), Iop.Proof.dressSent (D.B.batchLayout false) play.sent 0⟩ :=
  Iop.Proof.Bares.self.play τ (first := []) rfl (.inr fun _ => Iop.Proof.look_cons rfl fun _ => Iop.Proof.look_cons rfl fun _ => rfl)
def bondGood (some) {guess} (small : D.B.guess D.H ≤ guess) (light : D.B.toils false 32) : (D.bond some).Good guess moves asks :=
  have yes : D.B.passes ∧ D.H.passes D.B.toPair := let ⟨_, f⟩ := f some.1; ⟨f.passes.1, f.passes.2.1⟩
  have kept {τ s side z t} (k : (D.bond some).Kept τ s side z t) := (congrArg Prod.snd (played some τ s side z t).2.1).symm.trans k
  { copies := ⟨show given ≠ guardWord by decide, fun _ => nofun, Nat.le_add_left _ _, show 2 ≤ 2 ^ 35 by norm_num⟩
    label := show Ride.Fit "batch" ∧ "batch" ∉ innerLabels by simp [Ride.Fit, innerLabels]; decide
    neat := have long := D.B.lengths.2.2
      ⟨_, shapes_fit' (long.trans ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))) (Option.isSome_of_eq_some (Pair.ran yes.1 false).1), fun z t s a b => by
        obtain ⟨_, f⟩ := f z.1
        exact ((D.B.at (D.rider.pick s)).both_follows D.H ((D.W z.1).at _ (D.mix z.1)) yes.1 D.mode _ _ t _ a.1 b.1 false).neat (fun j => (D.B.work_le _ j).1) (fun _ => rfl) ((D.B.at s).trees_begin yes.1 rfl rfl) (by simp) ((Nat.mul_le_mul_left 2 long).trans f.sizes.2.1) f.sizes.2.2.2.1⟩
    within _ _ _ m := (mem_asked.1 m).2
    opened τ s side z t k move m := by
      obtain ⟨_, f⟩ := f z.1
      rw [(played some τ s side z t).1] at m
      replace m := mem_dressed m
      cases move
      case work => obtain ⟨j, rfl⟩ := m; exact (D.B.work_le _ j).2 _ (of_decide_eq_true light).2
      case answer names places _ found =>
        obtain ⟨_, -, core⟩ := Guarded.both_view (S := D.B.at (D.rider.pick s)) (W := (D.W z.1).at _ (D.mix z.1)) (x := (D.W z.1).load _ (D.mix z.1)) yes.1 yes.2 (Spun.Valid.branch_lt D.B D.H (D.W z.1) yes.2 (f.meets ()).1 _) τ D.mode (D.join z.2.1 z.2.2) [D.text]
          (side false).data.1 (side true).data.1 (fun g => (D.bond some).word z s (g != given)) (fun _ _ => ∅) (fun _ _ _ _ hi => of_decide_eq_true (List.all_eq_true.1 (of_decide_eq_true (of_decide_eq_true yes.2).2.2.2.2.2.1).2.2 _ hi))
          (List.forall_mem_cons.2 ⟨fun _ _ _ => rfl, List.forall_mem_singleton.2 fun _ _ _ => rfl⟩)
        obtain ⟨σ, -, moves, -, -, pub, -⟩ := core t (kept k)
        erw [moves, pub.moves fun i hi => if_pos hi] at m
        obtain ⟨q, u, v⟩ := List.mem_flatMap.1 m
        cases q <;> simp only [Move.seen, List.mem_singleton, List.not_mem_nil, reduceCtorEq, Iop.Move.answer.injEq] at v
        obtain ⟨rfl, rfl, -⟩ := v
        intro c e; obtain rfl := (List.mem_singleton.1 e).symm
        obtain ⟨-, -, a, b, -⟩ := pub.did _ u
        refine List.mem_flatMap.2 ⟨_, u, Eq.mpr (congrArg (_ ∈ ·) (if_pos rfl)) (List.mem_singleton.2 ?_)⟩
        rw [(pub.draws _ a).2]
        refine (List.filter_eq_self.2 fun x m => decide_eq_true ?_).symm
        obtain ⟨y, -, rfl⟩ := List.mem_map.1 (List.mem_dedup.1 m)
        refine (placeOf_lt (Nat.succ_pos _) _).trans_eq ?_
        cases c
        · exact (congrArg (·.headD 0 + 1) (fixed_unique pub.apart b (pub.first.2 (show (given, [(D.B.codeAt true).n - 1, D.B.rows - 1]) ∈ D.B.begin.fixed by simp [Pair.begin, Programs.start])))).trans (System.cp_sizes (Guarded.sides yes.1).1).2.2.1
        · exact (congrArg (·.headD 0 + 1) (fixed_unique pub.apart b (pub.first.2 List.mem_cons_self))).trans (System.cp_sizes (Guarded.sides yes.1).2).2.2.1
      all_goals trivial
    online τ s a b seen := let G := D.B.at (D.rider.pick s)
      ((G.simulateBoth D.H.view D.H.size D.mode τ [a, b] [seen false, seen true]).map fun z => (z.2.1, G.masksOf D.H D.mode D.text z.2.2)).map fun z => ([0, 0], Iop.Proof.dressMoves (D.B.batchLayout false) z.1 0 0 0, z.2)
    hides τ s side z := by
      obtain ⟨_, f⟩ := f z.1
      obtain ⟨total, valid, admits, rel, none⟩ := f.meets ()
      have seen c {x} a b : (D.bond some).seen τ s z c x = (D.bond some).word z s c x := if_pos (mem_asked.2 ⟨a, b⟩)
      obtain ⟨dom, shut⟩ := Guarded.alone (S := D.B.at (D.rider.pick s)) (H := D.H) (mode := D.mode) (text := D.text) (W := (D.W z.1).at _ (D.mix z.1)) (x := (D.W z.1).load _ (D.mix z.1)) yes.1 yes.2 (Spun.Valid.branch_lt D.B D.H (D.W z.1) yes.2 total _) τ (D.join z.2.1 z.2.2) (side false).data (side true).data
        (total.2.2.2 (D.rider.pick s) _ _ _ valid (.inl admits)).1 rel none ((D.bond some).seen τ s z false) ((D.bond some).seen τ s z true)
        (List.forall_mem_cons.2 ⟨fun _ a b => seen false a b, List.forall_mem_singleton.2 fun _ a b => seen true a b⟩)
      rw [Spun.Valid.entry_at D.B D.H (D.W z.1) yes.2 total] at dom shut
      have v t : (D.bond some).view τ s side z t = _ := congrArg (fun b => (([0, 0] : Bytes), b, D.rider.masks z.1 t)) (played some τ s side z t).1
      exact ⟨Iop.Proof.dominated_map _ dom (fun _ k => kept k) v, (Iop.Proof.unguessable_of (fun z : List (Iop.Move ℕ) × Bytes × Bytes × Bytes => (([0, 0] : Bytes), Iop.Proof.dressMoves (D.B.batchLayout false) z.1 0 0 0, z.2)) shut (fun _ k => kept k) v
        (fun t => (Iop.Proof.leaves_alike (played some τ s side z t)).1) fun t _ => (Iop.Proof.leaves_alike (played some τ s side z t)).2).more small⟩ }
theorem few_lists (some τ c) : #((D.bond some).lists τ c).flatten.toFinset ≤ D.H.opens := by
  obtain ⟨_, f⟩ := f some.1
  refine (card_le_card fun x m => (mem_asked (some := some).1 ?_).1).trans ((D.B.openedOf_le τ (D.copyAt c).1).trans ((of_decide_eq_true f.passes.2.1).2.2.1 _ (by cases c <;> simp [copyAt, Pair.begin, only])))
  obtain ⟨l, u, v⟩ := List.mem_flatten.1 (List.mem_toFinset.1 m)
  exact (List.mem_append.1 u).elim (fun u => List.mem_flatten.2 ⟨l, u, v⟩) fun u => by obtain ⟨y, u', rfl⟩ := List.mem_map.1 u; exact List.mem_singleton.1 v ▸ u'
theorem ready (some x s r d) {root : Star.Side} {node : Bool → Star.Side} {w} (own : Shows root (D.name, ⟨(D.A.codeAt true).n, 16 * D.A.rows⟩, D.word x d) ∧ D.A.CpIndex (D.root x) (D.A.tailOf D.plans d 1) root.data.1)
    (other : Shared x s r w (node D.front).data.1 ∧ Shows (node D.front) w) : let B := D.bond some; let side := B.order root node
    (∀ τ, B.Fits τ s side (x, r, d)) ∧ ∑' t, PMF.uniformOfFintype B.Tape t * (B.attempts (x, r, d) t s (side false).data (side true).data false).2.dropped ≤ ε := by
  intro B side
  obtain ⟨_, f⟩ := f x
  obtain ⟨yes, plans, one, ok, far, rare⟩ := f.passes; obtain ⟨total, valid, admits, -⟩ := f.meets ()
  obtain ⟨copies, indexed⟩ := f.shares () s r d _ _ _ other.1 own.2
  have both : (∀ c, Shows (side c) ((D.copyAt c).1, (D.copyAt c).2, B.word (x, r, d) s c)) ∧ (D.B.at (D.rider.pick s)).Indexed D.H ((D.W x).load _ (D.mix x)) (D.join r d) (side false).data.1 (side true).data.1 := by
    obtain ⟨a, b⟩ := List.cons.inj copies; replace b := (List.cons.inj b).1
    simp only [side, Star.Bond.order, Rider.order, show B.front = D.front from rfl, show (D.only x).rider.front = D.front from rfl, Bool.forall_bool] at a b indexed ⊢
    revert a b indexed other; cases D.front <;> intro other a b indexed
    exacts [⟨⟨Eq.mpr (congrArg (Shows _) a) other.2, Eq.mpr (congrArg (Shows _) b) own.1⟩, indexed⟩, ⟨⟨Eq.mpr (congrArg (Shows _) a) own.1, Eq.mpr (congrArg (Shows _) b) other.2⟩, indexed⟩]
  refine ⟨fun τ c place m => both.1 c place (mem_asked.1 m).2, ?_⟩
  have hd := Spun.Valid.branch_lt D.B D.H (D.W x) plans total (D.mix x).1
  have met := total.2.2.2 (D.rider.pick s) _ _ _ valid (.inl admits)
  have : (D.B.at (D.rider.pick s)).Fed := (one (D.rider.pick s)).2
  exact (tails.tails.mean true _ fun t => (Iop.Proof.dropped_dress (by rintro _ _ ⟨⟩; exact fun _ _ => Cell.place.inj) ..).trans_le ((CpEnds.dropped (Guarded.ends_at (S := D.B.at _) yes plans (one _).1 hd t false met both.2)).trans
    ((D.B.at _).hazard_at _ _ yes plans ok (one _).1 far hd met t both.2))).trans ((up_mono le_self_add).trans rare)
theorem few_made (second : effort (D.B.online true) ≤ asks) (some z o s side) : Few ((D.bond some).make z o s side) (2 * asks + 7) Any := by
  obtain ⟨_, f⟩ := f z.1; have v : effort (D.B.online false) ≤ asks := f.sizes.2.2.2.1
  have runs second : Runs ((D.bond some).tries z o s side second).2 (effort (D.B.online second)) := by
    refine (((D.B.at (D.rider.pick s)).both_follows D.H ((D.W z.1).at _ (D.mix z.1)) f.passes.1 D.mode _ _ o.1 _ _ _ second).runs' fun x => ?_).salted _
    rw [Nat.zero_add]; cases second <;> rfl
  exact Counted.step (Star.few_sealing ..) (fun _ _ => Counted.step (few_write (runs false) (runs true) ..) (fun _ _ => done trivial) (by omega)) (by omega)
end Ridden
namespace Spun
open _root_.KL.Guarded
variable {S : Spun p} {H : PairPlans} {W : S.Witnesses} {L : PairLinks} {first : S.Mode} {budget : LinkBudget}
theorem begins {y} (b : (S.node H W L first budget).Begins y) : (∃ m d, y = chainInput zeros "batch" (S.describe m ++ d)) ∨ ∃ l ∈ ["link", "link2", "weights", "safeguard", "sample", "sample2"], ∃ d, y = chainInput zeros l d := by
  obtain ⟨m, b | ⟨_, u, b⟩⟩ := b; · exact .inl ⟨m, b⟩
  rcases List.mem_pair.1 u with rfl | rfl <;> obtain ⟨_, b | ⟨-, b⟩⟩ | ⟨_, ⟨⟩, _, b | ⟨-, b⟩⟩ := b
  exacts [.inr ⟨"weights", by simp, _, b⟩, .inr ⟨"sample", by simp, _, b⟩, .inr ⟨"safeguard", by simp, _, b⟩, .inr ⟨"sample2", by simp, _, b⟩,
    .inr ⟨"link", by simp, _, b⟩, .inr ⟨"sample", by simp, _, b⟩, .inr ⟨"link2", by simp, _, b⟩, .inr ⟨"sample2", by simp, _, b⟩]
variable (yes : S.passes) (one : S.Settled) (plans : H.passes S.toPair) (total : S.Meets H W)
include yes one plans total
theorem shown (x h) : ∀ r ∈ (lawOf (S.node H W L first budget).honest.sample).support, let a := ((S.node H W L first budget).sides x r).evaluate h; ∀ c, ∃ w, S.Shares H W c x a.1 r.1 w (a.2 c).data.1 ∧ KL.Shows (a.2 c) w := fun r m => by
  have full : r.2.Full 32 := salts_full (x := CodeToy.uniform _) (fun _ => trivial) m
  simp only [Star.Node.sides, evaluate_bind, evaluate_pure]
  erw [release_at (P := S.firstAt H first) rfl]
  rintro (_ | _)
  · have k := System.shows (sides yes).1 (planSides plans).1 ⟨(one []).1.1.1, nofun⟩ total.1 x.1 r.1.1 (q := ((S.workers H W S.bareKinds id id).committers x r.1).model.dress S.spun.model) (s := (drawString S.index.pieces).evaluate h) h KL.given full ⟨rfl, rfl, rfl, fun _ _ _ => rfl⟩
    exact ⟨_, ⟨rfl, k.2⟩, k.1⟩
  · let s := (drawString S.index.pieces).evaluate h
    have k := System.shows (S := (S.at s).safe) (sides yes).2 (planSides plans).2 (one s).1.2 (total.2.1 s) (W.load s x).2 r.1.2 (q := (S.guardProver H W x r.1.2).dress S.guardLayout) (s := s) (σ := upper r.2) h guardWord
      (fun j => (full _).trans (by simp [zeroSalts])) ⟨rfl, rfl, rfl, fun _ _ _ => rfl⟩
    exact ⟨_, ⟨rfl, k.2⟩, k.1⟩
set_option maxHeartbeats 800000 in
theorem nodeGood {ζ guess asks wide serves} (small : 0 < S.slots) (links : L.passes S.toPair H) (rare : S.Seldom H W S.bareKinds id id first ζ) (rare' : S.atLink.Seldom (S.after H L) (W.atLink S) S.bareKinds id id first ζ)
    (shut : S.guess H ≤ guess) (few : S.toPair.batchEffort + S.atLink.toPair.sizes.start ≤ asks) (wider : H.opens ≤ wide ∧ wide * serves ≤ H.opens * H.serves) (room : budget.links * L.opens ≤ H.spare) :
    Nonempty ((S.node H W L first budget).Good ⟨wide, serves, H.spare, ζ, guess⟩ (sup S.toPair.sizes S.atLink.toPair.sizes) L.opens asks) := by
  obtain ⟨g, ⟨k⟩⟩ := givenLinks (D := Empty.elim) (V := nofun) (certs := nofun) (tails := nofun) (ε := 0) (moves := 0) first yes one plans total small links rare rare' shut few nofun ⟨nofun, nofun, nofun, nofun⟩ wider budget.links
  have eq : S.toPair.batchEffort = S.toPair.sizes.start + 37 * S.slots + effort (S.online false) + effort (S.online true) + S.index.counts.sum + 9 := rfl
  have side {a : Release ℕ} (u : ∀ c, Few (a.statement c) 2 Any) : Few (Star.sideOf a) 2 Any := Counted.step (u 1) (fun _ _ => done trivial) le_rfl
  refine ⟨⟨g.hides, g.form, k.hides, k.form, room, fun _ => ⟨⟨nofun, nofun, rfl, rfl⟩, _, rfl, ⟨nofun, nofun, rfl, rfl⟩, show guardWord ≠ KL.given by decide⟩, k.draw, fun m x r => ?_, k.even,
    ⟨g.one.2.2.trans (by omega), fun x r => ⟨⟨(g.turn x r).1, ?_⟩, (g.turn x r).2⟩⟩, k.turn, fun m x r f texts n _ kind => fresh_to (g.form.saltsOnline m x (S.renewBoth H r.1 f.1, r.2) texts n _ kind) (·.1) (fun _ => rfl) fun _ _ => rfl, fun x s c r m => ?_⟩⟩
  · exact g.even m x r
  · exact Counted.step (few_start first _ yes first x r) (fun _ u => Counted.step (side u.1) (fun _ _ => Counted.step (side u.2) (fun _ _ => Counted.step (S.few_string yes) (fun _ _ => done trivial) (by omega)) (by omega)) (by omega)) (by omega)
  have full : r.2.Full 32 := salts_full (x := CodeToy.uniform _) (fun _ => trivial) m
  exact List.forall_mem_cons.2 ⟨fun _ => (full _).trans (by simp [zeroSalts, littleEndian]), List.forall_mem_singleton.2 fun _ => (full _).trans (by simp [zeroSalts, littleEndian])⟩
theorem blankedGood {ζ guess asks wide serves} (small : 0 < S.slots) (links : L.passes S.toPair H) (rare : S.Seldom H W S.bareKinds id id first ζ) (rare' : S.atLink.Seldom (S.after H L) (W.atLink S) S.bareKinds id id first ζ)
    (shut : S.guess H ≤ guess) (few : S.toPair.batchEffort + S.atLink.toPair.sizes.start ≤ asks) (wider : H.opens ≤ wide ∧ wide * serves ≤ H.opens * H.serves) (room : budget.links * L.opens ≤ H.spare) (b : S.Secrets) :
    Nonempty (((S.node H W L first budget).blanked b).Good ⟨wide, serves, H.spare, ζ, guess⟩ (sup S.toPair.sizes S.atLink.toPair.sizes) L.opens asks) :=
  nodeGood (W := { W with model := { W.model with blank := b.1 }, blank := b.2 }) yes one plans total small links rare rare' shut few wider room
end Spun
theorem card_lists {k} (P : Fin k → Prop) [DecidablePred P] (l : Fin k → List (List ℕ)) (n : Fin k → ℕ) (few : ∀ e, #(l e).flatten.toFinset ≤ n e) :
    #((List.finRange k).flatMap fun e => if P e then l e else []).flatten.toFinset ≤ ∑ e with P e, n e := by
  refine (card_le_card fun x m => ?_).trans ((card_biUnion_le (t := fun e => (l e).flatten.toFinset)).trans (sum_le_sum fun e _ => few e))
  obtain ⟨a, u, v⟩ := List.mem_flatten.1 (List.mem_toFinset.1 m); obtain ⟨e, -, w⟩ := List.mem_flatMap.1 u
  split at w; swap; · cases w
  exact mem_biUnion.2 ⟨e, by simpa, List.mem_toFinset.2 (List.mem_flatten.2 ⟨a, w, v⟩)⟩
end KL
