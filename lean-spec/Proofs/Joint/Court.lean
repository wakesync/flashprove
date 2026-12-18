-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Joint.Each
import Proofs.JointJudge.Own

/-! An installation whose judges share nothing is the implementation's court over the hall of its sites. -/

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Proofs.Joint
open Statements Proofs.Prover Proofs.Sites HashCore.F128
open FlashProve.Compiler (Star.Side Star.Posted Star.Node Kits.Master Kits.outset)
open KL.Final (Chair HallBy FloorBy JoinedBy)
open VerifiableInference (RandomizedOracleAlgorithm)

theorem inOrder_restrict {α : Type} (draw : RandomizedAlgorithm α) (h) {n} : ∀ {m} {f : Fin m → Fin n}, f.Injective →
    ((inOrder fun _ : Fin n => draw).run h).map (· ∘ f) = (inOrder fun _ : Fin m => draw).run h
  | 0, _, _ => Eq.trans (congrArg (PMF.map · _) (funext fun _ => Subsingleton.elim ..)) (PMF.map_const ..)
  | m + 1, f, inj => by
    have ih := inOrder_restrict draw h (inj.comp (Fin.succ_injective _))
    rw [← JointJudge.inOrder_fresh h draw (f 0)]
    generalize (inOrder fun _ : Fin n => draw).run h = P at ih ⊢
    simp only [inOrder, RandomizedAlgorithm.run_bind, RandomizedAlgorithm.run_pure, ← ih, PMF.bind_map, PMF.map_bind, PMF.map_comp]
    refine Eq.trans (congrArg _ (funext fun s => congrArg (PMF.bind _) (funext fun a => congrArg PMF.pure (funext (Fin.cases ?_ fun i => ?_))))) (PMF.bind_comm ..)
    exacts [Function.update_self .., Function.update_of_ne (fun e => Fin.succ_ne_zero _ (inj e)) ..]

attribute [local irreducible] FlashProve.Compiler.withSalts drawSalts drawShared

variable {n : ℕ} (V : Installation n)

@[reducible] def sitesOnly : Installation V.coServices.commitments :=
  { V with judges := 0, judge := fun j => V.judge j.elim0, number := .refl _, judgeNumber := Fin.elim0, judgeLabelling := Fin.elim0 }

variable {V}

theorem sitesOnly_consistent (k : V.Consistent) : (sitesOnly V).Consistent :=
  ⟨k.1, k.2.1, fun j => let ⟨i, g, e⟩ := V.coServices.named j; ⟨.inl i, g, e⟩,
    fun | .inl i, g, .inl j, g', e => k.2.2.2 (.inl i) g (.inl j) g' (congrArg V.number e)⟩

@[reducible] def sitesSecrets (y : V.Secrets) : (sitesOnly V).Secrets :=
  ⟨y.coServices, y.masters, (·.elim0), (fun | c, .inl i, .inl j, g, e => y.coServices.tied c i j g e), fun _ j => j.elim0⟩

theorem sitesOnly_fit (fit : V.Fit {i | i.isLeft}) : (sitesOnly V).Fit .univ := by
  have left : ({i | i.isLeft} : Finset V.Server) = Finset.univ.map .inl := by ext (_ | _) <;> simp
  have mem (i) : (.inl i : V.Server) ∈ ({i | i.isLeft} : Finset V.Server) := by simp
  have sum (f : V.Server → ℕ) (f' : (sitesOnly V).Server → ℕ) (e : ∀ i, f' (.inl i) = f (.inl i)) :
      ∑ i : (Finset.univ : Finset (sitesOnly V).Server), f' i = ∑ i : ({i | i.isLeft} : Finset V.Server), f i := by
    rw [Finset.sum_coe_sort, Finset.sum_coe_sort, left]; simp [e]
  obtain ⟨few, ⟨copies, words⟩, ⟨ties, apart, roots⟩, members⟩ := fit
  refine ⟨by simpa [left] using few, ⟨(sum (fun i => (V.server i).bound.links + 1) (fun i => ((sitesOnly V).server i).bound.links + 1) fun _ => rfl).trans_le copies, ?_⟩,
    ⟨ties, fun e d m => ?_, roots⟩, members⟩
  · rintro ⟨i | j, _⟩
    swap; exact j.elim0
    refine ⟨(words ⟨_, mem i⟩).1, fun g => ((words ⟨_, mem i⟩).2 g).imp_right (le_trans (Nat.add_le_add_right (le_of_eq ?_) 2))⟩
    rw [Finset.sum_filter, Finset.sum_filter]
    let opens {n} (S : ServerData n) := symbolsOpened (listedOneTimeProgram S.schedules S.proverDescription g false).moves.1 1 +
      S.bound.links * symbolsOpened (listedOneTimeProgram S.schedules S.proverDescription g true).moves.1 1
    exact sum (fun j => if (V.server j).commitmentOf g = (V.server (.inl i)).commitmentOf g then opens (V.server j) else 0)
      (fun j => if ((sitesOnly V).server j).commitmentOf g = ((sitesOnly V).server (.inl i)).commitmentOf g then opens ((sitesOnly V).server j) else 0)
      fun j => if_congr (V.number.apply_eq_iff_eq _ _).symm rfl rfl
  · obtain ⟨⟨i | j, _⟩, m⟩ := Set.mem_iUnion.1 m
    exacts [apart e d (Set.mem_iUnion.2 ⟨⟨_, mem i⟩, m⟩), j.elim0]

scoped instance [k : V.Total] : (sitesOnly V).Total := ⟨k.sites, fun j => j.elim0⟩

variable (V) [V.Total] (c : Fin (V.coServices.last + 1))

theorem judgeTables (j) : Judges.AreTables ((V.judge j).proverSetup c) (Judges.tables_exist _ (V.witnesses j c)).choose :=
  (Judges.tables_exist _ (V.witnesses j c)).choose_spec
abbrev bench (j : Fin V.judges) : Chair := JointJudge.seat (judgeTables V c j) (budget := (V.judge j).bound) ((V.judge j).same c ▸ (V.judge j).renews) (framesAt V j)
abbrev benchTables (j) : (bench V c j).Tables := JointJudge.tables (judgeTables V c j)
variable {V} in
abbrev benchSecrets (y : V.Secrets) (j) : (bench V c j).Secrets := Judges.secretsEquiv _ (y.judge j)

variable {V c} {S : Statements.Searches} (Z : Seating (sitesOnly V) c)

abbrev sitesHall := Z.hall V.cells rfl
variable (S) in
abbrev courtFace := FlashProve.Compiler.Joint.courtFace (Places (sitesHall Z)) Unit (fun j => (bench V c j).Places) (sitesHall Z).seated.Published ℕ S.count

abbrev courtTurn : ∀ i : V.Server, Turns (Option (V.server i).iop.BatchLayout)
    (sumMode (fun j => (bench V c j).Places) (fun i => Option (Z.seat (place (sitesOnly V) (.inl i))).Places) i)
  | .inl i => turnsBy (Z.at' (.inl i)).μ
  | .inr j => turnsBy (P := (V.server (.inr j)).iop) fun _ => ⟨(), ()⟩

variable (S) in
abbrev courtTurns : Turns (V.interface S).Mode (courtFace S Z).Mode :=
  .all (P := fun i => (V.server i).iop) (courtTurn Z) (courtPut (Mode' := Places (sitesHall Z)) (fun i m => ⟨place (sitesOnly V) (.inl i), m⟩) Unit)

abbrev seatedIn (p : (courtFace S Z).Published) : (sitesHall Z).seated.Published := (p.1 0).2.elim id default
abbrev ownIn (p : (courtFace S Z).Published) : V.Server → Commitment × List SrcFiles :=
  Sum.elim (fun i => (seatedIn Z p).1 (place (sitesOnly V) (.inl i))) fun j => ((p.1 j.succ.succ).1, (p.1 j.succ.succ).2.elim default id)

variable (S) in
abbrev readCourt (p : (courtFace S Z).Published × Notes V S) := readAll V S (ownIn Z p.1) (seatedIn Z p.1).2 p.2

variable (u w : Fin V.judges → KL.Stamps) (v : Fin S.count → KL.Paths.Indexed KL.Tag)

variable (S) in
abbrev addsOf := courtAdds (A := fun j => (bench V c j).Tagged) (hallAdds (sitesHall Z)) (fun j => seatAdds (bench V c j) (u j)) Unit S.count

abbrev courtMore : V.Server → Keyed.More := Sum.elim (fun i => Z.more (.inl i)) fun j => seatMore (bench V c j) (w j)

abbrev courtNoted := noting (addsOf S Z u) fun _ p => noteAll V S (courtMore Z w) (ownIn Z p) (pastes v p.2)

abbrev courtSetups (h : Hash) (p : (courtFace S Z).Published) (i : V.Server) : Setups := (courtMore Z w i (ownIn Z p i).1 (firstFiles (ownIn Z p i).2)).evaluate (ruledHash h)

theorem court_shows (p k) : readCourt S Z ((courtNoted Z u w v).shows p k) = readCourt S Z (p, k.2) := by
  obtain ⟨k, e⟩ := k
  have a : seatedIn Z ((addsOf S Z u).shows p k) = seatedIn Z p := hall_shows ..
  have b : ownIn Z ((addsOf S Z u).shows p k) = ownIn Z p := funext fun
    | .inl i => congrArg (fun z : (sitesHall Z).seated.Published => z.1 (place (sitesOnly V) (.inl i))) a | .inr j => Prod.ext rfl (seat_shows (bench V c j) _ _ (k j.succ.succ))
  exact congr(readAll V S $b ($a).2 e)

abbrev courtNow (h : Hash) (p : (courtFace S Z).Published) : ∀ i : V.Server, Now (Option (V.server i).iop.BatchLayout)
    (sumMode (fun j => (bench V c j).Tagged) (fun i => Option (Z.seat (place (sitesOnly V) (.inl i))).Tagged) i)
  | .inl i => Z.nowAt h (fun i => (seatedIn Z p).1 (place _ i)) (.inl i)
  | .inr j => let o := ownIn Z p (.inr j); let X := seatAdds (bench V c j) (u j)
    nowOf (turnsBy (P := (V.server (.inr j)).iop) fun _ => ⟨(), ()⟩) h X ((X.start o.1 o.2).evaluate (ruledHash h)) fun _ => courtSetups Z w h p (.inr j)

theorem court_now (h C p) : nowOf (courtTurns S Z) h (addsOf S Z u) (((addsOf S Z u).start C p).evaluate (ruledHash h)) (fun m => courtSetups Z w h p m.1) =
    .all (P := fun i => (V.server i).iop) (courtNow Z u w h p) (courtPut (Mode' := (sitesHall Z).seated.Mode) (fun i m => ⟨place (sitesOnly V) (.inl i), m⟩) Unit) := by
  have e : ((addsOf S Z u).start C p).evaluate (ruledHash h) = _ := VerifiableInference.DeterministicOracleAlgorithm.evaluate_each ..
  have first : ((hallAdds (sitesHall Z)).start (p.1 0).1 (seatedIn Z p)).evaluate (ruledHash h) = _ := VerifiableInference.DeterministicOracleAlgorithm.evaluate_each ..
  rw [e]
  simp only [nowOf, Now.all, Now.mk.injEq]
  refine ⟨funext fun | ⟨.inl _, _⟩ | ⟨.inr _, _⟩ => rfl, funext fun | ⟨.inl i, m⟩ => ?_ | ⟨.inr _, _⟩ => rfl, funext fun | ⟨.inl i, m⟩ => ?_ | ⟨.inr _, _⟩ => rfl⟩
  · exact congrArg (fun k => (⟨0, (hallAdds (sitesHall Z)).mode k ⟨_, (courtTurn Z (.inl i)).mode m⟩⟩ :
      Σ k : Fin (V.judges + 2), (FlashProve.Compiler.Joint.who k).Turn (sitesHall Z).seated.Mode Unit fun j => (bench V c j).Tagged)) first
  · exact congrArg (fun k f => let X := hallAdds (sitesHall Z); ((X.file k (X.mode k ⟨_, (courtTurn Z (.inl i)).mode m⟩) f).evaluate (ruledHash h)).1) first

theorem court_fine (few : V.coServices.count ≤ 16 ∧ V.judges ≤ 16) (few' : S.count ≤ 16) : Fine (courtNoted Z u w v) (19 * 2 ^ 57) :=
  ((Fine.court Unit (hall_fine _ Z.formed few.1) (fun j => (seat_fine (s := bench V c j) (Judges.formedOnce _) _).mono (by norm_num)) _).noting fun _ _ =>
    noteAll_few V S (a := 2 ^ 49) (by rintro (i | j); exacts [more_few (Z.formed _) _, more_few (s := bench V c j) (Judges.formedOnce _) _]) (pastes_few ..)).mono (by omega)

variable {Z} {y : V.Secrets} {x : (sitesHall Z).Secrets} (holds : Z.Holds V.cells rfl (sitesSecrets y) x) (B : Stocks S) (M : S.Secrets)
  (consistent : V.Consistent) (apart : ∀ i j g, (V.server i).commitmentOf g = V.judgeNumber j g → i = .inr j)

variable (y x) in
abbrev courtSource (tags : Fin S.count → Bytes) := HallBy.court x Unit (B.shelf.at tags) (B.lines M) (bench V c) (benchTables V c) (benchSecrets c y) u

include consistent apart

theorem court_law {β : Type} (h) (F : (∀ i, Started c y (.inl i)) → (∀ j, Started c y (.inr j)) → PMF β) :
    (((inOrder fun _ : Fin n => drawShared V.cells).run h).bind fun shared => ((sitesStart c y shared).run h).bind fun a => ((judgesStart c y shared).run h).bind (F a)) =
    ((inOrder fun _ => drawShared V.cells).run h).bind fun shared => ((sitesStart (V := sitesOnly V) c (sitesSecrets y) shared).run h).bind fun a =>
      ((inOrder fun j => (batchProverOf c y (.inr j)).start).run h).bind (F a) := by
  have own {i g j g'} (e : (V.server i).commitmentOf g = V.judgeNumber j g') : i = .inr j ∧ g = g' := by
    obtain rfl : g = g' := congrArg (·.1) (consistent.2.2.2 i g (.inr j) g' e)
    exact ⟨apart _ _ _ e, rfl⟩
  have sites shared : sitesStart c y shared = sitesStart (V := sitesOnly V) c (sitesSecrets y) (shared ∘ V.number) := by
    simp only [sitesStart, startOf, Installation.offline]; rfl
  have k := JointJudge.inOrder_own h (drawShared V.cells) (γ := fun j => Started c y (.inr j)) V.judgeNumber (fun j s => startOf c y s (.inr j))
    (fun j => (batchProverOf c y (.inr j)).start) (fun s b => ((sitesStart c y s).run h).bind (F · b))
    (fun j _ _ _ e => (own (i := .inr j) e).imp_left (Sum.inr_injective ·))
    (fun j => by
      have k := JointJudge.judge_own (N := V.cells) h ((V.judge j).proverSetup c) (V.judgeLabelling j) (V.judge j).batchLayout (V.judge j).bound (y.judge j)
      rw [(V.judge j).same c] at k
      exact k fun g => Finset.le_sup (f := fun o : V.Server × Bool => (V.offline o.1 o.2).cells) (Finset.mem_univ ((.inr j, g) : V.Server × Bool)))
    fun s j g v => by
      rw [sites, sites, Function.update_comp_eq_of_forall_ne]
      intro k e
      obtain ⟨i, g, rfl⟩ := V.coServices.named k
      exact Sum.inl_ne_inr (own (i := .inl i) e).1
  rw [← inOrder_restrict (drawShared V.cells) h V.number.injective, PMF.bind_map]
  refine Eq.trans (congrArg (PMF.bind _) (funext fun _ => PMF.bind_comm ..)) (k.trans (congrArg (PMF.bind _) (funext fun s => ?_)))
  rw [PMF.bind_comm, sites]; rfl

include holds

set_option maxHeartbeats 2000000 in
theorem court_starts (h) (marked : Z.Marked h) (judges : ∀ j, Marked (bench V c j) h (u j) (w j)) : let tags := tagsAt S (ruledHash h)
    Starts (courtTurns S Z) (fun m => scoreOf c y m.1) (fixedInner V c S y M) (courtSource u y x B M tags) (V.limits y 0).admits h
      (courtNoted Z u w (madeFor S (ruledHash h))) (readCourt S Z) := by
  intro tags
  let N j := (bench V c j).stampedNode (benchTables V c j) (u j)
  let z j : (N j).Secrets := (bench V c j).hold (benchTables V c j) (u j) (benchSecrets c y j)
  have source : (courtSource u y x B M tags).start.run (ruledHash h) = ((FloorBy.draw ⟨_, V.cells, Z.leaves⟩).run (ruledHash h)).bind fun ν =>
      ((HallBy.seatsFrom x ν).run (ruledHash h)).bind fun a => ((RandomizedOracleAlgorithm.each fun j => ((N j).service (z j)).start.bind fun b =>
        .done (b.1, (Sum.inr b.2.1 : (sitesHall Z).seated.Published ⊕ _), b.2.2)).run (ruledHash h)).bind fun b =>
      ((FlashProve.Compiler.Joint.posts (B.shelf.at tags) (B.lines M)).run (ruledHash h)).bind fun f =>
      let all : ∀ k, Commitment × ((sitesHall Z).seated.Published ⊕ List SrcFiles) × (FlashProve.Compiler.Joint.member (Other := fun j => (bench V c j).Tagged) Unit (HallBy.seats x)
        (fun j => (N j).service (z j)) (FlashProve.Compiler.Joint.who k)).State := Fin.cons (a.1, .inl a.2.1, a.2.2) (Fin.cons (default, .inr [], ()) b)
      PMF.pure (default, (fun k => ((all k).1, (all k).2.1), f), fun k => (all k).2.2, []) := by
    simp only [courtSource, HallBy.court, FlashProve.Compiler.Joint.court, VerifiableInference.Service.also, VerifiableInference.Service.all,
      RandomizedOracleAlgorithm.each, run_bind', run_done, PMF.bind_bind, PMF.pure_bind]
    erw [run_bind' _ (HallBy.seats x).start, HallBy.seats_start]
    simp only [run_bind', run_done, PMF.bind_bind, PMF.pure_bind]
    exact congrArg _ (funext fun _ => congrArg _ (funext fun _ => PMF.pure_bind ..))
  have page : (fixedInner V c S y M).start.run h = ((inOrder fun _ => drawShared V.cells).run h).bind fun shared =>
      (Seating.seatsLaw (V := sitesOnly V) c (sitesSecrets y) h shared).bind fun a => ((inOrder fun j => (batchProverOf c y (.inr j)).start).run h).bind fun b => ((S.prove M).run h).bind fun f =>
      let all := both (c := c) (y := y) (fun i => a.1 (.inl i)) b
      PMF.pure (fun _ => false, (fun i => ((all i).1, (all i).2.1), a.2, f), fun i => (all i).2.2, []) := by
    rw [run_start, court_law consistent apart]
    simp only [Seating.seatsLaw, PMF.bind_bind, PMF.pure_bind]
    exact congrArg _ (funext fun _ => congrArg _ (funext fun _ => (PMF.bind_comm ..).trans (PMF.bind_const ..).symm))
  have judge j : Coupled (fun a b => ∃ b', b = (b'.1, (Sum.inr b'.2.1 : (sitesHall Z).seated.Published ⊕ _), b'.2.2) ∧
        Begun (V.provers y c (.inr j)) (y.judge j) (fun _ => Judges.Good _ (y.judge j).1) (z j) (JointJudge.adder (judgeTables V c j) _ (framesAt V j) (u j) (w j)) h a b')
      ((batchProverOf c y (.inr j)).start.run h) ((((N j).service (z j)).start.bind fun b => .done (b.1, Sum.inr b.2.1, b.2.2)).run (ruledHash h)) := by
    erw [run_renewing_start, run_bind', ← KL.Final.Beside.outset_own, run_outset, PMF.bind_map]
    exact (JointJudge.drawn (judgeTables V c j) _ (framesAt V j) (V.judge j).batchLayout (u j) h).bind fun _ _ _ _ k => Coupled.pure ⟨_, rfl, (JointJudge.matched _ _ _ _ _ h (judges j) k).begun⟩
  unfold Starts
  rw [page, source]
  refine (Seating.draws (Z := Z) h rfl _ _).bind fun shared _ ν drawn shares => (Seating.seats_coupled holds h marked shares drawn).bind fun a _ a' _ k =>
    (Sites.inOrder_coupled judge).bind fun b _ b' _ e => (B.posts M h).bind ?_
  rintro _ - f - rfl
  choose o e begun using e
  obtain rfl := funext e
  refine Coupled.pure ?_
  dsimp only
  erw [noting_start, noteAll_eq, court_shows, pastes_eq, show nowOf _ h (courtNoted Z u w _) _ _ = _ from court_now Z u w h _ _]
  refine ⟨rfl, ?_, ?_⟩
  · rw [k.ties]
    exact read_eq (V := V) (y := y) (a := both (fun i => a.1 (.inl i)) b)
      (by rintro (i | j); exacts [k.read (.inl i), Prod.ext (begun j).commitment (begun j).published]) ..
  · refine (((Seating.switch x).comap Sum.inl_injective).court (M := fun j => (bench V c j).Tagged) (fun j => (N j).service (z j)) Unit (B.shelf.at tags) (B.lines M)).sims
      (P := fun i => (V.server i).iop) (Z := batchProverOf c y) (first := pure (both (fun i => a.1 (.inl i)) b)) (slots := fun i => (courtTurn Z i).slots)
      (admits := (V.limits y 0).admits) (score := scoreOf c y)
      (σ := Sum.rec (fun i => a'.2.2.1 (place (sitesOnly V) (.inl i))) fun j => (o j).2.2) ?_ ⟨⟨_, ⟨rfl, k.log⟩, rfl⟩, fun _ => rfl, rfl⟩
    rintro (i | j)
    exacts [Seating.seats_sims holds k (.inl i), (JointJudge.stands (judgeTables V c j) _ (framesAt V j) (V.judge j).batchLayout _ _ _).sims (begun j)]

omit holds consistent apart in
variable (Z y) in
theorem court_own : (fun m : (V.interface S).Mode => scoreOf c y m.1).FactorsThrough (courtTurns S Z).mode := by
  let who : (courtFace S Z).Mode → Option V.Server := fun m => Fin.cases (motive := fun k => (FlashProve.Compiler.Joint.who k).Turn (Places (sitesHall Z)) Unit (fun j => (bench V c j).Places) → Option V.Server)
    (fun m : Places (sitesHall Z) => ((place (sitesOnly V)).symm (Sigma.fst m)).getLeft?.map .inl) (Fin.cases (fun _ => none) fun j _ => some (.inr j)) m.1 m.2
  have back : ∀ m, who ((courtTurns S Z).mode m) = some m.1 := by
    rintro ⟨i | j, m⟩
    exacts [congrArg (fun o : (sitesOnly V).Server => (o.getLeft?.map Sum.inl : Option V.Server)) ((place (sitesOnly V)).symm_apply_apply (.inl i)), rfl]
  exact fun a b e => congrArg (scoreOf c y) (Option.some_injective _ ((back a).symm.trans ((congrArg who e).trans (back b))))

omit holds consistent apart
variable (y x) in
abbrev courtPlainTakes (m : (courtFace S Z).Mode) := (FlashProve.Compiler.Joint.who m.1).admits (plainTakes x) (fun j => (bench V c j).takes (benchTables V c j) (benchSecrets c y j)) m.2
variable (y x) in
abbrev courtPlainTells : VerifiableInference.Batch (courtFace S Z).Mode → Told := VerifiableInference.leakOfAll fun i =>
  (FlashProve.Compiler.Joint.who i).told (plainTells x) (none, none) fun j => ((bench V c j).node (benchTables V c j)).tells (benchSecrets c y j)

include holds in
theorem court_told (b : Batch (V.interface S).Mode) : (V.limits y 0).admits b.mode (b.members.map (·.1)) →
    Tells (courtTurns S Z) (fun m => scoreOf c y m.1) (courtPlainTakes y x) (courtPlainTells y x) (V.leak y) b := by
  revert b
  rintro ⟨⟨i | j, m⟩, members⟩ ok
  · exact holds.tells ⟨⟨.inl i, m⟩, members⟩ ok
  · unfold Tells
    rw [leak_at y c]
    exact (JointJudge.stands (judgeTables V c j) ((V.judge j).same c ▸ (V.judge j).renews) (framesAt V j) (V.judge j).batchLayout (y.judge j) (fun _ => KL.Indexes.nothing) fun _ => KL.Indexes.nothing).tells
      (JointJudge.fit (judgeTables V c j) ((V.judge j).same c ▸ (V.judge j).renews) (framesAt V j) _ (((V.judge j).proverSetup c).provers (V.judge j).batchLayout)) ⟨m, members⟩ ok

end Proofs.Joint
