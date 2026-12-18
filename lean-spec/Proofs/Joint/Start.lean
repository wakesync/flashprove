-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Joint.Hall
import Proofs.JointSource.Bonds
import Proofs.Masters.Passes

/-! The start of an installation is that of its hall. -/

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Proofs.Joint
open Statements Proofs.Prover Proofs.Sites HashCore.F128
open FlashProve.Compiler (Star.Side Star.Posted Star.Node Kits.Master Kits.outset)
open KL.Final (Chair HallBy FloorBy JoinedBy)
open VerifiableInference (RandomizedOracleAlgorithm)

set_option maxHeartbeats 300000
attribute [local irreducible] FlashProve.Compiler.withSalts drawSalts

theorem each_apply (h : Hash) : ∀ {n} {α : Fin n → Type} (f : ∀ i, RandomizedOracleAlgorithm (α i)) (x),
    (RandomizedOracleAlgorithm.each f).run h x = ∏ i, (f i).run h (x i)
  | 0, _, _, x => (congrArg _ (Subsingleton.elim ..)).trans (PMF.pure_apply_self _)
  | n + 1, α, f, x => by
    classical
    simp only [RandomizedOracleAlgorithm.each, run_bind', run_done, PMF.bind_apply, PMF.pure_apply, Fin.prod_univ_succ]
    rw [tsum_eq_single (x 0), tsum_eq_single (Fin.tail x), if_pos (Fin.cons_self_tail x).symm, mul_one, each_apply]
    · rfl
    · exact fun b ne => by rw [if_neg fun e => ne (by rw [e, Fin.tail_cons]), mul_zero]
    · exact fun a ne => mul_eq_zero_of_right _ (ENNReal.tsum_eq_zero.2 fun b => by rw [if_neg fun e => ne (by rw [e, Fin.cons_zero]), mul_zero])

/-- Two lists in order against one. -/
theorem both_coupled {h h' : Hash} {a b} {α : Fin a ⊕ Fin b → Type} {β : Fin (a + b) → Type} {f : ∀ i, RandomizedAlgorithm (α i)}
    {f' : ∀ k, RandomizedOracleAlgorithm (β k)} {R : ∀ i, α i → β (finSumFinEquiv i) → Prop}
    (k : ∀ i, Coupled (R i) ((f i).run h) ((f' (finSumFinEquiv i)).run h')) :
    Coupled (fun x z => (∀ i, R (.inl i) (x.1 i) (z _)) ∧ ∀ j, R (.inr j) (x.2 j) (z _))
      (((inOrder fun i => f (.inl i)).run h).bind fun x => ((inOrder fun j => f (.inr j)).run h).bind fun y => PMF.pure (x, y))
      ((RandomizedOracleAlgorithm.each f').run h') := by
  classical
  let E := (Equiv.piCongrLeft β finSumFinEquiv).symm.trans (Equiv.sumPiEquivProdPi _)
  have c := (Sites.inOrder_coupled fun i => k (.inl i)).bind (S := fun (x : (∀ i, α (.inl i)) × ∀ j, α (.inr j)) z => (∀ i, R (.inl i) (x.1 i) (E z |>.1 i)) ∧ ∀ j, R (.inr j) (x.2 j) (E z |>.2 j))
    (f := fun x => ((inOrder fun j => f (.inr j)).run h).bind fun y => PMF.pure (x, y))
    (g := fun x => ((RandomizedOracleAlgorithm.each fun j => f' (finSumFinEquiv (.inr j))).run h').bind fun y => PMF.pure (E.symm (x, y)))
    fun _ _ _ _ u => (Sites.inOrder_coupled fun j => k (.inr j)).bind fun _ _ _ _ v => Coupled.pure (by rw [E.apply_symm_apply]; exact ⟨u, v⟩)
  refine (congrArg _ (PMF.ext fun z => ?_)).mp c
  simp only [PMF.bind_apply, PMF.pure_apply, E.eq_symm_apply]
  rw [tsum_eq_single (E z).1, tsum_eq_single (E z).2, if_pos rfl, mul_one, each_apply, each_apply, each_apply, Fin.prod_univ_add]
  · rfl
  · exact fun b ne => by rw [if_neg fun e => ne (by rw [e]), mul_zero]
  · exact fun a ne => mul_eq_zero_of_right _ (ENNReal.tsum_eq_zero.2 fun b => by rw [if_neg fun e => ne (by rw [e]), mul_zero])

variable {n : ℕ} {V : Installation n} {c : Fin (V.coServices.last + 1)}

variable (V) in
def readTies (own : Fin V.coServices.count → ProofStrings) (p : (Fin V.ties.masters → Star.Posted) × (Fin V.ties.count → List Bytes)) : V.ties.Published :=
  (fun j => (p.1 j).1, fun e => Masters.equalityProof (V.ties.tie e).text (own (V.ties.setupOf e)) (p.1 (V.ties.masterOf e)) (p.2 e))

section
open Masters
variable {files : ParsedVerifierDescription} {plans} {setup : KL.Final.Setup} {F : KL.Final.Footing setup} {x} {T : Tables files} (G : Grounded plans F T x)
  (E : SameWeightsProverDescription files plans) {t : JoinedBy F false} {σ κ} (same : t = G.tie E σ κ) (l : DomainSeparators)
include same

theorem release_as {z y} (matrix : E.sameWeights.reference.Secret) (k : t.Matches z y) (rows : y = arrayOf matrix) {σ'} (fill : σ.1 = σ') (h : Hash) :
    Coupled (fun (a : CommitOutput × RandomTape) (b : t.free.A.Drawn t.free.plans × Star.Posted × Star.Side) =>
        a.2.array 1 [(E.sameWeights.contents.half false).tail - 1, (E.sameWeights.contents.half false).rows - 1] = KL.tapeLeaf b.1 1 [(E.sameWeights.contents.half false).tail - 1, (E.sameWeights.contents.half false).rows - 1] ∧
        (b.2.1 = (a.1.commitment, a.1.proof, a.1.copy) ∧ a.1.key = {}) ∧ Lies a.1 b.2.2 (E.sameWeights.contents.half false))
      ((E.release (l.withReference κ) matrix σ').run h) (((t.free.stockBy t.blank).make (t.secret k)).run (ruledHash h)) := by
  subst same; exact release_coupled G E l matrix k rows fill h

theorem prove_as {secrets z y y' σ'} (fill : σ.2 = σ') (k : t.Matches z y) (mine : z = x secrets) (rows : y = y') {own master : CommitOutput} (r : setup.kernel.Both F.planned)
    {n m} (d : KL.Tape p128 n m) {ρ' : RandomTape}
    (tape : ρ'.array 1 [(E.sameWeights.contents.half false).tail - 1, (E.sameWeights.contents.half false).rows - 1] = KL.tapeLeaf d 1 [(E.sameWeights.contents.half false).tail - 1, (E.sameWeights.contents.half false).rows - 1])
    (h : Hash) {s} {root : Star.Side} {node : Bool → Star.Side}
    (string : s = (FlashProve.Compiler.drawString setup.kernel.index.pieces).evaluate (ruledHash h))
    (ownLies : Lies own (node false) (halfOf (files.contents 0).schedules false)) (rootLies : Lies master root (E.sameWeights.contents.half false))
    (shared : ∃ w, setup.kernel.Shares F.planned F.tables false (x secrets) s r w (node false).data.1 ∧ KL.Shows (node false) w) :
    let D := t.free; let B := D.bondBy (t.blank, fun _ _ => 0, fun _ _ => 0)
    let d' : D.A.Drawn D.plans := KL.Final.Tied.retape [t.told.1.tail - 1, t.told.1.rows - 1] d
    KL.Shows root (D.name, ⟨(D.A.codeAt true).n, 16 * D.A.rows⟩, D.word (t.secret k) d') ∧
      D.A.CpIndex (D.root (t.secret k)) (D.A.tailOf D.plans d' 1) root.data.1 →
    Coupled (fun (π : EqualityProof) (made : List Bytes) => π = ⟨E.text.1, E.text.2,
        { publishedStrings none (own, master) with batch := made.getD 0 [], slotString := made.getD 1 [] }, [made.getD 2 []]⟩)
      ((E.proveUnder (l.withReference κ) secrets.1 y' σ' (own, Plans.tapesOf r false) (master, ρ')).run h)
      ((B.own.bind fun o => (B.make (t.secret k, r, d') o s (B.order root node)).asExperimentStep).run (ruledHash h)) := by
  subst same mine rows; exact prove_coupled G E l fill k r d tape h string ownLies rootLies shared
end

theorem pass_as {files : ParsedVerifierDescription} {plans setup} {F : KL.Final.Footing setup} {x} {T : Tables files} (G : Masters.Grounded plans F T x) (E : SameWeightsProverDescription files plans)
    {t : JoinedBy F false} {σ κ} (same : t = G.tie E σ κ) {h c} {f : SrcFiles} {root file} {u : Setups} {made b l} (bytes : b = Framing.setSeal files l) (is : made = (setup.outerUnder b).make.evaluate (ruledHash h)) (zero : f.weights.head? = some 0) :
    let own := ((setup.outerUnder b).paste made (c, f.safeguardCommitment) (f.weights, f.safeguardWeights)).evaluate (ruledHash h)
    let key g : IndexKey := if setup.kernel.hasIndex g then .of (KL.Final.stampsOf made g) else {}
    u.1 = own → u.2 = (key false, key true) →
    t.TakesOnce b h (KL.Final.stampsOf made false) (FlashProve.Compiler.Star.filed false c { f with weights := own.1, safeguardWeights := own.2 } root file) →
    ((E.sameWeights.iop.under (l.withReference κ)).checkEquality () root.1 c (Masters.equalityProof E.text (pageFiles u f) root file)).evaluate h = true := by
  intro own key a b yes
  subst same is bytes
  obtain rfl := G.base
  refine Masters.check_filed E.sameWeights l κ h E.text c _ root file ?_ yes
  simp only [pageFiles, zero, a, b]
  rfl

theorem making_eq {s : Chair} {T g} (t : s.TieBy T g) : s.making = (t.site.member.base.outerUnder t.bytes).make := by cases t; rfl

namespace Seating
variable {Z : Seating V c} {N : ℕ} {L} {same : Z.leaves = L} {y : V.Secrets} {x : (Z.hall N same).Secrets} (holds : Z.Holds N same y x) (h : Hash) (marked : Z.Marked h)

variable (Z y x) in
/-- Server i has started as its seat. -/
def Begins (i : V.Server) (a : Started c y i) (b : Commitment × List SrcFiles × (((Z.hall N same).node (place V i)).service (x.held _)).State) : Prop :=
  ∃ d, ∃ r : (Z.seat (place V i)).cast.S.Both (Z.seat _).planned × Salts,
    Matched (V.provers y c i) (y.own i) ((Z.at' i).Good y) (x.held (place V i)) (Z.adder i) h d (Chair.keep _ _ _ r) ∧
    (∃ d', d ≍ d' ∧ Drawn d' r) ∧ a = started (V.provers y c i) (y.own i) h d ∧ b = srcStarted ((Z.hall N same).node (place V i)) (x.held _) (ruledHash h) (Chair.keep _ _ _ r)

include holds marked
set_option maxHeartbeats 2000000 in
theorem ties_coupled {a : ∀ i, Started c y (.inl i)} {z : ∀ k, Commitment × List SrcFiles × (((Z.hall N same).node k).service (x.held k)).State}
    (begins : ∀ i, Z.Begins y x h (.inl i) (a i) (z _)) (usual : ∀ k, z k ∈ ((((Z.hall N same).node k).service (x.held k)).start.run (ruledHash h)).support) :
    Coupled (fun t p => t = readTies V (fun i => (a i).2.1) p) ((tiesOf c y a).run h)
      (((Z.hall N same).star.files x.hands fun k => (z k).2.2.2.2.1).run (ruledHash h)) := by
  let J := Z.hall N same
  simp only [tiesOf, Ties.prove, FlashProve.Compiler.Star.files, RandomizedAlgorithm.run_bind, RandomizedAlgorithm.run_pure, run_bind', run_done, Masters.each_step, PMF.pure_bind]
  refine (Sites.inOrder_coupled fun j => (release_as (Z.grounded _) (V.ties.tie (V.ties.maker j)) (Z.joined_eq _) (V.ties.labels (V.ties.maker j)).1 (y.masters.master j) (x.tied (V.ties.maker j))
    ((congrArg x.rows (V.ties.makes j)).trans (holds.rows j)) ((congrArg Prod.fst (congrFun holds.fill _)).trans (congrArg y.masters.masterArrays (V.ties.makes j))) h).mono
      (S := fun a b => _ ∧ b ∈ PMF.support _) fun _ _ _ m k => And.intro k m).bind fun masters _ masters' _ released => ?_
  refine (Sites.inOrder_coupled (R := fun e π made => π = Masters.equalityProof (V.ties.tie e).text (a (V.ties.setupOf e)).2.1
    (masters' (V.ties.masterOf e)).2.1 made) fun e => ?_).bind fun proofs _ made _ same =>
      Coupled.pure (Prod.ext (funext fun j => (congrArg (·.1) (released j).1.2.1.1).symm) (funext same))
  obtain ⟨d, r, -, ⟨_, ⟨⟩, drawn⟩, u, v⟩ := begins (V.ties.setupOf e)
  have mem : Chair.keep _ _ _ r ∈ ((J.node (J.memberOf e)).honest.sample.run (ruledHash h)).support := by
    have m := usual (J.memberOf e)
    erw [v, ← KL.Final.Beside.outset_own, run_outset] at m
    obtain ⟨r', m, e⟩ := (PMF.mem_support_map_iff ..).1 m
    exact (congrArg (·.2.2.2.2.1) e : r' = Chair.keep _ _ _ r) ▸ m
  obtain ⟨tapes, string, own, shares⟩ := (Z.tieable e (V.ties.tie e) (Z.fill e) (V.ties.labels e).2).choose_spec.choose_spec.2.2.2.2 y h _ _ (marked _) d r drawn mem
  rw [← holds.own] at string own shares
  obtain ⟨⟨tape, ⟨posted, key⟩, lies⟩, drawn⟩ := released (V.ties.masterOf e)
  rw [← Z.same_half e] at lies tape
  have made := KL.Ridden.madeBy (J.joined (V.ties.maker (V.ties.masterOf e))).each _ _ _ _ drawn
  have tied := x.tied e; rw [← J.makes (J.rootOf e)] at tied
  have one : (J.joined e).secret tied = (J.joined e).secret (x.tied e) := by congr 1; rw [J.makes]
  have k := prove_as (Z.grounded e) (V.ties.tie e) (Z.joined_eq e) (V.ties.labels e).1 (congrArg (· e |>.2) holds.fill) (x.tied e) ((congrArg _ (holds.own _)).trans (Z.own_eq e y)) (holds.rows _) _ (masters' (V.ties.masterOf e)).1 tape h
    string own lies shares (one ▸ JoinedBy.carried _ _ (J.same e).2 tied (x.tied _) _ made)
  have state : (z (J.memberOf e)).2.2.2.2.1 = Chair.keep _ _ _ r := congrArg (·.2.2.2.2.1) v
  rw [← tapes] at k
  have k' := k.mono (S := fun π made => π = Masters.equalityProof (V.ties.tie e).text (started (V.provers y c (.inl _)) (y.own _) h d).2.1 (masters' (V.ties.masterOf e)).2.1 made) (by
    rintro _ - _ - rfl
    rw [posted]
    simp only [Masters.equalityProof, ← key]
    rfl)
  rw [u]
  erw [state]
  exact byKernel% k'

variable (Z y x) in
/-- The servers and the ties have started as the seats and the roots. -/
structure Seats (ν : Fin n → Kits.Master (KL.Slot p128 N)) (a : ∀ i, Started c y i) (t : V.ties.Published)
    (b : Commitment × (Z.hall N same).seated.Published × (HallBy.seats x).State) : Prop where
  commitment : b.1 = fun _ => false
  log : b.2.2.2 = []
  begun : ∀ i, Begun (V.provers y c i) (y.own i) ((Z.at' i).Good y) (x.held (place V i)) (Z.adder i) h (a i)
    ((b.2.1.1 (place V i)).1, (b.2.1.1 (place V i)).2, b.2.2.1 (place V i))
  ties : t = readTies V (fun i => (a (.inl i)).2.1) b.2.1.2
  pass : V.ties.Pass h (fun i => (a (.inl i)).1) t
  named : ∀ i g, commitmentIn ((a i).1, (a i).2.1) g = ((Z.hall N same).fleet.id x.held ν ((V.server i).commitmentOf g)).evaluate (ruledHash h)

variable (c y) in
def seatsLaw (shared : Fin n → RandomTape × Salts) : PMF ((∀ i, Started c y i) × V.ties.Published) :=
  ((sitesStart c y shared).run h).bind fun a => ((judgesStart c y shared).run h).bind fun b => ((tiesOf c y a).run h).bind fun t => PMF.pure (both a b, t)

theorem seats_coupled {shared ν} (shares : ∀ k, Shares (L k) (shared k) (ν k)) (drawn : ν ∈ ((FloorBy.draw ⟨n, N, L⟩).run (ruledHash h)).support) :
    Coupled (fun a b => Z.Seats y x h ν a.1 a.2 b) (seatsLaw c y h shared) ((HallBy.seatsFrom x ν).run (ruledHash h)) := by
  let J := Z.hall N same
  have each i : Coupled (Z.Begins y x h i) ((startOf c y (shared ∘ (V.server i).commitmentOf) i).run h) ((HallBy.outset x (place V i) ν).run (ruledHash h)) := by
    have k := (Z.at' i).start y h _ _ (marked _) N (shared ∘ (V.server i).commitmentOf) (ν ∘ (V.server i).commitmentOf) fun g => by rw [leaves_eq, same]; exact shares _
    rw [← holds.own] at k
    unfold HallBy.outset HallBy.Secrets.held
    rwa [show J.master (place V i) = _ from congrArg (V.server · |>.commitmentOf) (Equiv.symm_apply_apply ..)]
  have two := both_coupled (h := h) (h' := ruledHash h) (α := Started c y) (f := fun i => startOf c y (shared ∘ (V.server i).commitmentOf) i)
    (β := fun k => Commitment × List SrcFiles × ((J.node k).service (x.held k)).State) (f' := fun k => HallBy.outset x k ν) (R := Z.Begins y x h) each
  have k := two.bind
    (S := fun (a : (∀ i, Started c y i) × V.ties.Published) (b : Commitment × J.seated.Published × (HallBy.seats x).State) => (b.1 = fun _ => false) ∧ b.2.2.2 = [] ∧
      (∀ i, Z.Begins y x h i (a.1 i) ((b.2.1.1 (place V i)).1, (b.2.1.1 (place V i)).2, b.2.2.1 (place V i))) ∧ a.2 = readTies V (fun i => (a.1 (.inl i)).2.1) b.2.1.2)
    (f := fun a => ((tiesOf c y a.1).run h).bind fun t => PMF.pure (both a.1 a.2, t))
    (g := fun z => ((J.star.files x.hands fun i => (z i).2.2.2.2.1).run (ruledHash h)).bind fun files =>
      PMF.pure (default, (fun i => ((z i).1, (z i).2.1), files), fun i => (z i).2.2, []))
    fun a _ z m k => by
      have usual := HallBy.begins (J := J) (x := x) holds.tied drawn z (FlashProve.Compiler.Star.mem_each m)
      refine (ties_coupled holds h marked (a := a.1) (z := z) k.1 usual).bind fun t _ p _ e => Coupled.pure ⟨rfl, rfl, ?_, e⟩
      rintro (i | j)
      exacts [k.1 i, k.2 j]
  simp only [PMF.bind_bind, PMF.pure_bind] at k
  replace k : Coupled _ (seatsLaw c y h shared) ((HallBy.seatsFrom x ν).run (ruledHash h)) :=
    (congrArg _ (by simp only [HallBy.seatsFrom, run_bind', run_done]; rfl)).mp k
  refine k.mono fun a _ b m ⟨zero, log, begins, ties⟩ => ?_
  have begun i : Begun (V.provers y c i) (y.own i) ((Z.at' i).Good y) (x.held (place V i)) (Z.adder i) h (a.1 i)
      ((b.2.1.1 (place V i)).1, (b.2.1.1 (place V i)).2, b.2.2.1 (place V i)) ∧ (a.1 i).2.1.weights.link = none := by
    obtain ⟨d, r, k, -, u, v⟩ := begins i
    rw [u, v]; exact ⟨k.begun, rfl⟩
  refine ⟨zero, log, fun i => (begun i).1, ties, fun e => ?_, fun i g => ?_⟩
  · obtain ⟨f, one, zero, held⟩ := HallBy.bondsPassFrom holds.tied h drawn b m e
    obtain ⟨⟨commitment, published, -, -⟩, plain⟩ := begun (.inl (V.ties.setupOf e))
    have takes := (Z.tie e).takesOnce (Z.formed _) (hash := h) (fun g => (marked _).1 ▸ (marked _).2 g) held
    dsimp only at one commitment published takes
    erw [one] at published
    obtain ⟨bytes, all⟩ := (Z.tieable e (V.ties.tie e) (Z.fill e) (V.ties.labels e).2).choose_spec.choose_spec.2.2.2.1
    obtain ⟨files, key⟩ := all (Z.made (place V (.inl (V.ties.setupOf e)))) (b.2.1.1 (place V (.inl (V.ties.setupOf e)))).1 f (ruledHash h)
    have made := (marked (place V (.inl (V.ties.setupOf e)))).1
    erw [← made] at takes
    rw [Adder.setups, (Z.at' _).more] at published
    simp only [ties, readTies, published, commitment]
    exact pass_as (Z.grounded e) (V.ties.tie e) (Z.joined_eq e) (bytes.trans (congrArg _ (Z.consistent.2.1 e).symm)) (made.trans (congrArg (fun m : VerifiableInference.DeterministicOracleAlgorithm KL.Stamps => m.evaluate (ruledHash h)) (making_eq (Z.tie e)))) zero files key takes
  · have k := HallBy.seats_named holds.tied _ ν b m (place V i)
    rw [show J.fleet.base (place V i) = _ from congrArg (V.server · |>.commitmentOf) (Equiv.symm_apply_apply ..)] at k
    cases g
    exacts [(begun i).1.commitment.trans k.1, List.singleton_injective ((begun i).1.guard.symm.trans k.2)]

omit holds marked in
theorem draws (same : Z.leaves = L) (N h') : Coupled (fun shared ν => ∀ k, Shares (L k) (shared k) (ν k))
    ((inOrder fun _ : Fin n => drawShared N).run h) ((FloorBy.draw ⟨n, N, L⟩).run h') :=
  Sites.inOrder_coupled fun k => shared_coupled (same ▸ Z.leaves_le k) N h h'

end Seating
end Proofs.Joint
