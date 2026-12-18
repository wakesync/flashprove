-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Keyed.Reframed
import Proofs.Masters.Bond
import Proofs.Masters.Masks
import Proofs.Masters.Release

/-! An equality proof is made as the implementation makes its bond. -/

set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Classical
namespace Proofs.Masters
open Statements Proofs.Prover HashCore.F128
open FlashProve.Compiler (Star.Side Star.Posted)
open KL.Final (Footing JoinedBy)
open Top (tapeOf)

theorem encode_any {C l plan s} {S : KL.System p128} {H} (k : Plans.Ready C l plan s S H) {ρ : RandomTape} {t : S.Drawn H}
    (e : ρ.array 1 [S.tail - 1, S.rows - 1] = S.tailOf H t 1) (w) :
    (C.encode ρ 1 C.copySymbols w).2 = (S.rowsOf (S.tailOf H t 1) w, S.wordOf (S.tailOf H t 1) w) := by
  refine Eq.trans ?_ (congrArg Prod.snd (k.encode_copy t w))
  have := e.trans (Top.array_eq t 1 _ (room k)).symm
  simp only [CommitmentFormat.encode, k.shape.rows, k.shape.tails, this]

variable {files : ParsedVerifierDescription} {plans : KL.Klv.Scrolls} {setup : KL.Final.Setup} {F : Footing setup}
  {x : files.iop.Secrets → setup.Weights × setup.Safeguard} {T : Statements.Tables files} (G : Grounded plans F T x) (E : SameWeightsProverDescription files plans)

abbrev plansOf : KL.PairPlans := E.joint.plans E.sameWeights.joint.schedules.pair

theorem ready (s) : Batch.Ready (E.sameWeights.reading.at s) (plansOf E) := by
  obtain ⟨⟨pass, -, -, granted⟩, each, -⟩ := KL.Bond.Root.settled (KL.Final.Proof.owed (files.rooms.setup 0)) E.sameWeights.accepted (files.rooms.setup 0).meaning.Format fun _ => True
  obtain ⟨⟨a, b, -, e⟩, rare, -⟩ := KL.Klv.honest_plain (S := E.sameWeights.reading) (honest E) rfl rfl rfl
  exact ⟨pass, (each s).1, ⟨KL.Guarded.fed pass granted s⟩, a, (of_decide_eq_true E.passes.2).1.1.ge, _, _, b, e,
    rare.trans_lt (by rw [one_div]; exact ENNReal.inv_lt_one.2 (by norm_num))⟩

omit E in
theorem conditions_eq [files.Faithful] : ((files.IsWeights, ⊤) : _ × ((List ℕ → Scalar) → Prop)) =
    ((files.rooms.setup 0).meaning.Format, fun _ => True) :=
  congrArg (fun c : _ × _ => (c.1, fun _ => True)) (files.conditions_eq 0)

theorem online_eq [files.Faithful] (u : Plans.Usable E.sameWeights.joint.schedules E.joint) (ruled : 0 < E.sameWeights.reading.batch.rules.length) {s} {W : (E.sameWeights.reading.at s).Witnesses} {y : (E.sameWeights.reading.at s).Secrets}
    (zero : W.model.branch y.1 = 0) (met : (E.sameWeights.reading.at s).Met (plansOf E) W y () [⟨0, E.text.1, E.text.2⟩]) (weights matrix σ ρ ρ') (t : E.sameWeights.reading.Reel (plansOf E)) :
    let online := E.onlineProver weights matrix σ ρ ρ' (tapeOf t)
    (E.sameWeights.reading.at s).entry (plansOf E) W () y t [E.text] 0 = ⟨(online.masks [] 0).1, List.replicate 20 0, (online.masks [] 0).2, E.text.1, E.text.2⟩ ∧
    ∀ drawn : E.sameWeights.reading.Both (plansOf E), E.sameWeights.reading.relation y.1 () E.text.1 E.text.2 → W.verdict () y [E.text] 0 = 0 →
      W.batch () y [E.text] = twoTables (σ s) y.1.1 y.2.1 →
      arrayOf weights.1 = y.1.1 → matrix = y.2.1 →
      ρ.array 1 [E.sameWeights.reading.tail - 1, E.sameWeights.reading.rows - 1] = E.sameWeights.reading.model.tailOf _ drawn.1 1 →
      ρ'.array 1 [E.sameWeights.reading.guard.tail - 1, E.sameWeights.reading.guard.rows - 1] = E.sameWeights.reading.safe.tailOf _ drawn.2 1 →
      ∀ second a b, online.prover second s a b [] = Check.strategyOf ((E.sameWeights.reading.at s).attemptBoth (plansOf E) W false () y drawn t [E.text] a b second) := by
  intro online
  have r := ready E s
  have one : E.sameWeights.reading.slots = 1 := (of_decide_eq_true E.passes.2).1.1
  have D : Describes E.sameWeights.parameters () E.sameWeights.reading () := ⟨MasterSound.sameBatch _ _, rfl, MasterSound.arrays_eq _ _, fun _ lt => MasterSound.clientArrays_eq _ _ lt, MasterSound.bitsReadArrays_eq _ _⟩
  have yes := D.same.passes
  have steers := Batch.steers (F := E.sameWeights.joint) (X := E.joint) (S := E.sameWeights.reading) ⟨rfl, rfl, rfl⟩ yes u.passes ruled
  rw [show E.sameWeights.reading.Format = files.IsWeights from (congrArg Prod.fst conditions_eq).symm] at steers
  have entry : (E.sameWeights.reading.at s).entry (plansOf E) W () y t [E.text] 0 = ⟨(online.masks [] 0).1, List.replicate 20 0, (online.masks [] 0).2, E.text.1, E.text.2⟩ :=
    entry_eq D steers r zero ruled met t [E.text] (slot := 0) r.slots
  refine ⟨entry, fun drawn rel verdict tables first last tape tape' second a b => ?_⟩
  let Φ := E.sameWeights.parameters
  have start := start_eq (x := y) (drawn := drawn) (format := fun c => bif c then Φ.safeguard else Φ.weights)
    (M := fun c _ => bif c then y.2.1 else y.1.1) (ρ := fun c => bif c then ρ' else ρ) D rfl
    ⟨rfl, rfl, encode_any (u.model _ (fun _ => True) s) tape _, encode_any (u.safe _ (fun _ => True) s) tape' _⟩ a b
  have same : (E.sameWeights.reading.at s).tables W () y [E.text] = (withArrays [(5, y.1.1), (12, y.2.1)] (σ s, 0)).1 := by
    rw [KL.Guarded.tables, tables]
    exact Function.update_eq_self 12 (twoTables (σ s) y.1.1 y.2.1)
  have k := steers.follows second s ((E.sameWeights.reading.at s).tables W () y [E.text]) t (fun σ κ => (second, σ, κ))
    (fun z σ κ => KL.allPass E.sameWeights.reading.config z σ κ ∧ (E.sameWeights.reading.at s).Served (plansOf E) W () y t [E.text] (second, KL.visible z σ, κ))
    (fun held => (∀ equation ∈ (Φ.batch second).equations, held.Solves equation) ∧
      E.sameWeights.iop.acceptsSlot () second held 0 (online.masks [] 0).1 E.text.1 E.text.2 ∧ Φ.readBits () second held 0 (online.masks [] 0).2 = some 0)
    ((E.sameWeights.reading.at s).startBoth (plansOf E) () y drawn a b) fun σ κ => by
      refine and_congr ?_ ?_
      · rw [D.same.batch]
        exact Top.keeps_eq _ _ _ _ _ _ σ κ (Iop.online_runs yes second) (KL.Pair.ran yes second).2.1
      rw [KL.Guarded.Served, show (E.sameWeights.reading.at s).slots = 1 from one]
      simp only [Nat.lt_one_iff, forall_eq, entry]
      refine and_congr ((MasterSound.clientAccepts_iff _ (MasterSound.meaning E.sameWeights) _ _ r.slots ..).trans (Iff.trans ?_ (imp_iff_right rel).symm)) ?_
      · show E.sameWeights.reading.client () _ _ _ _ _ = true ↔ E.sameWeights.reading.client () _ _ _ _ _ = true
        simp only [KL.Guarded.client, decide_eq_true_eq]
        simp only [Batch.ownPass_visible yes, Iop.outcomeOf]
      · rw [D.same.readVerdict_eq (D.bitsRead 0), KL.Guarded.verdictAt, verdict]
        show _ ↔ E.sameWeights.reading.read () _ _ _ = _
        simp only [KL.Guarded.read, Batch.ownPass_visible yes, Iop.outcomeOf]
  rw [KL.Guarded.attemptBoth, zero]
  refine Eq.trans ?_ k
  rw [← start, same, ← first, ← last]
  rfl

set_option maxHeartbeats 800000 in
theorem prove_coupled {secrets y σ σ' κ} (l : DomainSeparators) (fill : σ.2 = σ') (k : (G.tie E σ κ).Matches (x secrets) y) {own master : CommitOutput} (r : setup.kernel.Both F.planned)
    {n m} (d : KL.Tape p128 n m) {ρ' : RandomTape}
    (tape : ρ'.array 1 [(E.sameWeights.contents.half false).tail - 1, (E.sameWeights.contents.half false).rows - 1] = KL.tapeLeaf d 1 [(E.sameWeights.contents.half false).tail - 1, (E.sameWeights.contents.half false).rows - 1]) (h : Hash) {s} {root : Star.Side} {node : Bool → Star.Side}
    (string : s = (FlashProve.Compiler.drawString setup.kernel.index.pieces).evaluate (ruledHash h))
    (ownLies : Lies own (node false) (halfOf (files.contents 0).schedules false)) (rootLies : Lies master root (E.sameWeights.contents.half false))
    (shared : ∃ w, setup.kernel.Shares F.planned F.tables false (x secrets) s r w (node false).data.1 ∧ KL.Shows (node false) w) :
    let t := G.tie E σ κ; let D := t.free; let B := D.bondBy (t.blank, fun _ _ => 0, fun _ _ => 0)
    let d' : D.A.Drawn D.plans := KL.Final.Tied.retape [t.told.1.tail - 1, t.told.1.rows - 1] d
    KL.Shows root (D.name, ⟨(D.A.codeAt true).n, 16 * D.A.rows⟩, D.word (t.secret k) d') ∧
      D.A.CpIndex (D.root (t.secret k)) (D.A.tailOf D.plans d' 1) root.data.1 →
    Coupled (fun π (made : List Bytes) => π = ⟨E.text.1, E.text.2,
        { publishedStrings none (own, master) with batch := made.getD 0 [], slotString := made.getD 1 [] }, [made.getD 2 []]⟩)
      ((E.proveUnder (l.withReference κ) secrets.1 y σ' (own, Proofs.Plans.tapesOf r false) (master, ρ')).run h)
      ((B.own.bind fun o => (B.make (t.secret k, r, d') o s (B.order root node)).asExperimentStep).run (ruledHash h)) := by
  subst fill
  have := G.faithful
  have u := usable G E
  obtain ⟨-, matrix, retaped⟩ := (G.tie E σ κ).rootFacts (setup' := setup) k
  replace tape := tape.trans (retaped d).symm
  have weights := G.weights secrets; have rows := G.rows secrets; have branch := G.branch secrets
  have ownRoom := room_of (KL.Guarded.sides (Setup.vouched setup).passes).1 (KL.Guarded.planSides F.passes).1
  have ownRoom' := room_of (KL.Guarded.sides (Setup.vouched setup).passes).2 (KL.Guarded.planSides F.passes).2
  obtain rfl := G.base
  obtain ⟨X, W, meets, passes⟩ := F
  obtain rfl : X = _ := G.scrolls
  rintro t D B d' ⟨rootShows, index⟩
  obtain ⟨w, shared, ownShows⟩ := shared
  let z := t.secret k
  obtain ⟨V, f⟩ := t.each z
  obtain ⟨total, valid, admits, rel, verdict⟩ := f.meets ()
  obtain ⟨copies, indexed⟩ := f.shares () s r d' w _ _ shared index
  have met s := total.2.2.2 s _ _ _ valid (.inl admits)
  have light := Batch.batch_work (KL.Klv.honest_plain (S := E.sameWeights.reading) (honest E) rfl rfl rfl).1.2.2.1
  have one : E.sameWeights.reading.slots = 1 := (of_decide_eq_true E.passes.2).1.1
  have rounds := (MasterSound.sameBatch E.sameWeights _ : Iop.SameBatch _ E.sameWeights.reading).rounds_eq (p := ()) (mode := ()) (MasterSound.arrays_eq _ _) rfl
  simp only [SameWeightsProverDescription.proveUnder, RandomizedAlgorithm.run_bind, run_ruled, PMF.pure_bind, RandomizedAlgorithm.run_pure, run_bind', Src.run_step]
  rw [salted_bind]
  have tapes := Writer.salted_near (R := fun a b => a = tapeOf b) (h := h) (h' := ruledHash h) (tape := RandomTape.sample (plansOf E).slots (plansOf E).size)
    (tape' := FlashProve.Compiler.CodeToy.uniform (E.sameWeights.reading.Reel (plansOf E)))
    (Coupled.of_map_left tapeOf (by rw [Plans.run_sample, Plans.run_uniform]) fun _ _ => rfl) le_rfl 40
  let P := E.sameWeights.iop.under (l.withReference κ); let D₀ := t.plainly
  · refine tapes.map ?_
    rintro ⟨_, salts⟩ - ⟨τ, salts'⟩ - ⟨⟨⟩, near, -⟩
    obtain rfl : salts' = salts := near_eq near
    have ruled := Batch.ruled_batch (S := E.sameWeights.reading) (V := (D₀.W z).model) u.passes total.1
    have empty : P.drawString.evaluate (ruledHash h) = [] := by
      have : P.randomString = [] := congrArg (fun i : KL.Index => i.pieces) (index_empty E)
      rw [HolographicProtocol.drawString, this]; rfl
    have met₀ : (E.sameWeights.reading.at []).Met (plansOf E) ((D₀.W z).at [] (D₀.mix z)) ((D₀.W z).load [] (D₀.mix z)) () [⟨0, E.text.1, E.text.2⟩] := byKernel% (met [])
    have zero : ((D₀.W z).at [] (D₀.mix z)).model.branch ((D₀.W z).load [] (D₀.mix z)).1 = 0 := byKernel% branch
    replace rel : E.sameWeights.reading.relation ((D₀.W z).load [] (D₀.mix z)).1 () E.text.1 E.text.2 := byKernel% rel
    replace verdict : ((D₀.W z).at [] (D₀.mix z)).verdict () ((D₀.W z).load [] (D₀.mix z)) [E.text] 0 = 0 := byKernel% verdict
    obtain ⟨entry, plays⟩ := online_eq E u ruled (s := []) (W := (D₀.W z).at [] (D₀.mix z)) (y := (D₀.W z).load [] (D₀.mix z)) zero met₀ secrets.1 y σ.2 (Plans.tapesOf r false) ρ' τ
    obtain rfl := (List.cons.inj copies).1
    have ownTape : (Plans.tapesOf r false).array 1 [E.sameWeights.reading.tail - 1, E.sameWeights.reading.rows - 1] = E.sameWeights.reading.model.tailOf _ (D₀.join r d').1 1 :=
      (Top.array_eq _ _ _ ownRoom).trans (KL.Final.Proof.retape_leaf _ (of_decide_eq_true (KL.Guarded.planSides (S := E.sameWeights.reading) u.passes).1).2.1
        (room_of (KL.Guarded.sides (ready E []).passes).1 (KL.Guarded.planSides (S := E.sameWeights.reading) u.passes).1)).symm
    have indexed : (E.sameWeights.reading.at []).Indexed (plansOf E) ((D₀.W z).load [] (D₀.mix z)) (D₀.join r d') own.sample master.sample := by
      rw [← ownLies.data, ← rootLies.data]; exact byKernel% indexed
    have rows : (D₀.mix z).2.1 = y := if_pos rfl
    have root' : ((D₀.W z).load [] (D₀.mix z)).2.1 = y := byKernel% matrix
    have tape' : ρ'.array 1 [E.sameWeights.reading.guard.tail - 1, E.sameWeights.reading.guard.rows - 1] = E.sameWeights.reading.safe.tailOf (E.sameWeights.reading.plansOf (plansOf E) true) (D₀.join r d').2 1 := byKernel% tape
    have e := bond_eq (FlashProve.Compiler.searchesFind_on h) (D := D) (P := P) (p := ()) (byKernel% one) ((List.append_nil _).trans (List.append_nil _)).symm rfl (byKernel% light) (side := B.order root node)
      ownLies rootLies ownShows rootShows (online := E.onlineProver secrets.1 y σ.2 (Plans.tapesOf r false) ρ' (tapeOf τ)) (z := (z, r, d')) (t := τ) (s := s)
      (byKernel% (congrArg (fun e : FlashProve.Compiler.Sealed => (e.masks, e.replyMask, e.verdictMasks)) entry)) (fun second => by
        erw [empty]
        have a := Writer.plays_kernel (trees := 2 ^ 26) (plays (D₀.join r d') rel verdict
          (congrArg (twoTables (σ.2 []) _) (rows.trans root'.symm)) weights.symm root'.symm ownTape tape' second own.sample master.sample) (.inr rfl)
        have b := Writer.accepts_mono (agree' := fun _ _ => True) (fun _ _ _ => trivial) _ _ _ ((ready E []).accepts (zero.trans_lt ruled) met₀ indexed τ second)
        have c := rounds second [] own.sample master.sample
        exact ⟨byKernel% a, _, _, c, byKernel% b⟩)
      (t.blank, fun _ _ => 0, fun _ _ => 0) salts'
    exact byKernel% (congrArg (fun l : List Bytes => (⟨E.text.1, E.text.2, { publishedStrings none (own, master) with batch := l.getD 0 [], slotString := l.getD 1 [] }, [l.getD 2 []]⟩ : EqualityProof)) e).symm

end Proofs.Masters
