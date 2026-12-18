-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Joint.Defs
import Proofs.Masters.Release
import Proofs.Sites.Main

open scoped Proofs.Conditions

/-! A site as a kit of the implementation, and what its ties need. -/

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Proofs.Joint
open Statements Proofs.Prover Proofs.Sites HashCore.F128
open FlashProve.Compiler (Star.Side Star.Posted Star.Node Kits.Master Kits.outset)
open KL.Final (Chair HallBy FloorBy JoinedBy)
open VerifiableInference (RandomizedOracleAlgorithm)
open Proofs.Witnesses (src)

theorem cells_le {n} (V : Installation n) (i) {I : Type} {C : KL.Troupe p128 I} {format} (k : Sized C (V.offline i) format) :
    max (C.S.plansOf C.H false).size (C.S.plansOf C.H true).size ≤ V.cells :=
  have le g : _ ≤ V.cells := (k.cells g).ge.trans (Finset.le_sup (f := fun (i, g) => (V.offline i g).cells) (Finset.mem_univ (i, g)))
  max_le (le false) (le true)

section
variable {S : CoService} {T : Tables S.verifierDescription} (s : Staffed S T)

abbrev ownTables : (srcSite S s.staff).member.Tables := s.tables

theorem troupe_sides {I : Type} (C : KL.Troupe p128 I) (L first blank trees budget x r h) : let a := ((C.node L first blank trees budget).sides x r).evaluate h
    a.1 = (FlashProve.Compiler.drawString C.S.index.pieces).evaluate h ∧ ∀ g, a.2 g = Masters.firstSide C.S C.H C.W x r h g := by
  have k : (FlashProve.Compiler.Ride.released (C.node L first blank trees budget).honest x r).evaluate h = _ :=
    FlashProve.Compiler.Ride.release_at (P := C.firstAt first) rfl _ _
  simp only [FlashProve.Compiler.Star.Node.sides, Src.evaluate_bind, Src.evaluate_pure]
  refine ⟨rfl, fun g => ?_⟩
  cases g
  exacts [congrArg (fun a => (FlashProve.Compiler.Star.sideOf a.1).evaluate h) k, congrArg (fun a => (FlashProve.Compiler.Star.sideOf a.2).evaluate h) k]

theorem lies_at {C : CommitmentFormat} {half} (symbols : C.copySymbols = (Masters.copySize half).symbols) {r : CommitOutput} {fresh : Salts} {copy : ℕ → Bytes} {h name r'}
    (long : ∀ p, (copy p).length = 16 * half.rows) (full : FlashProve.Compiler.Salts.Full fresh 32)
    (sent : r.sent = (copy, ((C.oracle true).build (fun p => fresh (1, 1, p)) copy).evaluate h)) (same : Writer.SameRelease h name C.copySymbols r r') :
    Masters.Lies r ((FlashProve.Compiler.Star.sideOf r').evaluate h) half := by
  obtain ⟨tree, e, t⟩ := same.trees
  simp only [FlashProve.Compiler.Star.sideOf, Src.evaluate_bind, Src.evaluate_pure, e]
  refine ⟨same.statement, congrArg (·.1) same.data, symbols ▸ t, fun p lt => ?_⟩
  show r.sent.1 p = ((tree.opening [p]).drop 32).take (16 * half.rows)
  have salt : (fresh (1, 1, p)).length = 32 := (full _).trans (by simp [FlashProve.Compiler.zeroSalts, FlashProve.Compiler.littleEndian])
  rw [t.2 [p] (by simpa [symbols] using lt), sent]
  simp only [OracleFormat.build, DeterministicAlgorithm.evaluate_bind]
  rw [if_neg (by simp [OracleFormat.InFours, CommitmentFormat.oracle])]
  simp only [DeterministicAlgorithm.evaluate_bind, DeterministicAlgorithm.evaluate_pure, CommitmentFormat.oracle, List.flatMap_singleton,
    List.append_assoc, List.take_of_length_le salt.le, List.drop_left' salt, List.take_left' (long p)]

set_option maxHeartbeats 1000000 in
theorem staff_lies {files : ParsedVerifierDescription} [files.Faithful] {T : Tables files} {contents batches} {staff : files.rooms.Staff} (of : Witnesses.OfStaff contents T batches staff)
    (admitted : ∀ secrets p texts, batches secrets p texts → files.iop.Admitted p (Witnesses.requestsOf texts)) (v : Under.Variant files)
    (alone classes secrets h d) (r : staff.troupe.S.Both staff.troupe.H × Salts) (k : Drawn d r) :
    let releases := ((v.provers (T.provers contents alone classes)).commitOutputs secrets d.1 none d.2 d.2).evaluate (ruledHash h)
    let C := staff.tagged.best.named (files.rooms.namesTagged (v.bytes h))
    Masters.Lies releases.1 (Masters.firstSide C.S C.H C.W (src secrets) r (ruledHash h) false) (halfOf (files.contents 0).schedules false) := by
  have held := (Under.staff_held v files.full_outputsAgree files.full_verdictsAgree of admitted alone classes secrets staff.blank h h d r k.1 k.2.1).1
  obtain rfl : staff.plans = contents := of.plans
  obtain ⟨_, salts⟩ := d; obtain ⟨r, σ⟩ := r
  obtain rfl : σ = salts := k.salts
  obtain ⟨⟨⟩, -, full, -⟩ := k
  let H := v.provers (T.provers staff.plans alone classes); let S := (files.rooms.setup 0).kernel
  let y := (v.names).stamped (S.tagsOf (v.made h))
  have e := (Keyed.first_lifted (H := H) (v.pasting_rooms h) full held.shaped held.once).1
  have hands := Batch.hands (Witnesses.accepted_of_rooms (files := files) staff.accepted) staff.meets of.once (Batch.enough_page _) alone classes secrets (v.points h (y := y) ⟨rfl, rfl⟩)
  have opens := hands.begins.opens (src secrets) r
  have sizes : Setup.Sizes (files.contents 0).schedules := Setup.sizes_of_passes (files.kernel_passes 0)
  let s := v.iop.drawString.evaluate (ruledHash h)
  have string : (FlashProve.Compiler.drawString S.index.pieces).evaluate (ruledHash h) = s := Writer.string_eq (P := files.iop)
  have same := Writer.release_eq (S := (v.direct h).weights) (linking := false) (layout := (S.named y).model.schemeLayout) (FlashProve.Compiler.searchesFind_on h) (v.sides h).matches.1.1 nofun
    (fun a b => (opens.work a b).1) (trees := 2 ^ 26) (by norm_num) (secret := secrets.1) (c := ((H.direct (v.keys h)).committers secrets (Plans.tapesOf r) none).1)
    (have c := hands.model r s; ⟨byKernel% c.1, byKernel% c.2, byKernel% c.3, byKernel% c.4⟩) (opens.model s (fun _ _ => True) fun _ _ => trivial) (.refl _ σ) (.refl _ σ)
  intro releases C
  rw [show releases = _ from e, Keyed.release_eq]
  let bare := ((v.direct h).weights.commitOutput false false s secrets.1 ((H.direct (v.keys h)).committers secrets (Plans.tapesOf r) none).1 σ σ).evaluate (ruledHash h)
  have lies := lies_at (C := files.format false) (half := halfOf (files.contents 0).schedules false) (r := bare) (fresh := σ) (copy := ((H.direct (v.keys h)).committers secrets (Plans.tapesOf r) none).1.copy s) rfl
    (fun p => (Masters.length_column ..).trans (by have := sizes.rows; show 16 * (_ - 1 + 1) = 16 * (files.contents 0).schedules.model.rows; congr 1; exact Nat.sub_add_cancel this)) full
    (by simp only [bare, Encoding.commitOutput, DeterministicAlgorithm.evaluate_bind, DeterministicAlgorithm.evaluate_pure]; rfl) same.1
  simp only [Masters.firstSide]
  erw [string]
  exact ⟨byKernel% lies.1, byKernel% lies.2, byKernel% lies.3, byKernel% lies.4⟩

theorem seat_shown (u : Chair) (T) (formed : u.Formed) (marks x h r) : let A := u.stampedNode T marks; let C := u.stampedTroupe T marks
    u.keep T marks r ∈ (A.honest.sample.run h).support → ∀ g, let a := (A.sides (u.hold T marks x) (u.keep T marks r)).evaluate h
    ∃ w, KL.Spun.Shares C.S C.H C.W g (u.hold T marks x) a.1 r.1 w (a.2 g).data.1 ∧ KL.Shows (a.2 g) w := by
  intro A C m g
  have free (h') : A.honest.sample.run h = A.honest.sample.run h' :=
    (Writer.run_withSalts (FlashProve.Compiler.CodeToy.uniform _) _ _ _ h).trans
      (Eq.trans (by rw [Plans.run_uniform, Plans.run_uniform]) (Writer.run_withSalts (FlashProve.Compiler.CodeToy.uniform _) _ _ _ h').symm)
  exact ((KL.Final.Chair.steadyTagged (s := u) T formed).1.1.named (u.stampedNames marks)).shown (L := u.plans.links u.papers.pair) (first := u.someTagged)
    (blank := u.hold T marks (u.blank T)) (trees := 2 ^ 26) (budget := u.budget) _ h _ ((congrArg (u.keep T marks r ∈ PMF.support ·) (free _)).mp m) g
end

theorem same_bytes {kinds} (rooms : KL.Final.Rooms kinds) (b) {marks made : KL.Stamps} (e : ∀ g, (marks g).tag = (made g).tag) : rooms.stamped b marks = rooms.stamped b made :=
  congrArg b.stamped (funext fun g => by simp only [KL.Guarded.tagsOf, e])

theorem variant_index {files : ParsedVerifierDescription} (v : Under.Variant files) (g : Bool) : let S := (files.rooms.setup 0).kernel
    IsIndex (bif g then v.iop.safeguard.index else v.iop.weights.index) (KL.Guarded.stack S g, (files.rooms.sealed v.b 0).onceFrame g) := by
  have k := files.commitIndex_eq 0 g
  cases g
  · refine v.model.trans ((congrArg (Option.map _) k).trans ?_); unfold KL.Guarded.hasIndex; split <;> rfl
  · refine v.guard.trans ((congrArg (Option.map _) k).trans ?_); unfold KL.Guarded.hasIndex; split <;> rfl

theorem variant_named {files : ParsedVerifierDescription} (v : Under.Variant files) : let S := (files.rooms.setup 0).kernel.named v.names; let F := (files.rooms.sealed v.b 0).onceFrame
    IsIndex v.iop.weights.index (KL.Guarded.stack S false, F false) ∧ IsIndex v.iop.safeguard.index (KL.Guarded.stack S true, F true) := by
  have k := Under.sides_named (files.kernel_passes 0) rfl (files.formedOnce 0).2.1 v.names (files.rooms.sealed v.b 0).onceFrame (files.weights_eq 0) (files.safeguard_eq 0)
  have a : v.iop.weights = _ := (congrArg (fun index => ({ v.iop.weights with index } : Encoding _)) v.model).trans (Under.reformat_eq (files.format false) ..)
  have b : v.iop.safeguard = _ := (congrArg (fun index => ({ v.iop.safeguard with index } : Encoding _)) v.guard).trans (Under.reformat_eq (files.format true) ..)
  exact ⟨(congrArg Encoding.index a).trans k.1.index_eq, (congrArg Encoding.index b).trans k.2.index_eq⟩

end Proofs.Joint
