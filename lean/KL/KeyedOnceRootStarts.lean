-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/KeyedOnceRootStarts.lean: at any one-time indexes, the start of a tree's service is the provider's releases, and its coins open. After KL/KeyedRootTreeServes. -/
import KL.KeyedOnceRootGrove
import KL.KeyedOnceKitsRoom
import KL.KeyedRootTreeServes
noncomputable section
namespace KL.Keyed
open KL.Klv KL.Final FlashProve FlashProve.Compiler VerifiableInference HashCore.F128
namespace Root
variable {G : Grove} {side : ∀ kit, G.ring.circle.wheel.Drawn kit × Salts → DeterministicOracleAlgorithm Star.Seen} {hand : ∀ e, (G.ring.circle.tie e).bound.Hands}
/-- The coins open the root to the rows of its maker. -/
theorem twinFilesBy_opens {drawn h y} (m : y ∈ ((twinFilesBy side hand drawn).run (endRule.on h)).support) : let maker := G.ties.maker G.root
    ∀ rows : RootRows (G.ties.tie maker).root, rows.1 = (hand maker).2.rows → (y.2.1 G.root).1 = (commitRoot (G.site (G.ties.memberOf maker)).member.base (G.ties.tie maker).root rows y.1).evaluate h := by
  obtain ⟨z, u, rfl⟩ := Ride.mem_map_run m
  have posted (K : Star.Stock) y d h : ((K.release y d).evaluate h).1.1 = ((K.part.salted.release [] ((K.committer y d.1).salted d.2)).evaluate h).commitment := by simp only [Star.Stock.release, evaluate_bind, evaluate_pure]
  exact fun rows e => (congrArg (·.1) (strap_root u G.root)).trans ((posted ..).trans ((opens (G.ring.circle.tie (G.ties.maker G.root)).bound (rootIsTwin G) (hand _) (z.1 G.root :)).choose_spec h rows e))
set_option maxHeartbeats 800000 in
/-- They are the files on the first copies of any provers with these sides. -/
theorem twinFilesBy_files {x : G.ring.circle.Secrets} (provers : ∀ i, G.ring.TaggedParts i) (held : ∀ e, (G.ring.circle.tie e).bound.Hands) (twins : ∀ e, G.ties.guard e = false)
    (hands : ∀ e, (hand e).1.2.1 = (held e).1.2.1 ∧ (hand e).2.rows = (held e).2.rows ∧ (hand e).2.tables = (held e).2.tables) (drawn h)
    (same : ∀ i, let a := (side i (drawn i)).evaluate h; let b := (((provers i).node (G.site i).budget).sides (x.own i) (drawn i)).evaluate h; a.1 = b.1 ∧ a.2 false = b.2 false) :
    ((twinFilesBy side hand drawn).run h).map (·.2) = (Final.Ring.filesOf x provers (fun e => (G.ring.circle.tie e).bound.wide.only (held e)) drawn).run h := by
  have e : (fun e => ((G.ring.circle.tie e).bound.wide.only (hand e)).via (Prod.fst (β := Salts))) = fun e => ((G.ring.circle.tie e).bound.wide.only (held e)).via Prod.fst :=
    funext fun e => congrArg (Ridden.via · _) (only_twin _ (twins e) _ _ (hands e))
  refine ((congrArg (PMF.map _) (Ride.run_bind ..)).trans ((PMF.map_bind ..).trans (congrArg (PMF.bind _) (funext fun _ => PMF.pure_map ..)))).trans ?_
  refine (strap_files (side' := fun i => ((provers i).node (G.site i).budget).sides (x.own i)) (fun e => (G.ring.circle.tie e).bound.fits.1.trans (twins e)) h same).trans ?_
  let F (E : ∀ e, Ridden p128 Unit (G.ring.circle.wheel.Drawn (G.ties.memberOf e) × Salts)) := strapFiles (R := fun i => G.ring.circle.wheel.Drawn i × Salts) G.ties.memberOf G.ties.rootOf G.ties.maker (fun e => (G.ties.tie e).cut) E
    (fun i => ((provers i).node (G.site i).budget).sides (x.own i)) drawn
  exact congrArg (fun E => (F E).run h) e
end Root
namespace Tree
variable {T : Tree} (rule : T.Rule) (made : T.ring.Made)
namespace At
abbrev names (kit : Fin (T.last + 1)) := Final.Ring.namesAt (Final.Ring.tagsOf made) kit
abbrev honest (w : T.beside.Weights) (s : Beside.Safeguards T.beside) (kit : Fin (T.last + 1)) := let staff := (T.site kit).provider.toStaff
  Cards.Rooms.sideUnder (rule.kits.routines w s kit).tagged staff.someTagged (w.1 kit, s.1 kit) (names made kit)
theorem prover (w s kit r) : let staff := (T.site kit).provider.toStaff; let C := staff.tagged.named (names made kit)
    ((honest rule made w s kit).committers staff.someTagged (w.1 kit, s.1 kit) r).model = Once.modelProver C.S C.H { rule.kits.model w kit with } (w.1 kit) r := by
  intro staff C
  exact (congrArg (fun t : Witness ((T.beside.sets kit).setup 0).kernel.model => Once.modelProver C.S C.H { t with } (w.1 kit) r) (rule.kits.weightsAlone w s kit) :)
open Classical in
set_option maxHeartbeats 800000 in
theorem named (w s r h kit) : let staff := (T.site kit).provider.toStaff
    ((((honest rule made w s kit).release staff.someTagged (w.1 kit, s.1 kit) (r kit)).evaluate h).2.headD CodeToy.Argument.noFiles).names = (rule.namesAt made w r kit).evaluate h := by
  intro staff; let C := staff.tagged.named (names made kit)
  have k := Tree.Proof.named (U := staff.tagged.dressedTypes) (protocol := C.firstAt) (X := staff.troupe.Secrets) (Tape := fun _ => staff.troupe.S.Reel staff.troupe.H × Salts) (first := staff.someTagged)
    (honest := honest rule made w s kit) (x := (w.1 kit, s.1 kit)) (model := Once.modelProver C.S C.H { rule.kits.model w kit with } (w.1 kit)) Nat.one_pos (prover rule made w s kit) (r kit) h (by infer_instance)
  refine k.trans ?_
  simp only [Rule.namesAt, Rule.releaseAt, through_evaluate_bind]; rfl
theorem sides {U : ServiceTypes} {G X : Type} {Tape : U.Mode → Type} {protocol : U.Mode → Protocol U.Weights G ℕ} {honest : Honest protocol X Tape ℕ} {first x r} {model : (protocol first).model.Prover} (e : honest.first = first)
    (is : (honest.committers first x r).model = model) (h) (same : DecidableEq (protocol first).Name) : let both := (Ride.released honest x r).evaluate h
    let a := (((drawString (protocol first).randomString).bind fun string => ((protocol first).model.release string model).bind fun release => .done (string, release)).bind fun out =>
      (Star.sideOf out.2).bind fun side => (.done (out.1, fun _ => side) : DeterministicOracleAlgorithm Star.Seen)).evaluate h
    a.1 = (drawString (protocol first).randomString).evaluate h ∧ a.2 false = (Star.sideOf both.1).evaluate h := by
  subst e
  obtain rfl : same = (by clear same; infer_instance) := Subsingleton.elim ..
  simp only [through_evaluate_bind, evaluate_bind, evaluate_pure, Ride.released, release_model, ← is]
  exact ⟨rfl, rfl⟩
theorem sidesOf (A : Star.Node ℕ) (x r h) : let b := (A.sides x r).evaluate h; b.1 = (drawString A.first.randomString).evaluate h ∧ b.2 false = (Star.sideOf ((Ride.released A.honest x r).evaluate h).1).evaluate h := by
  simp only [Star.Node.sides, evaluate_bind, evaluate_pure, cond_false, and_self]
open Classical in
set_option maxHeartbeats 800000 in
theorem sameSides (rows s i r h) : let a := (rule.sideAt made (rule.weights rows) i r).evaluate h
    let b := ((((rule.rules rows s).proversAt (Final.Ring.tagsOf made) i).node (T.site i).budget).sides ((rule.secrets rows s).own i) r).evaluate h; a.1 = b.1 ∧ a.2 false = b.2 false := by
  let staff := (T.site i).provider.toStaff; let C := staff.tagged.named (names made i); let w := rule.weights rows
  have k := sides (U := staff.tagged.dressedTypes) (protocol := C.firstAt) (X := staff.troupe.Secrets) (Tape := fun _ => staff.troupe.S.Reel staff.troupe.H × Salts) (first := staff.someTagged)
    (honest := honest rule made w s i) (x := (w.1 i, s.1 i)) (model := Once.modelProver C.S C.H { rule.kits.model w i with } (w.1 i) r) rfl (prover rule made w s i r) h (by infer_instance)
  have k' := sidesOf (((rule.rules rows s).proversAt (Final.Ring.tagsOf made) i).node (T.site i).budget) ((rule.secrets rows s).own i) r h
  have a := k.1.trans (Eq.trans (by computes) k'.1.symm)
  have b := k.2.trans (Eq.trans (by computes) k'.2.symm)
  exact cast (by computes) (And.intro a b)
set_option maxHeartbeats 800000 in
theorem files (rows s) (r : ∀ kit, T.ring.circle.wheel.Drawn kit × Salts) (h) :
    ((Root.twinFilesBy (G := T.toGrove) (rule.sideAt made (rule.weights rows)) (fun e => ⟨_, rule.hand rows e⟩) r).run h).map (·.2) = ((rule.rules rows s).filesAt (Final.Ring.tagsOf made) r).run h := by
  have moves {setup base g} {t : Bound setup base g} (no : g = false) {W w s} (hand : t.Hand (W, w, s)) (W' s') : hand.rows = (moved no hand W' s').rows ∧ hand.tables = (moved no hand W' s').tables := ⟨rfl, rfl⟩
  have k := Root.twinFilesBy_files (G := T.toGrove) (side := rule.sideAt made (rule.weights rows)) (hand := fun e => ⟨_, rule.hand rows e⟩) (x := rule.secrets rows s) ((rule.rules rows s).proversAt (Final.Ring.tagsOf made))
    (fun e => ⟨_, (rule.rules rows s).hand e⟩) (fun e => (T.alone.1 e).1) (fun e => ⟨rfl, moves (T.alone.1 e).1 (rule.hand rows e) _ _⟩) r h fun i => cast (by computes) (sameSides rule made rows s i (r i) h)
  exact k.trans (by computes)
end At
theorem At.outset (A : Star.Node ℕ) (x f h) : let out r := (A.honest.release A.honest.first x r).evaluate h
    (Compiler.Kits.outset A x f).run h = ((A.honest.sample.bind fun own => .done (f own)).run h).map fun r => ((out r).1, (out r).2, [], none, r, []) := by
  intro out
  simp only [Compiler.Kits.outset, Ride.run_bind, Ride.run_step, PMF.pure_bind, PMF.map_bind]
  exact congrArg (PMF.bind _) (funext fun r => (ManyProofsKit.run_done ..).trans (Eq.trans (by rfl) ((congrArg (PMF.map _) (ManyProofsKit.run_done ..)).trans (PMF.pure_map ..)).symm))
set_option maxHeartbeats 800000 in
theorem At.begun (w s h ν kit) : let staff := (T.site kit).provider.toStaff; let out r := ((At.honest rule made w s kit).release staff.someTagged (w.1 kit, s.1 kit) r).evaluate h
    (rule.outsetAt made w s kit ν).run h = (((rule.kits.onceAt kit (made kit)).sample.bind fun own => .done (Grove.written (G := T.toGrove) kit ν own)).run h).map fun r => ((out r).1, (out r).2, [], none, r, []) := by
  intro staff out
  let own := Final.Beside.secrets s.1 w kit
  exact cast (by computes) (At.outset ((((rule.kits.routines w s kit).tagged.best.named (At.names made kit)).node staff.links staff.someTagged own (2 ^ 26) (T.site kit).budget).parts.node (T.site kit).budget) own (Grove.written (G := T.toGrove) kit ν) h)
set_option maxHeartbeats 800000 in
/-- **The start** is the releases, the names, root and twins. -/
theorem startsAt : Kits.Root.Starts (rule.providers.at made) (T.site · |>.budget) T.ring.draw (rule.outsetAt made) (rule.moreAt made) := fun rows s h => by
  let w := rule.weights rows
  have k ν := Star.each_map (h := h) (h' := h) (g := (rule.outsetAt made w s · ν)) _ (At.begun rule made w s h ν)
  refine (congrArg (PMF.map _) ((Ride.run_bind ..).trans (congrArg (PMF.bind · _) (Ride.run_bind ..)))).trans (.trans ?_ (congrArg (PMF.bind · _) (Ride.run_bind ..)).symm)
  rw [PMF.bind_bind, PMF.map_bind, PMF.bind_bind]
  refine congrArg (PMF.bind _) (funext fun ν => (congrArg (fun p => PMF.map _ (PMF.bind p _)) ((Ride.run_bind ..).trans (congrArg (PMF.bind · _) (k ν)))).trans ?_)
  rw [PMF.bind_bind, PMF.bind_map, PMF.map_bind]
  refine congrArg (PMF.bind _) (funext fun r => ?_)
  rw [Function.comp_apply]
  refine (congrArg (PMF.map _) (Proof.after ..)).trans ?_
  refine (congrArg (PMF.map _) (Ride.run_bind ..)).trans ?_
  refine (congrArg (fun p => PMF.map _ (PMF.bind p _)) (Eq.trans (by computes) (At.files rule made rows s r h).symm)).trans ?_
  refine (congrArg (PMF.map _) (PMF.bind_map ..)).trans ?_
  refine (PMF.map_bind ..).trans ?_
  refine congrArg (PMF.bind _) (funext fun y => (PMF.pure_map ..).trans (congrArg PMF.pure ?_))
  have a := funext fun kit => (Beside.namedReleased rule.kits kit (At.names made kit) w s (r kit) h).1
  have b := funext fun kit => (Beside.namedReleased rule.kits kit (At.names made kit) w s (r kit) h).2
  exact Prod.ext (cast (by computes) a) (Prod.ext (funext fun kit => At.named rule made w s r h kit) (Prod.ext rfl (Prod.ext (cast (by computes) b) rfl)))
/-- **The coins** open the root and the safeguards' digests. -/
theorem opensAt : Kits.Root.Opens (rule.providers.at made) := fun rows s _ _ =>
  ⟨fun _ m => Root.twinFilesBy_opens (G := T.toGrove) m rows.1 (rule.rows rows _).symm, fun _ => (Beside.onceCoins rule.kits _ _ _ s _ _).2⟩
end Tree
end KL.Keyed
