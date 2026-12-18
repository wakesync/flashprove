-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/KeyedRootKeysTree.lean: completeness and zero knowledge for the prover of KL/KeyedRootKeys on a tree. After KL/KeyedOnceRootStarts, KeyedGRunKitsKeysBelow and KeyedRootRunSecure. -/
import KL.KeyedRootKeysHides
import KL.KeyedRootRunSecure
import KL.KeyedGRunKitsKeysBelow
noncomputable section
open scoped ENNReal Classical
namespace KL.Keyed
open FlashProve FlashProve.Compiler VerifiableInference Counted CommitAndProve.Preprocessing
open CommitAndProve (OracleAlgorithm)
namespace Kits.Root
variable {K : Kits} {R : K.Root} {Key : Type}
theorem derivedHides {X Drawn A B : Type} {n : ℕ} {first : DeterministicOracleAlgorithm X} {D : R.Several X n} {budget} {draw : RandomizedOracleAlgorithm Drawn} {outset more} (plan : KeyPlan K.Turn) {w s c a b}
    (few : first.asExperimentStep.QueryBound c) (asks : ∀ i x, (((D.one i).at x).whole budget draw (outset i x) (more i x) w s).AsksAtMost a b 0) {S : ServiceSimulator R.slotFace A B} {leak admits turns q parts ε}
    (zk : ZeroKnowledgeBy S (slotService D first budget draw outset more w s) leak (Limits.all admits turns q parts) ε) :
    ZeroKnowledgeBy S (Keyed.Proof.RootKeys.derived first D budget draw outset more plan w s) leak (Limits.all admits turns q parts) (ε + KeyPlan.price (q + (c + a) + turns * b) turns + 1 / 2 ^ 250) :=
  ((derivedDrawsHide _ _ (drawn_asks fun i => asks_behind (P := D.one i) few (asks i)) (AsRun.Proof.costs (I := R.slotFace) _ plan _ _ _)).2 _ _ _ zk).underRule endRule_rare
open KL.Keyed.Proof.Serving hiding opening keys committed Kept in open KL.Keyed.Kits.Proof.Serving (forM_passes) in
theorem opensAlways {provider : R.Provider} {key : Key → K.Place × ℕ} (opens : Opens provider) (f rows safeguards) : false ∉ (((argument provider key).opens ((), ()) rows safeguards).run f).support := fun m => by
  obtain ⟨⟨cm, π, mst⟩, m₁, m⟩ := mem_then.1 m
  obtain ⟨⟨cm', π', st⟩, m₂, m⟩ := mem_then.1 m
  obtain ⟨r, -, made, hm, rfl, rfl, rfl, rfl, rfl, z⟩ := Root.Proof.committed (key := key) (st := (none, st)) m₁ (mem_then.2 ⟨_, m₂, mem_done.2 rfl⟩)
  obtain rfl := (Prod.mk.inj z).2
  obtain ⟨a, ha, m⟩ := mem_then.1 m
  obtain ⟨b, hb, m⟩ := mem_then.1 m
  have k := opens rows safeguards r f
  obtain ⟨c, hc, ha⟩ := mem_then.1 ha
  rw [Root.Proof.run_step, PMF.mem_support_pure_iff] at hc
  have ha : a = true := (mem_done.1 ha).trans (decide_eq_true (hc.trans (k.1 made hm).symm))
  have said {a} {check : Check Unit} (m : a ∈ ((decides check).run f).support) (yes : Check.at (endRule.on f) check = some ()) : a = true := (PMF.mem_support_pure_iff ..).1 (run_decides yes ▸ m)
  have hb := said hb (forM_passes (fun master => by rw [Check.at_bind, Check.at_liftM, Option.bind_some, Check.at_guard]; exact if_pos (k.2 master).symm) _)
  have bad := mem_done.1 m
  rw [ha, hb] at bad; cases bad
variable {Y : K.Outers} {compare : Twinned Y} {P : R.Providers Y.Made} {key : Key → Y.seals.Place × ℕ} {index : DeterministicOracleAlgorithm (Key → Paths.Indexed Y.Tag)} {T : Prover (byKit (P.behind Y.make) (Y.seals.names key))}
open Seals.ByKit (budget budgetBelow)
theorem provedComplete (keeps : ∀ master, K.guardOf (K.keeper master) = master) (opened : ∀ x, Opens (P.at x)) (within : T.Within) {Q : Relation Key R.Rows K.Safeguards (Option Request) (Option Unit)} {bound}
    (k : Completeness Q (((pins compare P key index).byKey (onceByKit compare P key index) id).argument fun name => (key name).1.1) bound 0) :
    Completeness Q ((pinnedProver compare index T).linking.argument fun name => (key name).1.1) bound 0 := by
  refine Prover.completeness (Pins.proverWithin _ _ (CommitKeys.proverWithin _ _ (Proved.within within))) (fun f => ⟨_, by simp only [Pins.argument, CommitAndProve.run_bind, Served.steady, PMF.pure_bind]; rfl⟩) (fun f ck w s m => opensAlways (key := Y.seals.names key) (provider := P.behind Y.make) (fun w s r h => opened r.1 w s r.2 h) f w s ?_) k
  refine (congrArg (false ∈ PMF.support ·) ?_).mp m
  simp only [Argument.opens, Pins.argument, pins, CommitKeys.argument, sealedBy, CommitAndProve.run_bind, OracleAlgorithm.run, PMF.bind_bind, PMF.pure_bind, Indexed.Proof.run_reading]
  refine congrArg _ (funext fun a => congrArg _ (funext fun b => congrArg₂ _ rfl (funext fun x => ?_)))
  simp only [argument, Kits.argument, Outers.Own.Proof.master_ofFn, keeps]
theorem provedHidden {first each turns n m : ℕ} {links N : K.Kit → ℕ} {Rel : Relation (Key × Y.Tag) R.Rows K.Safeguards Request Unit} {Rel' : Relation Key R.Rows K.Safeguards Request Unit}
    (same : ∀ name tag, Rel.holds (name, tag) = Rel'.holds name ∧ Rel.takes (name, tag) = Rel'.takes name) (short : FewAlg index first Any ∧ ∀ place made heads proof, FewAlg (Y.seals.pasted place made heads proof) each Any) (makes : FewAlg Y.make n Any)
    (pastes : ∀ kit (made own : Bool → Paths.Indexed Y.Tag), let M := K.modes kit; let keys := (Y.outer kit).keys made
      (∀ c π, FewAlg (Once.pasted M.model M.randomString (keys.1, own false) c π) m Any) ∧ ∀ c π, FewAlg (Once.pasted (K.part kit) M.randomString (keys.2, own true) c π) m Any) {ζ}
    {S : (byKit (P.behind Y.make) (Y.seals.names key)).Simulator Unit} (hidden : ZeroKnowledge Rel.withLinks (Proved.below T) (budgetBelow Y.seals key turns links N) ((T.simulator S).linked _) ζ) (rows safeguards) :
    let X := (pinnedByKit compare P key index rows safeguards S).provedBy (pinnedProver compare index T)
    ZeroKnowledge Rel'.withLinks (X.linking.argument fun name => (key name).1.1) (budget key turns links N) (X.simulator.linked _) fun q => ζ (q + (n + 2 * (n + (K.last + 1) * m)) + turns * each + first) + 1 / 2 ^ 250 + 1 / 2 ^ 250 := by
  let O := ahead compare P key index
  have brief : FewAlg O.index n fun made => (∀ c π, FewAlg (O.pasteModel made.1 c π) (n + (K.last + 1) * m) Any) ∧ ∀ c π, FewAlg (O.pasteSafeguards made.2 c π) (n + (K.last + 1) * m) Any :=
    FewAlg.bind makes (fun x _ => ⟨fun _ _ => FewAlg.bind makes (fun y _ => FewAlg.bind (Each.few fun kit => (pastes kit (x kit) (y kit)).1 ..) (fun _ _ => trivial) (by omega)) (Nat.le_add_right ..),
      fun _ _ => FewAlg.bind makes (fun y _ => FewAlg.bind (Each.few fun kit => (pastes kit (x kit) (y kit)).2 ..) (fun _ _ => trivial) (by omega)) (Nat.le_add_right ..)⟩) le_rfl
  have a := CommitKeys.proverHides (T := sealedProver T index endRule) O checkLinkAt (fun h => ⟨_, Held.index_run h⟩) brief (Proved.sealedHides same short hidden)
  exact Pins.proverHides (M := onceByKit compare P key index) (T := O.prover (sealedProver T index endRule) checkLinkAt) (pins compare P key index) id 0 (fun f => ⟨_, Served.steady f⟩) a
end Kits.Root
namespace Root
open KL.Klv KL.Bond KL.Final HashCore.F128
open RandomizedOracleAlgorithm (each)
theorem each_pure : ∀ {n} {α : Fin n → Type} (a : ∀ i, α i), (RandomizedOracleAlgorithm.each fun i => .done (a i)) = RandomizedOracleAlgorithm.done a
  | 0, _, _ => congrArg RandomizedOracleAlgorithm.done (funext (·.elim0))
  | _ + 1, _, a => by simp only [RandomizedOracleAlgorithm.each, RandomizedOracleAlgorithm.bind, each_pure fun i => a (Fin.succ i)]; exact congrArg _ (funext (Fin.cases rfl fun _ => rfl))
theorem strap_fixed {n m k : ℕ} {memberOf : Fin k → Fin n} {rootOf : Fin k → Fin m} {maker : Fin m → Fin k} {cut : Fin k → List ℕ} {R : Fin n → Type} {E : ∀ e, Ridden p128 Unit (R (memberOf e))} {side side' : ∀ i, R i → DeterministicOracleAlgorithm Star.Seen} {r : ∀ i, R i}
    (twins : ∀ e, (E e).front = false) (h) (same : ∀ i, let a := (side i (r i)).evaluate h; let b := (side' i (r i)).evaluate h; a.1 = b.1 ∧ a.2 false = b.2 false) :
    ((fixed h (strapDrawn memberOf rootOf maker cut E side r)).bind fun y => .done y.2) = fixed h (strapFiles memberOf rootOf maker cut E side' r) := by
  have order e (root) : ((E e).bond ((), r _)).order root ((side _ (r (memberOf e))).evaluate h).2 = ((E e).bond ((), r _)).order root ((side' _ (r (memberOf e))).evaluate h).2 := funext fun c => by
    unfold Star.Bond.order; split; swap; · rfl
    rename_i u; rw [u, show ((E e).bond ((), r _)).front = false from twins e]; exact (same _).2
  simp only [strapDrawn, strapFiles, Star.Stock.make, fixed_bind, fixed_each, fixed_step, fixed, each_pure, each_then, Ride.assoc, RandomizedOracleAlgorithm.bind, order, fun i => (same i).1]
variable {G : Grove} {side : ∀ kit, G.ring.circle.wheel.Drawn kit × Salts → DeterministicOracleAlgorithm Star.Seen} {hand : ∀ e, (G.ring.circle.tie e).bound.Hands}
set_option maxHeartbeats 800000 in
theorem twinFilesBy_fixed {x : G.ring.circle.Secrets} (provers : ∀ i, G.ring.TaggedParts i) (held : ∀ e, (G.ring.circle.tie e).bound.Hands) (twins : ∀ e, G.ties.guard e = false)
    (hands : ∀ e, (hand e).1.2.1 = (held e).1.2.1 ∧ (hand e).2.rows = (held e).2.rows ∧ (hand e).2.tables = (held e).2.tables) (drawn h)
    (same : ∀ i, let a := (side i (drawn i)).evaluate h; let b := (((provers i).node (G.site i).budget).sides (x.own i) (drawn i)).evaluate h; a.1 = b.1 ∧ a.2 false = b.2 false) :
    fixed h (Final.Ring.filesOf x provers (fun e => (G.ring.circle.tie e).bound.wide.only (held e)) drawn) = (fixed h (twinFilesBy side hand drawn)).bind fun y => .done y.2 := by
  have e : (fun e => ((G.ring.circle.tie e).bound.wide.only (hand e)).via (Prod.fst (β := Salts))) = fun e => ((G.ring.circle.tie e).bound.wide.only (held e)).via Prod.fst :=
    funext fun e => congrArg (Ridden.via · _) (only_twin _ (twins e) _ _ (hands e))
  refine Eq.symm ((congrArg (RandomizedOracleAlgorithm.bind · _) (fixed_bind ..)).trans ((Ride.assoc ..).trans ?_))
  refine (strap_fixed (side' := fun i => ((provers i).node (G.site i).budget).sides (x.own i)) (fun e => (G.ring.circle.tie e).bound.fits.1.trans (twins e)) h same).trans ?_
  let F (E : ∀ e, Ridden p128 Unit (G.ring.circle.wheel.Drawn (G.ties.memberOf e) × Salts)) := strapFiles (R := fun i => G.ring.circle.wheel.Drawn i × Salts) G.ties.memberOf G.ties.rootOf G.ties.maker (fun e => (G.ties.tie e).cut) E
    (fun i => ((provers i).node (G.site i).budget).sides (x.own i)) drawn
  exact congrArg (fun E => fixed h (F E)) e
end Root
namespace Tree
open KL.Klv KL.Final HashCore.F128
variable {T : Tree}
theorem At.outsetFixed (A : Star.Node ℕ) (x f h) : let out r := (A.honest.release A.honest.first x r).evaluate h
    fixed h (Compiler.Kits.outset A x f) = (fixed h (A.honest.sample.bind fun own => .done (f own))).bind fun r => .done ((out r).1, (out r).2, [], none, r, []) := by
  simp only [Compiler.Kits.outset, fixed_bind, fixed_step, fixed, Ride.assoc, RandomizedOracleAlgorithm.bind]; rfl
section
variable (rule : T.Rule) (made : T.ring.Made)
set_option maxHeartbeats 800000 in
theorem At.filesFixed (rows s) (r : ∀ kit, T.ring.circle.wheel.Drawn kit × Salts) (h) :
    fixed h ((rule.rules rows s).filesAt (Final.Ring.tagsOf made) r) = (fixed h (Root.twinFilesBy (G := T.toGrove) (rule.sideAt made (rule.weights rows)) (fun e => ⟨_, rule.hand rows e⟩) r)).bind fun y => .done y.2 := by
  have moves {setup base g} {t : Bound setup base g} (no : g = false) {W w s} (hand : t.Hand (W, w, s)) (W' s') : hand.rows = (moved no hand W' s').rows ∧ hand.tables = (moved no hand W' s').tables := ⟨rfl, rfl⟩
  have k := Root.twinFilesBy_fixed (G := T.toGrove) (side := rule.sideAt made (rule.weights rows)) (hand := fun e => ⟨_, rule.hand rows e⟩) (x := rule.secrets rows s) ((rule.rules rows s).proversAt (Final.Ring.tagsOf made))
    (fun e => ⟨_, (rule.rules rows s).hand e⟩) (fun e => (T.alone.1 e).1) (fun e => ⟨rfl, moves (T.alone.1 e).1 (rule.hand rows e) _ _⟩) r h fun i => cast (by computes) (At.sameSides rule made rows s i (r i) h)
  exact Eq.trans (by computes) k
theorem _root_.KL.Keyed.Beside.Proof.onceStill' (w s made kit) : ((rule.kitsAt made).service w s kit).Still := fun _ _ _ => ⟨_, rfl⟩
set_option maxHeartbeats 800000 in
theorem begunAt : Kits.Root.Begun (rule.providers.at made) (T.site · |>.budget) T.ring.draw (rule.outsetAt made) (rule.moreAt made) := fun rows s h => by
  let w := rule.weights rows
  let out kit r := ((At.honest rule made w s kit).release (T.site kit).provider.toStaff.someTagged (w.1 kit, s.1 kit) r).evaluate h
  refine ⟨fun r => (default, fun kit => out kit (r kit)), ?_, fun r kit => ⟨(Beside.namedReleased rule.kits kit (At.names made kit) w s (r kit) h).1.symm, (Beside.namedReleased rule.kits kit (At.names made kit) w s (r kit) h).2.symm, (At.named rule made w s r h kit).symm⟩⟩
  have k ν kit : fixed h (rule.outsetAt made w s kit ν) = (fixed h ((rule.kits.onceAt kit (made kit)).sample.bind fun own => .done (Grove.written (G := T.toGrove) kit ν own))).bind fun r => .done ((out kit r).1, (out kit r).2, [], none, r, []) := by
    let staff := (T.site kit).provider.toStaff; let own := Final.Beside.secrets s.1 w kit
    exact cast (by computes) (At.outsetFixed ((((rule.kits.routines w s kit).tagged.best.named (At.names made kit)).node staff.links staff.someTagged own (2 ^ 26) (T.site kit).budget).parts.node (T.site kit).budget) own (Grove.written (G := T.toGrove) kit ν) h)
  refine (fixed_bind ..).trans ((congrArg (RandomizedOracleAlgorithm.bind · _) (fixed_bind ..)).trans ((Ride.assoc ..).trans (.trans (congrArg _ (funext fun ν => ?_)) ((congrArg (RandomizedOracleAlgorithm.bind · _) (fixed_bind ..)).trans (Ride.assoc ..)).symm)))
  refine (congrArg (RandomizedOracleAlgorithm.bind · _) ((fixed_bind ..).trans (congrArg (RandomizedOracleAlgorithm.bind · _) ((fixed_each ..).trans ((congrArg _ (funext (k ν))).trans (each_then ..)))))).trans ?_
  refine (Ride.assoc ..).trans ((Ride.assoc ..).trans (congrArg₂ _ (fixed_each ..).symm (funext fun r => ?_)))
  exact (fixed_bind ..).trans ((congrArg (RandomizedOracleAlgorithm.bind · _) (Eq.trans (by computes) (At.filesFixed rule made rows s r h))).trans (Ride.assoc ..))
set_option maxHeartbeats 800000 in
attribute [local irreducible] Service.AsksAtMost in
theorem asksAt (formed : T.ring.FormedOnce) (room : T.ring.HasRoom) (w s) : ((rule.providers.at made).whole (T.site · |>.budget) T.ring.draw (rule.outsetAt made) (rule.moreAt made) w s).AsksAtMost (2 ^ 61) (2 ^ 53 + 2 ^ 48) 0 := by
  let other : T.ring.Other := ⟨fun i => ⟨(T.site i).provider, rfl, rfl⟩, T.tables, fun e => ⟨_, (T.ties.tie e).equal⟩⟩
  obtain ⟨-, hands, e⟩ := Final.Ring.Once.filed (J := T.ring.runBy other) (x := rule.secrets w s) (rule.rules w s)
  let o : T.ring.Other := { other with tables := Final.Ring.Proof.adopting (J := T.ring.runBy other) (rule.rules w s) }; let K := T.ring.runBy o; let t := Final.Ring.tagsOf made
  have f := Final.Ring.Once.formed' (J := K) formed
  have files := Final.Ring.Once.filesMeek (J := K) t f hands (Final.Ring.Proof.roomBy (other := o) room)
  have k := (Final.Ring.Once.meek (J := K) t (x := (rule.secrets w s).taking _) f (fun i => (room.renews i).1) room.roots.few.1 files.1 files.2).2.1
  have u := (e t ((rule.rules w s).filesAt t)).1.trans (congrArg _ (e t ((rule.rules w s).filesAt t)).2)
  exact (congrArg (fun S : Service T.ring.taggedFace => S.AsksAtMost _ _ _) ((rule.wholeAt_isRing made w s).trans u)).mpr k
end
variable [Lifetime] {Key : Type} {seating : Seating (Beside.kits T.beside).Place} (run : T.Run seating) (keys : KeyPlan (Beside.tagged T.beside).Turn) {standIn : T.ring.circle.Secrets}
  {links N : Fin (T.last + 1) → ℕ} {turns : ℕ} (within : ∀ kit, links kit ≤ (T.site kit).budget.links ∧ N kit ≤ (T.site kit).budget.batches) (few : turns ≤ Lifetime.turns)
  (room : T.ring.HasRoom) (quiet : standIn.Quiet) (stands : Final.Ring.Tied standIn)
include within few room quiet stands
set_option maxHeartbeats 800000 in
attribute [local irreducible] ZeroKnowledgeBy Service.AsksAtMost in
theorem Run.keysTagged (formed : T.ring.FormedOnce) (kits : T.last + 1 ≤ 32) (key : Key → (Beside.tagged T.beside).Place × ℕ) : let first := (Beside.outers T.beside).make; let P := run.providers.behind first; let kitOf name := (key name).1.1
    let U := run.several.fromKeys first keys (seating.on (Beside.untagged T.beside)) (fun w s m => run.kits.dealer.batch w s (Beside.untagged T.beside m)) P key
    ZeroKnowledge (run.fitting fun name => (Beside.untagged T.beside (key name).1, (key name).2)).withLinks (U.linking.argument kitOf) (byGroup kitOf turns fun kit => renewing (links kit) (N kit) turns)
      ((U.simulator (Kits.Root.seatedByKit P key (Ring.slotsInner standIn) (seating.on (Beside.untagged T.beside)) Lifetime.turns)).linked kitOf) fun queries => if queries ≤ Ring.onceMost then Ring.onceError T.ring + Lifetime.square / 2 ^ 195 else 1 := by
  let staff i w s kit := Beside.Proof.staff (run.kits.rules i) (run.weights w) s kit
  have f := Final.Ring.Once.formed' formed
  have fits {i w s kit m l} (k : ((run.kits.rules i).routines (run.weights w) s kit).troupe.Fits ((run.weights w).1 kit, s.1 kit) m l) : (staff i w s kit).troupe.Fits ((run.weights w).1 kit, s.1 kit) m l := (congrFun₂ (InOrder.Rooms.Proof.adopts _) ..).mpr k
  have cheap : (Beside.outers T.beside).make.asExperimentStep.QueryBound (2 ^ 54) := ManyProofsKit.qb_mono (by norm_num) (Beside.make_few (J := T.beside) formed.1 kits).queryBound
  have price : KeyPlan.price (Ring.onceMost + (2 ^ 54 + 2 ^ 61) + Lifetime.turns * (2 ^ 53 + 2 ^ 48)) Lifetime.turns ≤ Lifetime.square / 2 ^ 195 := by
    rw [show Ring.onceMost + (2 ^ 54 + 2 ^ 61) + Lifetime.turns * (2 ^ 53 + 2 ^ 48) = 2 ^ 54 + 2 ^ 61 + Lifetime.turns * (7 * 2 ^ 47 + (2 ^ 53 + 2 ^ 48)) by simp only [Ring.onceMost]; ring]
    exact Lifetime.price_le (by omega) (by omega)
  have each w s : ZeroKnowledgeBy (I := T.rooted.slotFace) (Ring.slotsInner standIn).perAsk (Kits.Root.slotService run.several (Beside.outers T.beside).make (T.site · |>.budget) T.ring.draw (fun i => (run.rule i).outsetAt) (fun i => (run.rule i).moreAt) w s)
      (slotLeak (leakOfAll fun kit => leakWithLinks ((staff 0 w s kit).tagged.best.tells ((run.weights w).1 kit, s.1 kit))))
      (Limits.all (fun kit move requests => move.elim (requests = []) fun m => ∀ i, (staff i w s kit).tagged.Fits ((run.weights w).1 kit, s.1 kit) m requests) Lifetime.turns Ring.onceMost Lifetime.turns) (Ring.slotError T.ring) :=
    undrawn (drawn_hides fun i => OwnSlot.fewerRuns (slotsHideAt formed room quiet stands (run.rule i) w s :) (fun | ⟨_, .none⟩, _, k => k | ⟨_, .some _⟩, _, k => k i) le_rfl le_rfl le_rfl)
  exact Keyed.Proof.RootKeys.zeroKnowledge (K := Beside.tagged T.beside) (T := T.rooted) (D := run.several) (outset := fun i => (run.rule i).outsetAt) (more := fun i => (run.rule i).moreAt)
    (admits := fun w s kit m l => ∀ i, (staff i w s kit).tagged.Fits ((run.weights w).1 kit, s.1 kit) m l) (tells := fun w s kit => (staff 0 w s kit).tagged.best.tells ((run.weights w).1 kit, s.1 kit))
    (fun i => begunAt (run.rule i)) (fun w s i => Beside.Proof.onceStill' (run.rule i) w s) within ⟨few, le_rfl⟩ (fun w s name request v _ r le => let k := v.2 _ (.head _) r le
      ⟨fun i => (Final.Keyed.Proof.fits (f _) ..).2 (fits (k.1 i)), AsRun.Rooms.Proof.told (staff 0 w s _) (Beside.untagged T.beside (key name).1).2 (key name).1.2.2.2 (fits (k.1 0)) v.1.1 v.1.2 k.2⟩) fun w s => (Kits.Root.derivedHides (D := run.several) keys cheap (fun i made => asksAt (run.rule i) made formed room w s) (each w s)).mono' (le_of_le_of_eq (add_le_add (add_le_add le_rfl price) le_rfl) (add_right_comm ..))
variable (key : Key → (Beside.seals T.beside).Place × ℕ) (all : Sets.AllFormedOnce T.beside.sets) (rooms : ∑ kit, ((T.beside.sets kit).last + 1) ≤ 32) {ζ} (le' : T.ring.error + Lifetime.square / 2 ^ 182 ≤ ζ)
include all rooms le'
set_option maxHeartbeats 800000 in
theorem Run.keysHide : let X := run.fromKeys keys key standIn; let kitOf name := (key name).1.1
    ZeroKnowledge (run.fitting key).withLinks (X.linking.argument kitOf) (byGroup kitOf turns fun kit => renewing (links kit) (N kit) turns) (X.simulator.linked kitOf) fun queries => if queries ≤ 2 ^ 64 then ζ + Lifetime.square / 2 ^ 195 else 1 := by
  let J := T.beside; have formed := ringFormed all
  have f : J.Formed := Final.Ring.Once.formed' formed; have once : J.FormedOnce := formed.1; have kits := Beside.fewKits rooms
  have all := Kits.Root.provedHidden (R := T.rooted) (Y := Beside.outers J) (compare := T.under.twinOnce) (P := run.providers) (key := key) (T := run.several.fromKeys (Beside.outers J).make keys (seating.on (Beside.untagged J)) (fun w s m => run.kits.dealer.batch w s (Beside.untagged J m)) _ _)
    (run.same key) (Beside.index_counted f (Beside.roomOf key) rooms) (Beside.make_few once kits) (fun kit made own => let A := (J.sets kit).setup 0; let c := Final.Proof.checked A.accepted
      Once.Proof.fewPastesBy (x := A.kernel.ownNames) (n := (J.sets kit).fronts 0) made c.1.passes c.2.1 ((once kit).2 0).1.2.1 own) (run.keysTagged keys within few room quiet stands formed kits _) T.extractor (Beside.someSafeguards J)
  refine fun w s t V Z fair bound => (all w s t V Z fair bound).imp_left fun near => ?_
  dsimp only; split; swap; · exact iSup_le fun T => max_le (tsub_le_self.trans (CommitAndProve.Pr_le_one ..)) (tsub_le_self.trans (CommitAndProve.prob_le_one ..))
  have := Lifetime.least; have : turns * (4 + (2 ^ 49 + 4 + 2 ^ 47)) ≤ Lifetime.turns * (3 * 2 ^ 48) := Nat.mul_le_mul few (by norm_num)
  have : ((Beside.tagged T.beside).last + 1) * 2 ^ 48 ≤ 32 * 2 ^ 48 := Nat.mul_le_mul_right _ kits
  exact near.trans (le_of_eq_of_le (congrArg (· + _ + _) (if_pos (by unfold Ring.onceMost; omega))) (le_of_eq_of_le (by ring) (add_le_add (Ring.onceError_le.trans le') le_rfl)))
omit room quiet stands le' in
theorem Run.keysServe (some : ∀ kit, 1 ≤ N kit) : Completeness (run.fitting key).withLinks ((run.fromKeys keys key standIn).linking.argument fun name => (key name).1.1) (byGroup (fun name => (key name).1.1) turns fun kit => renewing (links kit) (N kit) turns) 0 :=
  Kits.Root.provedComplete (R := T.rooted) (Y := Beside.outers T.beside) (P := run.providers) (key := key) T.keeps (fun x w s r h => opensAt (run.rule r.1) x w s r.2 h) Keyed.Proof.RootKeys.nothingNew (run.serves (standIn := standIn) key all rooms within some few)
/-- All four, for requests with room in a total room. -/
theorem Run.keysSecure (some : ∀ kit, 1 ≤ N kit) (one : Sets.OneFrame T.beside.sets) (kept : Sets.Kept T.beside.sets) (twins : T.under.Kept) (shaped : T.under.TwinsFormed) (digests : 2 * (T.last + 1) + T.guards ≤ 35) (common : T.beside.Common) : let ε a b := UnderRoot.Pinned.rootError (a + b)
    (run.fromKeys keys key standIn).Secure (T.seatedRelation key) (fun name => (key name).1.1) N links turns 0 ε ε fun queries => if queries ≤ 2 ^ 64 then ζ + Lifetime.square / 2 ^ 195 else 1 := by
  have old := (run.secure key all rooms room quiet stands within some few le' one kept twins shaped digests common).linked
  obtain ⟨a, b⟩ := Prover.sound old.binding old.soundness
  have sub name w s x (v : (T.seatedRelation key).holds name w s x) (t : (T.seatedRelation key).takes name x) : (run.fitting key).holds name w s x ∧ (run.fitting key).takes name x :=
    ⟨⟨v _ ((run.rule 0).paired w), List.forall_mem_singleton.2 (run.kits.deals_ofRoom _ s _ _ t)⟩, trivial⟩
  exact .of_linked ⟨(run.keysServe keys within few key all rooms some).inside sub, a, b, (run.keysHide keys within few room quiet stands key all rooms le').inside sub⟩
end Tree
end KL.Keyed
