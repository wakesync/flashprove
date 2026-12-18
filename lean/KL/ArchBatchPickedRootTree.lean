-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/ArchBatchPickedRootTree.lean: batches on a tree of kits under a pinned root, under any bytes for the digests of kits, root and twins; with fresh draws and with draws from keys. After KL/PickedRootHides, PickedRootWins and ArchBatchRootTree. -/
import KL.ArchBatchPickedRootSteps
import KL.ArchBatchRootTree
import KL.PickedRootHides
import KL.PickedRootWins
noncomputable section
open scoped ENNReal Classical
namespace KL.Picked
open KL.Klv hiding Asked
open KL.Final FlashProve FlashProve.Compiler VerifiableInference Counted Given
open CommitAndProve CommitAndProve.Preprocessing CommitAndProve.Preprocessing.Picked
variable {l : QueryLog}
namespace Ring
open KL.Final.Ring KL.Keyed.Ring
variable {J : Final.Ring} [Lifetime] (formed : J.Formed) (room : J.HasRoom) {standIn : J.circle.Secrets} (quiet : standIn.Quiet) (stands : Tied standIn) {other : J.Other} {x : (J.runBy other).circle.Secrets}
include formed room quiet stands
set_option maxHeartbeats 1600000 in
attribute [local irreducible] ZeroKnowledgeAtValuesBy in
/-- Ring.slotsAt, with an ask for each slot of each batch. -/
theorem allSlotsAt (rules : Rules x) {X : Type} {first : DeterministicOracleAlgorithm X} (few : first.asExperimentStep.QueryBound (2 ^ 47)) (bytes : X → Seal J) (fine : ∀ z, Fine (bytes z)) {t : Service J.taggedFace} (still : t.Still) (le : l.length ≤ 2 ^ 66)
    (real : Mix.Real (I := J.taggedFace) first.asExperimentStep t fun z => served (J := J.runBy other) (bytes z) rules) : let C i := (Final.Rooms.Proof.adopting (rules.routine i)).tagged
    Hidden (I := J.taggedFace.asking (Option ℕ)) l (ServiceSimulator.perAsk (.behind (first.asExperimentStep.withValues (l.lookup ·)) fun z L => let t := bytes z
        Compiler.Joint.from' (Compiler.Joint.slotsProgram ((fleetAt t).sites standIn.own) ((fleetAt t).firsts standIn.own) (ownFiles t standIn)) (Given.joined l L))) (t.asking () slotPart)
      (slotLeak (leakOfAll fun i => leakWithLinks ((C i).best.tells (x.own i)))) (.all (fun i move requests => move.elim (requests = []) ((C i).Fits (x.own i) · requests)) Lifetime.turns onceMost (2 ^ 54)) (plainError J.copies + 4 * stuckAt l) := by
  intro C
  have := Lifetime.most; have := Lifetime.least
  obtain ⟨k, hands, e⟩ := filed rules
  let o : J.Other := { other with tables := Final.Ring.Proof.adopting rules }; let y : (J.runBy o).circle.Secrets := x.taking _
  simp only [served, (e _ _).1, fun t => (e t (filesAt t rules)).2] at real
  have z := Given.behind (I := J.taggedFace) (l := l) (t := t) (s := fun z => taggedBesides (J := J.runBy o) y (proversAt (J := J.runBy o) (bytes z)) (filesBy (J := J.runBy o) (bytes z) y (proversAt (J := J.runBy o) (bytes z)) hands.held))
    (S := fun z T => Compiler.Joint.from' (programAt (J := J) (bytes z) standIn) T) few (cast (by computes) real) (Mix.ideal_behind _)
    fun z l' u => hidesAt formed room quiet stands (other := o) (x := y) k hands (bytes z) (fine z) (l := l') (q := onceMost) (by unfold onceMost; omega)
  let leak : VerifiableInference.Batch J.taggedFace.Mode → _ := leakOfAll fun i => leakWithLinks ((C i).best.tells (x.own i))
  let L : Limits J.taggedFace.Mode := .all (fun i move requests => Option.elim move (requests = []) ((C i).Fits (x.own i) · requests)) Lifetime.turns onceMost (2 ^ 54)
  replace z : Hidden (I := J.taggedFace) l (.behind (first.asExperimentStep.withValues (l.lookup ·)) fun z T => Compiler.Joint.from' (programAt (J := J) (bytes z) standIn) (Given.joined l T)) t leak { L with parts := 2 ^ 64 }
    (J.copies * Lifetime.turns / 2 ^ 156 + Lifetime.turns / 2 ^ 160 + 4 * stuckAt l) := cast (by computes) z
  let Q (z : X) : Star.Program (J.taggedFace.asking (Option ℕ)) (Option (List Bool × List ℕ)) (Option ℕ → Option (List ℕ)) := let t := bytes z; (Compiler.Joint.slotsProgram ((fleetAt t).sites standIn.own) ((fleetAt t).firsts standIn.own) (ownFiles t standIn)).perAsk
  have w := OwnSlot.askedAt (limits := L) (leak' := slotLeak leak) (d := []) (most := 2 ^ 24) (parts := 2 ^ 54) (S' := fun z T => Compiler.Joint.from' (I := J.taggedFace.asking (Option ℕ)) (Q z) (Given.joined l T)) OwnSlot.hit_rare
    (fun a => Twin.drawBytes_le fun s u s' v _ _ => u.trans v.symm) () slotPart still (Mix.ideal_behind _) (Mix.ideal_behind _) (OwnSlot.fewerAt z (fun _ _ => id) le_rfl le_rfl (show 2 ^ 54 + Lifetime.turns ≤ 2 ^ 64 by omega))
    (fun z T n => let small := slots (bytes z) standIn.own; let first := (fleetAt (bytes z)).firsts standIn.own; let more := ownFiles (bytes z) standIn
      ((OwnSlot.jointLazy _ small (by norm_num) first more).world (OwnSlot.jointStarts _ small (by norm_num) first more (Given.joined l T)) leak (TwoParty.Proof.pairedAll fun _ => .withLinks _) n :)) fun _ _ => remembering_consistent _ _ _ _
  exact Hidden.mono w (le_of_le_of_eq (add_le_add le_rfl (mul_le_mul_left (Nat.cast_le.2 (show onceMost + Lifetime.turns * 2 ^ 24 ≤ Lifetime.turns * 2 ^ 50 by unfold onceMost; omega)) _)) (add_right_comm ..))
end Ring
namespace Root.InBatches
open KL.Keyed.InBatches (Asked Rooted.Steps withTags Slotted)
open KL.Keyed.InBatches.OnTree (Rules price)
open KL.Keyed.InBatches.Kits (budgetOf)
open KL.Keyed.Beside.Proof (staff)
local notation "zero" => Keyed.InBatches.Kits.zero
def idle {Key M G Rq Sh Group : Type} {A : Argument 256 Key M G Rq} {L : LinkingByKey A Group} : L.Simulator Sh := ⟨⟨Empty, .pure none, nofun, nofun⟩, fun _ => nofun⟩
variable {T : Keyed.Tree} (bytes : Seal T) (run : Rules T) (keys : Option (KeyPlan (Keyed.Beside.tagged T.beside).Turn)) {Key : Type} (key : Key → Σ kit, (T.beside.sets kit).Places)
def several : (rooted bytes).Several T.ring.Made run.count := ⟨fun i => kitsAt bytes (run.rule i), run.weights, fun i => namesAt bytes (run.rule i), fun i => (providers bytes (run.rule i)).files⟩
def drawn : (rooted bytes).Providers T.ring.Made := Keyed.InBatches.Rooted.drawn (several bytes run)
/-- **The steps**: with fresh draws, or with all draws hashed from a key schedule. -/
def steps : Option (KeyPlan (Keyed.Beside.tagged T.beside).Turn) → Rooted.Steps (rooted bytes)
  | none => .of ((drawn bytes run).behind (Kits.outers bytes.kits).make)
  | some keys => .fromKeys (several bytes run) (Kits.outers bytes.kits).make keys
/-- **OnTree.batched, under these bytes.** The simulator begins on the given answers. -/
def own [Lifetime] (standIn : T.ring.circle.Secrets) : BatchedAfter 256 Key T.Model (Keyed.Beside.Safeguards T.beside) Asked Unit (Fin (T.last + 1)) :=
  Keyed.InBatches.Rooted.after (R := rooted bytes) (Y := Kits.outers bytes.kits) (steps bytes run keys) (twins bytes) (drawn bytes run) key (Kits.index bytes.kits (Kits.roomOf (zero key))) (rowsOf bytes) (Shared.someSafeguards bytes.kits) (slotsFrom bytes standIn) Lifetime.turns
variable [Lifetime] {run key} (apart : bytes.Apart) (bare : ∀ kit, (T.under.root kit).papers.guard.part.near = none) (all : Sets.AllFormedOnce T.beside.sets) (first : ∀ kit, T.under.room kit = 0)
  {R : Relation Key T.Model (Keyed.Beside.Safeguards T.beside) (BatchOf Asked) Unit} {links N : Fin (T.last + 1) → ℕ} {turns : ℕ}
  (within : ∀ kit, links kit ≤ (T.site kit).budget.links ∧ N kit ≤ (T.site kit).budget.batches) (some : ∀ kit, 1 ≤ N kit) (few : turns ≤ Lifetime.turns) (asked : Keyed.InBatches.OnTree.Asks run key R)
section
include apart bare all first within some few asked
set_option maxHeartbeats 1600000 in
theorem servesHeld (made : T.ring.Made) : let Y := Kits.outers bytes.kits; let B := Keyed.Kits.Root.heldBy (R := rooted bytes) (Y := Y) (twins bytes) (drawn bytes run) made
    Completeness (withTags Tag R).withLinks (Keyed.InBatches.Rooted.directLinked (R := Keyed.Kits.Root.held (Y := Y) (rooted bytes) (twins bytes) made) (.of B) B (Keyed.InBatches.Kits.tagged (Y.heldSeals made) key))
      (budgetOf (fun name => (Keyed.InBatches.Kits.tagged Y.seals key name).1) turns links N) 0 := by
  intro Y _
  let J := T.beside; let w := run.weights
  have formed : J.FormedOnce := all.2.1; have F : T.ring.Formed := fun kit => (formed kit).1; have fine := fine bytes apart bare made
  let own i rows s kit := Final.Rooms.Proof.adopting ((run.kits i).routines (w rows) s kit)
  have opens i := opensAt bytes (run.rule i) made
  have same {N A} [DecidableEq N] (D) (p : Committed N A) s w r : p.commit s w r = (Paths.Direct.part D p).commit s w r := (Keyed.Once.Proof.commit_eq (p := p) (D := D) rfl .rfl).symm
  let D : (Keyed.Kits.Root.held (Y := Y) (rooted bytes) (twins bytes) made).Several Unit run.count := ⟨fun i _ => Y.heldBy made (kitsAt bytes (run.rule i) made), w, fun i _ => namesAt bytes (run.rule i) made, fun i _ => (providers bytes (run.rule i)).files made⟩
  refine Keyed.InBatches.Rooted.directServes (K := Y.held made) (T := Keyed.Kits.Root.held (Y := Y) (rooted bytes) (twins bytes) made) (D := D) (x := ())
    (budget := (T.site · |>.budget)) (draw := T.ring.draw) (outset := fun i => outsetAt bytes (run.rule i) made) (more := fun i => moreAt bytes (run.rule i) made)
    (admits := fun i rows s kit => (own i rows s kit).tagged.Fits ((w rows).1 kit, s.1 kit)) (Valid := fun kit m w => ((J.sets kit).setup m.1).ValidOutput (w.at m.1))
    (IsVerdict := fun kit m w s => ((J.sets kit).setup m.1).IsVerdict (w.at m.1) (s.at m.1)) (fun _ => rfl) (fun i => startsAt bytes (run.rule i) made) (fun i => begins bytes (run.rule i) made F fine) (fun i rows s h z a kit => ?_)
    (fun i rows s r h => ⟨(opens i rows s r h).1, fun j => ((opens i rows s r h).2 j).trans (congrArg _ (same ..))⟩) (fun i w s kit => Keyed.Beside.namedInOrder (run.kits i) kit _ w s)
    (by have := Lifetime.most; omega) (fun kit => ⟨(within kit).1, (within kit).2, (some kit).trans (within kit).2⟩) (fun i rows s kit => ?_) (fun name rows s batch a b => ?_) fun i rows s kit => ?_
  · have k := (congrArg (fun S : Service T.ring.taggedFace => S.Begins (endRule.on h) fun _ y => Ring.Held (ringSeal bytes made) (endRule.on h) y) (whole_isRing bytes (run.rule i) made rows s)).mpr
      (Ring.held (J := T.ring) _ F fine (fun e => (T.alone.1 e).1) (fun _ _ => ⟨rfl, rfl⟩) ((run.rule i).rules rows s) h) z a
    refine (evaluate_underRule ..).trans ((through_evaluate_bind ..).trans ?_)
    split; swap; · rfl
    rename_i e
    exact compared bytes formed first (fun j => congrFun (e.symm.trans Keyed.Kits.Outers.Proof.make_eq) j) k kit
  · exact ⟨⟨0, (Final.Proof.facts ((J.sets kit).setup 0)).2.1.some, someTag⟩, (Final.Keyed.Proof.fits (F kit) ..).2 (Final.Rooms.Proof.fitted (own i rows s kit) ⟨0, _⟩ _ _ (absurd · (Final.Rooms.Proof.sizes (J.site kit).provider.accepted).1) (Keyed.OneSetup.Proof.idle _))⟩
  · have k := asked rows s name.1 batch a b
    exact ⟨fun i => (Final.Keyed.Proof.fits (F _) ..).2 (k.1 i), fun m mem => ⟨(k.2 m mem).1, (k.2 m mem).1.1, fun bits e b is => (Final.Proof.oneVerdict _ _ _ (k.2 m mem).1.1).unique is ((k.2 m mem).2 bits e)⟩⟩
  · have e : ((D.kits i ()).service (w rows) s kit).within (T.site kit).budget = _ := Kits.within bytes.kits (run.kits i) kit (made kit) (w rows) s _
    exact (congrArg (fun S => HoldsInEveryRun (Service.underRule endRule S) _ _) e).mpr (Kits.serves (bytes.kits.1 kit) (made kit) (formed kit) _ _ _)
end
variable (room : T.ring.HasRoom) {standIn : T.ring.circle.Secrets} (quiet : standIn.Quiet) (stands : Final.Ring.Tied standIn) (rooms : ∑ kit, ((T.beside.sets kit).last + 1) ≤ 32)
include apart bare all room quiet stands rooms
set_option maxHeartbeats 800000 in
attribute [local irreducible] ZeroKnowledgeAtValuesBy in
theorem allServiceAt (le : l.length ≤ 2 ^ 66) (rule : T.Rule) (w s) : let first := (Kits.outers bytes.kits).make; let budget kit := (T.site kit).budget; let staff kit := Keyed.Beside.Proof.staff rule.kits (rule.weights w) s kit; let x kit := ((rule.weights w).1 kit, s.1 kit)
    let P := providers bytes rule; let whole := (P.behind first).whole budget (Keyed.Kits.drawBehind first T.ring.draw) (Keyed.Kits.outsetBehind first P.kits budget (outsetAt bytes rule)) (Keyed.Kits.Root.moreBehind first P budget T.ring.draw (outsetAt bytes rule) (moreAt bytes rule)) w s
    Hidden (I := (rooted bytes).slotFace) l (slotsFrom bytes standIn l).perAsk (whole.asking () slotPart) (slotLeak (leakOfAll fun kit => leakWithLinks ((staff kit).tagged.best.tells (x kit))))
      (Limits.all (fun kit move requests => Option.elim move (requests = []) ((staff kit).tagged.Fits (x kit) · requests)) Lifetime.turns Keyed.Ring.onceMost (2 ^ 54)) (Keyed.Ring.plainError T.ring.copies + 4 * stuckAt l) := by
  intro first budget staff x P whole
  have real := Keyed.Kits.Root.real_behind (first := first) (P := P) (budget := budget) (draw := T.ring.draw) (outset := outsetAt bytes rule) (more := moreAt bytes rule) w s
  replace real := (congrArg (Mix.Real _ _) (funext fun made => whole_isRing bytes rule made w s)).mp real
  have b := Ring.allSlotsAt (J := T.ring) (l := l) (fun kit => (all.2.1 kit).1) room quiet stands (other := ⟨fun i => ⟨(T.site i).provider, rfl, rfl⟩, T.tables, fun e => ⟨_, (T.ties.tie e).equal⟩⟩) (x := rule.secrets w s) (rule.rules w s)
    (Kits.make_quiet bytes.kits all.2.1 (Keyed.Beside.fewKits rooms)).few.queryBound (ringSeal bytes) (fine bytes apart bare) (t := whole)
    (fun σ => Keyed.Kits.still_whole (draw := Keyed.Kits.drawBehind first T.ring.draw) (outset := Keyed.Kits.outsetBehind first P.kits budget (outsetAt bytes rule)) (fun kit => Keyed.Kits.still_behind fun made _ _ _ => ⟨_, rfl⟩) σ) le (cast (by computes) real)
  exact cast (by computes) b
include within few asked
set_option maxHeartbeats 1600000 in
attribute [local irreducible] ZeroKnowledgeAtValuesBy Service.AsksAtMost in
theorem taggedAt (le : l.length ≤ 2 ^ 66) : let Y := Kits.outers bytes.kits; let P := (drawn bytes run).behind Y.make; let names := Keyed.InBatches.Kits.tagged Y.seals key; let U := steps bytes run keys
    HidesAt l (withTags Tag R).withLinks (Keyed.InBatches.Rooted.directLinked U P names) (budgetOf (fun name => (names name).1) turns links N)
      ((Keyed.InBatches.Rooted.directSimulator U P names (slotsFrom bytes standIn l) Lifetime.turns).linked _) fun queries => if queries ≤ Keyed.Ring.onceMost then Keyed.Ring.plainError T.ring.copies + price keys + 5 * stuckAt l else 1 := by
  intro Y P names U
  let at' i w s kit := staff (run.kits i) (run.weights w) s kit
  have once : T.beside.FormedOnce := all.2.1; have f : T.beside.Formed := fun kit => (once kit).1; have := Lifetime.most; have make := Kits.make_quiet bytes.kits once (Keyed.Beside.fewKits rooms)
  have each w s : Hidden (I := (rooted bytes).slotFace) l (slotsFrom bytes standIn l).perAsk (Keyed.Kits.Root.slotService (several bytes run) Y.make (T.site · |>.budget) T.ring.draw (fun i => outsetAt bytes (run.rule i)) (fun i => moreAt bytes (run.rule i)) w s)
      (slotLeak (leakOfAll fun kit => leakWithLinks ((at' 0 w s kit).tagged.best.tells ((run.weights w).1 kit, s.1 kit))))
      (Limits.all (fun kit move requests => move.elim (requests = []) fun m => ∀ i, (at' i w s kit).tagged.Fits ((run.weights w).1 kit, s.1 kit) m requests) Lifetime.turns Keyed.Ring.onceMost (2 ^ 54)) (Keyed.Ring.plainError T.ring.copies + 4 * stuckAt l) :=
    Given.drawn fun i => OwnSlot.fewerAt (allServiceAt (l := l) bytes apart bare all room quiet stands rooms le (run.rule i) w s :) (fun | ⟨_, .none⟩, _, k => k | ⟨_, .some _⟩, _, k => k i) le_rfl le_rfl le_rfl
  have told w s (name : Key × Tag) batch (a : R.holds name.1 w s batch) (b : R.takes name.1 batch) : let m := names name
      ((∀ i, (at' i w s m.1).tagged.Fits ((run.weights w).1 _, s.1 _) m.2 (batch.requests.map Asked.client)) ∧ batch.length ≤ 2 ^ 24) ∧ Keyed.InBatches.Told ((at' 0 w s m.1).tagged.best.tells ((run.weights w).1 _, s.1 _)) m.2 batch :=
    let k := asked w s name.1 batch a b
    ⟨⟨fun i => (Final.Keyed.Proof.fits (f _) ..).2 (k.1 i), Keyed.InBatches.Rooms.Proof.few _ _ (k.1 0)⟩, Keyed.InBatches.Rooms.Proof.told (at' 0 w s _) (key name.1).2 name.2 (k.1 0) k.2⟩
  cases keys with
  | none =>
    exact Keyed.InBatches.Rooted.directAt (K := Kits.kits bytes.kits) (R := rooted bytes) (Q := withTags Tag R) (admits := fun w s kit m l => ∀ i, (at' i w s kit).tagged.Fits ((run.weights w).1 kit, s.1 kit) m l) (tells := fun w s kit => (at' 0 w s kit).tagged.best.tells ((run.weights w).1 kit, s.1 kit)) (each := 2 ^ 24) (parts := 2 ^ 54) ⟨few, by omega⟩
      (fun w s => Keyed.InBatches.Rooted.Proof.Hides.real_eq (D := several bytes run) (outset := fun i => outsetAt bytes (run.rule i)) (more := fun i => moreAt bytes (run.rule i)) (fun i => startsAt bytes (run.rule i)) (fun _ _ _ _ _ _ => ⟨_, rfl⟩) few within) told
      fun w s => Hidden.mono (each w s).underRule (le_of_eq (by simp only [price, Option.elim]; ring))
  | some keys =>
    have cost : KeyPlan.price (Keyed.Ring.onceMost + l.length + (2 ^ 47 + 2 ^ 61) + Lifetime.turns * (2 ^ 53 + 2 ^ 48)) Lifetime.turns ≤ Lifetime.square / 2 ^ 195 := by
      rw [show Keyed.Ring.onceMost + l.length + (2 ^ 47 + 2 ^ 61) + Lifetime.turns * (2 ^ 53 + 2 ^ 48) = l.length + 2 ^ 47 + 2 ^ 61 + Lifetime.turns * (7 * 2 ^ 47 + (2 ^ 53 + 2 ^ 48)) by simp only [Keyed.Ring.onceMost]; ring]
      exact Lifetime.price_le (by omega) (by omega)
    exact Keyed.InBatches.Rooted.directAt (K := Kits.kits bytes.kits) (R := rooted bytes) (Q := withTags Tag R) (admits := fun w s kit m l => ∀ i, (at' i w s kit).tagged.Fits ((run.weights w).1 kit, s.1 kit) m l) (tells := fun w s kit => (at' 0 w s kit).tagged.best.tells ((run.weights w).1 kit, s.1 kit)) (each := 2 ^ 24) (parts := 2 ^ 54) ⟨few, by omega⟩
      (fun w s => Keyed.InBatches.Rooted.Proof.Hides.held_eq (D := several bytes run) (outset := fun i => outsetAt bytes (run.rule i)) (more := fun i => moreAt bytes (run.rule i)) (fun i => begunFixed bytes (run.rule i)) (fun _ _ _ _ _ _ => ⟨_, rfl⟩) few within) told
      fun w s => Hidden.mono (Keyed.Kits.Root.derivedAt (D := several bytes run) keys make.few.queryBound (fun i made => asksAt bytes apart bare all room (run.rule i) made w s) (each w s))
        (le_of_le_of_eq (add_le_add (add_le_add le_rfl cost) le_rfl) (by simp only [price, Option.elim]; ring))
include first some
set_option maxHeartbeats 1600000 in
/-- **All right batches that fit are served and hidden**, also in first rooms. -/
theorem hides : (own bytes run keys key standIn).named.Hides R (fun name => (key name).1) N links turns (2 ^ 56) (2 ^ 64) (Keyed.Ring.plainError T.ring.copies + price keys) 7 := by
  let J := T.beside; have once : J.FormedOnce := all.2.1; have kits := Keyed.Beside.fewKits rooms
  let Y := Kits.outers bytes.kits; let P := drawn bytes run
  have one := Kits.index_quiet bytes.kits once (Kits.roomOf (zero key)) rooms; have make := Kits.make_quiet bytes.kits once kits
  have opened x : Keyed.Kits.Root.Opens (P.at x) := fun w s r h => opensAt bytes (run.rule r.1) x w s r.2 h
  refine ⟨Keyed.Once.Coinless.more (Keyed.InBatches.Rooted.plain (R := rooted bytes) (Y := Y) (T := steps bytes run keys) (compare := twins bytes) (P := P) (key := key) one.plain one.few ⟨make.few, make.plain⟩) (by norm_num), ?_, fun l le => ?_⟩
  · have fresh := Keyed.InBatches.Rooted.ownServes (R := rooted bytes) (Y := Y) T.keeps (Keyed.InBatches.Rooted.aheadServes (R := rooted bytes) (Y := Y) (compare := twins bytes) (key := key) (P := P) (fun _ => rfl) (Kits.honest bytes.kits once)
      ⟨one.few, fun x place made => Kits.held_few bytes.kits once x place made⟩ (fun h name => Kits.index_honest bytes.kits once (Kits.roomOf (zero key)) h name (key name).2.2)
      (Keyed.InBatches.Rooted.opensAhead opened) fun made => servesHeld bytes apart bare all first within some few asked made)
    cases keys with
    | none => exact fresh
    | some keys => exact Keyed.InBatches.Rooted.servesWithin (T := rooted bytes) (Y := Y) T.keeps opened (Keyed.InBatches.Rooted.nothingNew (D := several bytes run) (first := Y.make) keys) fresh
  refine HidesAt.upTo (Keyed.InBatches.Rooted.ownAt (R := rooted bytes) (Y := Y) (compare := twins bytes) (P := P) (key := key) (inner := slotsFrom bytes standIn) ⟨one.few, Kits.pasted_few bytes.kits once⟩ make.few
    (fun kit made own => let A := (J.sets kit).setup 0; let c := Final.Proof.checked A.accepted
      Keyed.Once.Proof.fewPastesBy (x := A.names ((bytes.kits.1 kit).at 0)) (n := ((bytes.kits.1 kit).batch 0).length) made c.1.passes c.2.1 ((once kit).2 0).1.2.1 own)
    (taggedAt bytes keys apart bare all within few asked room quiet stands rooms (by omega))) fun q u => ?_
  have := Lifetime.least; have : turns * (4 + (2 ^ 49 + 4 + 2 ^ 47)) ≤ Lifetime.turns * (3 * 2 ^ 48) := Nat.mul_le_mul few (by norm_num)
  have : ((Kits.kits bytes.kits).last + 1) * 2 ^ 48 ≤ 32 * 2 ^ 48 := Nat.mul_le_mul_right _ kits
  rw [if_pos (by unfold Keyed.Ring.onceMost; omega)]
  exact le_of_eq (by ring)
omit apart bare all room quiet stands rooms within few asked first some
open KL.Bond Picked.Proof in open Picked.Kits (weightsOf safeguardOf) in
/-- **A client's steps fall to the games at brought files and twins**, as Root.falls. -/
theorem falls (plans : Plans T) (texts : Texts T) (one : Sets.OneFrame T.beside.sets) (common : T.beside.Common) (formed : T.beside.FormedOnce)
    (masters : T.guards ≤ 16) (rooms : ∑ kit, ((T.beside.sets kit).last + 1) ≤ 32) (alone : bytes.Alone) (shaped : T.under.TwinsFormed)
    (sealed : ∀ kit room, (texts.kits.picked bytes.kits kit room).files.FormedOnce ∧ ((T.beside.sets kit).setup room).Unlisted) {Ok : Hash → Prop}
    (ok : ∀ h, Ok h → (∀ kit room, (Final.Once.tie (texts.kits.picked bytes.kits kit room)).evaluate h = true) ∧ ∀ kit, (texts.bonded bytes plans alone kit).tieOnce.evaluate h = true)
    {Sh} {Q : Relation Key T.Model (Keyed.Beside.Safeguards T.beside) Asked Sh} (right : ∀ name r s (x : Asked), (T.relation fun name : Key × ℕ => (key name.1, name.2)).holds (name, x.score) r s x.request → Q.holds name r s x) :
    FallsByKey ((own bytes run keys key standIn).one Sh) Q (fun name => (key name).1) (8 + 9) 192 (2 ^ 53 + 2 ^ 47) Ok RootWins OpensOtherRows (OpensOther guard) RootWins := by
  let J := T.beside; let b := bytes.kits
  let x kit room : Final.Once.Brings := ⟨texts.kits.picked b kit room, (sealed kit room).1, Final.Once.Proof.unlistedAt (sealed kit room).2⟩
  have twinned kit : (texts.bonded bytes plans alone kit).FormedOnce := have F := shaped kit; ⟨⟨fun | false => cast (by computes) (F.1.1 false) | true => cast (by computes) (F.1.1 true), cast (by computes) F.1.2⟩, cast (by computes) F.2⟩
  let y : At := ⟨T.base, T.papers, Keyed.Tree.Proof.taken, makerSeal bytes, bytes.at T.maker⟩
  let key' (name : Key × ℕ) := (key name.1, name.2); let I := (Kits.index b (Kits.roomOf (zero key))).bind fun made => .done fun name : Key × ℕ => made name.1
  let O := Keyed.Kits.Root.pins (R := rooted bytes) (Y := Kits.outers b) (twins bytes) (drawn bytes run) key' I; let A := O.argument; let M := O.byKey (Keyed.Kits.Root.onceByKit (R := rooted bytes) (Y := Kits.outers b) (twins bytes) (drawn bytes run) key' I) id
  have taken h (name : Key × ℕ) : let made := I.evaluate h name; Check.at h (((Kits.outers b).outer (key' name).1.1).inner.take ((key' name).1.2, made.tag) made.sealed) = Option.some () := by
    rw [show I.evaluate h = _ from through_evaluate_bind ..]; exact (Kits.index_honest b formed (Kits.roomOf (zero key)) h name.1 (key name.1).2.2).taken
  refine Keyed.InBatches.Rooted.afterFalls (R := rooted bytes) (Y := Kits.outers b) (Rel := T.relation key') (provedBy := ⟨A.ModelState, A.State, A.commitModel, A.commitSafeguards, A.modelCoins, A.safeguardsCoins, A.prove, M.renew⟩)
    (S := fun _ => idle) right ?_
  refine fallsPinned (R := rooted bytes) (Y := Kits.outers b) (Bad := TwinWins) (Bad' := WinsLate) (e := fun kit => weightsOf (b.1 kit)) (Shared.Proof.joinsAlone b one common).safeguard J.keeps (Shared.Proof.oneSafeguards b) (fun _ => rfl) (Kits.honest b formed)
    taken (((Kits.index_quiet b formed _ rooms).map _).both (Kits.make_quiet b formed (Keyed.Beside.fewKits rooms))).pays (show J.guards + 1 ≤ _ by show T.guards + 1 ≤ _; omega)
    (Valid := fun kit m w => ((J.sets kit).setup m.1).ValidOutput (Rooms.Weights.at w m.1)) (IsVerdict := fun kit m w s => ((J.sets kit).setup m.1).IsVerdict (Rooms.Weights.at w m.1) (Rooms.Safeguard.at s m.1)) (Paired := fun kit rows w => T.under.Of kit rows.1.1 w)
    (fun name _ _ _ _ of valid right _ all => have k := Keyed.Tree.Proof.sameUnder of (all _) (key name.1).2.1; ⟨(congrFun₂ k.1 ..).mp valid, fun bits m => (congrFun (congrFun₃ k.2 ..) _).mp (right bits m)⟩)
    (fun kit root own z => (⟨texts.bonded bytes plans alone kit, twinned kit⟩, (own, root), z)) (fun h yes kit told log later root own z m passes => ?_)
    (fun kit c m => ⟨x kit (Rooms.Proof.inRoom (rooms := J.sets kit) m).1, c, Picked.Proof.moved ((b.1 kit).at _) (Rooms.Proof.inRoom (rooms := J.sets kit) m).2⟩) (fun h yes kit _ _ _ _ _ among k => ⟨⟨among, (ok h yes).1 ..⟩, Proof.late (formed kit) k⟩)
    (fun r coins => some ⟨y, ⟨r.1.1, r.1.2, trivial⟩, coins⟩) (fun h _ told log r coins m k => ⟨_, rfl, ?_⟩)
    (fun kit w (r : Picked.Proof.Coins) => some ⟨(x kit 0).1, w, r⟩) fun _ _ kit _ _ _ _ m k => ⟨_, rfl, Kits.OpensOther.among (otherGuard (x kit 0).1 k) m⟩
  · refine (em _).symm.imp (fun no => ⟨⟨m, (ok h yes).2 kit⟩, ?_, no⟩) fun k => Proof.paired bytes one kit (cast (by computes) k)
    refine .trans ?_ passes
    simp only [Bonded.bitCheckOnce, twins, twinCheck, Bond.passes, BitCheck.underRule, through_evaluate_bind, evaluate_underRule]; computes
  have e : ((Proof.opening y).part.commit (Proof.opening y).pieces ⟨r.1.1, r.1.2, trivial⟩ coins).evaluate (endRule.on h) = ((rooted bytes).commit r coins).evaluate h := (evaluate_underRule ..).symm
  unfold OpensOtherRows; dsimp only; rw [e]
  refine ⟨m, fun u => k ?_⟩
  let S := kernel y.setup y.root y.own y.bytes
  obtain ⟨_, a, v⟩ := (reads (papers y.setup y.root y.own y.bytes) (y.root.meaning y.setup.schedules false) S.bareKinds id).2 _ log _ u
  exact Proof.found bytes (a.trans (congrArg some (v.trans (rows_clip a)).symm))
end Root.InBatches
end KL.Picked
