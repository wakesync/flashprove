-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/PickedRootHides.lean: completeness and zero knowledge after given answers for kits under a pinned root, under any bytes. After KL/PickedRootRing, PickedRootTop and KeyedRootRunTree. -/
import KL.PickedRootStarts
import KL.PickedRootTop
noncomputable section
open scoped ENNReal Classical
namespace KL.Picked
open KL.Klv KL.Final FlashProve FlashProve.Compiler VerifiableInference Counted Given
open CommitAndProve CommitAndProve.Preprocessing CommitAndProve.Preprocessing.Picked
variable {l : QueryLog}
namespace Ring
open KL.Final.Ring KL.Keyed.Ring
variable {J : Final.Ring} [Lifetime] (formed : J.Formed) (room : J.HasRoom) {standIn : J.circle.Secrets} (quiet : standIn.Quiet) (stands : Tied standIn) {other : J.Other} {x : (J.runBy other).circle.Secrets}
include formed room quiet stands
set_option maxHeartbeats 1600000 in
attribute [local irreducible] ZeroKnowledgeAtValuesBy in
theorem hidesAt (k : Tied x) (hands : Final.Ring.Proof.Hands x) (t : Seal J) (fine : Fine t) {q} (le : q + l.length ≤ Lifetime.turns * 2 ^ 50) : let K := J.runBy other
    Hidden (I := J.taggedFace) l (Compiler.Joint.from' (programAt t standIn) (l.lookup ·)) (taggedBesides (J := K) x (proversAt (J := K) t) (filesBy (J := K) t x (proversAt (J := K) t) hands.held))
      (leakOfAll fun i => leakWithLinks ((K.staff i).tagged.best.tells (x.own i))) (Final.Ring.Keyed.tags (J := K) x q) (J.copies * Lifetime.turns / 2 ^ 156 + Lifetime.turns / 2 ^ 160 + 4 * stuckAt l) := by
  intro K
  let _ : Star.At.Given := ⟨l⟩
  have near := acrossAt t formed fine hands room quiet stands k q (le.trans (Nat.mul_le_mul_left _ (by norm_num)))
  rw [if_pos (show q + Star.At.size ≤ _ from le), ← stuck_law] at near
  have z := Compiler.Joint.remembersAt (node := (sites (J := K) t x standIn.own).node) near
  rw [besides_eq (J := K) t formed fine standIn.own]
  exact cast (by computes) z
set_option maxHeartbeats 1600000 in
attribute [local irreducible] ZeroKnowledgeAtValuesBy in
/-- **Hidden at one slot an ask**, for any service that first hashes, and then serves by these rules under the bytes that it finds. -/
theorem slotsAt (rules : Rules x) {X : Type} {first : DeterministicOracleAlgorithm X} (few : first.asExperimentStep.QueryBound (2 ^ 47)) (bytes : X → Seal J) (fine : ∀ z, Fine (bytes z)) {t : Service J.taggedFace} (still : t.Still) (le : l.length ≤ 2 ^ 66)
    (real : Mix.Real (I := J.taggedFace) first.asExperimentStep t fun z => served (J := J.runBy other) (bytes z) rules) : let C i := (Final.Rooms.Proof.adopting (rules.routine i)).tagged
    Hidden (I := J.taggedFace.asking (Option ℕ)) l (ServiceSimulator.perAsk (.behind (first.asExperimentStep.withValues (l.lookup ·)) fun z L => let t := bytes z
        Compiler.Joint.from' (Compiler.Joint.slotsProgram ((fleetAt t).sites standIn.own) ((fleetAt t).firsts standIn.own) (ownFiles t standIn)) (Given.joined l L))) (t.asking () slotPart)
      (slotLeak (leakOfAll fun i => leakWithLinks ((C i).best.tells (x.own i)))) (.all (fun i move requests => move.elim (requests = []) ((C i).Fits (x.own i) · requests)) Lifetime.turns onceMost Lifetime.turns) (plainError J.copies + 4 * stuckAt l) := by
  intro C
  have := Lifetime.most; have := Lifetime.least
  obtain ⟨k, hands, e⟩ := filed rules
  let o : J.Other := { other with tables := Final.Ring.Proof.adopting rules }; let y : (J.runBy o).circle.Secrets := x.taking _
  simp only [served, (e _ _).1, fun t => (e t (filesAt t rules)).2] at real
  have z := Given.behind (I := J.taggedFace) (l := l) (t := t) (s := fun z => taggedBesides (J := J.runBy o) y (proversAt (J := J.runBy o) (bytes z)) (filesBy (J := J.runBy o) (bytes z) y (proversAt (J := J.runBy o) (bytes z)) hands.held))
    (S := fun z T => Compiler.Joint.from' (programAt (J := J) (bytes z) standIn) T) few (cast (by computes) real) (Mix.ideal_behind _)
    fun z l' u => hidesAt formed room quiet stands (other := o) (x := y) k hands (bytes z) (fine z) (l := l') (q := onceMost) (by unfold onceMost; omega)
  let leak : VerifiableInference.Batch J.taggedFace.Mode → _ := leakOfAll fun i => leakWithLinks ((C i).best.tells (x.own i))
  let L : Limits J.taggedFace.Mode := .all (fun i move requests => Option.elim move (requests = []) ((C i).Fits (x.own i) · requests)) Lifetime.turns onceMost Lifetime.turns
  replace z : Hidden (I := J.taggedFace) l (.behind (first.asExperimentStep.withValues (l.lookup ·)) fun z T => Compiler.Joint.from' (programAt (J := J) (bytes z) standIn) (Given.joined l T)) t leak { L with parts := 2 ^ 64 }
    (J.copies * Lifetime.turns / 2 ^ 156 + Lifetime.turns / 2 ^ 160 + 4 * stuckAt l) := cast (by computes) z
  let Q (z : X) : Star.Program (J.taggedFace.asking (Option ℕ)) (Option (List Bool × List ℕ)) (Option ℕ → Option (List ℕ)) := let t := bytes z; (Compiler.Joint.slotsProgram ((fleetAt t).sites standIn.own) ((fleetAt t).firsts standIn.own) (ownFiles t standIn)).perAsk
  have w := OwnSlot.askedAt (limits := L) (leak' := slotLeak leak) (d := []) (most := 2 ^ 24) (parts := Lifetime.turns) (S' := fun z T => Compiler.Joint.from' (I := J.taggedFace.asking (Option ℕ)) (Q z) (Given.joined l T)) OwnSlot.hit_rare
    (fun a => Twin.drawBytes_le fun s u s' v _ _ => u.trans v.symm) () slotPart still (Mix.ideal_behind _) (Mix.ideal_behind _) (OwnSlot.fewerAt z (fun _ _ => id) le_rfl le_rfl (show Lifetime.turns + Lifetime.turns ≤ 2 ^ 64 by omega))
    (fun z T n => let small := slots (bytes z) standIn.own; let first := (fleetAt (bytes z)).firsts standIn.own; let more := ownFiles (bytes z) standIn
      ((OwnSlot.jointLazy _ small (by norm_num) first more).world (OwnSlot.jointStarts _ small (by norm_num) first more (Given.joined l T)) leak (TwoParty.Proof.pairedAll fun _ => .withLinks _) n :)) fun _ _ => remembering_consistent _ _ _ _
  exact Hidden.mono w (le_of_le_of_eq (add_le_add le_rfl (mul_le_mul_left (Nat.cast_le.2 (show onceMost + Lifetime.turns * 2 ^ 24 ≤ Lifetime.turns * 2 ^ 50 by unfold onceMost; omega)) _)) (add_right_comm ..))
end Ring
namespace Root
open KL.Keyed (Seating Request)
open KL.Keyed.Beside (untagged)
variable {T : Keyed.Tree} (bytes : Seal T) (apart : bytes.Apart) (bare : ∀ kit, (T.under.root kit).papers.guard.part.near = none)
include apart bare
theorem fine (made) : Ring.Fine (ringSeal bytes made) := by
  refine ⟨fun | i, false => (bytes.kits.2 i).1.trans (bytes.kits.2 _).1.symm | i, true => (bytes.kits.2 i).2.trans (congrArg (fun j => (bytes.kits.1 j).safeguardFrame) (T.owned i).symm), apart, fun e => ?_⟩
  have half e : ((T.ties.tie e).root.half (T.ties.guard e)).part.near = ((T.ties.tie T.maker).root.half (T.ties.guard T.maker)).part.near := by
    have := congrArg (·.1.part.near) (T.ties.same e).2; rwa [T.alone.2 e] at this
  refine (half e).trans ((half (T.twinOf 0)).symm.trans ?_)
  exact (congrArg₂ (fun (R : Bond.Root) g => (R.half g).part.near) (T.checks 0).1.symm (T.twins 0).2.2).trans (bare 0)
omit apart bare in
set_option maxHeartbeats 800000 in
/-- A kit's twin passes on the pasted file. -/
theorem compared (formed : T.beside.FormedOnce) (zero : ∀ kit, T.under.room kit = 0) {h y} {made : T.ring.Made} (own : ∀ i, made i = ((T.sets i).outerUnder (bytes.kits.1 i)).make.evaluate h) (k : Ring.Held (ringSeal bytes made) h y) (kit) :
    let one := y.1 kit; let root := y.2.1 T.root; let filed := Star.filed false one.1 (one.2.headD CodeToy.Argument.noFiles) root (y.2.2 (T.twinOf kit)); let request := (T.ties.tie (T.twinOf kit)).request
    (Keyed.Kits.Root.comparePasted (Y := Kits.outers bytes.kits) (twins bytes) made kit root.1 one.1 (request.1, request.2, (filed.2.1, none, none), [filed.2.2])).evaluate h = true := by
  have plain {setup base g} (t : Bound setup base g) (no : g = false) (F : setup.kernel.FormedOnce) (own r) {c f root file} {z : Stamps} (e : z = (Guarded.makeOnce (setup.kernel.named (setup.names own)) (setup.sealed own).onceFrame).evaluate h)
      (yes : (t.wide.beside r (own.oneTime ++ setup.kernel.tagsOf z false) own.frame).Passes h (Star.filed false c f root file)) : let M := setup.modesUnder own
      let u := ((Guarded.keysOf (setup.kernel.named (setup.names own)) z).1.elim (pure f.weights) fun K => K.paste M.model ((drawString M.randomString).evaluate h) c f.weights (z false).word (z false).tree).evaluate h
      let y := Star.filed false c { f with weights := u } root file
      (twinCheck setup t.root own r root.1 c ((t.request.1, t.request.2, (y.2.1, none, none), [y.2.2]), stampsOf z false)).evaluate h = true := by subst no e; exact passesOnce t r F own yes
  obtain ⟨a, b, d⟩ := T.twins kit
  let e := T.twinOf kit; let t := T.ties.tie e
  obtain ⟨f, u, v⟩ := k e
  have passes := plain (T.ring.circle.tie e).bound d ((formed _).2 0).1.2.1 ((bytes.kits.1 _).at 0) (bytes.at e) (own _) v
  have b' : y.2.1 (T.ring.ties.rootOf e) = y.2.1 T.root := congrArg _ b
  rw [b'] at passes
  let Says (i : Fin (T.last + 1)) := (y.1 i).2 = [f] ∧ let w := (Keyed.Kits.Root.pasteWhole (Y := Kits.outers bytes.kits) made i (y.1 i).1 f.weights).evaluate h; let filed := Star.filed false (y.1 i).1 { f with weights := w } (y.2.1 T.root) (y.2.2 e)
    (twinCheck ((T.sets i).setup 0) t.root ((bytes.kits.1 i).at 0) (bytes.at e) (y.2.1 T.root).1 (y.1 i).1 ((t.request.1, t.request.2, (filed.2.1, none, none), [filed.2.2]), stampsOf (made i) false)).evaluate h = true
  have whole (i : Fin (T.last + 1)) : let S := (T.sets i).setup 0; let b := (bytes.kits.1 i).at 0; let M := S.modesUnder b
      (Keyed.Kits.Root.pasteWhole (Y := Kits.outers bytes.kits) made i (y.1 i).1 f.weights).evaluate h =
      ((Guarded.keysOf (S.kernel.named (S.names b)) (made i)).1.elim (pure f.weights) fun K => K.paste M.model ((drawString M.randomString).evaluate h) (y.1 i).1 f.weights (made i false).word (made i false).tree).evaluate h := by
    intro S b M
    unfold Keyed.Kits.Root.pasteWhole
    change DeterministicOracleAlgorithm.evaluate _ (Option.elim (Guarded.keysOf (S.kernel.named (S.names b)) (made i)).1 _ _) = _
    cases (Guarded.keysOf (S.kernel.named (S.names b)) (made i)).1; exacts [rfl, through_evaluate_bind ..]
  have said : Says (T.ties.memberOf e) := ⟨u, by dsimp only; rw [whole]; exact passes⟩
  obtain ⟨u, passes⟩ : Says kit := a ▸ said
  intro one root filed request
  have first : one.2.headD CodeToy.Argument.noFiles = f := by rw [show one.2 = [f] from u]; rfl
  rw [Keyed.Kits.Root.comparePasted, through_evaluate_bind]
  simp only [filed, first, twins, zero, (T.checks kit).1]
  exact passes
variable [Lifetime] {seating : Seating (Keyed.Beside.kits T.beside).Place} (run : T.Run seating) (all : Sets.AllFormedOnce T.beside.sets) (zero : ∀ kit, T.under.room kit = 0)
  {links N : Fin (T.last + 1) → ℕ} {turns : ℕ} (within : ∀ kit, links kit ≤ (T.site kit).budget.links ∧ N kit ≤ (T.site kit).budget.batches) (some : ∀ kit, 1 ≤ N kit) (few : turns ≤ Lifetime.turns) {Key : Type}
include all zero within some few
set_option maxHeartbeats 1600000 in
theorem servesHeld (made : T.ring.Made) (key : Key → (Kits.kits bytes.kits).Place × ℕ) : Completeness (run.fitting fun name => (untagged T.beside (key name).1, (key name).2)).withLinks
    (Keyed.Proof.DealingRooted.linked (Keyed.Kits.Root.heldBy (R := rooted bytes) (Y := Kits.outers bytes.kits) (twins bytes) (dealing bytes run) made) key) (byGroup (fun name => (key name).1.1) turns fun kit => renewing (links kit) (N kit) turns) 0 := by
  let J := T.beside; let w := run.weights; let Y := Kits.outers bytes.kits
  have formed : J.FormedOnce := all.2.1; have F : T.ring.Formed := fun kit => (formed kit).1; have fine := fine bytes apart bare made
  let own i rows s kit := Final.Rooms.Proof.adopting ((run.kits.rules i).routines (w rows) s kit)
  have fits i rows s kit (m : J.Tagged kit) l (total : ¬(J.site kit).provider.first m.1) (takes : ((J.sets kit).setup m.1).Admitted m.2.1 l) : (own i rows s kit).tagged.Fits ((w rows).1 kit, s.1 kit) m l :=
    (Final.Keyed.Proof.fits (F kit) ..).2 (Final.Rooms.Proof.fitted (own i rows s kit) ⟨m.1, m.2.1⟩ _ _ (absurd · total) takes)
  have opens i := opensAt bytes (run.rule i) made
  have same {N A} [DecidableEq N] (D) (p : Committed N A) s w r : p.commit s w r = (Paths.Direct.part D p).commit s w r := (Keyed.Once.Proof.commit_eq (p := p) (D := D) rfl .rfl).symm
  let D : (Keyed.Kits.Root.held (Y := Y) (rooted bytes) (twins bytes) made).Several Unit run.kits.count := ⟨fun i _ => Y.heldBy made (kitsAt bytes (run.rule i) made), w, fun i _ => namesAt bytes (run.rule i) made, fun i _ => (providers bytes (run.rule i)).files made⟩
  refine Keyed.Kits.Root.ByKit.serves (K := Y.held made) (T := Keyed.Kits.Root.held (Y := Y) (rooted bytes) (twins bytes) made) (D := D) (x := ()) (seating := seating.on (untagged J)) (company := fun w s m => run.kits.dealer.batch w s (untagged J m))
    (budget := (T.site · |>.budget)) (draw := T.ring.draw) (outset := fun i => outsetAt bytes (run.rule i) made) (more := fun i => moreAt bytes (run.rule i) made)
    (admits := fun i rows s kit => (own i rows s kit).tagged.Fits ((w rows).1 kit, s.1 kit)) (Valid := fun kit m w => ((J.sets kit).setup m.1).ValidOutput (w.at m.1))
    (IsVerdict := fun kit m w s => ((J.sets kit).setup m.1).IsVerdict (w.at m.1) (s.at m.1)) (fun _ => rfl) (fun i => startsAt bytes (run.rule i) made) (fun i => begins bytes (run.rule i) made F fine) (fun i rows s h z a kit => ?_)
    (fun i rows s r h => ⟨(opens i rows s r h).1, fun j => ((opens i rows s r h).2 j).trans (congrArg _ (same ..))⟩) (fun i w s kit => Keyed.Beside.namedInOrder (run.kits.rules i) kit _ w s)
    (by have := Lifetime.most; omega) (fun kit => ⟨(within kit).1, (within kit).2, (some kit).trans (within kit).2⟩) (fun i rows s kit => ?_) (fun name rows s request right _ => ?_) fun i rows s kit => ?_
  · have k := (congrArg (fun S : Service T.ring.taggedFace => S.Begins (endRule.on h) fun _ y => Ring.Held (ringSeal bytes made) (endRule.on h) y) (whole_isRing bytes (run.rule i) made rows s)).mpr
      (Ring.held (J := T.ring) _ F fine (fun e => (T.alone.1 e).1) (fun _ _ => ⟨rfl, rfl⟩) ((run.rule i).rules rows s) h) z a
    refine (evaluate_underRule ..).trans ((through_evaluate_bind ..).trans ?_)
    split; swap; · rfl
    rename_i e
    exact compared bytes formed zero (fun j => congrFun (e.symm.trans Keyed.Kits.Outers.Proof.make_eq) j) k kit
  · exact ⟨⟨0, (Final.Proof.facts ((J.sets kit).setup 0)).2.1.some, someTag⟩, fits i rows s kit _ _ (Final.Rooms.Proof.sizes (J.site kit).provider.accepted).1 (Keyed.OneSetup.Proof.idle _)⟩
  · exact ⟨fun i d le => (right.2 _ (.head _) d le).imp_left fun y => (Final.Keyed.Proof.fits (F _) ..).2 ((congrFun₂ (Keyed.InOrder.Rooms.Proof.adopts _) ..).mpr (y i)), right.1.1, right.1.1.1, fun bits e b is => (Final.Proof.oneVerdict _ _ _ right.1.1.1).unique is (right.1.2 bits e)⟩
  · have e : ((D.kits i ()).service (w rows) s kit).within (T.site kit).budget = _ := Kits.within bytes.kits (run.kits.rules i) kit (made kit) (w rows) s _
    exact (congrArg (fun S => HoldsInEveryRun (Service.underRule endRule S) _ _) e).mpr (Kits.serves (bytes.kits.1 kit) (made kit) (formed kit) _ _ _)
variable (room : T.ring.HasRoom)
include room
omit zero within some few [Lifetime] in
set_option maxHeartbeats 800000 in
attribute [local irreducible] Service.AsksAtMost in
theorem asksAt (rule : T.Rule) (made w s) : (((providers bytes rule).at made).whole (T.site · |>.budget) T.ring.draw (outsetAt bytes rule made) (moreAt bytes rule made) w s).AsksAtMost (2 ^ 61) (2 ^ 53 + 2 ^ 48) 0 := by
  let other : T.ring.Other := ⟨fun i => ⟨(T.site i).provider, rfl, rfl⟩, T.tables, fun e => ⟨_, (T.ties.tie e).equal⟩⟩
  obtain ⟨-, hands, e⟩ := Ring.filed (J := T.ring.runBy other) (x := rule.secrets w s) (rule.rules w s)
  let o : T.ring.Other := { other with tables := Final.Ring.Proof.adopting (J := T.ring.runBy other) (rule.rules w s) }; let K := T.ring.runBy o; let t := ringSeal bytes made
  have k := Ring.asks (J := K) t (fun kit => (all.2.1 kit).1) (fine bytes apart bare made) hands (Final.Ring.Proof.roomBy (other := o) room)
  have u := (e t (Ring.filesAt t (rule.rules w s))).1.trans (congrArg _ (e t (Ring.filesAt t (rule.rules w s))).2)
  exact (congrArg (fun S : Service T.ring.taggedFace => S.AsksAtMost _ _ _) ((whole_isRing bytes rule made w s).trans u)).mpr k
variable {standIn : T.ring.circle.Secrets} (quiet : standIn.Quiet) (stands : Final.Ring.Tied standIn) (rooms : ∑ kit, ((T.beside.sets kit).last + 1) ≤ 32)
include quiet stands rooms
omit zero within some few in
set_option maxHeartbeats 800000 in
attribute [local irreducible] ZeroKnowledgeAtValuesBy in
theorem serviceAt (le : l.length ≤ 2 ^ 66) (rule : T.Rule) (w s) : let first := (Kits.outers bytes.kits).make; let budget kit := (T.site kit).budget; let staff kit := Keyed.Beside.Proof.staff rule.kits (rule.weights w) s kit; let x kit := ((rule.weights w).1 kit, s.1 kit)
    let P := providers bytes rule; let whole := (P.behind first).whole budget (Keyed.Kits.drawBehind first T.ring.draw) (Keyed.Kits.outsetBehind first P.kits budget (outsetAt bytes rule)) (Keyed.Kits.Root.moreBehind first P budget T.ring.draw (outsetAt bytes rule) (moreAt bytes rule)) w s
    Hidden (I := (rooted bytes).slotFace) l (slotsFrom bytes standIn l).perAsk (whole.asking () slotPart) (slotLeak (leakOfAll fun kit => leakWithLinks ((staff kit).tagged.best.tells (x kit))))
      (Limits.all (fun kit move requests => Option.elim move (requests = []) ((staff kit).tagged.Fits (x kit) · requests)) Lifetime.turns Keyed.Ring.onceMost Lifetime.turns) (Keyed.Ring.plainError T.ring.copies + 4 * stuckAt l) := by
  intro first budget staff x P whole
  have real := Keyed.Kits.Root.real_behind (first := first) (P := P) (budget := budget) (draw := T.ring.draw) (outset := outsetAt bytes rule) (more := moreAt bytes rule) w s
  replace real := (congrArg (Mix.Real _ _) (funext fun made => whole_isRing bytes rule made w s)).mp real
  have b := Ring.slotsAt (J := T.ring) (l := l) (fun kit => (all.2.1 kit).1) room quiet stands (other := ⟨fun i => ⟨(T.site i).provider, rfl, rfl⟩, T.tables, fun e => ⟨_, (T.ties.tie e).equal⟩⟩) (x := rule.secrets w s) (rule.rules w s)
    (Kits.make_quiet bytes.kits all.2.1 (Keyed.Beside.fewKits rooms)).few.queryBound (ringSeal bytes) (fine bytes apart bare) (t := whole)
    (fun σ => Keyed.Kits.still_whole (draw := Keyed.Kits.drawBehind first T.ring.draw) (outset := Keyed.Kits.outsetBehind first P.kits budget (outsetAt bytes rule)) (fun kit => Keyed.Kits.still_behind fun made _ _ _ => ⟨_, rfl⟩) σ) le (cast (by computes) real)
  exact cast (by computes) b
set_option maxHeartbeats 1600000 in
attribute [local irreducible] ZeroKnowledgeAtValuesBy Service.AsksAtMost in
/-- **All right requests that it deals are served and hidden**, also in first rooms. -/
theorem hides (keys : KeyPlan (Keyed.Beside.tagged T.beside).Turn) (key : Key → (Σ kit, (T.beside.sets kit).Places) × ℕ) :
    (own bytes run keys standIn key).Hides (run.fitting key) (fun name => (key name).1.1) N links turns (2 ^ 56) (2 ^ 64) (Keyed.Ring.plainError T.ring.copies + Lifetime.square / 2 ^ 195) 7 := by
  let J := T.beside; have once : J.FormedOnce := all.2.1; have f : J.Formed := fun kit => (once kit).1; have kits := Keyed.Beside.fewKits rooms
  let Y := Kits.outers bytes.kits; let P := dealing bytes run; let names := Y.seals.names key; let I := Kits.index bytes.kits (Kits.roomOf key)
  have one := Kits.index_quiet bytes.kits once (Kits.roomOf key) rooms; have make := Kits.make_quiet bytes.kits once kits
  let R := run.fitting fun name => (untagged J (names name).1, (names name).2)
  have same (name : Key) (tag : Tag) : R.holds (name, tag) = (run.fitting key).holds name ∧ R.takes (name, tag) = (run.fitting key).takes name := run.same key name tag
  have opened x : Keyed.Kits.Root.Opens (P.at x) := fun w s r h => opensAt bytes (run.rule r.1) x w s r.2 h
  refine ⟨(Keyed.Once.Coinless.more (Keyed.Kits.Root.plain (T := rooted bytes) (Y := Y) (compare := twins bytes) (P := P) (key := key) one.plain one.few ⟨make.few, make.plain⟩) (by norm_num)).map _, ?_, fun l le => ?_⟩
  · exact Keyed.Kits.Root.provedComplete (R := rooted bytes) (Y := Y) (P := P) (key := key) T.keeps opened Keyed.Proof.RootKeys.nothingNew (Keyed.Kits.Root.ByKit.pinnedComplete (R := rooted bytes) (Y := Y) (rows := rowsOf bytes) (safeguards := Shared.someSafeguards bytes.kits) (S := Keyed.Kits.Root.seatedByKit _ _ (slotsFrom bytes standIn []) (seating.on (untagged J)) 0) T.keeps
      (Keyed.Kits.Root.ByKit.completeOnce (R := rooted bytes) (Y := Y) (key := key) (P := P) same (fun _ => rfl) (Kits.honest bytes.kits once) ⟨one.few, fun x place made => Kits.held_few bytes.kits once x place made⟩
        (fun h name => Kits.index_honest bytes.kits once (Kits.roomOf key) h name (key name).1.2.2) (Keyed.Kits.Root.ByKit.openingOnce opened) fun made => servesHeld bytes apart bare run all zero within some few made _))
  let staff i w s kit := Keyed.Beside.Proof.staff (run.kits.rules i) (run.weights w) s kit
  have fits {i w s kit m l} (k : ((run.kits.rules i).routines (run.weights w) s kit).troupe.Fits ((run.weights w).1 kit, s.1 kit) m l) : (staff i w s kit).troupe.Fits ((run.weights w).1 kit, s.1 kit) m l := (congrFun₂ (Keyed.InOrder.Rooms.Proof.adopts _) ..).mpr k
  have price : KeyPlan.price (Keyed.Ring.onceMost + l.length + (2 ^ 47 + 2 ^ 61) + Lifetime.turns * (2 ^ 53 + 2 ^ 48)) Lifetime.turns ≤ Lifetime.square / 2 ^ 195 := by
    rw [show Keyed.Ring.onceMost + l.length + (2 ^ 47 + 2 ^ 61) + Lifetime.turns * (2 ^ 53 + 2 ^ 48) = l.length + 2 ^ 47 + 2 ^ 61 + Lifetime.turns * (7 * 2 ^ 47 + (2 ^ 53 + 2 ^ 48)) by simp only [Keyed.Ring.onceMost]; ring]
    exact Lifetime.price_le (by omega) (by omega)
  have drawn w s : Hidden (I := (rooted bytes).slotFace) l (slotsFrom bytes standIn l).perAsk (Keyed.Kits.Root.slotService (several bytes run) Y.make (T.site · |>.budget) T.ring.draw (fun i => outsetAt bytes (run.rule i)) (fun i => moreAt bytes (run.rule i)) w s)
      (slotLeak (leakOfAll fun kit => leakWithLinks ((staff 0 w s kit).tagged.best.tells ((run.weights w).1 kit, s.1 kit))))
      (Limits.all (fun kit move requests => move.elim (requests = []) fun m => ∀ i, (staff i w s kit).tagged.Fits ((run.weights w).1 kit, s.1 kit) m requests) Lifetime.turns Keyed.Ring.onceMost Lifetime.turns) (Keyed.Ring.plainError T.ring.copies + 4 * stuckAt l) :=
    Given.drawn fun i => OwnSlot.fewerAt (serviceAt (l := l) bytes apart bare all room quiet stands rooms (by omega) (run.rule i) w s :) (fun | ⟨_, .none⟩, _, k => k | ⟨_, .some _⟩, _, k => k i) le_rfl le_rfl le_rfl
  have hidden := Keyed.Kits.Root.fromKeysAt (l := l) (K := Kits.kits bytes.kits) (T := rooted bytes) (D := several bytes run) (key := names) (outset := fun i => outsetAt bytes (run.rule i)) (more := fun i => moreAt bytes (run.rule i)) (seating := seating.on (untagged J))
    (company := fun w s m => run.kits.dealer.batch w s (untagged J m)) (R := R) (admits := fun w s kit m l => ∀ i, (staff i w s kit).tagged.Fits ((run.weights w).1 kit, s.1 kit) m l) (tells := fun w s kit => (staff 0 w s kit).tagged.best.tells ((run.weights w).1 kit, s.1 kit))
    within ⟨few, le_rfl⟩ (fun w s name request v _ r le => let k := v.2 _ (.head _) r le
      ⟨fun i => (Final.Keyed.Proof.fits (f _) ..).2 (fits (k.1 i)), Keyed.AsRun.Rooms.Proof.told (staff 0 w s _) (untagged J (names name).1).2 (names name).1.2.2.2 (fits (k.1 0)) v.1.1 v.1.2 k.2⟩)
    (plan := keys) (P.behind Y.make) (fun i => begunFixed bytes (run.rule i)) (fun _ _ _ _ _ _ _ _ => ⟨_, rfl⟩)
    fun w s => Hidden.mono (Keyed.Kits.Root.derivedAt (D := several bytes run) keys make.few.queryBound (fun i made => asksAt bytes apart bare all room (run.rule i) made w s) (drawn w s)) (add_le_add (add_le_add le_rfl price) le_rfl)
  refine HidesAt.upTo (Keyed.Kits.Root.provedAt (T := rooted bytes) (Y := Y) (compare := twins bytes) (P := P) (key := key) same ⟨one.few, Kits.pasted_few bytes.kits once⟩ make.few
    (fun kit made own => let A := (J.sets kit).setup 0; let c := Final.Proof.checked A.accepted
      Keyed.Once.Proof.fewPastesBy (x := A.names ((bytes.kits.1 kit).at 0)) (n := ((bytes.kits.1 kit).batch 0).length) made c.1.passes c.2.1 ((once kit).2 0).1.2.1 own) (rowsOf bytes) (Shared.someSafeguards bytes.kits) hidden) fun q u => ?_
  have := Lifetime.least; have : turns * (4 + (2 ^ 49 + 4 + 2 ^ 47)) ≤ Lifetime.turns * (3 * 2 ^ 48) := Nat.mul_le_mul few (by norm_num)
  have : ((Kits.kits bytes.kits).last + 1) * 2 ^ 48 ≤ 32 * 2 ^ 48 := Nat.mul_le_mul_right _ kits
  rw [if_pos (by unfold Keyed.Ring.onceMost; omega)]
  exact le_of_eq (by ring)
end Root
end KL.Picked
