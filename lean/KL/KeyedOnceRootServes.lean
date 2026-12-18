-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/KeyedOnceRootServes.lean: completeness with links for kits under one root and under commit keys. After KL/KeyedRootTreeServes and KL/FinalRingOnce. -/
import KL.KeyedOnceRootStarts
import KL.KeyedOnceRootWrap
import KL.KeyedOnceKitsCounts
import KL.KeyedRoot
noncomputable section
namespace KL.Keyed
open KL.Klv KL.Final FlashProve FlashProve.Compiler VerifiableInference Paths
open CommitAndProve.Preprocessing (Completeness renewing)
namespace Ring.At
open Final.Ring Final.Ring.Proof
variable {J : Final.Ring} {x : J.circle.Secrets} (t : J.Tags)
set_option maxHeartbeats 800000 in
theorem begun (formed : J.Formed) (k : Tied x) (more h) : ∀ a ∈ ((taggedBesides x (proversAt t) more).start.run h).support, OneId a.2.1 ∧
    a ∈ (((Service.all (I := Ride.Linked Unit ℕ) fun i => ((proversAt t i).node (J.site i).budget).service (x.own i)).also fun state => more fun i => (state.1 i).2.2.1).start.run h).support := fun a m => by
  have begins μ (d : μ ∈ (J.draw.run h).support) y m := Fleet.begins (F := fleetAt t) (fun i => (J.staff i).blank) (Once.ready t formed) (Fleet.Tied.named (F := J.taggedFleet) (Final.Ring.Keyed.tied k)) h μ (Once.masters t formed _ ▸ d) y m
  obtain ⟨_, u, v⟩ := Ride.mem_bind m; obtain ⟨μ, d, u'⟩ := Ride.mem_bind u; obtain ⟨y, u₀, rfl⟩ := Ride.mem_map_run u'
  have b := begins μ d y (Star.mem_each u₀)
  refine ⟨?_, into_bind (into_bind (Compiler.Kits.into_each b.1) ((PMF.mem_support_pure_iff ..).2 rfl)) v⟩
  obtain ⟨_, -, rfl⟩ := Ride.mem_map_run v; exact b.2
variable (formed : J.Formed) (rules : Rules x)
include formed
set_option maxHeartbeats 800000 in
theorem oneId (more h) : (taggedBesides x (rules.proversAt t) more).Begins h fun _ published => OneId published := by
  obtain ⟨k, hands, e⟩ := Once.filed rules
  rw [(e t more).1]
  exact fun a m => (begun (J := J.taking (adopting rules)) t formed k more h a m).1
set_option maxHeartbeats 800000 in
theorem held (hash) : (taggedBesides x (rules.proversAt t) (rules.filesAt t)).Begins (endRule.on hash) fun _ published => Once.Held t (endRule.on hash) published := by
  obtain ⟨k, hands, e⟩ := Once.filed rules
  rw [(e t _).1, (e t (rules.filesAt t)).2]
  intro a m
  have := Once.pass (J := J.taking (adopting rules)) t hands _ a (begun (J := J.taking (adopting rules)) t formed k _ _ a m).2 hash rfl
  exact cast (by computes) this
omit formed rules t
set_option maxHeartbeats 800000 in
/-- Twins and bonds that pass where the words are held pass, pasted, under the honest keys. -/
theorem takes (formed : J.FormedOnce) (x : J.circle.Secrets) {hash y} {made : J.Made} (own : ∀ i, made i = (J.site i).rooms.outer.make.evaluate (endRule.on hash)) (k : Once.Held (tagsOf made) (endRule.on hash) y) (e) :
    let i := J.ties.memberOf e; let c := (y.1 i).1; ∃ f, (y.1 i).2 = [f] ∧ f.weights.head? = some 0 ∧ (J.circle.member i).TakesOnce (J.circle.tie e) hash (stampsOf (made i) (J.ties.guard e))
      (Star.filed (J.ties.guard e) c (newly (((J.site i).rooms.outer.paste (made i) (c, f.safeguardCommitment) (f.weights, f.safeguardWeights)).evaluate (endRule.on hash)) f) (y.2.1 (J.ties.rootOf e)) (y.2.2 e)) := by
  obtain ⟨f, a, zero, b⟩ := k e
  refine ⟨f, a, zero, fun other has alike => ?_⟩
  have k := (J.circle.tie e).bound.takesOnce ((formed.1 _).2 0).1 (hash := hash) (c := (y.1 (J.ties.memberOf e)).1) (files := f) (root := y.2.1 (J.ties.rootOf e)) (file := y.2.2 e)
  dsimp only at k; erw [← own] at k
  exact k b zero other (((J.circle.member _).first (J.tables _) (x.own _) hash).1.2.2.2 other has _ _ alike)
end Ring.At
namespace Tree
variable {T : Tree} (rule : T.Rule) (made : T.ring.Made)
namespace At
abbrev node (w : T.beside.Weights) (s : Beside.Safeguards T.beside) (kit : Fin (T.last + 1)) : Star.Node ℕ := let staff := (T.site kit).provider.toStaff
  (((rule.kits.routines w s kit).tagged.best.named (names made kit)).node staff.links staff.someTagged (Final.Beside.secrets s.1 w kit) (2 ^ 26) (T.site kit).budget).parts.node (T.site kit).budget
set_option maxHeartbeats 800000 in
theorem ownStart (w s kit) {h ν} (d : ν ∈ (T.ring.draw.run h).support) : let own := Final.Beside.secrets s.1 w kit; ∀ y : Commitment × List ProofFiles × ((node rule made w s kit).service own).State,
    y ∈ ((Compiler.Kits.outset (node rule made w s kit) own (Grove.written (G := T.toGrove) kit ν)).run h).support → y ∈ (((node rule made w s kit).service own).start.run h).support := by
  intro own y m
  obtain ⟨r, u, v⟩ := Ride.mem_bind m
  have k := Troupe.written_drawn (C := (rule.kits.routines w s kit).tagged.best.named (names made kit)) (trees := 2 ^ 26) h (ν ∘ T.master kit) r
    (Pair.passes_named _ _ (Final.Rooms.Proof.steady (T.site kit).provider.toStaff).1.1.one.base.1.passes) (by norm_num) (fun | false => Proof.drawn (J := T.ring) d kit false | true => Proof.drawn (J := T.ring) d kit true) u
  rw [← Final.Beside.outset_own]; exact into_bind (cast (by computes) k) v
set_option maxHeartbeats 800000 in
theorem begunAt (formed : T.ring.Formed) (rows s h ν) (d : ν ∈ (T.ring.draw.run h).support) : let w := rule.weights rows; let own := Final.Beside.secrets s.1 w
    ∀ y : ∀ kit, Commitment × List ProofFiles × ((node rule made w s kit).service (own kit)).State, (∀ kit, y kit ∈ ((Compiler.Kits.outset (node rule made w s kit) (own kit) (Grove.written (G := T.toGrove) kit ν)).run h).support) →
      let guard kit := ((y kit).2.1.headD CodeToy.Argument.noFiles).safeguardCommitment
      ∀ kit, y kit ∈ (((node rule made w s kit).service (own kit)).start.run h).support ∧ guard kit = guard (T.keeper (T.guardOf kit)) := by
  intro w own y m
  let files : T.ring.circle.Files := (fun _ => default, fun _ => [])
  let S : Service T.ring.taggedFace := (Compiler.Kits.together (I := Ride.Linked Unit ℕ) (M := fun i => Option (T.ring.Tagged i)) T.ring.draw (fun i => (node rule made w s i).service (own i))
    fun i drawn => Compiler.Kits.outset (node rule made w s i) (own i) (Grove.written (G := T.toGrove) i drawn)).also fun _ => .done files
  have all : S.Begins h fun _ published => Final.Ring.OneId (J := T.ring) published := cast (by computes) (Ring.At.oneId (J := T.ring) (Final.Ring.tagsOf made) formed (rule.rules rows s) (fun _ => .done files) h)
  obtain ⟨id, one⟩ := all _
    (into_bind (into_bind d (into_bind (Compiler.Kits.into_each m) ((PMF.mem_support_pure_iff ..).2 rfl))) (into_bind ((PMF.mem_support_pure_iff ..).2 rfl) ((PMF.mem_support_pure_iff ..).2 rfl)))
  have guard kit : ((y kit).2.1.headD CodeToy.Argument.noFiles).safeguardCommitment = id (T.master kit true) := by
    have := (one kit).2; dsimp only at this
    generalize (y kit).2.1 = l at this ⊢
    cases l; · cases this
    exact (List.cons.inj this).1
  have same kit : T.master (T.keeper (T.guardOf kit)) true = T.master kit true := by
    have := T.owns (T.master kit true); rwa [T.owned, (T.alike kit true).1] at this
  exact fun kit => ⟨ownStart rule made _ s kit d _ (m kit), (guard kit).trans (.trans (congrArg id (same kit).symm) (guard _).symm)⟩
theorem begins (formed : T.ring.Formed) : Kits.Root.Begins (rule.providers.at made) (T.site · |>.budget) T.ring.draw (rule.outsetAt made) := fun rows s h ν d => cast (by computes) (begunAt rule made formed rows s h ν d)
omit rule in
set_option maxHeartbeats 800000 in
/-- A kit's twin passes on the pasted file. -/
theorem compared (formed : T.ring.FormedOnce) (x : T.ring.circle.Secrets) {hash y} (own : ∀ i, made i = (T.site i).rooms.outer.make.evaluate (endRule.on hash)) (k : Final.Ring.Once.Held (Final.Ring.tagsOf made) (endRule.on hash) y) (kit) :
    let one := y.1 kit; let root := y.2.1 T.root; let filed := Star.filed false one.1 (one.2.headD CodeToy.Argument.noFiles) root (y.2.2 (T.twinOf kit)); let request := (T.ties.tie (T.twinOf kit)).request
    (Kits.Root.comparePasted (Y := Beside.outers T.beside) T.under.twinOnce made kit root.1 one.1 (request.1, request.2, (filed.2.1, none, none), [filed.2.2])).evaluate (endRule.on hash) = true := by
  have each e kit (a : T.ties.memberOf e = kit) (room : (T.sets kit).Room) : (T.ring.circle.member (T.ties.memberOf e)).Has ((T.sets kit).setup room) := by subst a; exact ⟨room, rfl⟩
  have plain {M : Final.Member} {U g} (t : Final.Joined (M.footing U) g) (no : g = false) {c f r m} {z : Stamps} (k : M.TakesOnce t hash (stampsOf z g) (Star.filed g c f r m)) (other) (has : M.Has other) (yes : TakesRoot other t.root) :
    (twinToOnce other t.root r.1 c ((t.request.1, t.request.2, ((Star.filed false c f r m).2.1, none, none), [(Star.filed false c f r m).2.2]), stampsOf z false)).evaluate hash = true := by subst no; exact k other has nofun yes
  obtain ⟨a, b, d⟩ := T.twins kit
  obtain ⟨f, u, zero, v⟩ := Ring.At.takes formed x own k (T.twinOf kit)
  have passes := plain _ d v _ (each _ _ a (T.under.room _)) ((T.checks _).1 ▸ T.under.taken _)
  have b' : y.2.1 (T.ring.ties.rootOf (T.twinOf kit)) = y.2.1 T.root := congrArg _ b
  rw [b'] at passes
  let new (i : Fin (T.last + 1)) := newly (((T.site i).rooms.outer.paste (made i) ((y.1 i).1, f.safeguardCommitment) (f.weights, f.safeguardWeights)).evaluate (endRule.on hash)) f
  let Says (i : Fin (T.last + 1)) := (y.1 i).2 = [f] ∧ let t := T.ties.tie (T.twinOf kit); let filed := Star.filed false (y.1 i).1 (new i) (y.2.1 T.root) (y.2.2 (T.twinOf kit))
    (twinToOnce ((T.sets kit).setup (T.under.room kit)) t.root (y.2.1 T.root).1 (y.1 i).1 ((t.request.1, t.request.2, (filed.2.1, none, none), [filed.2.2]), stampsOf (made i) false)).evaluate hash = true
  obtain ⟨u, passes⟩ : Says kit := a ▸ (⟨u, passes⟩ : Says (T.ties.memberOf (T.twinOf kit)))
  intro one root filed request
  let O := (T.site kit).rooms.outer; let out := (O.paste (made kit) (one.1, f.safeguardCommitment) (f.weights, f.safeguardWeights)).evaluate (endRule.on hash)
  have whole : (Kits.Root.pasteWhole (Y := Beside.outers T.beside) made kit one.1 f.weights).evaluate (endRule.on hash) = out.1 := by
    refine .trans ?_ (O.pasted (h := endRule.on hash) (made kit) (one.1, f.safeguardCommitment) (f.weights, f.safeguardWeights) rfl).1.symm
    unfold Kits.Root.pasteWhole
    change DeterministicOracleAlgorithm.evaluate _ (Option.elim (O.keys (made kit)).1 _ _) = _
    cases (O.keys (made kit)).1; exacts [rfl, through_evaluate_bind ..]
  have swap : out.1.head? = some 0 := by
    simp only [out, Outer.paste, evaluate_bind, evaluate_pure]; cases (O.keys (made kit)).1; exacts [zero, (@Paths.Once.paste_head _ _ (T.site kit).rooms.tagged.names ..).trans zero]
  have e : new kit = { f with weights := out.1, safeguardWeights := out.2 } := if_pos (And.intro zero swap)
  rw [e] at passes; dsimp only at passes; rw [← (T.checks kit).1] at passes
  have first : one.2.headD CodeToy.Argument.noFiles = f := by rw [show one.2 = [f] from u]; rfl
  rw [Kits.Root.comparePasted, through_evaluate_bind]
  simp only [filed, first]
  erw [whole]
  exact (T.under.twinOnce_eq ..).symm.trans passes
end At
set_option maxHeartbeats 1600000 in
/-- **Completeness with links where the one-time indexes are held**, with error 0, for every rule. -/
theorem heldComplete [Lifetime] (formed : T.ring.FormedOnce) {Key : Type} (key : Key → (Beside.tagged T.beside).Place × ℕ) {links N turns}
    (within : ∀ kit, links ≤ (T.site kit).budget.links ∧ N ≤ (T.site kit).budget.batches) (some : 1 ≤ N) (few : turns ≤ Lifetime.turns) :
    Completeness (T.taggedRelation key).withLinks (Kits.Root.linking (Kits.Root.heldBy (R := T.rooted) (Y := Beside.outers T.beside) T.under.twinOnce rule.providers made) key).argument (renewing links N turns) 0 := by
  let J := T.beside; let w := rule.weights; let Y := Beside.outers J
  have F : T.ring.Formed := fun kit => (formed.1 kit).1
  let own rows s kit := Final.Rooms.Proof.adopting (rule.kits.routines (w rows) s kit)
  have fits rows s kit (m : J.Tagged kit) l (total : ¬(J.site kit).provider.first m.1) (takes : ((J.sets kit).setup m.1).Admitted m.2.1 l) : (own rows s kit).tagged.Fits ((w rows).1 kit, s.1 kit) m l :=
    (Final.Keyed.Proof.fits (F kit) ..).2 (Final.Rooms.Proof.fitted (own rows s kit) ⟨m.1, m.2.1⟩ _ _ (absurd · total) takes)
  have opens := opensAt rule made
  have same {N A} [DecidableEq N] (D) (p : Committed N A) s w r : p.commit s w r = (Paths.Direct.part D p).commit s w r := (Once.Proof.commit_eq (p := p) (D := D) rfl .rfl).symm
  refine Kits.Root.serves (K := Y.held made) (T := Kits.Root.held (Y := Y) T.rooted T.under.twinOnce made) (provider := Kits.Root.heldBy (R := T.rooted) (Y := Y) T.under.twinOnce rule.providers made)
    (budget := (T.site · |>.budget)) (draw := T.ring.draw) (outset := rule.outsetAt made) (more := rule.moreAt made)
    (admits := fun rows s kit => (own rows s kit).tagged.Fits ((w rows).1 kit, s.1 kit)) (Valid := fun kit m w => ((J.sets kit).setup m.1).ValidOutput (w.at m.1))
    (IsVerdict := fun kit m w s => ((J.sets kit).setup m.1).IsVerdict (w.at m.1) (s.at m.1)) (fun _ => rfl) (startsAt rule made) (At.begins rule made F) (fun rows s h z a kit => ?_)
    (fun rows s r h => ⟨(opens rows s r h).1, fun j => ((opens rows s r h).2 j).trans (congrArg _ (same ..))⟩) (fun w s kit => Beside.onceFirst rule.kits kit _ w s)
    (by have := Lifetime.most; omega) (fun kit => ⟨(within kit).1, (within kit).2, some.trans (within kit).2⟩) (fun rows s kit => ?_) (fun name rows s request right takes => ?_)
    fun rows s kit => Beside.onceServes rule.kits kit (made kit) (formed.1 kit) _ s _ _
  · have k := (congrArg (fun S : Service T.ring.taggedFace => S.Begins (endRule.on h) fun _ y => Final.Ring.Once.Held (Final.Ring.tagsOf made) (endRule.on h) y) (rule.wholeAt_isRing made rows s)).mpr
      (Ring.At.held (J := T.ring) _ F (rule.rules rows s) h) z a
    refine (evaluate_underRule ..).trans ((through_evaluate_bind ..).trans ?_)
    split; swap; · rfl
    rename_i e
    exact At.compared made formed (rule.secrets rows s) (fun i => congrFun (e.symm.trans Kits.Outers.Proof.make_eq) i) k kit
  · exact ⟨⟨0, (Final.Proof.facts ((J.sets kit).setup 0)).2.1.some, someTag⟩, fits rows s kit _ _ (Final.Rooms.Proof.sizes (J.site kit).provider.accepted).1 (OneSetup.Proof.idle _)⟩
  · have right := right _ (rule.of rows)
    exact ⟨fits rows s _ _ _ takes.1 takes.2, right.1, right.1.1, fun bits e b is => (Final.Proof.oneVerdict _ _ _ right.1.1).unique is (right.2 bits e)⟩
omit made in
/-- **Completeness with links under a root and under commit keys**, with error 0, for every rule. -/
theorem onceComplete [Lifetime] {Key : Type} (key : Key → (Beside.seals T.beside).Place × ℕ) (standIn : T.ring.circle.Secrets) (formed : T.ring.FormedOnce) (rooms : ∑ kit, ((T.beside.sets kit).last + 1) ≤ 32) {N links turns : ℕ}
    (within : ∀ kit, links ≤ (T.site kit).budget.links ∧ N ≤ (T.site kit).budget.batches) (few : 1 ≤ N ∧ N ≤ turns ∧ turns * (T.last + 1) ≤ Lifetime.turns) :
    Completeness (T.relation key).withLinks (sealedOnce key rule standIn).linking.argument (renewing links N turns) 0 :=
  have F : T.beside.Formed := fun kit => (formed.1 kit).1
  Kits.Root.completeOnce (R := T.rooted) (Y := Beside.outers T.beside) (key := key) (P := rule.providers) (fun _ => rfl) (Beside.onceHonest formed.1) (untagged key)
    ⟨(Beside.index_counted F (Beside.roomOf key) rooms).1, Beside.held_few formed.1⟩ (fun h name => Beside.index_honest F (Beside.roomOf key) h name (key name).1.2.2) (opensAt rule)
    fun made => heldComplete rule made formed _ within few.1 ((Nat.le_mul_of_pos_right _ T.last.succ_pos).trans few.2.2)
end Tree
end KL.Keyed
