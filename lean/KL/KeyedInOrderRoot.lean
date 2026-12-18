-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/KeyedInOrderRoot.lean: the single theorem for kits under one root, where the provider first tries a first program of the kit that is asked. After KL/KeyedOnceRootServes and KeyedOnceRootHidden.
The limits at the heads of KL/KeyedOnceRootTop and KL/KeyedInOrderTop hold. The bit may tell of the root's rows, and of the weights that the rule pairs with them. -/
import KL.KeyedInOrderKits
import KL.KeyedOnceRootTop
noncomputable section
open scoped ENNReal Classical
namespace KL.Keyed.Tree
open KL.Klv KL.Final FlashProve FlashProve.Compiler VerifiableInference Counted CommitAndProve.Preprocessing
theorem anyTry {Key : Type} {K : Kits} {R : K.Root} {Y : K.Outers} (key : Key → Y.seals.Place × ℕ) (one other : R.Providers Y.Made) (compare index rows safeguards inner count) {tried Q Q'} (T : Try Q _) (T' : Try Q' _) :
    let S := ((Kits.Root.namedOnce compare one key index rows safeguards inner count).inOrder T tried).simulator; let S' := ((Kits.Root.namedOnce compare other key index rows safeguards inner count).inOrder T' tried).simulator
    S.State = S'.State ∧ S.start ≍ S'.start ∧ S.answer ≍ S'.answer ∧ S.prove ≍ S'.prove ∧ S.renew ≍ S'.renew := ⟨rfl, .rfl, .rfl, .rfl, .rfl⟩
variable [Lifetime] {T : Tree} {Key : Type} (rule : T.Rule)
def fitting (key : Key → (Beside.kits T.beside).Place × ℕ) : Relation Key T.Model (Beside.Safeguards T.beside) Request Unit := ⟨fun name rows => (Beside.fitting rule.kits key).holds name (rule.weights rows), fun _ _ => True, fun _ _ _ _ => ()⟩
abbrev taggedFitting (key : Key → (Beside.tagged T.beside).Place × ℕ) := fitting rule fun name => (Beside.untagged T.beside (key name).1, (key name).2)
omit [Lifetime] in
theorem same (key : Key → (Beside.seals T.beside).Place × ℕ) (name tag) : let R := taggedFitting rule ((Beside.seals T.beside).names key)
    R.holds (name, tag) = (fitting rule key).holds name ∧ R.takes (name, tag) = (fitting rule key).takes name := ⟨rfl, rfl⟩
variable (formed : T.ring.FormedOnce) {N links turns : ℕ} (within : ∀ kit, links ≤ (T.site kit).budget.links ∧ N ≤ (T.site kit).budget.batches)
include formed within
set_option maxHeartbeats 1600000 in
theorem heldServes (made : T.ring.Made) (key : Key → (Beside.tagged T.beside).Place × ℕ) (some : 1 ≤ N) (few : turns ≤ Lifetime.turns) :
    Completeness (taggedFitting rule key).withLinks (Kits.Root.linking (Kits.Root.heldBy (R := T.rooted) (Y := Beside.outers T.beside) T.under.twinOnce rule.providers made) key).argument (renewing links N turns) 0 := by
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
    (by have := Lifetime.most; omega) (fun kit => ⟨(within kit).1, (within kit).2, some.trans (within kit).2⟩) (fun rows s kit => ?_) (fun name rows s request right _ => ?_)
    fun rows s kit => Beside.onceServes rule.kits kit (made kit) (formed.1 kit) _ s _ _
  · have k := (congrArg (fun S : Service T.ring.taggedFace => S.Begins (endRule.on h) fun _ y => Final.Ring.Once.Held (Final.Ring.tagsOf made) (endRule.on h) y) (rule.wholeAt_isRing made rows s)).mpr
      (Ring.At.held (J := T.ring) _ F (rule.rules rows s) h) z a
    refine (evaluate_underRule ..).trans ((through_evaluate_bind ..).trans ?_)
    split; swap; · rfl
    rename_i e
    exact At.compared made formed (rule.secrets rows s) (fun i => congrFun (e.symm.trans Kits.Outers.Proof.make_eq) i) k kit
  · exact ⟨⟨0, (Final.Proof.facts ((J.sets kit).setup 0)).2.1.some, someTag⟩, fits rows s kit _ _ (Final.Rooms.Proof.sizes (J.site kit).provider.accepted).1 (OneSetup.Proof.idle _)⟩
  · exact ⟨(Final.Keyed.Proof.fits (F _) ..).2 right.2, right.1.1, right.1.1.1, fun bits e b is => (Final.Proof.oneVerdict _ _ _ right.1.1.1).unique is (right.1.2 bits e)⟩
theorem fittingServes (key : Key → (Beside.seals T.beside).Place × ℕ) (standIn : T.ring.circle.Secrets) (rooms : ∑ kit, ((T.beside.sets kit).last + 1) ≤ 32) (few : 1 ≤ N ∧ N ≤ turns ∧ turns * (T.last + 1) ≤ Lifetime.turns) :
    Completeness (fitting rule key).withLinks (sealedOnce key rule standIn).linking.argument (renewing links N turns) 0 :=
  have F : T.beside.Formed := fun kit => (formed.1 kit).1
  Kits.Root.completeOnce (R := T.rooted) (Y := Beside.outers T.beside) (key := key) (P := rule.providers) (fun _ => rfl) (Beside.onceHonest formed.1) (same rule key)
    ⟨(Beside.index_counted F (Beside.roomOf key) rooms).1, Beside.held_few formed.1⟩ (fun h name => Beside.index_honest F (Beside.roomOf key) h name (key name).1.2.2) (opensAt rule)
    fun made => heldServes rule formed within made _ few.1 ((Nat.le_mul_of_pos_right _ T.last.succ_pos).trans few.2.2)
variable (room : T.ring.HasRoom) {standIn : T.ring.circle.Secrets} (quiet : standIn.Quiet) (stands : Final.Ring.Tied standIn)
include room quiet stands
set_option maxHeartbeats 800000 in
attribute [local irreducible] ZeroKnowledgeBy in
theorem taggedHides (key : Key → (Beside.tagged T.beside).Place × ℕ) (few : turns * (T.last + 1) ≤ Lifetime.turns) : let P := rule.providers.behind (Beside.outers T.beside).make
    ZeroKnowledge (taggedFitting rule key).withLinks (Kits.Root.linking P key).argument (renewing links N turns) (Kits.Root.simulator P key (Ring.onceInner standIn) Lifetime.turns).linked
      fun queries => if queries ≤ Ring.onceMost then Ring.onceError T.ring else 1 := by
  let staff rows s kit := Final.Rooms.Proof.adopting (rule.kits.routines (rule.weights rows) s kit)
  have f := Final.Ring.Once.formed' formed
  refine Kits.Root.hides (K := Beside.tagged T.beside) (T := T.rooted) (parts := 2 ^ 64) (admits := fun w s kit => (staff w s kit).tagged.Fits ((rule.weights w).1 kit, s.1 kit))
    (tells := fun w s kit => (staff w s kit).tagged.best.tells ((rule.weights w).1 kit, s.1 kit)) (Kits.Root.starts_behind (P := rule.providers) (startsAt rule)) within ⟨few, by have := Lifetime.most; omega⟩ (fun w s name request v _ => ?_) fun w s => ?_
  · exact ⟨(Final.Keyed.Proof.fits (f _) ..).2 v.2, (Indexed.Rooms.Proof.told _ _ (key name).1.2.2.2 v.2 v.1.1).imp fun _ => .imp_right fun k bits asked => k bits (v.1.2 bits asked)⟩
  let first := (Beside.outers T.beside).make; let budget kit := (T.site kit).budget
  let whole : Service T.ring.taggedFace := (rule.providers.behind first).whole budget (Kits.drawBehind first T.ring.draw) (Kits.outsetBehind first rule.providers.kits budget rule.outsetAt)
    (Kits.Root.moreBehind first rule.providers budget T.ring.draw rule.outsetAt rule.moreAt) w s
  have real := Kits.Root.real_behind (first := (Beside.outers T.beside).make) (P := rule.providers) (budget := (T.site · |>.budget)) (draw := T.ring.draw) (outset := rule.outsetAt) (more := rule.moreAt) w s
  replace real := (congrArg (Mix.Real _ _) (funext fun made => rule.wholeAt_isRing made w s)).mp real
  have k := Ring.onceHides (J := T.ring) formed room quiet stands (other := ⟨fun i => ⟨(T.site i).provider, rfl, rfl⟩, T.tables, fun e => ⟨_, (T.ties.tie e).equal⟩⟩) (x := rule.secrets w s) (rule.rules w s) (t := whole) (cast (by computes) real)
  exact cast (by computes) k
set_option maxHeartbeats 800000 in
theorem fittingHides (key : Key → (Beside.seals T.beside).Place × ℕ) (rooms : ∑ kit, ((T.beside.sets kit).last + 1) ≤ 32) (few : 1 ≤ N ∧ N ≤ turns ∧ turns * (T.last + 1) ≤ Lifetime.turns)
    {ζ} (le' : T.ring.error + Lifetime.square / 2 ^ 182 ≤ ζ) : let own := sealedOnce key rule standIn
    ZeroKnowledge (fitting rule key).withLinks own.linking.argument (renewing links N turns) own.simulator.linked fun queries => if queries ≤ 2 ^ 64 then ζ else 1 := by
  let J := T.beside
  have f : J.Formed := Final.Ring.Once.formed' formed; have once : J.FormedOnce := formed.1; have kits := Beside.fewKits rooms
  have fewer := (Nat.le_mul_of_pos_right _ T.last.succ_pos).trans few.2.2
  have all := Kits.Root.hiddenOnce (T := T.rooted) (Y := Beside.outers J) (compare := T.under.twinOnce) (P := rule.providers) (key := key) (rows := T.extractor) (safeguards := Beside.safeguardsExtractor J) (R' := fitting rule key)
    (same rule key) (Beside.index_counted f (Beside.roomOf key) rooms) (Beside.make_few once kits) (fun kit made own => let A := (J.sets kit).setup 0; let c := Final.Proof.checked A.accepted
      Once.Proof.fewPastesBy (x := A.kernel.ownNames) (n := (J.sets kit).fronts 0) made c.1.passes c.2.1 ((once kit).2 0).1.2.1 own) (taggedHides rule formed within room quiet stands _ few.2.2)
  refine fun w s t V Z fair bound => (all w s t V Z fair bound).imp_left fun near => ?_
  dsimp only; split; swap; · exact iSup_le fun T => max_le (tsub_le_self.trans (CommitAndProve.Pr_le_one ..)) (tsub_le_self.trans (CommitAndProve.prob_le_one ..))
  have := Lifetime.least; have : turns * (4 + (2 ^ 49 + 4 + 2 ^ 47)) ≤ Lifetime.turns * (3 * 2 ^ 48) := Nat.mul_le_mul fewer (by norm_num)
  have : ((Beside.tagged T.beside).last + 1) * 2 ^ 48 ≤ 32 * 2 ^ 48 := Nat.mul_le_mul_right _ kits
  exact near.trans (le_of_eq_of_le (congrArg (· + _ + _) (if_pos (by unfold Ring.onceMost; omega))) (Ring.onceError_le.trans le'))
end KL.Keyed.Tree
namespace KL.Keyed.InOrder.UnderRoot
open KL.Klv KL.Final FlashProve FlashProve.Compiler VerifiableInference CommitAndProve.Preprocessing
open SeveralKits (Par)
open Keyed.UnderRoot (Planner PublicParameters)
open InOrder.Kits (Order)
variable [Lifetime]
/-- **The bit**: whether the try is kept. -/
abbrev Bit : Type := ∀ pp : PublicParameters, pp.kits.Key → pp.Model → pp.kits.Safeguards → Request → Bool
variable (copies : ℕ) (order : Order) (kept : Bit)
/-- **The indexer's check**: that of KL/KeyedOnceRootPlanned, and the order's in each kit. -/
structure Passes (pp : PublicParameters) : Prop where
  once : Keyed.UnderRoot.Once.Passes copies pp
  ordered : ∀ kit, Ordered (pp.kits.kit kit) (order pp.kits kit)
set_option genSizeOf false in
set_option genInjectivity false in
/-- **The provider**: a rule, and a try that is kept only where a first program has tables. -/
structure Provider where
  rule : Keyed.UnderRoot.Rule copies
  attempt : ∀ pp (passes : pp.Passes copies), Try (pp.relation.showing (kept pp)) (Keyed.UnderRoot.Once.keyed passes (rule pp passes)).argument
  fits : ∀ pp (passes : pp.Passes copies) key rows safeguards request, pp.relation.holds key rows safeguards request → pp.relation.takes key request → kept pp key rows safeguards request →
    ((rule pp passes).kits.routines ((rule pp passes).weights rows) safeguards key.1.1).FirstFits (order pp.kits key.1.1 key.1.2) key.2 request
variable {copies}
/-- The bit of the service: the routine's own tables meet the rules of the first program. -/
def ownTables (rule : Keyed.UnderRoot.Rule copies) : Bit := fun pp key rows safeguards request =>
  ∃ passes : pp.Passes copies, ∀ string, ((rule pp passes).kits.routines ((rule pp passes).weights rows) safeguards key.1.1).FirstMeets (order pp.kits key.1.1 key.1.2) key.2 request string
variable {order kept} (provider : Provider copies order kept)
def keyed {pp : PublicParameters} (passes : pp.Passes copies) : Named 256 pp.kits.Key pp.Model pp.kits.Safeguards Request Bool := (Keyed.UnderRoot.Once.keyed passes (provider.rule pp passes)).inOrder (provider.attempt pp passes) order.key
def named (pp : PublicParameters) : Named 256 pp.kits.Key pp.Model pp.kits.Safeguards Request Bool := .ifPasses (Passes copies order pp) fun passes => keyed provider passes.once.toPasses
variable {pp : PublicParameters}
/-- **The simulator follows neither rule, nor try, nor the rule for the bit.** -/
theorem oneSimulator (passes : pp.Passes copies) {kept'} (other : Provider copies order kept') : let S := (keyed provider passes).simulator; let S' := (keyed other passes).simulator
    S.State = S'.State ∧ S.start ≍ S'.start ∧ S.answer ≍ S'.answer ∧ S.prove ≍ S'.prove ∧ S.renew ≍ S'.renew :=
  Tree.anyTry (Y := Beside.outers passes.tree.beside) pp.kits.key (provider.rule pp passes).providers (other.rule pp passes).providers _ _ _ _ _ _ (provider.attempt pp passes) (other.attempt pp passes)
/-- **Keys and verifier.** A verifier key holds two keys of the scheme without tries, and steps 5 and 7 are its steps at the key that the bit names; so its ties to klv pair and klo speak of them. -/
theorem acceptsAll_eq (passes : Passes copies order pp) : let P := passes.once.toPasses; let own := keyed provider P; let A := own.linking.argument; let B := (Keyed.UnderRoot.Once.keyed P (provider.rule pp P)).linking.argument
    named provider pp = own ∧ ∀ hash below, B.index.run hash = .pure (some below) → ∃ keys : A.Keys, A.index.run hash = .pure (some keys) ∧ ∀ asked (bit : Bool), let ran := if bit then order.key asked else asked
      Function.eval bit (keys.2 asked).2.2 = (below.2 ran).2.2 ∧ ∀ model safeguard proofs request link proof, A.acceptsAll keys model safeguard (asked, proofs, request, .inr (link, bit, proof)) = B.acceptsAll below model safeguard (ran, proofs, request, .inr (link, proof)) :=
  ⟨dif_pos passes, fun _ _ made => (Named.inOrder_reads (provider.attempt pp passes.once.toPasses) order.key made).imp fun _ => .imp_right fun k asked bit => k asked bit _ rfl⟩
omit provider in
/-- **Not empty**: what passes the check without tries (UnderRoot.Once.notEmpty_underRoot) passes with the service's order, behind klr on each kit. The service's provider keeps a try in each first room, at each class, for some rule and rows and all safeguards. -/
theorem notEmpty (passes : Keyed.UnderRoot.Once.Passes copies pp) (klr : ∀ kit, Rostered (passes.each kit).toAreRooms) : let order : Order := fun pp kit => itsFirst (pp.kit kit)
    Passes copies order pp ∧ ∃ (rule : Keyed.UnderRoot.Rule copies) (rows : _), ∀ safeguards kit room, (pp.kits.kit kit).first room → ∀ scoreClass : Fin 42, ∃ asked request, let key : pp.kits.Key := (⟨kit, asked⟩, scoreClass)
      ((order pp.kits kit asked).1 = room ∧ request.bits.isSome ∧ pp.relation.holds key rows safeguards request ∧ pp.relation.takes key request) ∧ ownTables order rule pp key rows safeguards request := by
  have k kit := (klr kit).ordered (passes.each kit)
  have each (q : PublicParameters) (y : q.Passes copies) : ∃ (rule : y.tree.Rule) (rows : _) (base : Beside.Rule y.beside), (∀ s, Final.Beside.Quiet (Final.Beside.secrets s (rule.weights rows))) ∧ rule.kits.routines = fun w s kit => (base.routines w s kit).able := by
    obtain ⟨w, quiet⟩ := Final.Beside.someQuiet y.oneFrame; obtain ⟨rows, equal⟩ := Tree.someRows (T := y.tree) w; obtain ⟨base⟩ := (Beside.rules y.common fun _ _ _ _ _ => rfl).1
    obtain ⟨rule, a, b⟩ := Tree.rules (T := y.tree) ⟨base.model, fun w s kit => (base.routines w s kit).able, fun w s kit => ⟨fun _ _ _ => .inl rfl, (base.fit w s kit).2⟩, base.weightsAlone⟩
      (fun r => if r = rows then w else r.2.choose) fun r => by split <;> rename_i e; exacts [e ▸ equal, r.2.choose_spec]
    exact ⟨rule, rows, base, by rw [show rule.weights rows = w from (congrFun b rows).trans (if_pos rfl)]; exact quiet, congrArg (·.routines) a⟩
  choose rule rows base quiet able using each
  let P := passes.toPasses; let w := (rule pp P).weights (rows pp P)
  refine ⟨⟨passes, (k · |>.1)⟩, rule, rows pp P, fun s kit i first c => ((k kit).2 (w.1 kit) (s.1 kit) i first c).imp fun _ => .imp fun _ k =>
    ⟨⟨k.1.1, k.1.2.1, (Keyed.UnderRoot.holds_atWeights P.toAreTwins ((rule pp P).of _) ..).2 k.1.2.2.1, k.1.2.2.2⟩, decide_eq_true ⟨P, ?_⟩⟩⟩
  cases k.1.1; rw [able]; exact Final.Rooms.Routine.able_meets first (quiet pp P s.1 kit _ first) k.2
end KL.Keyed.InOrder.UnderRoot
