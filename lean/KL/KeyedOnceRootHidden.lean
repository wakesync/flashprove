-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/KeyedOnceRootHidden.lean: zero knowledge of the kits under one root, with a key for each commitment. After KL/KeyedRootHidden. -/
import KL.KeyedOnceRootMix
import KL.KeyedOnceRootRing
import KL.KeyedOnceKitsCounts
import KL.KeyedRoot
noncomputable section
namespace KL.Keyed.Kits.Root
open FlashProve FlashProve.Compiler VerifiableInference Counted CommitAndProve.Preprocessing
open scoped ENNReal Classical
/-- From the argument whose keys name tags, for the queries that indexers and pasting add. -/
theorem hiddenOnce {K : Kits} {T : K.Root} {Y : K.Outers} {compare : Twinned Y} {P : T.Providers Y.Made} {Key : Type} {key : Key → Y.seals.Place × ℕ} {index rows safeguards inner count} {first each n m turns links N : ℕ}
    {R : Relation (Key × Y.Tag) T.Rows K.Safeguards Request Unit} {R' : Relation Key T.Rows K.Safeguards Request Unit} (same : ∀ name tag, R.holds (name, tag) = R'.holds name ∧ R.takes (name, tag) = R'.takes name)
    (short : FewAlg index first Any ∧ ∀ place made heads proof, FewAlg (Y.seals.pasted place made heads proof) each Any) (makes : FewAlg Y.make n Any)
    (pastes : ∀ kit (made own : Bool → Paths.Indexed Y.Tag), let M := K.modes kit; let keys := (Y.outer kit).keys made
      (∀ c π, FewAlg (Once.pasted M.model M.randomString (keys.1, own false) c π) m Any) ∧ ∀ c π, FewAlg (Once.pasted (K.part kit) M.randomString (keys.2, own true) c π) m Any) {ζ}
    (below : let Q := P.behind Y.make; ZeroKnowledge R.withLinks (linking Q (Y.seals.names key)).argument (renewing links N turns) (simulator Q _ inner count).linked ζ) : let own := namedOnce compare P key index rows safeguards inner count
    ZeroKnowledge R'.withLinks own.linking.argument (renewing links N turns) own.simulator.linked fun q => ζ (q + (n + 2 * (n + (K.last + 1) * m)) + turns * each + first) + 1 / 2 ^ 250 + 1 / 2 ^ 250 := by
  let O := ahead compare P key index
  have brief : FewAlg O.index n fun made => (∀ c π, FewAlg (O.pasteModel made.1 c π) (n + (K.last + 1) * m) Any) ∧ ∀ c π, FewAlg (O.pasteSafeguards made.2 c π) (n + (K.last + 1) * m) Any :=
    FewAlg.bind makes (fun x _ => ⟨fun _ _ => FewAlg.bind makes (fun y _ => FewAlg.bind (Each.few fun kit => (pastes kit (x kit) (y kit)).1 ..) (fun _ _ => trivial) (by omega)) (Nat.le_add_right ..),
      fun _ _ => FewAlg.bind makes (fun y _ => FewAlg.bind (Each.few fun kit => (pastes kit (x kit) (y kit)).2 ..) (fun _ _ => trivial) (by omega)) (Nat.le_add_right ..)⟩) le_rfl
  exact CommitKeys.zeroKnowledge (O := O) (fun h => ⟨_, by simp only [sealedBy, CommitAndProve.run_bind, Indexed.Proof.run_reading, PMF.pure_bind]; rfl⟩) brief (zeroKnowledge same short below)
end KL.Keyed.Kits.Root
namespace KL.Keyed.Tree
open KL.Klv KL.Final FlashProve FlashProve.Compiler VerifiableInference Counted
open CommitAndProve.Preprocessing (ZeroKnowledge renewing)
open scoped ENNReal Classical
variable [Lifetime] {T : Tree} {Key : Type} (rule : T.Rule) (formed : T.ring.FormedOnce) (room : T.ring.HasRoom) {standIn : T.ring.circle.Secrets} (quiet : standIn.Quiet) (stands : Final.Ring.Tied standIn)
  (starts : ∀ made, Kits.Root.Starts (rule.providers.at made) (T.site · |>.budget) T.ring.draw (rule.outsetAt made) (rule.moreAt made)) {N links turns : ℕ}
  (within : ∀ kit, links ≤ (T.site kit).budget.links ∧ N ≤ (T.site kit).budget.batches)
include formed room quiet stands starts within
set_option maxHeartbeats 800000 in
attribute [local irreducible] ZeroKnowledgeBy in
/-- Behind the one-time indexes, for keys that name tags. -/
theorem taggedHiddenOnce (key : Key → (Beside.tagged T.beside).Place × ℕ) (few : turns * (T.last + 1) ≤ Lifetime.turns) : let P := rule.providers.behind (Beside.outers T.beside).make
    ZeroKnowledge (T.taggedRelation key).withLinks (Kits.Root.linking P key).argument (renewing links N turns) (Kits.Root.simulator P key (Ring.onceInner standIn) Lifetime.turns).linked
      fun queries => if queries ≤ Ring.onceMost then Ring.onceError T.ring else 1 := by
  let staff rows s kit := Final.Rooms.Proof.adopting (rule.kits.routines (rule.weights rows) s kit)
  have f := Final.Ring.Once.formed' formed
  refine Kits.Root.hides (K := Beside.tagged T.beside) (T := T.rooted) (parts := 2 ^ 64) (admits := fun w s kit => (staff w s kit).tagged.Fits ((rule.weights w).1 kit, s.1 kit))
    (tells := fun w s kit => (staff w s kit).tagged.best.tells ((rule.weights w).1 kit, s.1 kit)) (Kits.Root.starts_behind (P := rule.providers) starts) within ⟨few, by have := Lifetime.most; omega⟩ (fun w s name request v ok => ?_) fun w s => ?_
  · replace v := v _ (rule.paired w)
    have fits := Final.Rooms.Proof.fitted (staff w s _) (Beside.untagged T.beside (key name).1).2 ((rule.weights w).1 _, s.1 _) _ (absurd · ok.1) ok.2
    exact ⟨(Final.Keyed.Proof.fits (f _) ..).2 fits, (Indexed.Rooms.Proof.told _ _ (key name).1.2.2.2 fits v.1).imp fun _ => .imp_right fun k bits asked => k bits (v.2 bits asked)⟩
  let first := (Beside.outers T.beside).make; let budget kit := (T.site kit).budget
  let whole : Service T.ring.taggedFace := (rule.providers.behind first).whole budget (Kits.drawBehind first T.ring.draw) (Kits.outsetBehind first rule.providers.kits budget rule.outsetAt)
    (Kits.Root.moreBehind first rule.providers budget T.ring.draw rule.outsetAt rule.moreAt) w s
  have real := Kits.Root.real_behind (first := (Beside.outers T.beside).make) (P := rule.providers) (budget := (T.site · |>.budget)) (draw := T.ring.draw) (outset := rule.outsetAt) (more := rule.moreAt) w s
  replace real := (congrArg (Mix.Real _ _) (funext fun made => rule.wholeAt_isRing made w s)).mp real
  have k := Ring.onceHides (J := T.ring) formed room quiet stands (other := ⟨fun i => ⟨(T.site i).provider, rfl, rfl⟩, T.tables, fun e => ⟨_, (T.ties.tie e).equal⟩⟩) (x := rule.secrets w s) (rule.rules w s) (t := whole) (cast (by computes) real)
  exact cast (by computes) k
set_option maxHeartbeats 800000 in
/-- **Zero knowledge with links under a root, with a key for each commitment**, by a simulator that reads no rule. -/
theorem onceHidden (key : Key → (Beside.seals T.beside).Place × ℕ) (rooms : ∑ kit, ((T.beside.sets kit).last + 1) ≤ 32) (few : 1 ≤ N ∧ N ≤ turns ∧ turns * (T.last + 1) ≤ Lifetime.turns)
    {ζ} (le' : T.ring.error + Lifetime.square / 2 ^ 182 ≤ ζ) : let own := sealedOnce key rule standIn
    ZeroKnowledge (T.relation key).withLinks own.linking.argument (renewing links N turns) own.simulator.linked fun queries => if queries ≤ 2 ^ 64 then ζ else 1 := by
  let J := T.beside
  have f : J.Formed := Final.Ring.Once.formed' formed; have once : J.FormedOnce := formed.1; have kits := Beside.fewKits rooms
  have fewer := (Nat.le_mul_of_pos_right _ T.last.succ_pos).trans few.2.2
  have all := Kits.Root.hiddenOnce (T := T.rooted) (Y := Beside.outers J) (compare := T.under.twinOnce) (P := rule.providers) (key := key) (rows := T.extractor) (safeguards := Beside.safeguardsExtractor J) (R' := T.relation key)
    (untagged key) (Beside.index_counted f (Beside.roomOf key) rooms) (Beside.make_few once kits) (fun kit made own => let A := (J.sets kit).setup 0; let c := Final.Proof.checked A.accepted
      Once.Proof.fewPastesBy (x := A.kernel.ownNames) (n := (J.sets kit).fronts 0) made c.1.passes c.2.1 ((once kit).2 0).1.2.1 own) (taggedHiddenOnce rule formed room quiet stands starts within _ few.2.2)
  refine fun w s t V Z fair bound => (all w s t V Z fair bound).imp_left fun near => ?_
  dsimp only; split; swap; · exact iSup_le fun T => max_le (tsub_le_self.trans (CommitAndProve.Pr_le_one ..)) (tsub_le_self.trans (CommitAndProve.prob_le_one ..))
  have := Lifetime.least; have : turns * (4 + (2 ^ 49 + 4 + 2 ^ 47)) ≤ Lifetime.turns * (3 * 2 ^ 48) := Nat.mul_le_mul fewer (by norm_num)
  have : ((Beside.tagged T.beside).last + 1) * 2 ^ 48 ≤ 32 * 2 ^ 48 := Nat.mul_le_mul_right _ kits
  exact near.trans (le_of_eq_of_le (congrArg (· + _ + _) (if_pos (by unfold Ring.onceMost; omega))) (Ring.onceError_le.trans le'))
end KL.Keyed.Tree
