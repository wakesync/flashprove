-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/KeyedOnceRootGrove.lean: the kits under one root of KL/KeyedRootGrove in the terms of KL/KeyedOnceRootSystem. Definitions. -/
import KL.KeyedOnceRootSystem
import KL.KeyedOnceKitsBeside
import KL.KeyedRootGrove
import KL.KeyedRootSlot
import KL.KeyedKitsSealed
import KL.FinalRingOnce
import KL.FinalRootOnce
noncomputable section
namespace KL
open KL.Klv KL.Final FlashProve FlashProve.Compiler VerifiableInference HashCore.F128
open scoped ENNReal Classical
/-- Root.checkOnce for a twin, before the rule that ends a search for work. -/
def Final.Sets.UnderRoot.twinOnce {last} {kinds : Fin (last + 1) → ℕ → Bool} {sets : ∀ kit, Rooms (kinds kit)} (under : Sets.UnderRoot sets) (kit : Fin (last + 1)) (root own : Commitment) (x : Bond.Given × Tag × Bytes) : DeterministicOracleAlgorithm Bool :=
  let setup := (sets kit).setup (under.room kit); let R := under.root kit; let T := setup.schedules; let S := R.system T false
  Bond.passes (gateBitCheck (R.ahead T setup.layout false ()).isSome (Paths.bitCheckOnce (R.linked T false setup.kernel.bareKinds id) (S.takeOnce (fun _ => T.model.indexFrame) false) fun stamp => (S.onceKey false stamp, none)))
    (own, root) (x.1.1, x.1.2.1, (x.1.2.2.1, x.2), x.1.2.2.2)
theorem Final.Sets.UnderRoot.twinOnce_eq {last} {kinds : Fin (last + 1) → ℕ → Bool} {sets : ∀ kit, Rooms (kinds kit)} (under : Sets.UnderRoot sets) (kit root own x h) :
    (under.checkOnce kit root own x).evaluate h = (under.twinOnce kit root own x).evaluate (endRule.on h) := by
  simp only [Sets.UnderRoot.checkOnce, twinToOnce, comparesOnce, Cards.Rooted.checkOnce, Option.elim, Bond.Root.checkOnce, Bond.Root.bitCheckOnce, Sets.UnderRoot.twinOnce, Bond.passes, BitCheck.underRule, through_evaluate_bind, evaluate_underRule]
  rfl
namespace Keyed
open RandomizedOracleAlgorithm (each)
/-- As twinFiles, with any first copies of the weights. -/
def Root.twinFilesBy {G : Grove} (side : ∀ kit, G.ring.circle.wheel.Drawn kit × Salts → DeterministicOracleAlgorithm Star.Seen) (hand : ∀ e, (G.ring.circle.tie e).bound.Hands) (drawn : ∀ kit, G.ring.circle.wheel.Drawn kit × Salts) :
    RandomizedOracleAlgorithm (Root.Opening G × G.ring.circle.Files) :=
  (Root.strapDrawn (R := fun i => G.ring.circle.wheel.Drawn i × Salts) G.ties.memberOf G.ties.rootOf G.ties.maker (fun e => (G.ties.tie e).cut) (fun e => ((G.ring.circle.tie e).bound.wide.only (hand e)).via Prod.fst)
    side drawn).bind fun made => .done (Root.rootCoins (G.ring.circle.tie (G.ties.maker G.root)).bound (Root.rootIsTwin G) (hand _) (made.1 G.root :), made.2)
/-- The same simulator, which keeps the last part of its start to itself. -/
def unshown {I : Interface} {X A B : Type} (S : ServiceSimulator (I.also X) A B) : ServiceSimulator I A B := { S with start := fun count => (S.start count).map fun (c, published, state) => (c, published.1, state) }
/-- **The service's simulator**, at tables, secrets and rows of its own. It draws the tags of the one-time indexes, lays them, and opens the first slot alone. -/
def Ring.onceInner {J : Final.Ring} (standIn : J.circle.Secrets) : ServiceSimulator J.taggedFace (Option (List Bool × List ℕ)) (Option (List ℕ)) :=
  unshown (X := J.Made) (J.indexes.simulator (I := J.taggedFace) Function.curry fun t =>
    Compiler.Joint.firstSlotsSimulator ((Final.Ring.fleetAt t).sites standIn.own) ((Final.Ring.fleetAt t).firsts standIn.own) (Final.Ring.ownFiles t standIn) 1)
namespace Tree
variable {T : Tree}
namespace Rule
variable (rule : T.Rule) (made : T.ring.Made)
/-- As kitsProvider, at these one-time indexes. -/
def kitsAt : (Beside.tagged T.beside).Provider := .ofEach (fun kit => rule.kits.onceAt kit (made kit)) <| T.ring.draw.bind fun drawn => each fun kit =>
  (rule.kits.onceAt kit (made kit)).sample.bind fun own => .done (Grove.written kit drawn own)
/-- The string, and the release of a kit's weights. -/
def releaseAt (weights : T.beside.Weights) (kit) (drawn : T.ring.circle.wheel.Drawn kit × Salts) := let staff := (T.site kit).provider.toStaff
  let C := staff.tagged.named (Final.Ring.namesAt (Final.Ring.tagsOf made) kit); let first := C.firstAt staff.someTagged
  (drawString first.randomString).bind fun string => (first.model.release string (Once.modelProver C.S C.H { rule.kits.model weights kit with } (weights.1 kit) drawn)).bind fun release => .done (string, release)
def namesAt (weights : T.beside.Weights) (drawn : (rule.kitsAt made).Randomness) (kit : Fin (T.last + 1)) : DeterministicOracleAlgorithm Bytes :=
  (rule.releaseAt made weights kit (drawn kit)).bind fun out => .done (out.2.namesFile 1)
def sideAt (weights : T.beside.Weights) (kit : Fin (T.last + 1)) (drawn : T.ring.circle.wheel.Drawn kit × Salts) : DeterministicOracleAlgorithm Star.Seen :=
  (rule.releaseAt made weights kit drawn).bind fun out => (Star.sideOf out.2).bind fun side => .done (out.1, fun _ => side)
/-- **The provider** at any one-time indexes, before pasting. -/
def providers : T.rooted.Providers T.ring.Made := ⟨rule.kitsAt, rule.weights, rule.namesAt, fun made rows =>
  Root.twinFilesBy (G := T.toGrove) (rule.sideAt made (rule.weights rows)) fun e => ⟨_, rule.hand rows e⟩⟩
set_option maxHeartbeats 1600000 in
def outsetAt (weights : T.beside.Weights) (safeguards : Beside.Safeguards T.beside) (kit : Fin (T.last + 1)) (drawn : Fin T.masters → Compiler.Kits.Master (Slot p128 T.ring.size)) :
    RandomizedOracleAlgorithm (Commitment × List ProofFiles × (((rule.kitsAt made).service weights safeguards kit).within (T.site kit).budget).State) := let staff := (T.site kit).provider.toStaff; let own := Final.Beside.secrets safeguards.1 weights kit
  Compiler.Kits.outset ((((rule.kits.routines weights safeguards kit).tagged.best.named (Final.Ring.namesAt (Final.Ring.tagsOf made) kit)).node staff.links staff.someTagged own (2 ^ 26) (T.site kit).budget).parts.node (T.site kit).budget) own
    (Grove.written (G := T.toGrove) kit drawn)
variable (rows : T.Model) (safeguards : Beside.Safeguards T.beside)
def moreAt (state : ((rule.kitsAt made).whole (T.site · |>.budget) T.ring.draw (rule.outsetAt made) (rule.weights rows) safeguards).State) : RandomizedOracleAlgorithm T.ring.circle.Files :=
  (rule.rules rows safeguards).filesAt (Final.Ring.tagsOf made) fun kit => (state.1 kit).2.2.1
set_option maxHeartbeats 1600000 in
/-- With its budgets, root and twins it is the service of KL/FinalRingOnce after its first step. -/
theorem wholeAt_isRing : (rule.providers.at made).whole (T.site · |>.budget) T.ring.draw (rule.outsetAt made) (rule.moreAt made) rows safeguards = let t := Final.Ring.tagsOf made
    Ring.taggedBesides (rule.secrets rows safeguards) ((rule.rules rows safeguards).proversAt t) ((rule.rules rows safeguards).filesAt t) := by computes
end Rule
/-- **The argument**, with links, extractor and simulator. -/
def sealedOnce [Lifetime] {Key : Type} (key : Key → (Beside.seals T.beside).Place × ℕ) (rule : T.Rule) (standIn : T.ring.circle.Secrets) : CommitAndProve.Preprocessing.Named 256 Key T.Model (Beside.Safeguards T.beside) Request Unit :=
  Kits.Root.namedOnce (R := T.rooted) (Y := Beside.outers T.beside) T.under.twinOnce rule.providers key (Beside.index T.beside (Beside.roomOf key)) T.extractor (Beside.safeguardsExtractor T.beside) (Ring.onceInner standIn) Lifetime.turns
end Tree
end Keyed
end KL
