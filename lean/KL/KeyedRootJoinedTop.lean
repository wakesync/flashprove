-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/KeyedRootJoinedTop.lean: the single theorem for keys that share a commitment under a pinned root, in one statement; completeness and hiding speak of a provider's own commitments and root under secret keys. Clients pin the root's digest and their safeguard's, and read one kit and its twin. Each kit has its own N and links, first programs are tried in a public order, and the prover draws tables and slot and fills its batch. Steps: KL/KeyedRootByKit, KeyedRootRun. Inputs and check: KL/KeyedRootOwn.
The limits at the heads of KL/KeyedGRootTop, KeyedGJoinedTop and KeyedGJoinedRun hold, but for equal counts, links of all kits, no first program, no root and fixed tables. Binding and soundness: rootError. Hiding at 2^22 turns: 2^-128 up to 62 copies, 2^-126.2 at 217; 2^-124.2 at 2^24 turns. The main limits:
- Zero knowledge is weaker by one bit a request: whether the try was kept. It may follow rows, weights, safeguards and request, and the asker can steer it. It follows neither coins, drawn tables, the slot's draw, the hash function nor earlier requests; fillers that follow the draw must never flip it.
The service sends whole batches, and lost ones, to the total program; no try here does. No program checks the try, or that a dropped one releases nothing. The caller runs klv on the room that ran; no program checks that the order names it. The bit may tell of the root's rows. Tries are shown kept only at zero matrices.
- All kits have one commit text of the weights, and the root lists all tensors; no program tests either for rows alone or frames=any. A site of setup --beside, or a published root, has soundness alone, if all keys pass one check.
- All kits, root and twins begin together. All drawn rules pick the same weights and the same hands for the twins. All draws are fresh: no PRF keys. One request of the verifier in a proof. Up to 32 rooms, and twice the kits and the masters are at most 35.
- A link isn't checked apart, so completeness says nothing of a link by itself. One count of turns spans all kits; the provider that counts doesn't count a dropped try.
- No program shows that a seal is the indexer's, or is tied to this prover. No run was made for this file. -/
import KL.KeyedRootRunSecure
import KL.KeyedRootOwnTies
import KL.KeyedRootOwnMet
import KL.KeyedGPinnedMore
noncomputable section
open scoped ENNReal Classical
namespace KL.Keyed.Joined.UnderRoot
open KL.Klv KL.Final FlashProve FlashProve.Compiler VerifiableInference CommitAndProve.Preprocessing
open OwnRoot (Planner PublicParameters underSeals TwinPasses RightOnDigests ofGroup)
open Keyed.UnderRoot (Guards)
open Keyed.UnderRoot.Pinned (rootError)
open Keyed.AsRun.Kits (Seatings)
open InOrder (itsFirst Rostered Ordered)
open InOrder.OwnCounts (Order)
open Keyed.Top (cutAtHeads proofOfFiles)
open Keyed.Kits.Outers.Own (only modelDigest masterDigest)
open Keyed.Kits.Root (KitFiles)
open OneSetup (Pinned)
open Quick.Run (L)
variable [Lifetime] (copies : ℕ) (seatings : Seatings) (order : Order)
/-- That of KL/KeyedRootOwn, but a key takes each request that has room at any of its places. -/
def relation (pp : PublicParameters) : Relation pp.kits.Key pp.Model pp.kits.Safeguards Request Unit := ⟨pp.relation.holds, (Keyed.AsRun.Kits.relation pp.kits).takes, fun _ _ _ _ => ()⟩
/-- **The bit**: whether the try is kept. -/
abbrev Bit : Type := ∀ pp : PublicParameters, pp.kits.Key → pp.Model → pp.kits.Safeguards → Request → Bool
/-- **The indexer's check**: that of KL/KeyedRootOwn, and the order's in each kit. -/
structure Passes (pp : PublicParameters) : Prop where
  once : pp.Passes copies
  ordered : ∀ kit, Ordered (pp.kits.kit kit) (order pp.kits kit)
abbrev Runs : Type := ∀ (pp : PublicParameters) (passes : pp.Passes copies), passes.tree.Run (seatings pp.kits)
variable {copies} in
/-- The steps without tries. -/
def below {pp : PublicParameters} (passes : pp.Passes copies) {seating : Seating pp.kits.Place} (run : passes.tree.Run seating) : NamedByKey 256 pp.kits.Key pp.Model pp.kits.Safeguards Request Unit pp.kits.Kit := run.pinned pp.kits.key passes.standIn
variable (kept : Bit)
set_option genSizeOf false in
set_option genInjectivity false in
/-- **The provider**: what it runs, and a try that is kept only where a first program has tables. -/
structure Provider where
  runs : Runs copies seatings
  attempt : ∀ (pp : PublicParameters) (passes : pp.Passes copies), Try ((relation pp).showing (kept pp)) (below passes (runs pp passes)).argument
  fits : ∀ (pp : PublicParameters) (passes : pp.Passes copies) key rows safeguards request, (relation pp).holds key rows safeguards request → (relation pp).takes key request → kept pp key rows safeguards request →
    (pp.kits.kit key.1.1).first (order pp.kits key.1.1 key.1.2).1 ∧ (runs pp passes).kits.Deals ((runs pp passes).weights rows) safeguards (order.key key).1 (alone key.2 request)
def claims : Claims := { OwnRoot.claims with Shown := fun _ => Bool, relation := fun pp => (relation pp).showing (kept pp) }
variable {copies seatings}
def whereDealt (runs : Runs copies seatings) : Bit := fun pp key rows safeguards request =>
  ∃ passes : pp.Passes copies, (pp.kits.kit key.1.1).first (order pp.kits key.1.1 key.1.2).1 ∧ (runs pp passes).kits.Deals ((runs pp passes).weights rows) safeguards (order.key key).1 (alone key.2 request)
/-- It proves in full under the key tried, and keeps all that it may keep. -/
def keepingAll (runs : Runs copies seatings) : Provider copies seatings order (whereDealt order runs) :=
  ⟨runs, fun pp _ => .inFull (fun key rows safeguards request => .pure (whereDealt order runs pp key rows safeguards request)) fun _ _ _ _ _ _ _ => rfl, fun _ _ _ _ _ _ _ _ k => (of_decide_eq_true k).2⟩
variable {order kept} (provider : Provider copies seatings order kept)
def keyed {pp : PublicParameters} (passes : pp.Passes copies) : NamedByKey 256 pp.kits.Key pp.Model pp.kits.Safeguards Request Bool pp.kits.Kit := (below passes (provider.runs pp passes)).inOrder (provider.attempt pp passes) order.key
def named (pp : PublicParameters) : NamedByKey 256 pp.kits.Key pp.Model pp.kits.Safeguards Request Bool pp.kits.Kit := .ifPasses (Passes copies order pp) fun passes => keyed provider passes.once
/-- **The scheme**, for any planner, law of the slot, order, bit and provider. The groups are the kits. -/
def scheme (planner : Planner) : Scheme.WithLinksByKey 256 (claims kept) where
  derive := planner.derive
  argument pp := (named provider pp).argument
  Group pp := pp.kits.Kit
  group pp := pp.kits.kitOf
  linking pp := (named provider pp).linking
  requests pp kit := (pp.kits.kit kit).par.requests
  links pp kit := (pp.kits.kit kit).par.links
  turns := OwnCounts.Par.turns
variable {pp : PublicParameters}
namespace Proof
theorem claims (passes : Passes copies order pp) (key : pp.kits.Key) (w s r) : pp.kits.relation.holds (order.key key) w s r = pp.kits.relation.holds key w s r := congrFun₃ ((passes.ordered key.1.1).claims key.1.2 key.2) (w.1 _) (s.1 _) r
theorem relation_eq (passes : pp.Passes copies) : relation pp = passes.tree.seatedRelation pp.kits.key := by rw [relation, passes.relation_eq]; rfl
attribute [local irreducible] CommitAndProve.Preprocessing.ZeroKnowledge NamedByKey.Secure Tree.Run.pinned in
theorem secure (passes : Passes copies order pp) : (keyed provider passes.once).Secure ((relation pp).showing (kept pp)) pp.kits.kitOf (fun kit => (pp.kits.kit kit).par.requests) (fun kit => (pp.kits.kit kit).par.links) pp.par.turns 0
    (fun a b => rootError (a + b)) (fun a b => rootError (a + b)) fun queries => if queries ≤ 2 ^ 64 then (copies + 1) * Lifetime.turns / 2 ^ 156 + Lifetime.square / 2 ^ 182 else 1 := by
  have P := passes.once; let run := provider.runs pp P; obtain ⟨quiet, stands⟩ := P.stands.choose_spec
  have fewer : P.tree.ring.copies ≤ copies := P.few.2
  have le : P.tree.ring.error + Lifetime.square / 2 ^ 182 ≤ (copies + 1) * Lifetime.turns / 2 ^ 156 + Lifetime.square / 2 ^ 182 := by unfold Final.Ring.error; gcongr
  have within kit : (pp.kits.kit kit).par.links ≤ (P.tree.site kit).budget.links ∧ (pp.kits.kit kit).par.requests ≤ (P.tree.site kit).budget.batches := ⟨le_rfl, le_rfl⟩
  have some kit : 1 ≤ (pp.kits.kit kit).par.requests := (P.each kit).requests.1
  have old := run.secure (T := P.tree) pp.kits.key P.formed P.rooms P.hasRoom quiet stands within some P.turns.2 le P.oneFrame P.kept P.twinsKept P.shaped P.few.1 P.common
  rw [← relation_eq P] at old
  choose asked back using fun kit => (passes.ordered kit).back
  refine NamedByKey.inOrder_secure (R' := run.fitting pp.kits.key) _ (fun _ => rfl) old (run.serves (T := P.tree) pp.kits.key P.formed P.rooms within some P.turns.2) (run.hides (T := P.tree) pp.kits.key P.formed P.rooms P.hasRoom quiet stands within P.turns.2 le)
    (fun _ _ _ _ k w of => (claims passes ..).mp (k w of)) (fun key => ((⟨key.1.1, (asked _ key.1.2).1⟩, key.2), (asked _ key.1.2).2)) (fun _ => rfl) fun key w s r right takes => ?_
  have fits := provider.fits pp P key w s r right takes; have back := back _ key.1.2 (takes _ (.head _)).choose_spec.1.1; replace right := right _ ((run.rule 0).of w)
  have plain {key w} (v : pp.kits.relation.holds key w s r) : (Beside.relation P.beside pp.kits.key).holds key w s r := ⟨v.1.2, fun bits y => (v.2 bits y).2⟩
  revert fits; cases kept pp key w s r <;> intro fits
  · exact ⟨⟨⟨plain right, List.forall_mem_singleton.2 (run.kits.deals_ofRoom _ s _ _ takes)⟩, trivial⟩, congrArg (fun a : _ × Bool => (((⟨key.1.1, a.1⟩, key.2) : pp.kits.Key), a.2)) back.1⟩
  · exact ⟨⟨⟨plain ((claims passes ..).mpr right), List.forall_mem_singleton.2 (fits rfl).2⟩, trivial⟩, congrArg (fun a : _ × Bool => (((⟨key.1.1, a.1⟩, key.2) : pp.kits.Key), a.2)) (back.2 (fits rfl).1)⟩
theorem pinnedKeys {T : Tree} {Key seating} (run : T.Run seating) (key : Key → _) (standIn) : (run.pinned key standIn).argument.GivesKeys := Keyed.Kits.Root.pinnedGivesKeys (R := T.rooted) (Y := Beside.outers T.beside)
attribute [local irreducible] Tree.Run.pinned in
theorem givesKeys (passes : pp.Passes copies) : (keyed provider passes).argument.GivesKeys := fun f =>
  (CommitAndProve.Preprocessing.Proof.PrCoins_map f _ (Option.map _) _).trans ((congrArg _ (Set.ext fun | none => ⟨fun _ => rfl, fun _ => rfl⟩ | some _ => ⟨nofun, nofun⟩)).trans (pinnedKeys (T := passes.tree) (provider.runs pp passes) pp.kits.key passes.standIn f))
omit [Lifetime] in
theorem anyBelow {K : Keyed.Kits} {R : K.Root} {Y : K.Outers} {Key} (key : Key → Y.seals.Place × ℕ) (one other : R.Providers Y.Made) (compare index rows safeguards inner seating count) {tried Q Q'} :
    let of P := Keyed.Kits.Root.pinnedByKit compare P key index rows safeguards (Keyed.Kits.Root.seatedByKit _ _ inner seating count)
    ∀ (T : Try Q _) (T' : Try Q' _), let S := ((of one).inOrder T tried).simulator; let S' := ((of other).inOrder T' tried).simulator
      S.State = S'.State ∧ S.start ≍ S'.start ∧ S.answer ≍ S'.answer ∧ S.prove ≍ S'.prove ∧ S.renew ≍ S'.renew := fun _ _ => ⟨rfl, .rfl, .rfl, .rfl, .rfl⟩
omit [Lifetime] in
theorem atEither {Key W G Rq Group Seals C D P : Type} {R} {X : NamedByKey 256 Key W G Rq Unit Group} (group : Key → Group) (T : Try R X.argument) (tried) {Q : Relation Key W G Rq Unit} (stands : ∀ key w s r, Q.holds (tried key) w s r → Q.holds key w s r) {judge ε}
    (k : CheatsAtMost X.argument X.extractor (Answer := Seals × Key × C × D × Rq × P) (fun _ => judge) (fun found found' x => ¬∃ w ∈ found, ∃ s ∈ found', Q.holds x.2.1 w s x.2.2.2.2.1) ε) : let own := X.inOrder T tried
    CheatsAtMost own.argument own.extractor (fun _ c c' (x : Bool × Seals × Key × C × D × Rq × P) => judge c c' (x.2.1, ranAt tried x.2.2.1 x.1, x.2.2.2)) (fun found found' x => ¬∃ w ∈ found, ∃ s ∈ found', Q.holds x.2.2.1 w s x.2.2.2.2.2.1) ε :=
  ((CommitAndProve.Preprocessing.Proof.ByKey.cheats_iff group (T.byKey tried X.linking)).1 (Try.ByKey.cheats (judge := fun _ c c' (x : Bool × Seals × Key × C × D × Rq × P) => judge c c' (x.2.1, ranAt tried x.2.2.1 x.1, x.2.2.2))
    (Wrong := fun found found' x => ¬∃ w ∈ found, ∃ s ∈ found', Q.holds x.2.2.1 w s x.2.2.2.2.2.1) (CommitAndProve.Preprocessing.Proof.cheats_map (fun x : Bool × Seals × Key × C × D × Rq × P => (x.2.1, ranAt tried x.2.2.1 x.1, x.2.2.2)) (fun _ _ _ _ => rfl)
      (fun _ _ ⟨bit, _⟩ bad ⟨w, u, g, v, right⟩ => bad ⟨w, u, g, v, by cases bit; exacts [right, stands _ _ _ _ right]⟩) k)) :)
theorem underSeals {T : Tree} {Key seating} (run : T.Run seating) (rooms : ∑ kit, ((T.beside.sets kit).last + 1) ≤ 32) (formed : Sets.AllFormedOnce T.beside.sets) (common : T.beside.Common) (key : Key → (Beside.seals T.beside).Place × ℕ) {ε}
    (game : OnDigests (Keyed.Once.both (Beside.index T.beside (Beside.roomOf key)) (Beside.outers T.beside).make) T.WrongOnDigests ε) (standIn) : let N := run.pinned key standIn
    CheatsAtMost N.argument N.extractor (fun _ root masters (x : ((Tag × Bytes) × Tag × Bytes) × Key × (KitFiles × Bytes) × Option Keyed.Proof.Sound.Link × Request × Keyed.Proof) =>
      decides (Keyed.Kits.Root.checkUnderSeals (Y := Beside.outers T.beside) T.under.twinOnce (key x.2.1) x.1 root masters x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2))
      (fun rows safeguards x => ¬∃ r ∈ rows, ∃ s ∈ safeguards, (T.relation key).holds x.2.1 r s x.2.2.2.2.1) fun a b => ε (a + b) := by
  rw [← (Beside.Proof.indexingOnce rooms formed (Beside.roomOf key)).1.2] at game
  exact Keyed.Kits.Root.pinnedUnderSeals (R := T.rooted) (Y := Beside.outers T.beside) (P := run.providers) (inner := Ring.onceInner standIn) (count := 0) (Beside.joinsAlone common).safeguard game (fun _ => rfl) (Tree.Proof.rightAt key)
omit [Lifetime] in
open Keyed.Once Keyed.Once.Proof.Staged Keyed.Staged in
theorem staged {T : Tree} {Key Shown Group} (common : T.beside.Common) (few : 2 * (T.last + 1) + T.guards ≤ 35) {X : NamedByKey 256 Key T.Model (Beside.Safeguards T.beside) Request Shown Group} (N : CommitmentNames X.argument (List Commitment))
    (bound : X.argument.index.QueryBound (2 ^ 54)) (model : ∀ key c, X.extractor.model key c = T.extractor ((N.model c).headD default)) (guards : ∀ key c, X.extractor.safeguards key c = Beside.someSafeguards T.beside fun j => (N.safeguards c).getD j default)
    {R group requests links turns α ζ} {e : ℕ → ℝ≥0∞} (secure : X.Secure R group requests links turns α (fun a b => e (a + b)) (fun a b => e (a + b)) ζ) : let ε t n := e t + steadyErrorForKits t n
    IsStaged R X.extractor N steadyErrorForKits ε ∧ IsStaged R.withLinks (X.linking.extractor group X.extractor) ⟨N.model, N.safeguards⟩ steadyErrorForKits ε := by
  let J := T.beside; let root := T.papers.papers.guard.committed false
  have masters : J.guards ≤ 16 := by have : T.guards ≤ T.last + 1 := Tree.Proof.masters; show T.guards ≤ 16; omega
  let at' := (root.frame.length + 32 * root.publicFiles.length) :: List.ofFn fun master => guardAt ((J.sets (J.keeper master)).setup 0).toPublicFiles
  have a key c c' log later (e : N.model c' = N.model c) (k : ∀ d ∈ readOf (N.model c), FindAlike at' d log later) : X.extractor.model key c log = X.extractor.model key c' later := by
    rw [model, model, e]
    have same : rowsOfRoot T.papers ((N.model c).headD default) log = rowsOfRoot T.papers ((N.model c).headD default) later := by
      unfold rowsOfRoot Bond.rowsOf; exact k _ (head_readOf _) root _ trivial (.head _)
    exact congrArg (fun x => (Option.map _ x).bind _) same
  have b key c c' log later (e : N.safeguards c' = N.safeguards c) (k : ∀ d ∈ readOf (N.safeguards c), FindAlike at' d log later) : X.extractor.safeguards key c log = X.extractor.safeguards key c' later := by
    rw [guards, guards, e]; exact someGuardsOf common masters k
  have le t n j (le : j ≤ 2) : ((at'.length + 12 : ℕ) : ℝ≥0∞) / 16 * collisionError (2 ^ 54 + t + 16 * (n + j)) ≤ steadyErrorForKits t n := by
    have room : at'.length + 12 ≤ 16 * 2 := by simp [at']; omega
    have : 2 ^ 54 + t + 16 * (n + j) ≤ t + 16 * n + 2 ^ 55 := by omega
    rw [steadyErrorForKits]; generalize 2 ^ 54 + t + 16 * (n + j) = a at this; generalize t + 16 * n + 2 ^ 55 = b at this
    refine mul_le_mul' (ENNReal.div_le_of_le_mul' (by exact_mod_cast room)) ?_
    unfold collisionError; gcongr
  exact ⟨.of secure.core.binding secure.core.soundness (Keyed.Staged.steady bound readOf readOf_few at' a b) le, .of secure.linked.binding secure.linked.soundness
    (Keyed.Staged.steady (A := X.linking.argument group) (E := X.linking.extractor group X.extractor) (N := ⟨N.model, N.safeguards⟩) (CommitAndProve.Preprocessing.Proof.queryBound_map _ _ _ bound) readOf readOf_few at' a b) le⟩
open Counted in
theorem short {T : Tree} {Key seating} (run : T.Run seating) (rooms : ∑ kit, ((T.beside.sets kit).last + 1) ≤ 32) (formed : Sets.AllFormedOnce T.beside.sets) (key : Key → _) (standIn) : (run.pinned key standIn).argument.index.QueryBound (2 ^ 54) := by
  refine Keyed.Once.Proof.Staged.unmapped _ _ _ (?_ : (Keyed.Kits.Root.pins (R := T.rooted) (Y := Beside.outers T.beside) T.under.twinOnce run.providers key (Beside.index T.beside (Beside.roomOf key))).linking.argument.index.QueryBound _)
  rw [Keyed.Kits.Root.Steps.index_eq, Indexed.reading]; erw [(Beside.Proof.indexingOnce rooms formed _).1.2]
  exact CommitAndProve.Preprocessing.Proof.queryBound_map _ _ _ ((RandomizedOracleAlgorithm.queryBound_toCommitAndProve ..).2 (Tree.Proof.shortOnce rooms formed _).queryBound)
theorem game (passes : pp.Passes copies) : let T := passes.tree
    OnDigests (Keyed.Once.both (Beside.index T.beside (Beside.roomOf pp.kits.key)) (Beside.outers T.beside).make) T.WrongOnDigests rootError :=
  Tree.onDigests (T := passes.tree) passes.rooms passes.formed passes.oneFrame passes.twinsKept passes.shaped passes.kept passes.few.1 _
end Proof

/-! ## The single theorem -/

/-- **The single theorem for keys that share a commitment under a pinned root**, up to one bit a request. It holds where the asker keeps the counts, and where the provider does. -/
theorem isPreprocessingArgument (planner : Planner) :
    let Admits spec par := Passes copies order (planner.derive spec par); let E pp := (named provider pp).extractor; let S pp := (named provider pp).simulator; let ε a b := rootError (a + b)
    let ζ queries : ℝ≥0∞ := if queries ≤ 2 ^ 64 then (copies + 1) * Lifetime.turns / 2 ^ 156 + Lifetime.square / 2 ^ 182 else 1
    (scheme provider planner).IsSecure Admits E S 0 ε ε ζ ∧ (scheme provider planner).IsSecureCounting Admits E S 0 ε ε ζ := by
  intro Admits E S ε ζ
  have secure : (scheme provider planner).IsSecure Admits E S 0 ε ε ζ := fun spec par => ⟨NamedByKey.ifPasses_secure fun passes => Proof.secure provider passes, fun passes =>
    ⟨(NamedByKey.ifPasses_givesKeys fun p => Proof.givesKeys provider p.once).2 passes,
      ⟨⟨(⟨0, (passes.once.each 0).first⟩, 0)⟩, fun kit => ⟨(⟨kit, (passes.once.each kit).first⟩, 0), rfl⟩⟩, passes.once.turns.1, fun kit => (passes.once.each kit).requests.1⟩⟩
  exact ⟨secure, secure.counting⟩
attribute [local irreducible] Keyed.Kits.Root.pinnedByKit NamedByKey.inOrder in
/-- **The simulator follows order and law of the slot alone.** -/
theorem oneSimulator (passes : pp.Passes copies) {kept'} (other : Provider copies seatings order kept') : let S := (keyed provider passes).simulator; let S' := (keyed other passes).simulator
    S.State = S'.State ∧ S.start ≍ S'.start ∧ S.answer ≍ S'.answer ∧ S.prove ≍ S'.prove ∧ S.renew ≍ S'.renew :=
  Proof.anyBelow (R := passes.tree.rooted) (Y := Beside.outers passes.tree.beside) pp.kits.key (provider.runs pp passes).providers (other.runs pp passes).providers _ _ _ _ (Ring.slotsInner passes.standIn) _ Lifetime.turns (provider.attempt pp passes) (other.attempt pp passes)
include provider in
/-- At a key that tries no first room the bit is never set. -/
theorem noBitWithoutFirst (passes : pp.Passes copies) {key rows safeguards request} (right : (relation pp).holds key rows safeguards request) (taken : (relation pp).takes key request)
    (total : ¬(pp.kits.kit key.1.1).first (order pp.kits key.1.1 key.1.2).1) : kept pp key rows safeguards request = false := Bool.eq_false_iff.2 fun k => total (provider.fits pp passes _ _ _ _ right taken k).1
variable (passes : Passes copies order pp)
/-- **The relation in the terms of each kit's spec**, under the inputs' texts and counts for the kit. Each model has weights with its tensors, and all weights have a model. At any such weights a right request is right for the kit's rooms, and a key takes all that it takes there. -/
theorem overTheSpec (kit : pp.kits.Kit) : (pp.spec[kit.1]? = some (pp.kits.kit kit).spec ∧ pp.par.kits[kit.1]? = some (pp.kits.kit kit).par) ∧ type_of% (Keyed.Top.overTheSpec_forRooms (passes.once.each kit)) ∧
    ((∀ rows, ∃ weights, pp.Of rows weights) ∧ ∀ weights, ∃ rows, pp.Of rows weights) ∧
    ∀ mode scoreClass request, ((pp.kits.kit kit).relation.takes (mode, scoreClass) request → (relation pp).takes (⟨kit, mode⟩, scoreClass) request) ∧
      ∀ rows weights safeguards, pp.Of rows weights → ((relation pp).holds (⟨kit, mode⟩, scoreClass) rows safeguards request ↔ (pp.kits.kit kit).relation.holds (mode, scoreClass) (weights.1 kit) (safeguards.1 kit) request) :=
  have at' {α : Type} {d : α} {l : List α} (e : l.length = pp.last + 1) : l[kit.1]? = some (l.getD kit d) := by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (kit.2.trans_eq e.symm)]; rfl
  ⟨⟨at' passes.once.count.1, at' passes.once.count.2⟩, Keyed.Top.overTheSpec_forRooms (passes.once.each kit), OwnRoot.rowsAndWeights passes.once.toAreTwins,
    fun _ _ _ => ⟨(Keyed.AsRun.Kits.sameRelation pp.kits).2 (⟨kit, _⟩, _) _, fun _ _ _ of => OwnRoot.holds_atWeights passes.once.toAreTwins of ..⟩⟩
open Keyed.Once (steadyErrorForKits) in
/-- **Binding and soundness in stages**, without links and with them, within the limits of KL/KeyedGPinnedMore. A name is the root's digest, or the list of the safeguards' digests. -/
theorem isStaged : let own := keyed provider passes.once; let R := (relation pp).showing (kept pp); let ε t n := rootError t + steadyErrorForKits t n
    IsStaged R own.extractor (⟨id, id⟩ : CommitmentNames own.argument (List Commitment)) steadyErrorForKits ε ∧
      IsStaged R.withLinks (own.linking.extractor pp.kits.kitOf own.extractor) (⟨id, id⟩ : CommitmentNames _ (List Commitment)) steadyErrorForKits ε :=
  Proof.staged (T := passes.once.tree) passes.once.common passes.once.few.1 (X := keyed provider passes.once) ⟨id, id⟩
    (CommitAndProve.Preprocessing.Proof.queryBound_map _ _ _ (Proof.short (T := passes.once.tree) _ passes.once.rooms passes.once.formed _ _)) (fun _ _ => rfl) (fun _ _ => rfl) (Proof.secure provider passes)
attribute [local irreducible] blake2b in
/-- **The verifier.** With BLAKE2b each room and each one-time program has one seal with its tag. On one kit's files alone, steps 5 and 7 are step 7 under these seals, packed, at the places that the bit names. -/
theorem acceptsAll_eq_underSeals : let own := keyed provider passes.once; let A := own.linking.argument pp.kits.kitOf; let rooms kit := (passes.once.each kit).rooms; let once kit := (rooms kit).outer.make.evaluate (endRule.on blake2b)
    named provider pp = own ∧ ∃ keys, A.index.run blake2b = .pure (some keys) ∧ ∀ (asked : pp.kits.Key) (bit : Bool), let ran := ranAt order.key asked bit; let kit := ran.1.1
      ∃ first, let made := (((pp.kits.kit kit).room ran.1.2.1).sealing.make first).evaluate (endRule.on blake2b)
      ∀ (root masters : List Commitment) (part : KitFiles) (file : Bytes) (link : Option Keyed.Proof.Sound.Link) request proof, let only := only (K := Beside.tagged passes.once.tree.beside) (α := KitFiles) kit
      (A.acceptsAll keys root masters (asked, (only part, only { part with file }), some request, .inr (link.map (·, ()), bit, (part, file), proof))).run blake2b =
        (underSeals passes.once root masters (((made.tag, (rooms kit).outer.pack ran.1.2 made.sealed (once kit)), stampsOf (once kit) false), ran, (part, file), link, request, proof)).run blake2b := by
  intro own A rooms once
  obtain ⟨below, a, b⟩ := (provider.runs pp passes.once).atKey (T := passes.once.tree) pp.kits.key (standIn := passes.once.standIn) passes.once.formed.2.1
  obtain ⟨keys, c, d⟩ := NamedByKey.inOrder_reads (provider.attempt pp passes.once) order.key (group := pp.kits.kitOf) (fun _ => rfl) a
  exact ⟨dif_pos passes, keys, c, fun asked bit => ⟨_, fun root masters part file link request proof => (congrArg _ ((d asked bit _ rfl).2 ..)).trans (b _ root masters part file link request proof)⟩⟩
/-- **Step 7 alone is sound, under any seals that pass**, at the key that the bit names and for the claim of the key asked. -/
theorem soundUnderAnySeals : let own := keyed provider passes.once
    CheatsAtMost own.argument own.extractor (fun _ root masters (x : Bool × _ × pp.kits.Key × _) => underSeals passes.once root masters (x.2.1, ranAt order.key x.2.2.1 x.1, x.2.2.2))
      (fun rows safeguards x => ¬∃ r ∈ rows, ∃ s ∈ safeguards, (relation pp).holds x.2.2.1 r s x.2.2.2.2.2.1) fun a b => rootError (a + b) := by
  have P := passes.once
  have k := Proof.underSeals (T := P.tree) (provider.runs pp P) P.rooms P.formed P.common pp.kits.key (Proof.game P) P.standIn
  rw [← P.relation_eq] at k
  exact Proof.atEither (Q := pp.relation) pp.kits.kitOf (provider.attempt pp P) order.key (fun key _ s r k w of => (Proof.claims passes ..).mp (k w of)) k
/-- **The program klo**, behind its keep on the texts of any room of the kit and of the kit's root, and its seal on any stamp. On any files its exit code is other than 1 just if the twin passes under that stamp. -/
theorem twinPasses_iff_program (kit : pp.kits.Kit) (room) {pin pin' texts texts' statement tokens head stamp} (read : ((pp.kits.kit kit).room room).Read pin texts statement tokens) :
    let R := pp.twins.root (pp.twinOf kit); (∀ B, Main.papers texts' = .ok (B, true) → Bond.rootOf B (Main.laidOf texts').1 R.proofs = R) →
    ∀ kept ∈ Bond.keepTold statement tokens R.proofs pin pin' texts texts' head, ∀ out ∈ Bond.sealing (Hash.blake false kept) kept stamp,
      ∃ tag : Tag, (((pp.kits.kit kit).room room).kernel.hasIndex false → tag.1 = (L stamp).take 64) ∧ ∀ log root own (files : Cards.Rooted.Files),
        Bond.exit (Bond.onKept false log root own files (Hash.blake false out) out) ((Entry.noteOf out).endsWith ". ") ≠ 1 ↔ TwinPasses passes.once kit root own (files.given false root own) (tag, (L stamp).drop 64) :=
  OwnRoot.Proof.twinPasses_iff_program passes.once kit room read
/-- **The game on digests.** After the indexers the cheater names the root's digest and those of the safeguards. It then names a kit and brings its digest of the weights, twin, files, links, tags and seals. -/
theorem soundOnDigests : let T := passes.once.tree
    OnDigests (Keyed.Once.both (Beside.index T.beside (Beside.roomOf pp.kits.key)) (Beside.outers T.beside).make) T.WrongOnDigests rootError := Proof.game passes.once
/-- **One safeguard's digest binds** by itself: it opens, under the commitment of any kit on that master, to what the kit extracts alone. -/
theorem oneSafeguardBinds : let J := passes.once.tree.beside
    OnDigests (Keyed.Once.both (Beside.index J (Beside.roomOf pp.kits.key)) (Beside.outers J).make) (Beside.OpensOtherSafeguard J) indexedError := let P := passes.once
  (Beside.bindsOnDigests (J := P.tree.beside) P.rooms P.formed _ (by have := Tree.Proof.masters (T := P.tree); have := P.few.1; change pp.guards ≤ pp.last + 1 at *; show pp.guards ≤ 16; omega) P.oneFrame).2
/-- **What is right in the room that ran is right in the room asked.** -/
theorem rightWhereAsked {c log kit} (asked : (pp.kits.kit kit).Mode) (bit : Bool) {client answer} : let ran := if bit then order pp.kits kit asked else asked
    RightOnDigests passes.once c log kit ran.1 client answer → RightOnDigests passes.once c log kit asked.1 client answer := by
  cases bit; · exact id
  intro ran ⟨w, u, g, v, right⟩
  have k := Final.Rooms.sameTerms_sameClaims (rooms := passes.once.tree.beside.sets kit) (i := ran.1) (j := asked.1) ((passes.ordered kit).terms asked)
  exact ⟨w, u, g, v, fun y of => ⟨(k ..).1 (right y of).1, fun b m => (k ..).2 _ _ ((right y of).2 b m)⟩⟩
section
open KL.Main KL.Hash
attribute [local irreducible] Entry.committing Entry.committingBase Entry.split Entry.sealingAll blake Entry.noteOf in
/-- **And klv commit**, on the sealed file or on a base beside the room's own part (two bases must not have one note). After its yes on the weights, beside a twin that passes, the root gives rows; after its yes on the safeguard that is extracted; or the files win the game at BLAKE2b. -/
theorem commit_isInTheGame (c : Commitment × (Fin pp.guards → Commitment)) (kit : pp.kits.Kit) (room) {own bond stamp build kept sealed out}
    (keeps : ((passes.once.each kit).rooms.setup room).KeptAs build kept) (seals : Entry.sealingAll build (blake false kept) kept sealed = some out) {guard text log file} : let told := bif guard then c.2 (pp.guardOf kit) else own
    (guard = false → TwinPasses passes.once kit c.1 own bond stamp) →
    ((∃ digest, Entry.committing guard text log told build digest out file) ∨ ∃ part mine d other otherPart otherOwn d' digest digest', Entry.split build d out = some (part, mine) ∧ Entry.split build d' other = some (otherPart, otherOwn) ∧
      (Entry.noteOf part = Entry.noteOf otherPart → part = otherPart) ∧ Entry.committingBase guard text log told build digest mine digest' otherPart file) → ∀ trace, let T := passes.once.tree
      let once := Keyed.Once.Proof.unpack ((pp.kits.kit kit).room 0).kernel ((pp.kits.kit kit).room room).kernel.ownLength (L sealed)
      (bif guard then ((T.beside.sets kit).safeguardExtractor told trace).isSome else (T.extractor c.1 trace).isSome) = true ∨ T.WrongOnDigests (endRule.on blake2b) c trace ⟨kit, (own, bond, stamp), .inl (once, guard, L file)⟩ :=
  OwnRoot.Proof.commit_isInTheGame passes.once c kit room keeps seals
end

/-! ## Not empty -/

omit provider passes
open Klp.Rooms in
/-- **Behind the programs.** As UnderRoot.Pinned.notEmpty, with each kit's own budget, and with the service's order; klo keep and seal beside room 0. Left as premises: the root's texts, a whole root of rows alone, one frame, indexes alike, which kits share masters, counts, no collision. -/
theorem passes_ofPrograms : ∀ {G : Group} (yes : G.Checked), yes.rooted.Level → G.Apart → ∀ (guards : Guards G) (root : Fin G.twins.roots) (twinOf : Fin (G.last + 1) → Fin G.twins.count),
    (∀ kit, G.twins.memberOf (twinOf kit) = kit) ∧ (∀ e, G.twins.rootOf e = root) →
    (let bytes kit := (G.twins.root (twinOf kit)).bytes ((G.sets kit).setup 0).schedules ((G.sets kit).setup 0).layout; ∀ kit, Bridge.hexDigest (bytes kit) = Bridge.hexDigest (bytes 0) → bytes kit = bytes 0) →
    (∀ kit, ((G.sets kit).files 0).schedules.model.frame = ((G.sets 0).files 0).schedules.model.frame) → (∀ kit room, ∃ build, ((G.sets kit).setup room).SealedAllAs build) →
    (∀ kit guard, ((G.sets kit).setup 0).kernel.hasIndex guard = ((G.sets 0).setup 0).kernel.hasIndex guard) → Set.InjOn Bridge.hexDigest {x | ∃ kit room, x ∈ ((G.sets kit).setup room).onceDigested} →
    ∑ kit, ((G.sets kit).last + 1) ≤ 32 ∧ 2 * (G.last + 1) + guards.count ≤ 35 → ∀ (pinned : ∀ kit, (G.sets kit).Room → Pinned) (spec : Fin (G.last + 1) → Dsl.Files) (parameters : Fin (G.last + 1) → String),
    (∀ kit i, let own := pinned kit i; let files := (G.sets kit).files i; (((G.sets kit).setup i).Read own.pin own.texts (some own.statement) own.tokens ∧ (Dsl.tiedKey own.pin own.texts own.statement (spec kit) (parameters kit)).isSome) ∧
      room files.certificates files.oneTimeNames files.batchNames (some (G.plans kit i)) (G.first kit i) (some own.statement) own.tokens own.pin own.texts = some (yes.lines kit i)) →
    ∀ klo : Fin (G.last + 1) → Keyed.UnderRoot.Pinned.Given, (∀ kit, (klo kit).Yes (pinned kit 0) ((G.sets kit).setup 0) (G.twins.root (twinOf kit))) →
    Set.InjOn Bridge.hexDigest {x | ∃ kit, (∃ i, x ∈ Bridge.Tie.digested (pinned kit i).texts ((G.sets kit).files i).schedules ((G.sets kit).files i).layout) ∨
      x ∈ [1, 2].flatMap (Compiler.asks blake2b <| Bridge.Tie.firstDigest (klo kit).texts ((G.twins.root (twinOf kit)).on ((G.sets kit).setup 0).schedules false) ·)} →
    ∀ {turns : ℕ}, (∀ kit, 1 ≤ (G.budget kit).batches) ∧ 1 ≤ turns ∧ turns ≤ Lifetime.turns →
    let pp := ofGroup G guards root twinOf pinned spec parameters turns
    (∃ passes : Passes (∑ kit, ((G.budget kit).links + 1)) (fun pp kit => itsFirst (pp.kit kit)) pp, ∀ kit, Rostered (passes.once.each kit).toAreRooms) ∧ ((Nonempty pp.Model ∧ Nonempty pp.kits.Safeguards) ∧ ∀ kit, ¬G.first kit 0) ∧ ∀ kit i, ∃ places,
      (¬G.first kit i → ∀ (scoreClass : Fin 42) (request : Request), ((pp.kits.kit kit).room i).WellFormed (scoreClass :: request.words) request.reply → pp.relation.takes (⟨kit, i, places⟩, scoreClass) request) ∧ ∀ rows safeguards,
      (∀ scoreClass, ∃ request, request.bits.isSome ∧ pp.relation.holds (⟨kit, i, places⟩, scoreClass) rows safeguards request ∧ (¬G.first kit i → pp.relation.takes (⟨kit, i, places⟩, scoreClass) request)) ∧
      ∃ request : Request, request.bits = none ∧ ((pp.kits.kit kit).room i).WellFormed (0 :: request.words) request.reply ∧ ¬pp.relation.holds (⟨kit, i, places⟩, 0) rows safeguards request := fun yes a b guards root twinOf c d e f g h i pinned spec parameters j klo k l _ m =>
  (OwnRoot.Proof.passes_ofPrograms yes a b guards root twinOf c d e f g h i pinned spec parameters j klo k l m).imp_left fun ⟨passes, klr⟩ => ⟨⟨passes, fun kit => ((klr kit).ordered (passes.each kit)).1⟩, klr⟩
/-- **Tries are kept.** Under a law that reaches each slot with room, some runs keep a try in each first room behind klr, at each class, for some rows and all safeguards. -/
theorem notEmpty : ∃ (seatings : Seatings) (runs : Runs copies seatings), ∀ pp : PublicParameters, let order : Order := fun pp kit => itsFirst (pp.kit kit)
    (∀ (place : pp.kits.Place) batch slot x, ((pp.kits.kit place.1).room place.2.1).Admitted place.2.2 batch → batch[slot]? = some x → ∃ r ≤ (seatings pp.kits).bound place x, (seatings pp.kits).slot place x r = slot) ∧
    ∀ passes : pp.Passes copies, (∀ kit, Rostered (passes.each kit).toAreRooms) → ∃ rows, ∀ safeguards kit room, (pp.kits.kit kit).first room → ∀ scoreClass : Fin 42, ∃ asked request, let key : pp.kits.Key := (⟨kit, asked⟩, scoreClass)
      ((order pp.kits kit asked).1 = room ∧ request.bits.isSome ∧ (relation pp).holds key rows safeguards request ∧ (relation pp).takes key request) ∧ whereDealt order runs pp key rows safeguards request := by
  have each (q : PublicParameters) (y : q.Passes copies) : ∃ (rule : y.tree.Rule) (rows : _), ∀ s, Final.Beside.Quiet (Final.Beside.secrets s (rule.weights rows)) := by
    obtain ⟨w, quiet⟩ := Final.Beside.someQuiet y.oneFrame; obtain ⟨rows, equal⟩ := Tree.someRows (T := y.tree) w; obtain ⟨base⟩ := (Beside.rules y.common fun _ _ _ _ _ => rfl).1
    obtain ⟨rule, -, b⟩ := Tree.rules (T := y.tree) base (fun r => if r = rows then w else r.2.choose) fun r => by split <;> rename_i e; exacts [e ▸ equal, r.2.choose_spec]
    exact ⟨rule, rows, by rw [show rule.weights rows = w from (congrFun b rows).trans (if_pos rfl)]; exact quiet⟩
  choose rule rows quiet using each
  let All (pp : OwnCounts.PublicParameters) (m : pp.Place) := ((pp.kit m.1).room m.2.1).Admitted m.2.2
  let dealer (pp : OwnCounts.PublicParameters) := (Keyed.AsRun.Proof.reaching_deals (Admits := All pp) (fun m => ((pp.kit m.1).room m.2.1).schedules.slots) pp.Model pp.Safeguards).some
  refine ⟨fun pp => Keyed.AsRun.Proof.reaching (All pp) fun m => ((pp.kit m.1).room m.2.1).schedules.slots, fun pp P => ⟨⟨0, fun _ => (rule pp P).kits, (dealer pp.kits).batch, fun w s m x room r le => ((dealer pp.kits).fits w s m x (fun y u => (room y u).imp fun _ => .imp_left And.right) r le).imp_left
    (⟨(room _ (.head _)).choose_spec.1.1, ·⟩)⟩, (rule pp P).weights, (rule pp P).hand, (rule pp P).rows⟩, fun pp => ⟨Keyed.AsRun.Proof.reaching_all fun _ _ => Keyed.AsRun.Proof.short, fun P klr => ?_⟩⟩
  let w := (rule pp P).weights (rows pp P)
  refine ⟨rows pp P, fun s kit i first c => (((klr kit).ordered (P.each kit)).2 (w.1 kit) (s.1 kit) i first c).imp fun _ => .imp fun _ k =>
    ⟨⟨k.1.1, k.1.2.1, (OwnRoot.holds_atWeights P.toAreTwins ((rule pp P).of _) ..).2 k.1.2.2.1, (Keyed.AsRun.Kits.sameRelation pp.kits).2 _ _ k.1.2.2.2⟩, decide_eq_true ⟨P, ?_⟩⟩⟩
  cases k.1.1
  exact ⟨first, fun r le => ((dealer pp.kits).fits w s _ _ (Keyed.AsRun.Proof.hasRoom (Admits := All pp.kits) k.2) r le).imp_left fun y _ =>
    (congrFun₂ (InOrder.Rooms.Proof.adopts _) ..).mp (Final.Rooms.Proof.fitted _ _ (w.1 kit, s.1 kit) _ (fun _ => quiet pp P s.1 kit _ first) y)⟩
end KL.Keyed.Joined.UnderRoot
