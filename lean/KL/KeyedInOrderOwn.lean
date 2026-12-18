-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/KeyedInOrderOwn.lean: the single theorem with first programs, where commitments are digests and a verifier reads one kit: beside other kits, with own counts, and under a pinned root.
The limits at the heads of KL/KeyedGOwnTop, KeyedGOwnByKitTop, KeyedGRootTop, KeyedInOrderTop and KeyedInOrderCounts hold, but for those on first rooms. Order, bit, check and claims are those of InOrder.Kits, OwnCounts and UnderRoot, so their notEmpty speaks of asServed‡ here too.
The games on digests name the room that ran; Ordered.claims gives the claim of the key asked. -/
import KL.KeyedInOrderCounts
import KL.KeyedGOwnTop
import KL.KeyedGOwnByKitTop
import KL.KeyedGRootTop
noncomputable section
open scoped ENNReal Classical
namespace KL.Keyed.InOrder
open KL.Klv KL.Final FlashProve FlashProve.Compiler VerifiableInference CommitAndProve.Preprocessing
section
variable [Lifetime] {Key : Type} {α : ℝ≥0∞} {ζ : ℕ → ℝ≥0∞} {budget : Budget Key (Option Request)}
omit [Lifetime] in
theorem Proof.toOwn {K : Keyed.Kits} {Y : K.Outers} (keeps : ∀ master, K.guardOf (K.keeper master) = master) (P : Y.Made → K.Provider) (key : Key → Y.seals.Place × ℕ) (index model strict safeguards inner count) {R} :
    let X := Y.named P key index model strict inner count; let Z := Keyed.Kits.Outers.Own.named Y P key index model safeguards X.simulator
    Completeness R X.linking.argument budget α → ZeroKnowledge R X.linking.argument budget X.simulator.linked ζ → Completeness R Z.linking.argument budget α ∧ ZeroKnowledge R Z.linking.argument budget Z.simulator.linked ζ := fun a b =>
  ⟨Keyed.Kits.Outers.Own.Proof.completeness keeps a, Keyed.Kits.Outers.Own.Proof.zeroKnowledge b⟩
omit [Lifetime] in
theorem Proof.toOwnByKit {K : Keyed.Kits} {Y : K.Outers} (keeps : ∀ master, K.guardOf (K.keeper master) = master) (P : Y.Made → K.Provider) (key : Key → Y.seals.Place × ℕ) (index model strict safeguards inner count) {R} :
    let X := Y.namedByKit P key index model strict inner count; let Z := Keyed.Kits.Outers.Own.namedByKit Y P key index model safeguards X.simulator; let kit name := (key name).1.1
    Completeness R (X.linking.argument kit) budget α → ZeroKnowledge R (X.linking.argument kit) budget (X.simulator.linked kit) ζ → Completeness R (Z.linking.argument kit) budget α ∧ ZeroKnowledge R (Z.linking.argument kit) budget (Z.simulator.linked kit) ζ := fun a b =>
  ⟨Keyed.Kits.Outers.Own.ByKit.completeness keeps a, Relays.zeroKnowledge (fun f => ⟨_, Keyed.Kits.Outers.Own.ByKit.runs f⟩) (Keyed.Kits.Outers.Own.ByKit.simulates _) b⟩
theorem Proof.toPinned {T : Tree} (key : Key → (Beside.seals T.beside).Place × ℕ) (rule : T.Rule) (standIn) {R} : let X := Tree.sealedOnce key rule standIn; let Y := Tree.pinned key rule standIn
    Completeness R X.linking.argument budget α → ZeroKnowledge R X.linking.argument budget X.simulator.linked ζ → Completeness R Y.linking.argument budget α ∧ ZeroKnowledge R Y.linking.argument budget Y.simulator.linked ζ := fun a b =>
  ⟨Keyed.Kits.Root.pinnedComplete (R := T.rooted) (Y := Beside.outers T.beside) T.keeps a, Keyed.Kits.Root.pinnedHidden (R := T.rooted) (Y := Beside.outers T.beside) b⟩
end
namespace Own
open SeveralKits (Par Planner PublicParameters)
theorem anyTry {K : Keyed.Kits} {Y : K.Outers} {Key : Type} (key : Key → Y.seals.Place × ℕ) (one other : Y.Made → K.Provider) (index model safeguards inner count) {tried R R'} :
    let of P := Keyed.Kits.Outers.Own.simulator Y P key index (Y.named P key index model safeguards inner count).simulator; ∀ (T : Try R _) (T' : Try R' _), let S := T.simulator tried (of one); let S' := T'.simulator tried (of other)
    S.State = S'.State ∧ S.start ≍ S'.start ∧ S.answer ≍ S'.answer ∧ S.prove ≍ S'.prove ∧ S.renew ≍ S'.renew := fun _ _ => ⟨rfl, .rfl, .rfl, .rfl, .rfl⟩
variable [Lifetime] (copies : ℕ) (order : Kits.Order) (kept : Kits.Bit)
set_option genSizeOf false in
set_option genInjectivity false in
/-- **The provider**: a rule, and a try that is kept only where a first program has tables. -/
structure Provider where
  rule : SeveralKits.Rule copies
  attempt : ∀ pp (passes : pp.Passes copies), Try (pp.relation.showing (kept pp)) (Keyed.Own.keyed passes (rule pp passes)).argument
  fits : ∀ pp (passes : pp.Passes copies) key weights safeguards request, pp.relation.holds key weights safeguards request → pp.relation.takes key request → kept pp key weights safeguards request →
    ((rule pp passes).routines weights safeguards key.1.1).FirstFits (order pp key.1.1 key.1.2) key.2 request
variable {copies}
variable {order kept} (provider : Provider copies order kept)
def keyed {pp : PublicParameters} (passes : pp.Passes copies) : Named 256 pp.Key pp.Model pp.Safeguards Request Bool := (Keyed.Own.keyed passes (provider.rule pp passes)).inOrder (provider.attempt pp passes) order.key
def named (pp : PublicParameters) : Named 256 pp.Key pp.Model pp.Safeguards Request Bool := .ifPasses (Kits.Passes copies order pp) fun passes => keyed provider passes.once.toPasses
variable {pp : PublicParameters} (passes : Kits.Passes copies order pp)
omit provider passes in
theorem Proof.below (once : Once.Kits.Passes copies pp) (rule : Beside.Rule once.beside) : (Keyed.Own.keyed once.toPasses rule).Secure pp.relation pp.par.requests pp.par.links pp.par.turns 0 (fun a b => indexedError (a + b)) (fun a b => indexedError (a + b))
    fun queries => if queries ≤ 2 ^ 64 then (copies + 1) * (9 * Lifetime.turns) / 2 ^ 160 + Lifetime.square / 2 ^ 181 + copies ^ 2 / 2 ^ 155 else 1 := by
  have below := Once.Kits.secure once rule
  rw [SeveralKits.Proof.relation_eq once.toAreKits] at below ⊢
  exact Beside.own_secure (J := once.beside) _ _ _ once.oneFrame once.kept once.common once.few.1 once.rooms once.formed once.turns.1 below
theorem Proof.secure : (keyed provider passes.once.toPasses).Secure (pp.relation.showing (kept pp)) pp.par.requests pp.par.links pp.par.turns 0 (fun a b => indexedError (a + b)) (fun a b => indexedError (a + b))
    fun queries => if queries ≤ 2 ^ 64 then (copies + 1) * (9 * Lifetime.turns) / 2 ^ 160 + Lifetime.square / 2 ^ 181 + copies ^ 2 / 2 ^ 155 else 1 := by
  have once := passes.once; let rule := provider.rule pp once.toPasses
  have fewer : once.beside.copies ≤ copies := le_of_eq_of_le (Fin.sum_const (pp.last + 1) (pp.par.links + 1)) once.few.2
  obtain ⟨a, b⟩ := Beside.fitting_once (J := once.beside) (ζ := (copies + 1) * (9 * Lifetime.turns) / 2 ^ 160 + Lifetime.square / 2 ^ 181 + copies ^ 2 / 2 ^ 155) (links := pp.par.links) (N := pp.par.requests) rule (fun _ => ⟨le_rfl, le_rfl⟩) pp.key once.toPasses.standIn once.rooms
    once.room once.formed ⟨(once.each 0).requests.1, once.turns.2⟩ (by unfold Final.Beside.keyedError; gcongr)
  obtain ⟨a, b⟩ := InOrder.Proof.toOwn (Y := Beside.outers once.beside) once.beside.keeps rule.onceProvider pp.key _ _ _ (Beside.someSafeguards _) _ _ a b
  choose asked back using fun kit => (passes.ordered kit).back
  refine Named.inOrder_secure (R' := Beside.fitting rule pp.key) _ once.turns.1 (Proof.below once _) a b (fun _ _ _ _ => (passes.claims ..).mp)
    (fun key => ((⟨key.1.1, (asked _ key.1.2).1⟩, key.2), (asked _ key.1.2).2)) fun key w s r right takes => ?_
  have fits := provider.fits pp once.toPasses key w s r right takes; have back := back _ key.1.2 takes.1
  have plain {key} (v : pp.relation.holds key w s r) : (Beside.relation once.beside pp.key).holds key w s r := ⟨v.1.2, fun bits y => (v.2 bits y).2⟩
  revert fits; cases kept pp key w s r <;> intro fits
  · exact ⟨⟨⟨plain right, Final.Rooms.Proof.fitted _ _ _ _ (absurd · takes.1) takes.2⟩, trivial⟩, congrArg (fun a : _ × Bool => (((⟨key.1.1, a.1⟩, key.2) : pp.Key), a.2)) back.1⟩
  · exact ⟨⟨⟨plain ((passes.claims ..).mpr right), (congrFun₂ (Rooms.Proof.adopts _) ..).mpr (fits rfl).2⟩, trivial⟩, congrArg (fun a : _ × Bool => (((⟨key.1.1, a.1⟩, key.2) : pp.Key), a.2)) (back.2 (fits rfl).1)⟩
omit passes
/-- **The simulator follows neither rule, nor try, nor the rule for the bit.** -/
theorem oneSimulator (passes : pp.Passes copies) {kept'} (other : Provider copies order kept') : let S := (keyed provider passes).simulator; let S' := (keyed other passes).simulator
    S.State = S'.State ∧ S.start ≍ S'.start ∧ S.answer ≍ S'.answer ∧ S.prove ≍ S'.prove ∧ S.renew ≍ S'.renew :=
  anyTry (Y := Beside.outers passes.beside) pp.key (provider.rule pp passes).onceProvider (other.rule pp passes).onceProvider (Beside.index _ (Beside.roomOf (J := passes.beside) pp.key)) _ _ (Beside.onceInner passes.standIn) Lifetime.turns
    (provider.attempt pp passes) (other.attempt pp passes)
/-- **Keys and verifier.** A verifier key holds two keys of the scheme without tries, and steps 5 and 7 are its steps at the key that the bit names; so its ties to klv pair speak of them. -/
theorem acceptsAll_eq (passes : Kits.Passes copies order pp) : let P := passes.once.toPasses; let own := keyed provider P; let A := own.linking.argument; let B := (Keyed.Own.keyed P (provider.rule pp P)).linking.argument
    named provider pp = own ∧ ∀ hash below, B.index.run hash = .pure (some below) → ∃ keys : A.Keys, A.index.run hash = .pure (some keys) ∧ ∀ asked (bit : Bool), let ran := if bit then order.key asked else asked
      Function.eval bit (keys.2 asked).2.2 = (below.2 ran).2.2 ∧ ∀ model safeguard proofs request link proof, A.acceptsAll keys model safeguard (asked, proofs, request, .inr (link, bit, proof)) = B.acceptsAll below model safeguard (ran, proofs, request, .inr (link, proof)) :=
  ⟨dif_pos passes, fun _ _ made => (Named.inOrder_reads (provider.attempt pp passes.once.toPasses) order.key made).imp fun _ => .imp_right fun k asked bit => k asked bit _ rfl⟩
end Own
namespace OwnByKit
open Keyed.OwnCounts (Planner PublicParameters)
theorem anyTry {K : Keyed.Kits} {Y : K.Outers} {Key : Type} (key : Key → Y.seals.Place × ℕ) (one other : Y.Made → K.Provider) (index model safeguards inner count) {tried R R'} :
    let of P := Keyed.Kits.Outers.Own.simulatorByKit Y P key index (Y.namedByKit P key index model safeguards inner count).simulator; ∀ (T : Try R _) (T' : Try R' _), let S := T.simulatorByKey tried (of one); let S' := T'.simulatorByKey tried (of other)
    S.State = S'.State ∧ S.start ≍ S'.start ∧ S.answer ≍ S'.answer ∧ S.prove ≍ S'.prove ∧ S.renew ≍ S'.renew := fun _ _ => ⟨rfl, .rfl, .rfl, .rfl, .rfl⟩
variable [Lifetime] (copies : ℕ) (order : OwnCounts.Order) (kept : OwnCounts.Bit)
set_option genSizeOf false in
set_option genInjectivity false in
/-- **The provider**: a rule, and a try that is kept only where a first program has tables. -/
structure Provider where
  rule : Keyed.OwnCounts.Rule copies
  attempt : ∀ (pp : PublicParameters) (passes : pp.Passes copies), Try (pp.relation.showing (kept pp)) (Keyed.Own.ByKit.keyed passes (rule pp passes)).argument
  fits : ∀ (pp : PublicParameters) (passes : pp.Passes copies) key weights safeguards request, pp.relation.holds key weights safeguards request → pp.relation.takes key request → kept pp key weights safeguards request →
    ((rule pp passes).routines weights safeguards key.1.1).FirstFits (order pp key.1.1 key.1.2) key.2 request
variable {copies}
variable {order kept} (provider : Provider copies order kept)
def keyed {pp : PublicParameters} (passes : pp.Passes copies) : NamedByKey 256 pp.Key pp.Model pp.Safeguards Request Bool pp.Kit := (Keyed.Own.ByKit.keyed passes (provider.rule pp passes)).inOrder (provider.attempt pp passes) order.key
def named (pp : PublicParameters) : NamedByKey 256 pp.Key pp.Model pp.Safeguards Request Bool pp.Kit := .ifPasses (OwnCounts.Passes copies order pp) fun passes => keyed provider passes.once
variable {pp : PublicParameters} (passes : OwnCounts.Passes copies order pp)
theorem Proof.secure : (keyed provider passes.once).Secure (pp.relation.showing (kept pp)) pp.kitOf (fun kit => (pp.kit kit).par.requests) (fun kit => (pp.kit kit).par.links) pp.par.turns 0 (fun a b => indexedError (a + b)) (fun a b => indexedError (a + b))
    fun queries => if queries ≤ 2 ^ 64 then (copies + 1) * (9 * Lifetime.turns) / 2 ^ 160 + Lifetime.square / 2 ^ 181 + copies ^ 2 / 2 ^ 155 else 1 := by
  have once := passes.once; let rule := provider.rule pp once
  have fewer : once.beside.copies ≤ copies := once.few.2
  have old := Keyed.OwnCounts.secure once rule
  obtain ⟨a, b⟩ := Beside.fitting_byKit (J := once.beside) (ζ := (copies + 1) * (9 * Lifetime.turns) / 2 ^ 160 + Lifetime.square / 2 ^ 181 + copies ^ 2 / 2 ^ 155) rule once.turns.2 (fun _ => ⟨le_rfl, le_rfl⟩) pp.key once.standIn once.rooms
    once.room once.formed (fun kit => (once.each kit).requests.1) (by unfold Final.Beside.keyedError; gcongr) old.linked.completeness.opens
  obtain ⟨a, b⟩ := InOrder.Proof.toOwnByKit (Y := Beside.outers once.beside) once.beside.keeps rule.onceProvider pp.key _ _ _ (Beside.someSafeguards _) _ _ a b
  choose asked back using fun kit => (passes.ordered kit).back
  refine NamedByKey.inOrder_secure (R' := Beside.fitting rule pp.key) _ (fun _ => rfl) (Keyed.Own.ByKit.Proof.secure once rule) a b (fun _ _ _ _ => (passes.claims ..).mp)
    (fun key => ((⟨key.1.1, (asked _ key.1.2).1⟩, key.2), (asked _ key.1.2).2)) (fun _ => rfl) fun key w s r right takes => ?_
  have fits := provider.fits pp once key w s r right takes; have back := back _ key.1.2 takes.1
  have plain {key} (v : pp.relation.holds key w s r) : (Beside.relation once.beside pp.key).holds key w s r := ⟨v.1.2, fun bits y => (v.2 bits y).2⟩
  revert fits; cases kept pp key w s r <;> intro fits
  · exact ⟨⟨⟨plain right, Final.Rooms.Proof.fitted _ _ _ _ (absurd · takes.1) takes.2⟩, trivial⟩, congrArg (fun a : _ × Bool => (((⟨key.1.1, a.1⟩, key.2) : pp.Key), a.2)) back.1⟩
  · exact ⟨⟨⟨plain ((passes.claims ..).mpr right), (congrFun₂ (Rooms.Proof.adopts _) ..).mpr (fits rfl).2⟩, trivial⟩, congrArg (fun a : _ × Bool => (((⟨key.1.1, a.1⟩, key.2) : pp.Key), a.2)) (back.2 (fits rfl).1)⟩
omit passes in
/-- **The simulator follows neither rule, nor try, nor the rule for the bit.** -/
theorem oneSimulator (passes : pp.Passes copies) {kept'} (other : Provider copies order kept') : let S := (keyed provider passes).simulator; let S' := (keyed other passes).simulator
    S.State = S'.State ∧ S.start ≍ S'.start ∧ S.answer ≍ S'.answer ∧ S.prove ≍ S'.prove ∧ S.renew ≍ S'.renew :=
  anyTry (Y := Beside.outers passes.beside) pp.key (provider.rule pp passes).onceProvider (other.rule pp passes).onceProvider (Beside.index _ (Beside.roomOf (J := passes.beside) pp.key)) _ _ (Beside.onceInner passes.standIn) Lifetime.turns
    (provider.attempt pp passes) (other.attempt pp passes)
/-- **Keys and verifier.** A verifier key holds two keys of the scheme without tries, and steps 5 and 7 are its steps at the key that the bit names; so its ties to klv pair speak of them. -/
theorem acceptsAll_eq : let P := passes.once; let own := keyed provider P; let A := own.linking.argument pp.kitOf; let B := (Keyed.Own.ByKit.keyed P (provider.rule pp P)).linking.argument pp.kitOf
    named provider pp = own ∧ ∀ hash below, B.index.run hash = .pure (some below) → ∃ keys : A.Keys, A.index.run hash = .pure (some keys) ∧ ∀ asked (bit : Bool), let ran := if bit then order.key asked else asked
      Function.eval bit (keys.2 asked).2.2 = (below.2 ran).2.2 ∧ ∀ model safeguard proofs request link proof, A.acceptsAll keys model safeguard (asked, proofs, request, .inr (link, bit, proof)) = B.acceptsAll below model safeguard (ran, proofs, request, .inr (link, proof)) :=
  ⟨dif_pos passes, fun _ _ made => (NamedByKey.inOrder_reads (provider.attempt pp passes.once) order.key (fun _ => rfl) made).imp fun _ => .imp_right fun k asked bit => k asked bit _ rfl⟩
end OwnByKit
namespace Pinned
open SeveralKits (Par)
open Keyed.UnderRoot (Planner PublicParameters)
open Keyed.UnderRoot.Pinned (rootError)
theorem anyTry {Key : Type} {K : Keyed.Kits} {R : K.Root} {Y : K.Outers} (key : Key → Y.seals.Place × ℕ) (one other : R.Providers Y.Made) (compare index rows safeguards inner count) {tried Q Q'} (T : Try Q _) (T' : Try Q' _) :
    let S := ((Keyed.Kits.Root.namedPinned compare one key index rows safeguards inner count).inOrder T tried).simulator; let S' := ((Keyed.Kits.Root.namedPinned compare other key index rows safeguards inner count).inOrder T' tried).simulator
    S.State = S'.State ∧ S.start ≍ S'.start ∧ S.answer ≍ S'.answer ∧ S.prove ≍ S'.prove ∧ S.renew ≍ S'.renew := ⟨rfl, .rfl, .rfl, .rfl, .rfl⟩
theorem atEither {Key W G Rq Seals C D P : Type} {R} {X : Named 256 Key W G Rq Unit} (T : Try R X.argument) (tried) {Q : Relation Key W G Rq Unit} (stands : ∀ key w s r, Q.holds (tried key) w s r → Q.holds key w s r) {judge ε}
    (k : CheatsAtMost X.argument X.extractor (Answer := Seals × Key × C × D × Rq × P) (fun _ => judge) (fun found found' x => ¬∃ w ∈ found, ∃ s ∈ found', Q.holds x.2.1 w s x.2.2.2.2.1) ε) : let own := X.inOrder T tried
    CheatsAtMost own.argument own.extractor (fun _ c c' (x : Bool × Seals × Key × C × D × Rq × P) => judge c c' (x.2.1, ranAt tried x.2.2.1 x.1, x.2.2.2)) (fun found found' x => ¬∃ w ∈ found, ∃ s ∈ found', Q.holds x.2.2.1 w s x.2.2.2.2.2.1) ε :=
  (CommitAndProve.Preprocessing.Proof.cheats_of_linked (T.linking tried X.linking) (Try.cheats (judge := fun _ c c' (x : Bool × Seals × Key × C × D × Rq × P) => judge c c' (x.2.1, ranAt tried x.2.2.1 x.1, x.2.2.2))
    (Wrong := fun found found' x => ¬∃ w ∈ found, ∃ s ∈ found', Q.holds x.2.2.1 w s x.2.2.2.2.2.1) (CommitAndProve.Preprocessing.Proof.cheats_map (fun x : Bool × Seals × Key × C × D × Rq × P => (x.2.1, ranAt tried x.2.2.1 x.1, x.2.2.2)) (fun _ _ _ _ => rfl)
      (fun _ _ ⟨bit, _⟩ bad ⟨w, u, g, v, right⟩ => bad ⟨w, u, g, v, by cases bit; exacts [right, stands _ _ _ _ right]⟩) k)) :)
variable [Lifetime] (copies : ℕ) (order : Kits.Order) (kept : UnderRoot.Bit)
set_option genSizeOf false in
set_option genInjectivity false in
/-- **The provider**: a rule, and a try that is kept only where a first program has tables. -/
structure Provider where
  rule : Keyed.UnderRoot.Rule copies
  attempt : ∀ pp (passes : pp.Passes copies), Try (pp.relation.showing (kept pp)) (Keyed.UnderRoot.Pinned.keyed passes (rule pp passes)).argument
  fits : ∀ pp (passes : pp.Passes copies) key rows safeguards request, pp.relation.holds key rows safeguards request → pp.relation.takes key request → kept pp key rows safeguards request →
    ((rule pp passes).kits.routines ((rule pp passes).weights rows) safeguards key.1.1).FirstFits (order pp.kits key.1.1 key.1.2) key.2 request
variable {copies}
variable {order kept} (provider : Provider copies order kept)
def keyed {pp : PublicParameters} (passes : pp.Passes copies) : Named 256 pp.kits.Key pp.Model pp.kits.Safeguards Request Bool := (Keyed.UnderRoot.Pinned.keyed passes (provider.rule pp passes)).inOrder (provider.attempt pp passes) order.key
def named (pp : PublicParameters) : Named 256 pp.kits.Key pp.Model pp.kits.Safeguards Request Bool := .ifPasses (UnderRoot.Passes copies order pp) fun passes => keyed provider passes.once.toPasses
variable {pp : PublicParameters}
theorem Proof.secure (passes : UnderRoot.Passes copies order pp) : (keyed provider passes.once.toPasses).Secure (pp.relation.showing (kept pp)) pp.par.requests pp.par.links pp.par.turns 0 (fun a b => rootError (a + b)) (fun a b => rootError (a + b))
    fun queries => if queries ≤ 2 ^ 64 then (copies + 1) * Lifetime.turns / 2 ^ 156 + Lifetime.square / 2 ^ 182 else 1 := by
  have once := passes.once; let P := once.toPasses; let rule := provider.rule pp P; have formed := Tree.ringFormed (T := P.tree) once.formedOnce
  have fewer : P.tree.ring.copies ≤ copies := le_of_eq_of_le (Fin.sum_const (pp.last + 1) (pp.par.links + 1)) once.few.2
  have a := Tree.fittingServes (T := P.tree) (links := pp.par.links) rule formed (fun _ => ⟨le_rfl, le_rfl⟩) pp.kits.key P.standIn once.rooms ⟨(once.each 0).requests.1, once.turns⟩
  have b := Tree.fittingHides (T := P.tree) (links := pp.par.links) (ζ := (copies + 1) * Lifetime.turns / 2 ^ 156 + Lifetime.square / 2 ^ 182) rule formed (fun _ => ⟨le_rfl, le_rfl⟩) P.hasRoom P.stands.choose_spec.1 P.stands.choose_spec.2 pp.kits.key once.rooms
    ⟨(once.each 0).requests.1, once.turns⟩ (by unfold Final.Ring.error; gcongr)
  have claims (key : pp.kits.Key) (w s r) : pp.kits.relation.holds (order.key key) w s r = pp.kits.relation.holds key w s r := congrFun₃ ((passes.ordered key.1.1).claims key.1.2 key.2) (w.1 _) (s.1 _) r
  obtain ⟨a, b⟩ := InOrder.Proof.toPinned (T := P.tree) pp.kits.key rule _ a b
  choose asked back using fun kit => (passes.ordered kit).back
  refine Named.inOrder_secure (R' := Tree.fitting rule pp.kits.key) _ once.turns.1 (Keyed.UnderRoot.Pinned.Proof.secure once _) a b (fun _ _ _ _ k w of => (claims ..).mp (k w of))
    (fun key => ((⟨key.1.1, (asked _ key.1.2).1⟩, key.2), (asked _ key.1.2).2)) fun key w s r right takes => ?_
  have fits := provider.fits pp P key w s r right takes; have back := back _ key.1.2 takes.1; replace right := right _ (rule.of w)
  have plain {key w} (v : pp.kits.relation.holds key w s r) : (Beside.relation once.beside pp.kits.key).holds key w s r := ⟨v.1.2, fun bits y => (v.2 bits y).2⟩
  revert fits; cases kept pp key w s r <;> intro fits
  · exact ⟨⟨⟨plain right, Final.Rooms.Proof.fitted _ _ _ _ (absurd · takes.1) takes.2⟩, trivial⟩, congrArg (fun a : _ × Bool => (((⟨key.1.1, a.1⟩, key.2) : pp.kits.Key), a.2)) back.1⟩
  · exact ⟨⟨⟨plain ((claims ..).mpr right), (congrFun₂ (Rooms.Proof.adopts _) ..).mpr (fits rfl).2⟩, trivial⟩, congrArg (fun a : _ × Bool => (((⟨key.1.1, a.1⟩, key.2) : pp.kits.Key), a.2)) (back.2 (fits rfl).1)⟩
/-- **The simulator follows neither rule, nor try, nor the rule for the bit.** -/
theorem oneSimulator (passes : pp.Passes copies) {kept'} (other : Provider copies order kept') : let S := (keyed provider passes).simulator; let S' := (keyed other passes).simulator
    S.State = S'.State ∧ S.start ≍ S'.start ∧ S.answer ≍ S'.answer ∧ S.prove ≍ S'.prove ∧ S.renew ≍ S'.renew :=
  anyTry (Y := Beside.outers passes.tree.beside) pp.kits.key (provider.rule pp passes).providers (other.rule pp passes).providers _ _ _ _ _ _ (provider.attempt pp passes) (other.attempt pp passes)
/-- **Keys and verifier.** A verifier key holds two keys of the scheme without tries, and steps 5 and 7 are its steps at the key that the bit names; so its ties to klv pair and klo speak of them. -/
theorem acceptsAll_eq (passes : UnderRoot.Passes copies order pp) : let P := passes.once.toPasses; let own := keyed provider P; let A := own.linking.argument; let B := (Keyed.UnderRoot.Pinned.keyed P (provider.rule pp P)).linking.argument
    named provider pp = own ∧ ∀ hash below, B.index.run hash = .pure (some below) → ∃ keys : A.Keys, A.index.run hash = .pure (some keys) ∧ ∀ asked (bit : Bool), let ran := if bit then order.key asked else asked
      Function.eval bit (keys.2 asked).2.2 = (below.2 ran).2.2 ∧ ∀ model safeguard proofs request link proof, A.acceptsAll keys model safeguard (asked, proofs, request, .inr (link, bit, proof)) = B.acceptsAll below model safeguard (ran, proofs, request, .inr (link, proof)) :=
  ⟨dif_pos passes, fun _ _ made => (Named.inOrder_reads (provider.attempt pp passes.once.toPasses) order.key made).imp fun _ => .imp_right fun k asked bit => k asked bit _ rfl⟩
/-- **Step 7 alone is sound, under any seals that pass**: the judge is Pinned.underSeals at the key that the bit names, and the claim is that of the key asked. -/
theorem soundUnderAnySeals (passes : UnderRoot.Passes copies order pp) : let own := keyed provider passes.once.toPasses
    CheatsAtMost own.argument own.extractor (fun _ root masters (x : Bool × _ × pp.kits.Key × _) => Keyed.UnderRoot.Pinned.underSeals passes.once root masters (x.2.1, ranAt order.key x.2.2.1 x.1, x.2.2.2))
      (fun rows safeguards x => ¬∃ r ∈ rows, ∃ s ∈ safeguards, pp.relation.holds x.2.2.1 r s x.2.2.2.2.2.1) fun a b => rootError (a + b) :=
  atEither (Q := pp.relation) (provider.attempt pp passes.once.toPasses) order.key (fun key _ s r k w of => (congrFun₃ ((passes.ordered key.1.1).claims key.1.2 key.2) (w.1 _) (s.1 _) r).mp (k w of)) (Keyed.UnderRoot.Pinned.soundUnderAnySeals passes.once _)
end Pinned
end KL.Keyed.InOrder
