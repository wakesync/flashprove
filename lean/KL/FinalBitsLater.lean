-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalBitsLater.lean: statement 5 with bits where clients show their files at any later time, for a setup, rooms, kits and kits under roots, also on sealed files. After KL/FinalOnceShown. -/
import KL.FinalBitsSealed
import KL.BitsLaterFits
import KL.FinalOnceLater
import KL.FinalRingOnceBegun
import KL.FinalTwinGroup
noncomputable section
open scoped ENNReal Classical
namespace KL.Final
open KL.Klv KL.Paths FlashProve FlashProve.Compiler FlashProve.Compiler.Later VerifiableInference
variable {setup : Setup} {kinds} {rooms : Rooms kinds} {J : Beside} {P : Type}

/-! ## The simulators: those of 5, which make a client's file and open its slot when it is shown -/
section
variable (provider : Provider setup) (formed : setup.FormedOnce) (step : Stamping Seal setup.Places) (kept : step.Made → List ProofFiles → P)
def Provider.showingBehind := (provider.openingBehind step kept).bitsSimulator seatOf (provider.opensBehind formed.1 step kept).opens (2 ^ 24)
def Provider.showingWithLinksBehind (budget) := (provider.openingWithLinksBehind step kept budget).bitsSimulator seatInTurn (provider.opensWithLinksBehind formed.1 step kept budget).opens (2 ^ 24)
end
def Rooms.Staff.showingBehind (staff : rooms.Staff) (formed : rooms.FormedOnce) (step : Stamping rooms.Seal rooms.Places) (kept : step.Made → List ProofFiles → P) (budget) :=
  (staff.openingBehind step kept budget).bitsSimulator seatInTurn (staff.opensBehind formed.1 step kept budget).opens (2 ^ 24)
def Beside.showingBehind (formed : J.FormedOnce) {X : Type} (first : RandomizedOracleAlgorithm X) (bytes : X → J.Seal) (z : X → J.Stamps) (kept : X → J.interface.Published → P) (tables : J.Tables) (standIn : J.Secrets) :=
  (Beside.openingBehind first bytes z kept tables standIn).bitsSimulator seatInTurn (Beside.opensBehind (Proof.formedOfOnce formed) first bytes z kept tables standIn).opens (2 ^ 24)
def Ring.showingOnce {J : Ring} (formed : J.FormedOnce) (standIn : J.circle.Secrets) := (onceOpening standIn).bitsSimulator seatInTurn (opensOnce formed standIn).opens (2 ^ 24)
def Ring.showingBegun {J : Ring} (formed : J.FormedOnce) (standIn : J.circle.Secrets) := (onceOpeningBegun standIn).bitsSimulator seatInTurn (((opensOnce formed standIn).coming onceShows).kept (I := J.onceInterfaceBegun)).opens (2 ^ 24)

/-! ## Proofs -/
namespace Bits.Proof
theorem later [Lifetime] {I : Interface} {A B N C D X : Type} [Inhabited I.Package] {S : ServiceSimulator I A B} {O : Opening S N D} {join} (g : Later.Good O join) {ask} {piece : I.Part → ℕ → Option X} {seat ok served} {bit : B → ℕ → C}
    (k : Bits.Sealed S ask piece seat ok served bit (2 ^ 24)) (fits : Fits g.Ahead k.opens) {passes : D → Bool} (fail : D) (no : passes fail = false) (numbered : ∀ m n l, ok (join m n l) ∧ ∀ s ∈ served (join m n l), ∃ d ∈ l[s]?, passes d)
    {s : Service I} {leak now} {check : VerifiableInference.Batch I.Mode → B} {own} {limits : Limits I.Mode} {ε} (zk : ZeroKnowledgeBy S s leak limits ε)
    (told : ∀ b : VerifiableInference.Batch I.Mode, limits.admits b.mode (b.members.map (·.1)) → b.members.length ≤ 2 ^ 32 ∧ leak (everyone b) = PMF.pure (join b.mode (now b) (b.members.map (own b ·.1)), check b))
    (few : limits.batches ≤ Lifetime.turns ∧ limits.queries ≤ 2 ^ 64 ∧ 2 ^ 30 ≤ limits.parts) :
    ZeroKnowledgeLaterWithBits (O.bitsSimulator seat k.opens (2 ^ 24)) (s.withBits ask piece seat) now (fun b => bit (check b)) own passes limits (ε + limits.batches / 2 ^ 166 + 1 / 2 ^ 192) :=
  have most := few.1.trans Lifetime.most
  ZeroKnowledgeBy.mono' (laterWithBits g k fits (g.seats k fail no numbered) zk (most.trans few.2.2) told ⟨few.1, few.2.1⟩ limits.parts) (add_le_add (add_le_add le_rfl (le_trans (by have := few.2.1; gcongr) (bitsPrice most))) le_rfl)
theorem ranged {D : Type} (passes : D → Bool) (l : List D) : (List.range l.length).Pairwise (· ≤ ·) ∧ ∀ s ∈ servedSlots (some (l.map passes, List.range l.length)), ∃ d ∈ l[s]?, passes d := ⟨List.pairwise_le_range, fun s m => by
  obtain ⟨⟨b, _⟩, m', rfl⟩ := List.mem_map.1 m; obtain ⟨m'', rfl⟩ := List.mem_filter.1 m'; obtain ⟨i, e⟩ := List.mem_iff_getElem?.1 m''
  obtain ⟨u, v⟩ := List.getElem?_zip_eq_some.1 e; obtain ⟨_, rfl⟩ := List.getElem?_eq_some_iff.1 v
  simpa using u⟩
theorem rangedIn {D M : Type} (passes : D → Bool) (m : Option M) (l : List D) : let told := m.map fun _ => (l.map passes, List.range (l.map passes).length); Bits.InOrder told ∧ ∀ s ∈ servedSlots told, ∃ d ∈ l[s]?, passes d := by
  cases m; exacts [⟨nofun, nofun⟩, by rw [List.length_map]; exact ⟨by rintro _ ⟨⟩; exact (ranged passes l).1, (ranged passes l).2⟩]
theorem fitsTabled {T : ServiceTypes} {G V X : Type} {Tape} {Q : T.Mode → Protocol T.Weights G V} {honest : Honest Q X Tape ℕ} {later budget h table most small} :
    Fits (σ := ((honest.linkingSimulator later table).within budget).State) (Afterwards.tabled_good (Afterwards.node honest later budget) h table).Ahead (Bits.linked honest later table budget (most := most) small).opens := Fits.linked (Afterwards.node honest later budget) (h := Afterwards.both _ h)
theorem turnsLater [Lifetime] : Lifetime.turns ≤ Lifetime.turns ∧ 2 ^ 64 ≤ 2 ^ 64 ∧ 2 ^ 30 ≤ 2 ^ 64 := ⟨le_rfl, le_rfl, by norm_num⟩
section
variable (formed : setup.Formed) (provider : Provider setup) (step : Stamping Seal setup.Places) (kept : step.Made → List ProofFiles → P)
theorem fitsAlone : Fits (Once.Proof.goodAlone formed provider step kept).Ahead (provider.opensBehind formed step kept).opens := by
  unfold Once.Proof.goodAlone Afterwards.scored_good Provider.opensBehind classes Provider.opensBelow
  exact .via (.via' (.recast (.after fun _ _ => .begun (.alone _))))
theorem fitsLinked (budget) : Fits (Once.Proof.goodLinked formed provider step kept budget).Ahead (provider.opensWithLinksBehind formed step kept budget).opens := by
  unfold Once.Proof.goodLinked Afterwards.graded_good Provider.opensWithLinksBehind Bits.Sealed.graded Provider.opensBelowWithLinks
  dsimp only [Good.via, Bits.Sealed.via]
  refine .recast (.after fun _ _ => ?_)
  exact fitsTabled
end
theorem fitsRooms (formed : rooms.Formed) (staff : rooms.Staff) (step : Stamping rooms.Seal rooms.Places) (kept : step.Made → List ProofFiles → P) (budget) :
    Fits (Final.Once.Proof.goodRooms formed staff step kept budget).Ahead (staff.opensBehind formed step kept budget).opens := by
  unfold Once.Proof.goodRooms Afterwards.named_good Afterwards.graded_good Afterwards.under_good Rooms.Staff.opensBehind Bits.Sealed.routed Bits.Sealed.graded Rooms.Staff.opensBelow
  dsimp only [Good.via, Bits.Sealed.via]
  refine .recast (.after fun _ _ => ?_)
  exact fitsTabled
theorem fitsKits (formed : J.Formed) {X : Type} (first : RandomizedOracleAlgorithm X) (bytes : X → J.Seal) (z : X → J.Stamps) (kept : X → J.interface.Published → P) (tables standIn) :
    Fits (Once.Proof.goodKits formed first bytes z kept tables standIn).Ahead (Beside.opensBehind formed first bytes z kept tables standIn).opens := by
  unfold Once.Proof.goodKits Once.Proof.recastKits Once.Proof.belowKits Afterwards.named_good Afterwards.graded_good Afterwards.fromTable_good Afterwards.fleet Beside.opensBehind Bits.Sealed.routed Bits.Sealed.graded Beside.opensBelow
  dsimp only [Good.via, Bits.Sealed.via]
  refine .recast (.after fun _ _ => .kept ?_)
  dsimp only [Good.begun]
  exact .sealed (.sites _)
theorem fitsAt {J : Ring} (t : J.Tags) (standIn : J.circle.Secrets) (more) : Fits (Ring.Once.goodAt t standIn more).Ahead (tabled (Ring.laidAt t standIn more).opens) := by
  unfold Ring.Once.goodAt Afterwards.fleet Ring.laidAt
  exact .begun (.joint _)
theorem fitsRing {J : Ring} (formed : J.FormedOnce) (standIn : J.circle.Secrets) : Fits (Ring.Once.later formed standIn).Ahead (Ring.opensOnce formed standIn).opens := by
  unfold Ring.Once.later Afterwards.named_good Afterwards.graded_good Ring.opensOnce Ring.opensOver Bits.Sealed.routed Bits.Sealed.graded Bits.Laid.sealed
  dsimp only [Good.via, Bits.Sealed.via]
  refine .recast (.ahead fun _ => .kept ?_)
  exact .sealed (fitsAt _ _ _)
variable [Lifetime]
section
variable (formed : setup.FormedOnce) (standIn provider : Provider setup) (step : Stamping Seal setup.Places) (kept : step.Made → List ProofFiles → P) {safeguard : setup.Safeguard} {weights : setup.Weights}
theorem laterAlone {s ε} (zk : ZeroKnowledgeBy (standIn.simulatorBehind step kept) s (provider.leakWithBits safeguard weights) provider.limits ε) : ZeroKnowledgeLaterWithBits (standIn.showingBehind formed step kept) s.handsBits (fun _ => ())
    (fun batch => bitsAt (provider.shownVerdicts safeguard weights batch.mode batch.members)) (fun _ => provider.score weights) Option.isSome provider.limits (ε + 1 / 2 ^ 151 + 1 / 2 ^ 192) := by
  refine ZeroKnowledgeBy.mono' (later (Once.Proof.goodAlone formed.1 standIn step kept) (standIn.opensBehind formed.1 step kept) (fitsAlone _ _ _ _) none rfl (fun _ _ => ranged _) zk (Afterwards.toldAlone provider _ _)
    ⟨(min_le_right ..).trans Lifetime.le, le_rfl, show 2 ^ 30 ≤ 2 ^ 64 by norm_num⟩) (add_le_add (add_le_add le_rfl ?_) le_rfl)
  have : provider.limits.batches ≤ 2 ^ 15 := (min_le_right ..).trans (by norm_num)
  calc _ ≤ ((2 ^ 15 : ℕ) / 2 ^ 166 : ℝ≥0∞) := by gcongr
    _ = _ := by rw [← ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)]; simp only [ENNReal.toReal_div, ENNReal.toReal_pow, ENNReal.toReal_ofNat, ENNReal.toReal_one, ENNReal.toReal_natCast]; norm_num
theorem laterLinked {budget s ε} (zk : ZeroKnowledgeBy (standIn.simulatorWithLinksBehind step kept budget) s (provider.leakWithLinks safeguard weights) provider.limitsWithLinks ε) :
    ZeroKnowledgeLaterWithBits (standIn.showingWithLinksBehind formed step kept budget) s.handsBitsInTurns (fun _ => ()) (fun batch => bitsInTurn (batch.mode.map (provider.shownVerdicts safeguard weights · batch.members)))
      (fun _ => provider.score weights) Option.isSome provider.limitsWithLinks (ε + Lifetime.turns / 2 ^ 166 + 1 / 2 ^ 192) :=
  later (Once.Proof.goodLinked formed.1 standIn step kept budget) (standIn.opensWithLinksBehind formed.1 step kept budget) (fitsLinked _ _ _ _ _) none rfl (fun m _ => rangedIn _ m) zk (Afterwards.toldLinks provider _ _) turnsLater
end
theorem laterRooms (formed : rooms.FormedOnce) (provider : rooms.Provider) (other : rooms.Staff) (step : Stamping rooms.Seal rooms.Places) (kept : step.Made → List ProofFiles → P) {budget safeguard weights s ε}
    (zk : ZeroKnowledgeBy (other.simulatorBehind step kept budget) s (provider.leak safeguard weights) provider.limits ε) : ZeroKnowledgeLaterWithBits (other.showingBehind formed step kept budget) s.handsBitsInTurns (provider.picked safeguard weights)
      (fun batch => bitsInTurn (provider.verdictsIn safeguard weights batch)) (provider.scoreIn safeguard weights) Option.isSome provider.limits (ε + Lifetime.turns / 2 ^ 166 + 1 / 2 ^ 192) :=
  later (Final.Once.Proof.goodRooms formed.1 other step kept budget) (other.opensBehind formed.1 step kept budget) (fitsRooms _ _ _ _ _) none rfl (fun _ m => rangedIn _ m) zk (Afterwards.told provider _ _) turnsLater
theorem laterKits (formed : J.FormedOnce) {X : Type} {first : RandomizedOracleAlgorithm X} {bytes : X → J.Seal} {z : X → J.Stamps} {kept : X → J.interface.Published → P} {tables standIn} {others : J.Others} {x : J.Secrets} {s ε}
    (zk : ZeroKnowledgeBy (Beside.simulatorBehind first bytes z kept tables standIn) s (Beside.leak (J := J.runBy others) x) J.limits ε) :
    let provider (batch : VerifiableInference.Batch J.interface.Mode) := ((J.runBy others).site batch.mode.1).provider; let there (batch : VerifiableInference.Batch J.interface.Mode) : VerifiableInference.Batch _ := ⟨batch.mode.2, batch.members⟩
    ZeroKnowledgeLaterWithBits (Beside.showingBehind formed first bytes z kept tables standIn) s.handsBitsInTurns (fun batch => ⟨_, (provider batch).picked (x _).2 (x _).1 (there batch)⟩)
      (fun batch => bitsInTurn ((provider batch).verdictsIn (x _).2 (x _).1 (there batch))) (fun batch => (provider batch).scoreIn (x _).2 (x _).1 (there batch)) Option.isSome J.limits (ε + Lifetime.turns / 2 ^ 166 + 1 / 2 ^ 192) :=
  later (Once.Proof.goodKits (Beside.Proof.formedOfOnce formed) first bytes z kept tables standIn) (Beside.opensBehind (Beside.Proof.formedOfOnce formed) first bytes z kept tables standIn) (fitsKits _ _ _ _ _ _ _) none rfl (fun _ m => rangedIn _ m.2) zk
    (fun b a => (Afterwards.told ((J.runBy others).site b.mode.1).provider (x _).2 (x _).1 ⟨b.mode.2, b.members⟩ a).imp_right fun e => Eq.trans (a := Beside.leak (J := J.runBy others) x (Later.everyone b)) (congrArg (PMF.map _) e) (PMF.pure_map ..)) turnsLater
end Bits.Proof
open Bits.Proof

/-! ## The statements -/
namespace Once
variable [Lifetime] (formed : setup.FormedOnce) (standIn provider : Provider setup) (samePlans : standIn.plans = provider.plans) {safeguard : setup.Safeguard} {weights : setup.Weights}
include samePlans
/-- **5 with bits, shown later**, on one copy and with links, with a routine that is fixed or drawn. -/
theorem zeroKnowledgeLaterWithBits :
    (let Hides (service : Service (keyedBatches setup.Places)) error := ZeroKnowledgeLaterWithBits (standIn.showingBehind formed setup.stamping fun _ => id) service.handsBits (fun _ => ())
        (fun batch => bitsAt (provider.shownVerdicts safeguard weights batch.mode batch.members)) (fun _ => provider.score weights) Option.isSome provider.limits (error + 1 / 2 ^ 151 + 1 / 2 ^ 192);
      (∀ routine : Routine setup provider.plans safeguard weights, Hides (provider.onceService routine) (keyedHidingError setup)) ∧
      ∀ count (routines : Fin (count + 1) → Routine setup provider.plans safeguard weights) keys, Hides (provider.onceDrawn routines id keys) (keyedHidingError setup + if keys.isSome then 1 / 2 ^ 165 else 0)) ∧
    ∀ budget, provider.Renews budget →
      let Hides (service : Service (keyedTurns setup.Places)) error := ZeroKnowledgeLaterWithBits (standIn.showingWithLinksBehind formed setup.stamping (fun _ => id) budget) service.handsBitsInTurns (fun _ => ())
        (fun batch => bitsInTurn (batch.mode.map (provider.shownVerdicts safeguard weights · batch.members))) (fun _ => provider.score weights) Option.isSome provider.limitsWithLinks (error + Lifetime.turns / 2 ^ 166 + 1 / 2 ^ 192)
      (∀ routine : Routine setup provider.plans safeguard weights, Hides (provider.onceServiceWithLinks routine budget) (keyedHidingErrorWithLinks setup)) ∧
      ∀ count (routines : Fin (count + 1) → Routine setup provider.plans safeguard weights) keys, Hides (provider.onceDrawnWithLinks routines budget keys) (keyedHidingErrorWithLinks setup + if keys.isSome then Lifetime.square / 2 ^ 195 else 0) :=
  have a := zeroKnowledge formed standIn provider samePlans safeguard weights; have b n := drawn (count := n) (safeguard := safeguard) (weights := weights) formed standIn provider samePlans
  ⟨⟨fun routine => laterAlone formed standIn provider _ _ (a routine).1.2, fun n routines keys => laterAlone formed standIn provider _ _ ((b n routines).1 keys).2⟩, fun budget renews =>
    ⟨fun routine => laterLinked formed standIn provider _ _ ((a routine).2 budget renews).1, fun n routines keys => laterLinked formed standIn provider _ _ ((b n routines).2 budget renews keys).2⟩⟩
/-- **For sealed files.** -/
theorem zeroKnowledgeLaterWithBitsForSealedFiles (sealer : RandomizedOracleAlgorithm Seal) (few : sealer.QueryBound (2 ^ 32)) :
    (let Hides (service : Service ((keyedBatches setup.Places).also Seal)) error := ZeroKnowledgeLaterWithBits (standIn.showingBehind formed (setup.stampingAfter sealer) showsBytes) (Service.handsBits service) (fun _ => ())
        (fun batch => bitsAt (provider.shownVerdicts safeguard weights batch.mode batch.members)) (fun _ => provider.score weights) Option.isSome provider.limits (error + 1 / 2 ^ 151 + 1 / 2 ^ 192);
      (∀ routine : Routine setup provider.plans safeguard weights, Hides ((provider.sealedOnceAlone sealer routine).underRule endRule) (keyedHidingError setup)) ∧
      ∀ count (routines : Fin (count + 1) → Routine setup provider.plans safeguard weights) keys,
        Hides (Service.underRule endRule <| fromKeys keys <| drawnService fun i => provider.sealedOnceAlone sealer (routines i)) (keyedHidingError setup + if keys.isSome then 1 / 2 ^ 165 else 0)) ∧
    ∀ budget, provider.Renews budget →
      let Hides (service : Service ((keyedTurns setup.Places).also Seal)) error := ZeroKnowledgeLaterWithBits (standIn.showingWithLinksBehind formed (setup.stampingAfter sealer) showsBytes budget) (Service.handsBitsInTurns service) (fun _ => ())
        (fun batch => bitsInTurn (batch.mode.map (provider.shownVerdicts safeguard weights · batch.members))) (fun _ => provider.score weights) Option.isSome provider.limitsWithLinks (error + Lifetime.turns / 2 ^ 166 + 1 / 2 ^ 192)
      (∀ routine : Routine setup provider.plans safeguard weights, Hides ((provider.sealedOnceRenewing sealer budget routine).underRule endRule) (keyedHidingErrorWithLinks setup)) ∧
      ∀ count (routines : Fin (count + 1) → Routine setup provider.plans safeguard weights) keys,
        Hides (Service.underRule endRule <| fromKeys keys <| drawnService fun i => provider.sealedOnceRenewing sealer budget (routines i)) (keyedHidingErrorWithLinks setup + if keys.isSome then Lifetime.square / 2 ^ 195 else 0) :=
  have k := Proof.sealedAll formed provider standIn samePlans (safeguard := safeguard) (weights := weights) sealer few
  ⟨⟨fun routine => laterAlone formed standIn provider _ _ (k.1.1 routine).2, fun n routines keys => laterAlone formed standIn provider _ _ (k.1.2 n routines keys).2⟩, fun budget renews =>
    ⟨fun routine => laterLinked formed standIn provider _ _ ((k.2 budget renews).1 routine).2, fun n routines keys => laterLinked formed standIn provider _ _ ((k.2 budget renews).2 n routines keys).2⟩⟩
end Once
namespace Rooms.Once
variable [Lifetime] (formed : rooms.FormedOnce) (provider : rooms.Provider) (other : rooms.Staff) (same : other.plans = provider.plans) (budget) (renews : provider.Renews budget) {safeguard : rooms.Safeguard} {weights : rooms.Weights}
include same renews
/-- **For rooms.** -/
theorem zeroKnowledgeLaterWithBits :
    let Hides (service : Service rooms.keyedInterface) error := ZeroKnowledgeLaterWithBits (other.showingBehind formed rooms.stamping (fun _ => id) budget) (Service.handsBitsInTurns service) (provider.picked safeguard weights)
      (fun batch => bitsInTurn (provider.verdictsIn safeguard weights batch)) (provider.scoreIn safeguard weights) Option.isSome provider.limits (error + Lifetime.turns / 2 ^ 166 + 1 / 2 ^ 192)
    let error := Lifetime.error (2 ^ 51 + 5 * 2 ^ 47)
    (∀ routine : Routine provider.toStaff safeguard weights, provider.PicksBy routine → Hides (provider.onceService routine budget) error) ∧
    ∀ count (routines : Fin (count + 1) → Routine provider.toStaff safeguard weights) keys, (∀ i, provider.PicksBy (routines i)) → Hides (provider.onceDrawn routines budget keys) (error + if keys.isSome then Lifetime.square / 2 ^ 195 else 0) :=
  have k := routinesServe formed provider other same budget renews (safeguard := safeguard) (weights := weights)
  ⟨fun routine picks => laterRooms formed provider other _ _ (k.1 routine picks).2, fun n routines keys picks => laterRooms formed provider other _ _ (k.2 n routines keys picks).2⟩
/-- **For sealed rooms.** -/
theorem zeroKnowledgeLaterWithBitsForSealedFiles (sealer : RandomizedOracleAlgorithm rooms.Seal) (few : sealer.QueryBound (2 ^ 32)) :
    let Hides (service : Service (rooms.keyedInterface.also rooms.Seal)) error := ZeroKnowledgeLaterWithBits (other.showingBehind formed (rooms.stampingAfter sealer) showsBytes budget) (Service.handsBitsInTurns service) (provider.picked safeguard weights)
      (fun batch => bitsInTurn (provider.verdictsIn safeguard weights batch)) (provider.scoreIn safeguard weights) Option.isSome provider.limits (error + Lifetime.turns / 2 ^ 166 + 1 / 2 ^ 192)
    let error := Lifetime.error (2 ^ 51 + 5 * 2 ^ 47)
    (∀ routine : Routine provider.toStaff safeguard weights, provider.PicksBy routine → Hides ((provider.sealedOnceRenewing sealer budget routine).underRule endRule) error) ∧
    ∀ count (routines : Fin (count + 1) → Routine provider.toStaff safeguard weights) keys, (∀ i, provider.PicksBy (routines i)) →
      Hides (Service.underRule endRule <| fromKeys keys <| drawnService fun i => provider.sealedOnceRenewing sealer budget (routines i)) (error + if keys.isSome then Lifetime.square / 2 ^ 195 else 0) :=
  have k := sealed_routinesServe formed provider other same budget renews (safeguard := safeguard) (weights := weights) sealer few
  ⟨fun routine picks => laterRooms formed provider other _ _ (k.1 routine picks).2, fun n routines keys picks => laterRooms formed provider other _ _ (k.2 n routines keys picks).2⟩
end Rooms.Once
namespace Beside
variable [Lifetime] (formed : J.FormedOnce) (room : J.HasRoom) (standIn : J.StandIn) {others : J.Others} {x : J.Secrets}
include room
/-- **For kits on one commitment to the weights.** -/
theorem zeroKnowledgeLaterWithBits :
    let provider (batch : VerifiableInference.Batch J.interface.Mode) := ((J.runBy others).site batch.mode.1).provider; let there (batch : VerifiableInference.Batch J.interface.Mode) : VerifiableInference.Batch _ := ⟨batch.mode.2, batch.members⟩
    let Hides (service : Service J.keyedInterface) error := ZeroKnowledgeLaterWithBits (showingBehind formed J.making.asExperimentStep (stamped J.own) J.ownStamps (fun _ => id) standIn.tables standIn.secrets) (Service.handsBitsInTurns service)
      (fun batch => ⟨_, (provider batch).picked (x _).2 (x _).1 (there batch)⟩) (fun batch => bitsInTurn ((provider batch).verdictsIn (x _).2 (x _).1 (there batch))) (fun batch => (provider batch).scoreIn (x _).2 (x _).1 (there batch))
      Option.isSome J.limits (error + Lifetime.turns / 2 ^ 166 + 1 / 2 ^ 192)
    (∀ routines : Routines (J := J.runBy others) x, routines.Fit → Hides routines.onceService J.onceError) ∧
    ∀ count (routines : Fin (count + 1) → Routines (J := J.runBy others) x), (∀ c, (routines c).Fit) → ∀ keys,
      Hides (Service.underRule endRule <| fromKeys keys <| drawnService fun c => (routines c).onceUnruled) (J.onceError + if keys.isSome then Lifetime.square / 2 ^ 195 else 0) :=
  have a := onceRoutinesServe (others := others) (x := x) formed room standIn
  ⟨fun routines fit => laterKits formed (a.1 routines fit).2, fun n routines fit keys => laterKits formed (a.2 n routines fit keys).2⟩
/-- **For sealed kits.** -/
theorem zeroKnowledgeLaterWithBitsForSealedFiles (sealer : RandomizedOracleAlgorithm J.Seal) (few : sealer.QueryBound (2 ^ 32)) :
    let provider (batch : VerifiableInference.Batch J.interface.Mode) := ((J.runBy others).site batch.mode.1).provider; let there (batch : VerifiableInference.Batch J.interface.Mode) : VerifiableInference.Batch _ := ⟨batch.mode.2, batch.members⟩
    let Hides (service : Service (J.keyedInterface.also J.Seal)) error := ZeroKnowledgeLaterWithBits (showingBehind formed (makingAfter sealer) (fun y => stamped y.1 y.2) stampsUnder (fun y p => (p, y.1)) standIn.tables standIn.secrets) (Service.handsBitsInTurns service)
      (fun batch => ⟨_, (provider batch).picked (x _).2 (x _).1 (there batch)⟩) (fun batch => bitsInTurn ((provider batch).verdictsIn (x _).2 (x _).1 (there batch))) (fun batch => (provider batch).scoreIn (x _).2 (x _).1 (there batch))
      Option.isSome J.limits (error + Lifetime.turns / 2 ^ 166 + 1 / 2 ^ 192)
    (∀ routines : Routines (J := J.runBy others) x, routines.Fit → Hides (routines.sealedOnceService sealer) J.onceError) ∧
    ∀ count (routines : Fin (count + 1) → Routines (J := J.runBy others) x), (∀ c, (routines c).Fit) → ∀ keys,
      Hides (Service.underRule endRule <| fromKeys keys <| drawnService fun c => (routines c).sealedOnceUnruled sealer) (J.onceError + if keys.isSome then Lifetime.square / 2 ^ 195 else 0) :=
  have a := onceRoutinesServeSealedFiles (others := others) (x := x) formed room standIn sealer few
  ⟨fun routines fit => laterKits formed (a.1 routines fit).2, fun n routines fit keys => laterKits formed (a.2 n routines fit keys).2⟩
end Beside
namespace Ring
variable {J : Ring} [Lifetime] (formed : J.FormedOnce) (room : J.HasRoom) {standIn : J.circle.Secrets} (quiet : standIn.Quiet) (stands : Tied standIn) {other : J.Other} {x : (J.runBy other).circle.Secrets}
include room quiet stands
/-- **For kits under roots**, with rules of one's own, fixed or drawn, by one simulator. -/
theorem zeroKnowledgeLaterWithBits :
    let Hides (service : Service J.onceInterface) error := ZeroKnowledgeLaterWithBits (showingOnce formed standIn) (Service.handsBitsInTurns service) (picked x :) (fun batch => bitsInTurn (verdictsIn x batch :)) (scoreIn x :) Option.isSome J.circle.limits (error + Lifetime.turns / 2 ^ 166 + 1 / 2 ^ 192)
    (∀ rules : Rules x, Hides rules.onceService J.error) ∧ ∀ count (rules : Fin (count + 1) → Rules x) keys, Hides (onceDrawnBy rules keys :) (J.error + if keys.isSome then Lifetime.square / 2 ^ 195 else 0) :=
  have a := rulesServeOnce (x := x) formed room quiet stands
  have k {s e} (zk : ZeroKnowledgeBy (onceSimulator standIn) s (Circle.leak x :) J.circle.limits e) := later (Once.later formed standIn) (opensOnce formed standIn) (fitsRing formed standIn) none rfl (fun _ m => rangedIn _ m.2) zk (Afterwards.toldRing x) turnsLater
  ⟨fun rules => k (a.1 rules).2, fun n rules keys => k (a.2 n rules keys).2⟩
/-- **Where kits, roots and twins are made at any turn.** -/
theorem zeroKnowledgeLaterWithBitsBegun :
    let Hides (service : Service J.onceInterfaceBegun) error := ZeroKnowledgeLaterWithBits (showingBegun formed standIn) (service.withBits () Compiler.openingAt seatInTurn) (onTurns (picked x :)) (fun batch slot => (onTurns (verdictsIn x :) batch).map (bitsInTurn · slot))
      (fun batch member => (onTurns (scoreIn x · member :) batch).join) Option.isSome J.limitsBegun (error + Lifetime.turns / 2 ^ 166 + 1 / 2 ^ 192)
    (∀ rules : Rules x, Hides rules.onceServiceBegun J.error) ∧ ∀ count (rules : Fin (count + 1) → Rules x) keys, Hides (onceDrawnBegunBy rules keys :) (J.error + if keys.isSome then Lifetime.square / 2 ^ 195 else 0) :=
  have a := rulesServeOnceBegun (x := x) formed room quiet stands
  have k {s e} (zk : ZeroKnowledgeBy (onceSimulatorBegun standIn) s (leakBegun (Circle.leak x :)) J.limitsBegun e) := later (now := onTurns (picked x :)) (check := onTurns (verdictsIn x :)) (own := fun batch member => (onTurns (scoreIn x · member :) batch).join)
    (Coming.opening_good (see := onceShows) (Once.later formed standIn)).kept (((opensOnce formed standIn).coming onceShows).kept (I := J.onceInterfaceBegun)) (Fits.kept (Fits.coming (fitsRing formed standIn))) (passes := Option.isSome) none rfl
    (fun | .inl _, some m, l => ⟨by rintro _ ⟨⟩; exact (rangedIn _ m.2 l).1, (rangedIn _ m.2 l).2⟩ | .inl _, none, _ | .inr _, _, _ => ⟨nofun, nofun⟩) zk (fun
      | ⟨.inl m, l⟩, a => (Afterwards.toldRing x ⟨m, l⟩ a).imp_right fun e => (congrArg (PMF.map _) e).trans (PMF.pure_map ..)
      | ⟨.inr _, l⟩, a => by cases List.map_eq_nil_iff.1 a; exact ⟨Nat.zero_le _, rfl⟩) turnsLater
  ⟨fun rules => k (a.1 rules).2.1, fun n rules keys => k (a.2 n rules keys).2.1⟩
end Ring
/-- **For a group**, behind the programs' yeses, as in servesBesideRootsOnce. -/
theorem Group.hidesLaterWithBits {G : Group} [Lifetime] (yes : G.Checked) (formed : (∀ kit, (G.sets kit).FormedOnce) ∧ ∀ kit other, PublicFiles.OneIndex ((G.sets kit).setup 0) ((G.sets other).setup 0)) :
    ∃ staff alike tie same, G.Runs staff tie ∧ let J := G.ring staff alike tie same
    yes.rooted.Level ∨ (∀ kit room, ¬G.first kit room) ∧ J.Held → ∃ tables, ∃ standIn : (J.taking tables).circle.Secrets, ∀ (other : J.Other) (x : (J.runBy other).circle.Secrets),
      let Hides (service : Service J.onceInterface) error := ZeroKnowledgeLaterWithBits (I := J.onceInterface) (Ring.showingOnce (J := J.taking tables) formed standIn :) (Service.handsBitsInTurns service) (Ring.picked x :) (fun batch => bitsInTurn (Ring.verdictsIn x batch :)) (Ring.scoreIn x :)
        Option.isSome J.circle.limits (error + Lifetime.turns / 2 ^ 166 + 1 / 2 ^ 192)
      (∀ rules : Ring.Rules x, Hides rules.onceService J.error) ∧ ∀ count (rules : Fin (count + 1) → Ring.Rules x) keys, Hides (Ring.onceDrawnBy rules keys :) (J.error + if keys.isSome then Lifetime.square / 2 ^ 195 else 0) := by
  obtain ⟨staff, alike, tie, same, is, room, -, -, stands⟩ := yes.ring
  refine ⟨staff, alike, tie, same, is, ?_⟩
  intro J some
  obtain ⟨T, y, quiet, tied⟩ := stands some
  refine ⟨T, y, fun other x => ?_⟩
  have k rules := Ring.zeroKnowledgeLaterWithBits (J := J.taking T) formed ⟨room.1, room.2, room.3, room.4, room.5.1, room.5.2, room.5.3, room.5.4⟩ quiet (tied other x rules) (other := ⟨other.provider, other.tables, other.rule⟩) (x := x)
  exact ⟨fun rules => (k rules).1 rules, fun n rules keys => (k (rules 0)).2 n rules keys⟩
end KL.Final
