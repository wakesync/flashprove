-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import KL.FinalBitsLater
import KL.FinalBitsListed
import KL.FinalBitsMore
import KL.FinalBitsReturns
import Proofs.Services.Base

/-! One setup, on one copy and with links. -/

noncomputable section
open scoped ENNReal Classical
namespace TwoParty
open KL KL.Klv KL.Paths KL.Final FlashProve FlashProve.Compiler VerifiableInference
variable {I : Interface} {D N : Type} {setup : Setup}
/-- A later call gives a slot with its bits, or orders a return to the start of a turn, which reveals nothing. -/
def Claims.returns (claims : Claims I D) : Values (returning (I.withBits SlotOpening)) D (Option Revealed) (Option ℕ) := ⟨claims.declared, claims.revealed, fun mode requests wanted => wanted.bind (claims.bits mode requests)⟩
/-- The view with the turns and the slots that were answered. -/
def answered (view : View (returning (I.withBits SlotOpening)) N D (Option Revealed) (Option ℕ)) : BitsView I N D := { view with proofs := view.proofs.filterMap fun
  | (.turn name mode declared own, .inl answer) => some (.turn name mode declared own, .inl answer)
  | (.later turn (some slot) bits, .inr (some opening)) => some (.later turn slot bits, .inr opening)
  | _ => none }
/-- **With ordered returns**: what was answered is served, and a slot is refused only after a return to its turn or an earlier one. -/
def ServesWithReturns (service : Service (returning (I.withBits SlotOpening))) (limits : Limits I.Mode) (claims : Claims I D) (Served : Hash → Record I → Prop)
    (simulator : Simulator (returning (I.withBits SlotOpening)) N D (Option Revealed) (Option ℕ)) (error : ℝ≥0∞) : Prop := let Z := prover service limits claims.returns N
  (Always Z fun hash view => Answered (I := returning (I.withBits SlotOpening)) claims.Names view ∧ Served hash (record (answered view)) ∧
    ∀ turn slot, (turn, some slot, none) ∈ View.laters view → ∃ earlier ≤ turn, (earlier, none, none) ∈ View.laters view) ∧ Hides Z simulator limits.queries error
/-- Beside the notes for requests without a proof, all is served, and these requests get no opening. -/
def ServedWithNotes {Places : Type} (Served : Hash → Record (keyedBatches Places) → Prop) (hash : Hash) (r : Record (keyedBatches Places)) : Prop := let noted := (refusing Places).shown (endRule.on hash) ()
  ∃ turns handed, Served hash { r with turns, handed } ∧ r.turns = turns.map noted ∧ r.handed = handed.map (Prod.map noted id) ∧
    ∀ x ∈ handed, x.2.1.isLeft → ∀ own ∈ x.1.2.2, (∃ all, (x.1.1, x.1.2.1, all) ∈ turns ∧ own ∈ all) ∧ (own.2.2 = none → x.2.2 = none)
namespace OneSetup
variable (provider : Provider setup) (safeguard : setup.Safeguard) (weights : setup.Weights) (budget : LinkBudget)
/-- Under these bytes. -/
def ServedUnder (bytes : Seal) (hash : Hash) := ServedBy provider safeguard weights (setup.outerUnder bytes) ((setup.sealed bytes).Opens safeguard weights hash) hash
def ServedWithLinksUnder (bytes : Seal) (hash : Hash) := ServedWithLinksBy provider safeguard weights budget (setup.outerUnder bytes) ((setup.sealed bytes).Opens safeguard weights hash) hash
/-- Each served request is accepted if the files take its temperature. -/
def AllAccepted {M F K : Type} (file : K → Option (ℕ × Bytes)) (pick : M → F → Option (setup.Places × (keyedBatches Unit).BatchFile)) (hash : Hash) (r : Record (proving M (List ProofFiles) F K)) : Prop :=
  Accepted file pick (fun _ => provider.score weights) (provider.AcceptedBy safeguard weights hash r.commitment r.published) (Provider.SlotTakenBy setup.outer hash r.commitment r.published) r.handed
end OneSetup

namespace Carry
variable {A B C : Type} {claims : Claims I D} {limits : Limits I.Mode}
theorem items_of {v : BitsView I N D} {u} (k : Same (I := I.withBits SlotOpening) limits claims.values (Named claims limits.admits :) v u) : record v = stripped u (record v).handed ∧ Items claims limits.admits u (record v).handed := by
  obtain ⟨b, c, d, e⟩ := k
  rw [record, b, c]; refine ⟨rfl, fun x m => ?_⟩
  obtain ⟨y, n, m⟩ := List.mem_flatMap.1 m; have good := e y n
  obtain ⟨⟨_, mode, _, own⟩ | ⟨t, slot, bits⟩, ⟨file, p⟩ | p⟩ := y; rotate_left; iterate 2 cases m
  · obtain ⟨was, i, rfl⟩ := List.mem_map.1 m
    exact ⟨⟨t, _, Option.mem_toList.1 i, d ▸ List.mem_filterMap.2 ⟨_, n, rfl⟩⟩, nofun⟩
  obtain ⟨y, i, rfl⟩ := List.mem_map.1 m; obtain ⟨-, members, ok, -, rfl, named⟩ := good
  obtain ⟨t, j⟩ := List.getElem?_of_mem (show (mode, file, ((claims.values.own mode members).map Prod.fst).zip p) ∈ u.batches by rw [← c]; exact List.mem_filterMap.2 ⟨_, n, rfl⟩)
  refine ⟨⟨t, _, j, List.forall_mem_singleton.2 ?_, nofun⟩, ?_⟩
  · rw [List.zip_map_left]; exact List.mem_map.2 ⟨y, i, rfl⟩
  rintro _ ⟨⟩; refine ⟨_, ok, named ok, List.forall_mem_singleton.2 ?_⟩
  obtain ⟨z, w, e⟩ := List.mem_map.1 (List.of_mem_zip (a := y.1) i).1
  exact ⟨z.2, by rw [← e, List.getElem?_map, List.mem_zipIdx_iff_getElem?.1 (List.mem_filter.1 w).1]; rfl, e ▸ rfl⟩
theorem same_answered {P} {v : View _ N D _ _} {u} (k : Same (I := returning (I.withBits SlotOpening)) limits claims.returns P v u) : Same (I := I.withBits SlotOpening) limits claims.values P (answered v) (answeredBitChecks u) := by
  obtain ⟨b, c, d, e⟩ := k
  refine ⟨b, .trans ?_ c, ?_, fun x m => ?_⟩
  · exact List.filterMap_filterMap.trans (List.filterMap_congr fun x _ => by obtain ⟨_ | ⟨_, _ | _, _⟩, _ | _ | _⟩ := x <;> rfl)
  · rw [answeredBitChecks, ← d]
    exact List.filterMap_filterMap.trans (.trans (List.filterMap_congr fun x _ => by obtain ⟨_ | ⟨_, _ | _, _⟩, _ | _ | _⟩ := x <;> rfl) List.filterMap_filterMap.symm)
  · obtain ⟨y, n, i⟩ := List.mem_filterMap.1 m; have := e y n
    obtain ⟨_ | ⟨_, _ | _, _⟩, _ | _ | _⟩ := y <;> cases i <;> exact this
theorem servesWithReturns {g : Reads I.Mode D A C} {served} {bit : B → ℕ → C} {leak ask piece seat Old New ε count} {s : Service (returning (I.withBits SlotOpening))} {T : Hash → _ → Prop} {S : ServiceSimulator (I.withBits SlotOpening) _ _}
    (old : (HoldsInEveryRun s limits fun h view => (T h (answeredBitChecks view) ∧ ∃ below, Old h below ∧ Bits.Shows ask piece seat below (answeredBitChecks view)) ∧ RefusedIfLost view) ∧ ZeroKnowledgeBy (forgetting S) s (bitsLeak served bit leak) limits ε)
    (tells : Tells claims g served bit leak) (carries : Carries claims limits.admits ask piece seat Old New) (files : Files s (Named claims limits.admits :)) (same : limits.batches = count)
    (perSlot : ∀ σ t a b, S.part σ t a b = S.part σ t a fun _ => b a) : ServesWithReturns s limits claims New (simulator (forgetting S) ⟨(g.reading served).now, fun m d _ v _ => g.bit m d v⟩ count N) ε := by
  refine ⟨always old.1 files fun h v u ⟨⟨_, below, a, b⟩, c⟩ k => ⟨fun x m => ?_, ?_, k.2.2.1 ▸ c⟩, hides old.2 (fun m members _ => ⟨_, tells.told m members, ?_⟩) same⟩
  · have := k.2.2.2 x m; obtain ⟨_ | _, _ | _⟩ := x <;> first | exact this | (obtain ⟨y, _, z, rfl, -, w⟩ := this; exact ⟨y, w z⟩)
  · obtain ⟨x, y⟩ := items_of (same_answered k); rw [x, stripped_eq b]; exact carries _ _ _ _ a b y
  · rintro σ t (_ | a); · rfl
    simp only [forgetting]; rw [perSlot]; rfl
theorem perAskRecast [Inhabited I.Package] {M P F} (R : Recast I M P F) (S : ServiceSimulator I A B) (σ t a b) : (R.simulator S.perAsk).part σ t a b = (R.simulator S.perAsk).part σ t a fun _ => b a := rfl
theorem lifted {α β : Type} {f : α → β} {P : α → Prop} : ∀ {l : List β}, (∀ x ∈ l, ∃ y, P y ∧ x = f y) → ∃ l' : List α, (∀ y ∈ l', P y) ∧ l = l'.map f
  | [], _ => ⟨[], nofun, rfl⟩
  | x :: l, k => let ⟨y, a, b⟩ := k x (.head _); let ⟨l', c, d⟩ := lifted fun z m => k z (.tail _ m); ⟨y :: l', List.forall_mem_cons.2 ⟨a, c⟩, congrArg₂ _ b d⟩
theorem noted {Places : Type} {claims : Claims (keyedBatches Places) D} {admits Old New h below served hd} (carries : Carries claims admits () openingAt seatOf Old New) (a : Old h below) (b : Bits.Shows () openingAt seatOf below served)
    (items : Items claims admits ((refusingWithBits Places).view (endRule.on h) served) hd) (empty : ∀ x ∈ hd, x.2.1.isRight → x.1.2.2 = []) : ServedWithNotes New h (stripped ((refusingWithBits Places).view (endRule.on h) served) hd) := by
  let f file := (((refusing Places).file () (Sigma.fst file) (Sigma.snd (β := fun _ => _) file)).evaluate (endRule.on h)).2
  have one (y) : (refusing Places).shown (endRule.on h) () y = (y.1, y.2.1, y.2.2.map fun o => (o.1, f ⟨y.1, y.2.1⟩ o.2)) := congrArg (fun z => (_, z, _)) (congrArg Prod.fst (evaluate_bind ..))
  have two (y) : (refusingWithBits Places).shown (endRule.on h) () y = (y.1, y.2.1, y.2.2.map fun o => (o.1, f ⟨y.1, y.2.1⟩ o.2.1, o.2.2)) := by
    simp only [Recast.shown, refusingWithBits]; erw [evaluate_bind]; exact Prod.ext rfl (Prod.ext (congrArg (·.2.1) (one (y.1, y.2.1, []))) rfl)
  obtain ⟨hd', c, rfl⟩ := lifted (l := hd) (f := Prod.map ((refusing Places).shown (endRule.on h) ()) id) (P := fun x => From served x ∧ Right claims admits x) (by
    rintro ⟨⟨m, file, p⟩, c, o⟩ n; obtain ⟨⟨t, l, e, u⟩, v⟩ := items _ n
    obtain ⟨⟨_, _, l'⟩, e', i⟩ := Option.map_eq_some_iff.1 (List.getElem?_map.symm.trans e)
    erw [two] at i; cases i
    obtain c | c := c
    · obtain ⟨p', x, rfl⟩ := lifted (l := p) (f := fun y : ClientRequest × _ => (y.1, f ⟨m, file⟩ y.2)) (P := fun y => (y.1, y.2, o) ∈ l') (by
        rintro ⟨r, q⟩ j; obtain ⟨⟨_, _, _⟩, z, ⟨⟩⟩ := List.mem_map.1 (u.1 _ j); exact ⟨(_, _), z, rfl⟩)
      exact ⟨((m, file, p'), .inl c, o), ⟨⟨t, l', e', x, fun z => u.2 (congrArg _ z)⟩, fun c j => (v c j).imp fun _ z => ⟨z.1, z.2.1, fun y n => z.2.2 (y.1, f ⟨m, file⟩ y.2) (List.mem_map.2 ⟨y, n, rfl⟩)⟩⟩, congrArg (·, _) (one (m, file, p')).symm⟩
    · obtain rfl : p = [] := empty _ n rfl
      obtain ⟨⟨_, _, q⟩, z, i⟩ := List.mem_map.1 u; obtain ⟨rfl, y⟩ := Prod.mk.inj i; obtain ⟨j, x⟩ := Prod.mk.inj y
      erw [e'] at x; obtain rfl : q = o := (Option.map_id_apply ..).symm.trans x
      exact ⟨((m, file, []), .inr c, q), ⟨⟨_, l', e', by dsimp only at j ⊢; rwa [← j]⟩, nofun⟩, congrArg (·, _) (one (m, file, [])).symm⟩)
  refine ⟨(stripped served hd').turns, hd', ?_, ?_, rfl, ?_⟩
  rotate_right
  · rintro ⟨y, _ | _, o⟩ n ⟨⟩ own m; obtain ⟨t, l, e, u, -⟩ := (c _ n).1
    exact ⟨⟨_, List.mem_map_of_mem (List.mem_of_getElem? e), List.mem_map.2 ⟨_, u own m, rfl⟩⟩, fun z => (noSeat b e).2 _ (u own m) (congrArg (Option.map _) z)⟩
  · have := carries _ _ _ _ a b c; rwa [← stripped_eq b] at this
  · simp only [Recast.view, List.map_map]; exact List.map_congr_left fun y _ => by erw [Function.comp, Function.comp, two, one]; simp only [List.map_map]; rfl
theorem withNotes {Places : Type} {claims : Claims (keyedBatches Places) D} {limits : Limits Places} {Old New s} {T : Hash → _ → Prop} (carries : Carries claims limits.admits () openingAt seatOf Old New)
    (old : HoldsInEveryRun s limits fun h view => ∃ served, (T h served ∧ ∃ below, Old h below ∧ Bits.Shows () openingAt seatOf below served) ∧ view = (refusingWithBits Places).view (endRule.on h) served)
    (files : Files s (Named claims limits.admits :)) : Completes s limits claims N (ServedWithNotes New) := by
  refine always old files ?_
  rintro h v _ ⟨u, ⟨-, below, a, b⟩, rfl⟩ k
  refine ⟨fun x m => ?_, (items_of k).1 ▸ noted carries a b (items_of k).2 fun x m => ?_⟩
  · have := k.2.2.2 x m; obtain ⟨_ | _, _ | _⟩ := x <;> first | exact this | (obtain ⟨y, _, z, rfl, -, w⟩ := this; exact ⟨y, w z⟩)
  obtain ⟨⟨_ | _, _ | _⟩, -, i⟩ := List.mem_flatMap.1 m <;> first | (obtain ⟨_, -, rfl⟩ := List.mem_map.1 i; first | exact fun _ => rfl | nofun) | cases i
variable {provider standIn : Provider setup} {s : setup.Safeguard} {w : setup.Weights} {budget : LinkBudget}
theorem sameCount (same : standIn.plans = provider.plans) : provider.batchLimit = standIn.batchLimit := by rw [Provider.batchLimit, Provider.batchLimit, same]
theorem carriesSealed {sealer} : Carries (I := (keyedBatches setup.Places).also Seal) ((OneSetup.claims provider s w).publishing _) provider.limits.admits () openingAt seatOf
    (Final.UnderTheSeal sealer (provider.OnceServedUnder · s w)) (UnderTheSeal sealer (OneSetup.ServedUnder provider s w)) := .of fun h u _ _ _ _ hd k shows items =>
  let ⟨z, x, a, b, c, d⟩ := k
  ⟨z, ⟨x, a, b, fun y m => ⟨c y m, proved d y m⟩⟩, accepted (P := _ × Seal) (Openable.accepted Openable.seatsAlone (openable d a _ fun _ _ _ u _ _ => Bits.Proof.oneAt u :) shows) items (tiesAlone fun _ _ _ _ => takesSays)⟩
theorem carriesSealedLinked [Lifetime] {sealer} : Carries (I := (keyedTurns setup.Places).also Seal) ((OneSetup.claimsWithLinks provider s w).publishing _) provider.limitsWithLinks.admits () openingAt seatInTurn
    (Final.UnderTheSeal sealer (provider.OnceServedWithLinksUnder budget · s w)) (UnderTheSeal sealer (OneSetup.ServedWithLinksUnder provider s w budget)) := .of fun h u _ _ _ _ hd k shows items =>
  let ⟨z, x, a, b, c, d, e⟩ := k
  ⟨z, ⟨x, a, b, c, d, proved e⟩, accepted (P := _ × Seal) (Openable.accepted Openable.seatsInTurn (Openable.withLinks (v := u.without) c (openable e a _ fun _ _ _ u _ _ => Bits.Proof.oneAt u) :) shows) items (tiesLinked fun _ _ _ _ => takesSays)⟩
theorem anyFiles {s : Service I} {P : I.Mode → List ClientRequest → Prop} : Files s fun m l _ => P m l → True := Files.any.mono fun _ _ _ _ _ => trivial
theorem laterAlone {P S v ε} (same : standIn.plans = provider.plans) (old : ZeroKnowledgeLaterWithBits (I := { keyedBatches setup.Places with Published := P }) S v (fun _ => ())
    (fun batch => bitsAt (provider.shownVerdicts s w batch.mode batch.members)) (fun _ => provider.score w) Option.isSome provider.limits ε) : HidesLaterBy v provider.limits ((OneSetup.claims provider s w).publishing P)
      (simulator S.byAsk ⟨fun _ _ _ => (), fun _ _ _ v _ => v.map id (·.map fun x => (x.1, x.2.bind (·.score), if (x.2.bind (·.score)).isSome then some (x.2.bind (·.bits)) else none))⟩ standIn.batchLimit N) ε :=
  hidesLaterBy old (fun _ _ => ()) (fun _ _ => id) (·.bind (·.score)) (fun m l _ => ⟨rfl, shown_at m l, fun _ _ _ => ⟨rfl, id⟩⟩) (sameCount same)
theorem laterLinked [Lifetime] {P S v ε} (old : ZeroKnowledgeLaterWithBits (I := { keyedTurns setup.Places with Published := P }) S v (fun _ => ())
    (fun batch => bitsInTurn (batch.mode.map (provider.shownVerdicts s w · batch.members))) (fun _ => provider.score w) Option.isSome provider.limitsWithLinks ε) : HidesLaterBy v provider.limitsWithLinks ((OneSetup.claimsWithLinks provider s w).publishing P)
      (simulator S.byAsk ⟨fun _ _ _ => (), fun m _ _ v _ => v.map (fun b => m.map fun _ => b) (·.map fun x => (x.1, x.2.bind (·.score), if (x.2.bind (·.score)).isSome then some (m.map fun _ => x.2.bind (·.bits)) else none))⟩ Lifetime.turns N) ε :=
  hidesLaterBy old (fun _ _ => ()) (fun m _ b => m.map fun _ => b) (·.bind (·.score)) fun
    | none, l, a => ⟨rfl, fun _ => rfl, fun _ _ e => by rw [show l.map _ = [] from a] at e; cases e⟩
    | some m, l, _ => ⟨rfl, fun slot => congrArg some (shown_at m l slot), fun _ _ _ => ⟨rfl, id⟩⟩
theorem weaker {M F K Z : Type} {file : K → Option (ℕ × Bytes)} {pick : M → F → Option Z} {score T T' S hd} (k : Accepted file pick score T S hd) (imp : ∀ z m c o, T z m c o → T' z m c o) : Accepted file pick score T' S hd := by
  rintro ⟨y, c | c, o⟩ x b p; exacts [fun m n own q => (k _ x b p m n own q).imp fun _ => .imp_right (.imp_left (imp _ _ _ _)), k _ x b p]
end Carry

namespace OneSetup
open Carry
section
variable (N) (formed : setup.FormedOnce) (standIn : Provider setup)
include formed
/-- **Completeness and zero knowledge**, on one copy and with links: for a routine, for drawn routines with keys, and where these are put back to earlier states and answer no later call. -/
theorem serves [Lifetime] : ∃ simulator, ∃ linked : LinkBudget → _, ∀ provider : Provider setup, standIn.plans = provider.plans → ∀ safeguard weights,
    let Alone service limits (keyed : Bool) := Serves (N := N) service limits (claims provider safeguard weights) (Served provider safeguard weights) simulator (keyedHidingError setup + (if keyed then 1 / 2 ^ 165 else 0) + 1 / 2 ^ 151)
    let Linked budget service limits (keyed : Bool) := Serves (N := N) service limits (claimsWithLinks provider safeguard weights) (ServedWithLinks provider safeguard weights budget) (linked budget)
      (keyedHidingErrorWithLinks setup + (if keyed then Lifetime.square / 2 ^ 195 else 0) + Lifetime.turns / 2 ^ 166)
    (∀ routine : Routine setup provider.plans safeguard weights, Alone (provider.onceService routine).handsBits provider.limits false ∧
      ∀ budget, provider.Renews budget → Linked budget (provider.onceServiceWithLinks routine budget).handsBitsInTurns provider.limitsWithLinks false) ∧
    ∀ count (routines : Fin (count + 1) → Routine setup provider.plans safeguard weights),
      ((∀ keys, Alone (provider.onceDrawn routines id keys).handsBits provider.limits keys.isSome) ∧
        ∀ back keys, Alone (provider.onceDrawn routines (fun service => Final.restored service.handsBits back) keys) { provider.limits with parts := 0 } keys.isSome) ∧
      ∀ budget, provider.Renews budget → (∀ keys, Linked budget (provider.onceDrawnWithLinks routines budget keys).handsBitsInTurns provider.limitsWithLinks keys.isSome) ∧
        ∀ back keys, Linked budget (Service.underRule endRule <| fromKeys keys <| drawnService fun i => putBack (provider.onceRenewing (routines i) budget).handsBitsInTurns (provider.bitsMarks (routines i) budget) back)
          { provider.limitsWithLinks with parts := 0 } keys.isSome :=
  ⟨_, _, fun P same s w => ⟨fun r => have k := Once.servesWithBits formed standIn P same s w r
      ⟨Carry.serves (k.1.mono (add_le_add le_self_add le_rfl)) tellsSetup carriesAlone anyFiles (sameCount same),
        fun b renews => Carry.serves (count := Lifetime.turns) ((k.2 b renews).mono (add_le_add le_self_add le_rfl)) tellsLinked carriesLinked anyFiles⟩,
    fun _ r => have k := Once.drawnServesWithBits formed standIn P same s w r
      ⟨⟨fun keys => Carry.serves (k.1 keys) tellsSetup carriesAlone anyFiles (sameCount same), fun back keys => have a := (Once.restoredWithBits formed standIn P same r).1 back keys
        ⟨Carries.completes carriesAlone a.1 anyFiles, hidesBy (a.2.mono' (add_right_comm ..).le) tellsSetup (sameCount same)⟩⟩,
      fun b renews => ⟨fun keys => Carry.serves (k.2 b renews keys) tellsLinked carriesLinked anyFiles, fun back keys => have a := Once.restoredWithLinksAndBits formed standIn P same r b renews back keys
        ⟨Carries.completes carriesLinked a.1 anyFiles, hidesBy (a.2.mono' (add_right_comm ..).le) tellsLinked⟩⟩⟩⟩⟩
/-- **With returns that calls order**, on one copy. -/
theorem servesWithReturns : ∃ simulator, ∀ provider : Provider setup, standIn.plans = provider.plans → ∀ safeguard weights count (routines : Fin (count + 1) → Routine setup provider.plans safeguard weights) keys,
    ServesWithReturns (N := N) (provider.onceDrawn routines (fun service => rolledBack service.handsBits) keys) provider.limits (claims provider safeguard weights) (Served provider safeguard weights) simulator
      (keyedHidingError setup + 1 / 2 ^ 151 + if keys.isSome then 1 / 2 ^ 165 else 0) :=
  ⟨_, fun P same _ _ _ r keys => Carry.servesWithReturns ((Once.restoredWithBits formed standIn P same r).2 keys) tellsSetup carriesAlone anyFiles (sameCount same) fun _ _ _ _ => rfl⟩
/-- **For sealed files.** Whatever makes the bytes within 2^32 queries. -/
theorem servesSealedFiles [Lifetime] (sealer : RandomizedOracleAlgorithm Seal) (few : sealer.QueryBound (2 ^ 32)) : ∃ simulator later, ∃ (linked : LinkBudget → _) (linkedLater : LinkBudget → _), ∀ provider : Provider setup, standIn.plans = provider.plans → ∀ safeguard weights,
    let Alone (service : Service ((keyedBatches setup.Places).also Seal)) more := let error := keyedHidingError setup + more + 1 / 2 ^ 151; let values := (claims provider safeguard weights).publishing _
      Serves (N := N) (Service.handsBits service) provider.limits values (UnderTheSeal (sealer.underRule endRule) (ServedUnder provider safeguard weights)) simulator error ∧
      HidesLaterBy (N := N) (Service.handsBits service) provider.limits values later (error + 1 / 2 ^ 192)
    let Linked budget (service : Service ((keyedTurns setup.Places).also Seal)) more := let error := keyedHidingErrorWithLinks setup + more + Lifetime.turns / 2 ^ 166; let values := (claimsWithLinks provider safeguard weights).publishing _
      Serves (N := N) (Service.handsBitsInTurns service) provider.limitsWithLinks values (UnderTheSeal (sealer.underRule endRule) (ServedWithLinksUnder provider safeguard weights budget)) (linked budget) error ∧
      HidesLaterBy (N := N) (Service.handsBitsInTurns service) provider.limitsWithLinks values (linkedLater budget) (error + 1 / 2 ^ 192)
    (∀ routine : Routine setup provider.plans safeguard weights, Alone ((provider.sealedOnceAlone sealer routine).underRule endRule) 0 ∧ ∀ budget, provider.Renews budget → Linked budget ((provider.sealedOnceRenewing sealer budget routine).underRule endRule) 0) ∧
    ∀ count (routines : Fin (count + 1) → Routine setup provider.plans safeguard weights),
      (∀ keys, Alone (Service.underRule endRule <| fromKeys keys <| drawnService fun i => provider.sealedOnceAlone sealer (routines i)) (if keys.isSome then 1 / 2 ^ 165 else 0)) ∧
      ∀ budget, provider.Renews budget → ∀ keys, Linked budget (Service.underRule endRule <| fromKeys keys <| drawnService fun i => provider.sealedOnceRenewing sealer budget (routines i)) (if keys.isSome then Lifetime.square / 2 ^ 195 else 0) :=
  ⟨_, _, _, _, fun P same s w => have k := Once.servesSealedFilesWithBits formed standIn P same s w sealer few; have l := Once.zeroKnowledgeLaterWithBitsForSealedFiles formed standIn P same (safeguard := s) (weights := w) sealer few
    ⟨fun r => ⟨⟨Carry.serves (k.1 r).1 tellsSetup carriesSealed anyFiles (sameCount same), laterAlone same ((add_zero (keyedHidingError setup)).symm ▸ l.1.1 r)⟩,
        fun b renews => ⟨Carry.serves (count := Lifetime.turns) ((k.1 r).2 b renews) tellsLinked carriesSealedLinked anyFiles, laterLinked ((add_zero (keyedHidingErrorWithLinks setup)).symm ▸ (l.2 b renews).1 r)⟩⟩,
      fun n r => ⟨fun keys => ⟨Carry.serves ((k.2 n r).1 keys) tellsSetup carriesSealed anyFiles (sameCount same), laterAlone same (l.1.2 n r keys)⟩,
        fun b renews keys => ⟨Carry.serves ((k.2 n r).2 b renews keys) tellsLinked carriesSealedLinked anyFiles, laterLinked ((l.2 b renews).2 n r keys)⟩⟩⟩⟩
/-- **Zero knowledge where requests are shown later.** -/
theorem hidesLater [Lifetime] : ∃ simulator, ∃ linked : LinkBudget → _, ∀ provider : Provider setup, standIn.plans = provider.plans → ∀ safeguard weights,
    (let Hides (service : Service (keyedBatches setup.Places)) error := HidesLaterBy (N := N) service.handsBits provider.limits (claims provider safeguard weights) simulator (error + 1 / 2 ^ 151 + 1 / 2 ^ 192);
      (∀ routine : Routine setup provider.plans safeguard weights, Hides (provider.onceService routine) (keyedHidingError setup)) ∧
      ∀ count (routines : Fin (count + 1) → Routine setup provider.plans safeguard weights) keys, Hides (provider.onceDrawn routines id keys) (keyedHidingError setup + if keys.isSome then 1 / 2 ^ 165 else 0)) ∧
    ∀ budget, provider.Renews budget →
      let Hides (service : Service (keyedTurns setup.Places)) error := HidesLaterBy (N := N) service.handsBitsInTurns provider.limitsWithLinks (claimsWithLinks provider safeguard weights) (linked budget) (error + Lifetime.turns / 2 ^ 166 + 1 / 2 ^ 192)
      (∀ routine : Routine setup provider.plans safeguard weights, Hides (provider.onceServiceWithLinks routine budget) (keyedHidingErrorWithLinks setup)) ∧
      ∀ count (routines : Fin (count + 1) → Routine setup provider.plans safeguard weights) keys, Hides (provider.onceDrawnWithLinks routines budget keys) (keyedHidingErrorWithLinks setup + if keys.isSome then Lifetime.square / 2 ^ 195 else 0) :=
  ⟨_, _, fun P same s w => have l := Once.zeroKnowledgeLaterWithBits formed standIn P same (safeguard := s) (weights := w)
    ⟨⟨fun r => laterAlone same (l.1.1 r), fun n r keys => laterAlone same (l.1.2 n r keys)⟩, fun b renews => ⟨fun r => laterLinked ((l.2 b renews).1 r), fun n r keys => laterLinked ((l.2 b renews).2 n r keys)⟩⟩⟩
/-- **With held work.** -/
theorem servesWithHeldWork [Lifetime] (W : Type) : ∃ simulator, ∃ linked : LinkBudget → _, ∀ provider : Provider setup, standIn.plans = provider.plans → ∀ safeguard weights count (routines : Fin (count + 1) → Routine setup provider.plans safeguard weights),
    ServesWithHeldWork (N := N) (W := W) (Served provider safeguard weights) () openingAt seatOf provider.limits (claims provider safeguard weights) simulator (fun c => provider.onceAlone (routines c)) (keyedHidingError setup) ∧
    ∀ budget, provider.Renews budget → ServesWithHeldWork (N := N) (W := W) (ServedWithLinks provider safeguard weights budget) () openingAt seatInTurn provider.limitsWithLinks (claimsWithLinks provider safeguard weights) (linked budget)
      (fun c => provider.onceRenewing (routines c) budget) (keyedHidingErrorWithLinks setup) :=
  ⟨_, _, fun P same _ _ _ r => have k := Once.withheldWithBits formed standIn P same r
    ⟨Carry.servesWithHeldWork tellsSetup k.1 carriesAlone (fun _ => unnamed) (sameCount same), fun b renews => Carry.servesWithHeldWork (most := Lifetime.turns) tellsLinked (k.2 b renews) carriesLinked fun _ => unnamed⟩⟩
/-- **Zero knowledge where all seals and tags are shown at the start.** -/
theorem hidesWithSealsShown [Lifetime] : ∃ simulator, ∃ linked : LinkBudget → _, ∀ provider : Provider setup, standIn.plans = provider.plans → ∀ safeguard weights (routine : Routine setup provider.plans safeguard weights),
    let seals := allSeals setup.indexing setup.outer.make
    HidesBy (N := N) (Service.handsBits (((provider.onceAlone routine).recast (.telling _ seals)).underRule endRule)) { provider.limits with queries := 2 ^ 64 - 2 ^ 49 } ((claims provider safeguard weights).publishing _) simulator (keyedHidingError setup + 1 / 2 ^ 151) ∧
    ∀ budget, provider.Renews budget → HidesBy (N := N) (Service.handsBitsInTurns (((provider.onceRenewing routine budget).recast (.telling _ seals)).underRule endRule)) { provider.limitsWithLinks with queries := 2 ^ 64 - 2 ^ 49 }
      ((claimsWithLinks provider safeguard weights).publishing _) (linked budget) (keyedHidingErrorWithLinks setup + Lifetime.turns / 2 ^ 166) :=
  ⟨_, _, fun P same _ _ r => have k := Once.zeroKnowledgeWithBits_sealsShown formed standIn P same r
    ⟨hidesBy k.1 tellsSetup (sameCount same), fun b renews => hidesBy (count := Lifetime.turns) (k.2 b renews) tellsLinked⟩⟩
/-- **With notes for requests without a proof**, on one copy. A note alone is rejected. -/
theorem servesWithNotes : ∃ simulator, ∀ provider : Provider setup, standIn.plans = provider.plans → ∀ safeguard weights (routine : Routine setup provider.plans safeguard weights),
    let service := ((provider.onceAlone routine).handsBits.recast (refusingWithBits setup.Places)).underRule endRule
    Completes service provider.limits (claims provider safeguard weights) N (ServedWithNotes (Served provider safeguard weights)) ∧
    (∀ hash commitment prompt output key sealed note, (setup.onceVerify commitment prompt output (key, sealed, { CodeToy.Argument.noFiles with client := note }, none, none)).evaluate hash = false) ∧
    HidesBy (N := N) service { provider.limits with queries := 2 ^ 64 - 2 ^ 15 } (claims provider safeguard weights) simulator (keyedHidingError setup + 1 / 2 ^ 151) :=
  ⟨_, fun P same _ _ r => have k := Once.notesWithBits formed standIn P same r
    ⟨withNotes carriesAlone k.1 anyFiles, (Once.notesForTheRefused formed standIn P same r).2.1, hidesBy k.2 tellsSetup (sameCount same) (perAskRecast _ _)⟩⟩
end
variable (N) [Lifetime] (formed : setup.FormedOnce) (provider : Provider setup)
include formed
/-- **Completeness where all scores are listed.** -/
theorem acceptsWhereAllListed (all : setup.ListsAll) (safeguard weights) (routine : Routine setup provider.plans safeguard weights) :
    Completes (provider.onceService routine).handsBits provider.limits (claims provider safeguard weights) N (AllAccepted provider safeguard weights fileOf fun places file => some (places, file)) ∧
    ∀ budget, provider.Renews budget → Completes (provider.onceServiceWithLinks routine budget).handsBitsInTurns provider.limitsWithLinks (claimsWithLinks provider safeguard weights) N (AllAccepted provider safeguard weights fileInTurn batchIn) :=
  let ⟨_, _, k⟩ := serves N formed provider; have k := (k provider rfl safeguard weights).1 routine
  ⟨fun h n c z v m => (k.1.1 h n c z v m).imp_right fun y => weaker y.2 fun _ _ _ _ t cool => t.1.accepts (Bits.Proof.allowed all cool),
    fun b renews h n c z v m => ((k.2 b renews).1 h n c z v m).imp_right fun y => weaker y.2 fun _ _ _ _ t cool => t.1.accepts (Bits.Proof.allowed all cool)⟩
/-- **At equal instances secrets look alike**, across providers and routines on the same plans. Nothing is declared, so a verifier without requests and later calls sees places and renewals. -/
theorem lookAlike (other : Provider setup) (alike : other.plans = provider.plans) (safeguard safeguard' weights weights') :
    let error (keyed : Bool) := keyedHidingErrorWithLinks setup + (if keyed then Lifetime.square / 2 ^ 195 else 0) + Lifetime.turns / 2 ^ 166
    let Linked (service service' : Service (keyedTurns setup.Places)) := Alike service.handsBitsInTurns service'.handsBitsInTurns provider.limitsWithLinks (claimsWithLinks provider safeguard weights) (claimsWithLinks other safeguard' weights') N
    (∀ (routine : Routine setup provider.plans safeguard weights) (routine' : Routine setup other.plans safeguard' weights'), let alone := keyedHidingError setup + 1 / 2 ^ 151
      Alike (provider.onceService routine).handsBits (other.onceService routine').handsBits provider.limits (claims provider safeguard weights) (claims other safeguard' weights') N (alone + alone) ∧
      ∀ budget, provider.Renews budget → Linked (provider.onceServiceWithLinks routine budget) (other.onceServiceWithLinks routine' budget) (error false + error false)) ∧
    ∀ count count' (routines : Fin (count + 1) → Routine setup provider.plans safeguard weights) (routines' : Fin (count' + 1) → Routine setup other.plans safeguard' weights') budget, provider.Renews budget →
      ∀ keys keys', Linked (provider.onceDrawnWithLinks routines budget keys) (other.onceDrawnWithLinks routines' budget keys') (error keys.isSome + error keys'.isSome) := by
  obtain ⟨_, _, k⟩ := serves N formed provider
  have a := k provider rfl safeguard weights; have b := k other alike.symm safeguard' weights'
  have e : other.limits = provider.limits := by rw [Provider.limits, Provider.limits, sameCount alike.symm]
  have r budget (y : provider.Renews budget) : other.Renews budget := by unfold Provider.Renews at y ⊢; rwa [alike]
  refine ⟨fun u v => ⟨?_, fun c y => ((a.1 u).2 c y).2.alike ((b.1 v).2 c (r c y)).2⟩, fun _ _ u v c y p q => (((a.2 _ u).2 c y).1 p).2.alike (((b.2 _ v).2 c (r c y)).1 q).2⟩
  have c := (b.1 v).1.2; rw [e] at c; have := (a.1 u).1.2.alike c
  simpa only [Bool.false_eq_true, if_false, add_zero] using this
/-- **The class of shapes.** The usual shapes are committed and differ (none under a pattern), and any two providers with fixed routines look alike. -/
theorem shapesLookAlike {depth dial} (isClass : setup.layout.lineup = .menu depth dial) (unfixed : setup.Unfixed 0) :
    Listed setup depth dial ∧ ∀ other : Provider setup, other.plans = provider.plans → ∀ safeguard safeguard' weights weights' (routine : Routine setup provider.plans safeguard weights) (routine' : Routine setup other.plans safeguard' weights'),
      (let error := keyedHidingError setup + 1 / 2 ^ 151;
        Alike (provider.onceService routine).handsBits (other.onceService routine').handsBits provider.limits (claims provider safeguard weights) (claims other safeguard' weights') N (error + error)) ∧
      ∀ budget, provider.Renews budget → let error := keyedHidingErrorWithLinks setup + Lifetime.turns / 2 ^ 166
        Alike (provider.onceServiceWithLinks routine budget).handsBitsInTurns (other.onceServiceWithLinks routine' budget).handsBitsInTurns provider.limitsWithLinks (claimsWithLinks provider safeguard weights) (claimsWithLinks other safeguard' weights') N (error + error) :=
  ⟨(Once.shapesLookAlikeWithBits formed provider isClass unfixed).1, fun other alike _ _ _ _ u v => by simpa only [Bool.false_eq_true, if_false, add_zero] using (lookAlike N formed provider other alike _ _ _ _).1 u v⟩
end OneSetup
end TwoParty
