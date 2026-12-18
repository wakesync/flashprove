-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/SealedTroupe.lean: several programs on one copy under other frames and first bytes, which a first step makes. After KL/IndexTwoLink and CardsRoomsLink. -/
import KL.SealedSpun
import KL.CardsRoomsLink
noncomputable section
namespace KL
open FlashProve FlashProve.Compiler VerifiableInference Sealed
open scoped ENNReal NNRat Classical
variable {p : ℕ} [Big p] {I : Type}
theorem Pair.passes_named {S : Pair} (a b) (k : S.passes) : (S.named a b).passes :=
  have k := of_decide_eq_true k; have one (P : Programs) (x) : ({ P with bound := x } : Programs).accepts = P.accepts := rfl
  decide_eq_true ⟨Bool.rec ((one (S.side false) a).trans (k.1 false)) ((one (S.side true) b).trans (k.1 true)), k.2⟩
theorem Guarded.Firm.named {S : Guarded p} (k : S.Firm) (x) : (Spun.named S x).Firm := ⟨Pair.passes_named _ _ k.1, k.2, ⟨k.3.1⟩, k.4⟩
def Cast.named (C : Cast p I) (x : Names C.Mode) : Cast p I := ⟨Spun.named C.S { x with describe := C.S.describe }, fun i => { C.shift i with describe m := x.describe ⟨i, m⟩ }⟩
theorem Cast.at_named (C : Cast p I) (x i) : (C.named x).at i = Spun.named (C.at i) { x with describe m := x.describe ⟨i, m⟩ } := rfl
theorem Crew.Steady.named {C : Crew p I} {w b n g ε} (r : C.Steady w b n g ε) (x) {W t v} (model : W.model.branch = C.W.model.branch ∧ W.model.once = C.W.model.once) (safe : W.safe.branch = C.W.safe.branch ∧ W.safe.once = C.W.safe.once) :
    Crew.Steady ⟨C.toCast.named x, C.H, W, C.plans, t, v, C.seats⟩ w b n g ε := by
  have e (S : Guarded p) (y H) : (Spun.named S y).widest = S.widest ∧ (Spun.named S y).proverSizes = S.proverSizes ∧ (Spun.named S y).guess H = S.guess H := ⟨rfl, rfl, rfl⟩
  obtain ⟨c, t, u, v⟩ := r.base.2
  refine ⟨⟨r.base.1.named _, c, t, ⟨PairPlans.passes_named _ _ u.1, PairPlans.hopeful_named _ _ u.2, fun s => Pair.toils_named _ _ (u.3 s), ⟨fun y => ?_, fun y => ?_⟩, u.5⟩, v⟩, fun i => ?_, fun i => ?_, (e _ _ C.H).1.trans_le r.small.1, fun i => ?_⟩
  · rw [model.1, model.2]; exact ⟨(u.4.1 y).1, (u.4.1 y).2.1, nofun⟩
  · rw [safe.1, safe.2]; exact ⟨(u.4.2 y).1, (u.4.2 y).2.1, nofun⟩
  all_goals erw [Cast.at_named]
  · exact (r.each i).named _
  · obtain ⟨a, d, c, t, u, v⟩ := r.plans i
    have a := PairPlans.passes_named x.bound x.guardBound a; have d s := Pair.toils_named x.bound x.guardBound (d s); have u := PairPlans.hopeful_named x.bound x.guardBound u
    exact ⟨a, d, c, t, u, v⟩
  · rw [(e _ _ C.H).1, (e _ _ C.H).2.1, (e ..).2.2]; exact r.small.2 i
namespace Troupe
/-- The same programs under other bytes. -/
def named (C : Troupe p I) (x : Names C.Mode) : Troupe p I := { C with toCast := C.toCast.named x, W := C.W.named _ }
variable {C : Troupe p I} {w b n g ε} (x : Names C.Mode)
theorem room_named (i) : (C.named x).room i = Spun.named (C.room i) { x with describe m := x.describe ⟨i, m⟩ } := rfl
theorem same_named : (C.named x).Met = C.Met ∧ (C.named x).tells = C.tells := ⟨rfl, rfl⟩
theorem Steady.named (k : C.Steady w b n g ε) : (C.named x).Steady w b n g ε := ⟨fun s y => (k.1 s y).named x ⟨rfl, rfl⟩ ⟨rfl, rfl⟩, k.2⟩
theorem Steady.namedLink {L K} (k : (C.atLink L K).Steady w b n g ε) : ((C.named x).atLink L K).Steady w b n g ε := ⟨fun s y => (k.1 s y).named x ⟨rfl, rfl⟩ ⟨rfl, rfl⟩, k.2⟩
end Troupe
namespace Cards.Rooms
variable (C : Troupe HashCore.F128.p128 I) (J : PairLinks) (first : C.Mode) (blank : C.Secrets) (budget : LinkBudget) (x : Names C.Mode)
abbrev face : Interface := (proofsOnly C.Mode (List ProofFiles) ℕ).withLinks (List ProofFiles)
abbrev sideUnder := (C.best.named x).dressed first blank (fun _ => True) (2 ^ 26)
abbrev renewalsUnder := (C.best.named x).later J first blank (fun _ => True) (2 ^ 26)
/-- unruled and linkingSimulator under other bytes; the simulator starts from a table. -/
def unruledUnder (y : C.Secrets) : Service (face C) := ((sideUnder C first blank x).linkingService (renewalsUnder C J first blank x) y).within budget
def simulatorUnder (table : VerifiableInference.Table) : ServiceSimulator (face C) (Option (List Bool × List ℕ)) (Option (List ℕ)) := ((sideUnder C first blank x).linkingSimulator (renewalsUnder C J first blank x) table).within budget
variable {C J blank budget} {K most} (r : C.best.Steady (2 ^ 24) most (2 ^ 24) (1 / 2 ^ 381) (1 / 2 ^ 180)) (r' : (C.best.atLink J K).Steady (2 ^ 24) most (2 ^ 24) (1 / 2 ^ 381) (1 / 2 ^ 180)) (turns queries bitChecks : ℕ) (y : C.Secrets)
include r r'
theorem servesUnder : HoldsInEveryRun ((unruledUnder C J first blank budget x y).underRule endRule) (Limits.withLinks ⟨C.Fits y, turns, queries, bitChecks⟩)
    fun hash => (C.best.named x).Shows J first blank (fun _ => True) (2 ^ 26) y budget (endRule.on hash) :=
  Compiler.Proof.underRule_of_found (Troupe.Steady.servesFound (C := C.best.named x) first blank _ (r.named (C := C.best) x) (r'.namedLink (C := C.best) x) y budget ⟨C.Fits y, turns, queries, bitChecks⟩
    fun _ _ k => (congrFun₃ (Troupe.same_named (C := C.best) x).1 ..).mpr k.met) fun _ _ _ => id
end Cards.Rooms
end KL
