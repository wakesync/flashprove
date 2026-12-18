-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Blind.Steps
import Proofs.Under.Main

/-! At each hash function, the page's services show what the implementation's show behind its first step. -/

set_option maxRecDepth 20000
set_option maxHeartbeats 1000000
noncomputable section
open scoped ENNReal Classical
namespace Proofs.Under
open Statements Proofs.Prover Proofs.Witnesses Proofs.Framing Proofs.Keyed Proofs.Blind.Sharp
open Proofs.Wrapper (Couples)
open KL.Cards.Rooms (sideUnder renewalsUnder unruledUnder)
open FlashProve.Compiler (endRule)

variable {P : HolographicProtocol} {H : HonestProvers P} {secrets : P.Secrets} {Good : P.BatchLayout → Texts → Prop} {h : Hash}

section
variable {setup : KL.Final.Setup} {provider : KL.Final.Provider setup} {E : Step KL.Final.Seal} {y : E.Y} {μ : P.BatchLayout → setup.Places} {x : setup.kernel.Secrets}

abbrev oneService (provider : KL.Final.Provider setup) (E : Step KL.Final.Seal) (x : setup.kernel.Secrets) (y : E.Y) : VerifiableInference.Service (shownProofs setup.Places) :=
  (((namedProvers provider (E.bytes y)).service x).recast (oneAdds setup E y)).underRule endRule
abbrev oneTurns (provider : KL.Final.Provider setup) (E : Step KL.Final.Seal) (x : setup.kernel.Secrets) (budget : VerifiableInference.LinkBudget) (y : E.Y) : VerifiableInference.Service (shownTurns setup.Places) :=
  ((((namedProvers provider (E.bytes y)).linkingService (namedRenewals provider (E.bytes y)) x).within budget).recast (oneAddsLinked setup E y)).underRule endRule
abbrev oneAt (E : Step KL.Final.Seal) (y : E.Y) (μ : P.BatchLayout → setup.Places) (h : Hash) :=
  adding (P := P) (setup.sealingUnder (E.bytes y)) (setup.indexingUnder (E.bytes y)) (.refl _) μ (E.more y) (ruledHash h)

theorem one_couples {limits} (k : RealizesAt (T := oneTypes provider) H secrets Good x (oneAt E y μ h) (namedProvers provider (E.bytes y)).toStrategies (namedProvers provider (E.bytes y)).sample h)
    (suits : ∀ p l, limits.admits p l → Suits H secrets Good (setup.kernel.relation x.1 (μ p)) setup.kernel.slots p l) :
    ∃ R, Couples (H.service secrets) ((plainWrapper μ).service ((oneService provider E x y).grading (scoring H secrets.1))) limits h R :=
  couples_plain (T := oneTypes provider) (honest := namedProvers provider (E.bytes y)) (named := .refl _) (fun _ _ _ => rfl) k fun p l a _ => suits p l a

theorem one_couples_links {limits budget} (masked : Masked H secrets) (k : RealizesLinksAt (T := oneTypes provider) H secrets Good x (oneAt E y μ h) (namedProvers provider (E.bytes y)).toStrategies
      (namedProvers provider (E.bytes y)).sample (namedRenewals provider (E.bytes y)) h)
    (suits : ∀ p l, limits.admits (some p) l → Suits H secrets Good (setup.kernel.relation x.1 (μ p)) setup.kernel.slots p l) :
    ∃ R, Couples (H.renewingService budget secrets) ((linkWrapper μ).service ((oneTurns provider E x (srcBudget budget) y).grading (scoring H secrets.1))) limits h R :=
  couples_links (T := oneTypes provider) (honest := namedProvers provider (E.bytes y)) (named := .refl _) (fun _ _ _ => rfl) masked k budget fun p l a _ => suits p l a
end

variable {kinds : ℕ → Bool} {rooms : KL.Final.Rooms kinds} {staff : rooms.Staff} {E : Step rooms.Seal} {y : E.Y} {μ : P.BatchLayout → rooms.Places} {x : staff.troupe.Secrets}

abbrev roomsSide (staff : rooms.Staff) (b : rooms.Seal) := sideUnder staff.tagged staff.someTagged staff.blank (rooms.namesTagged b)
abbrev roomsLater (staff : rooms.Staff) (b : rooms.Seal) := renewalsUnder staff.tagged staff.links staff.someTagged staff.blank (rooms.namesTagged b)
def roomsProtocol (staff : rooms.Staff) (E : Step rooms.Seal) (y : E.Y) : staff.tagged.best.dressedTypes.Mode → FlashProve.Compiler.Protocol staff.tagged.best.dressedTypes.Weights rooms.Safeguard ℕ :=
  (staff.tagged.best.named (rooms.namesTagged (E.bytes y))).firstAt
abbrev roomsSides (staff : rooms.Staff) (E : Step rooms.Seal) (y : E.Y) : FlashProve.Compiler.Honest (T := staff.tagged.best.dressedTypes) (roomsProtocol staff E y)
  staff.tagged.best.Secrets (fun _ => staff.tagged.best.S.Reel staff.tagged.best.H × FlashProve.Compiler.Salts) ℕ := roomsSide staff (E.bytes y)
abbrev roomsLaters (staff : rooms.Staff) (E : Step rooms.Seal) (y : E.Y) : FlashProve.Compiler.LinkStrategies (T := staff.tagged.best.dressedTypes) (roomsProtocol staff E y)
  staff.tagged.best.Secrets (fun _ => staff.tagged.best.S.Reel staff.tagged.best.H × FlashProve.Compiler.Salts) := roomsLater staff (E.bytes y)
abbrev roomsService (staff : rooms.Staff) (E : Step rooms.Seal) (x : staff.troupe.Secrets) (y : E.Y) : VerifiableInference.Service (shownProofs rooms.Places) :=
  (((roomsSide staff (E.bytes y)).service x).recast (roomsAdds E y)).underRule endRule
abbrev roomsTurns (staff : rooms.Staff) (E : Step rooms.Seal) (x : staff.troupe.Secrets) (budget : VerifiableInference.LinkBudget) (y : E.Y) : VerifiableInference.Service (shownTurns rooms.Places) :=
  ((unruledUnder staff.tagged staff.links staff.someTagged staff.blank budget (rooms.namesTagged (E.bytes y)) x).recast (roomsAddsLinked E y)).underRule endRule
abbrev roomsAt (E : Step rooms.Seal) (y : E.Y) (μ : P.BatchLayout → rooms.Places) (h : Hash) :=
  adding (P := P) (rooms.sealingUnder (E.bytes y)) (rooms.indexingUnder (E.bytes y)) rooms.named μ (E.more y) (ruledHash h)

variable (k : RealizesLinksAt (T := staff.tagged.best.dressedTypes) H secrets Good x (roomsAt E y μ h) (roomsSide staff (E.bytes y)).toStrategies (roomsSide staff (E.bytes y)).sample
  (roomsLater staff (E.bytes y)) h)
include k

theorem rooms_couples {limits} (suits : ∀ p l, limits.admits p l → Suits H secrets Good (staff.provers.relation x (μ p)) (staff.troupe.best.firstAt (μ p)).slots p l) :
    ∃ R, Couples (H.service secrets) ((plainWrapper μ).service ((roomsService staff E x y).grading (scoring H secrets.1))) limits h R :=
  couples_plain (T := staff.tagged.best.dressedTypes) (honest := roomsSide staff (E.bytes y)) (named := rooms.named) (fun _ _ _ => rfl) k.realizes
    fun p l a _ => have k := suits p l a; ⟨k.1, k.2, k.3, k.4, k.5⟩

theorem rooms_couples_links {limits budget} (masked : Masked H secrets)
    (suits : ∀ p l, limits.admits (some p) l → Suits H secrets Good (staff.provers.relation x (μ p)) (staff.troupe.best.firstAt (μ p)).slots p l) :
    ∃ R, Couples (H.renewingService budget secrets) ((linkWrapper μ).service ((roomsTurns staff E x (srcBudget budget) y).grading (scoring H secrets.1))) limits h R :=
  couples_links (T := staff.tagged.best.dressedTypes) (honest := roomsSide staff (E.bytes y)) (named := rooms.named) (fun _ _ _ => rfl) masked k budget
    fun p l a _ => have k := suits p l a; ⟨k.1, k.2, k.3, k.4, k.5⟩

end Proofs.Under
