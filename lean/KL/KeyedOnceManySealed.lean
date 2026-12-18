-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/KeyedOnceManySealed.lean: the single theorem for one copy of the weights under several safeguards, with a key for each commitment. Inputs, planner, rules and relation are those of KL/KeyedManyTop. -/
import KL.KeyedOnceManyHides
import KL.KeyedOnceKitsGame
set_option linter.unusedSectionVars false
set_option maxRecDepth 4000
noncomputable section
namespace KL.Keyed.OneCopy.Once
open KL.Klv KL.Final KL.Final.Sets KL.Paths FlashProve FlashProve.Compiler VerifiableInference CommitAndProve.Preprocessing Counted
open Sealed (tagged untagged taggedRelation)
open scoped ENNReal Classical
variable {last : ℕ} {kinds : Fin (last + 1) → ℕ → Bool} {sets : ∀ kit, Final.Rooms (kinds kit)} (keeper : Keeper sets) (formed : AllFormedOnce sets) {Key : Type} (key : Key → Places sets × ℕ)
/-- The indexer makes one index for each room of each kit, and those of each kit's commit proofs. -/
def named (budget : LinkBudget) (turns : ℕ) : Named 256 Key (Weights sets) (Safeguards sets) Request Unit :=
  Many.Once.named (outers sets) (provider keeper formed) key (Sealed.index keeper key) (Sets.extractor sets) (safeguardsExtractor sets) (inner keeper budget) turns
set_option exponentiation.threshold 300 in
theorem Proof.small {turns links : ℕ} (few : turns + 8 * links ≤ 2 ^ 18) : Sets.linkedError turns links + (2 ^ 64 + turns * 2 ^ 50 + 2 ^ 56 + 2 ^ 48 : ℕ) * ((turns * 2 ^ 24 : ℕ) * (1 / 256 ^ 32)) + 1 / 2 ^ 143 + 1 / 2 ^ 250 + 1 / 2 ^ 250 + 1 / 2 ^ 250 ≤
    1 / 2 ^ 128 + 1 / 2 ^ 144 := by
  have fewer : turns ≤ 2 ^ 18 := by omega
  unfold Sets.linkedError; grw [few, fewer]
  rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness)]
  simp (disch := finiteness) only [ENNReal.toReal_add, ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.toReal_pow, ENNReal.toReal_ofNat, ENNReal.toReal_one, ENNReal.toReal_natCast]
  norm_num
set_option maxHeartbeats 800000 in
/-- **All four, with a key for each commitment.** -/
theorem secure [Lifetime] (rooms : ∑ kit, ((sets kit).last + 1) ≤ 32) (kept : Kept sets) {N links turns} (renews : keeper.Renews ⟨links, N⟩) (few : N ≤ turns ∧ turns + 8 * links ≤ 2 ^ 18) : let ε a b := indexedError (a + b)
    (named keeper formed key ⟨links, N⟩ turns).Secure (relation keeper key) N links turns 0 ε ε fun queries => if queries ≤ 2 ^ 64 then 1 / 2 ^ 128 + 1 / 2 ^ 144 else 1 := by
  let J := OneCopy.Proof.beside keeper; let P := provider keeper formed; let Y := outers sets; let I := Sealed.index keeper key; let room name : Σ kit, (J.sets kit).Room := ⟨(key name).1.1, (key name).1.2.1⟩
  have each := Sets.Proof.each formed; have once : J.FormedOnce := formed.2.1; have kits := Beside.fewKits (J := J) rooms; have guards : J.guards ≤ 16 := renews.1
  have short := Beside.index_counted (J := J) each room rooms
  have same (name : Key) (tag : Tag) : (taggedRelation keeper (Y.seals.names key)).holds (name, tag) = (relation keeper key).holds name ∧ (taggedRelation keeper (Y.seals.names key)).takes (name, tag) = (relation keeper key).takes name := ⟨rfl, rfl⟩
  have indexed h name := Beside.index_honest (J := J) each room h name (key name).1.2.2
  have honest : Y.Honest (Beside.onceTakes J) := Beside.onceHonest once
  have j : (tagged sets).Joins (sets · |>.extractor) (sets · |>.safeguardExtractor) (Sets.extractor sets) (safeguardsExtractor sets) := have k := OneCopy.Proof.joins keeper.one.one.toOneFrame; ⟨k.1, k.2, k.3, k.4⟩
  have game : Y.GameAt (Beside.onceTakes J) (sets · |>.extractor) (sets · |>.safeguardExtractor) (fun kit m w => ((sets kit).setup m.1.1.1).ValidOutput (Rooms.Weights.at w m.1.1.1))
      (fun kit m w s => ((sets kit).setup m.1.1.1).IsVerdict (Rooms.Weights.at w m.1.1.1) (Rooms.Safeguard.at s m.1.1.1)) (tagged sets).under ((Keyed.Once.both I Y.make).underRule endRule) indexedError := by
    have k := Beside.sealedGameOnce (J := J) rooms formed room guards kept
    have e : (Beside.outers J).answer (Beside.onceTakes J) = Y.answer (Beside.onceTakes J) := funext₃ fun _ _ x => by obtain ⟨_, _, _⟩ | _ := x <;> rfl
    unfold Kits.Outers.GameAt at k ⊢; rw [e] at k; exact k
  have bound : (tagged sets).Opened (sets · |>.extractor) (sets · |>.safeguardExtractor) (I.underRule endRule) fun q => collisionErrorAt (10 + (J.guards - 7)) (2 ^ 54 + q + 2 ^ 48) + 1 / 2 ^ 250 := by
    have k := (Keyed.Beside.Proof.indexing (J := J) rooms formed.1 room).1
    have o := Beside.opened (J := J) k.1
    rw [show I.underRule endRule = _ from k.2]; unfold Kits.Opened; exact o
  have complete := Many.Once.completeness (Y := Y) (key := key) (index := I) (links := links) (N := N) (turns := turns) same (fun _ => rfl) (fun h kit => (honest h kit).1) ⟨short.1, Beside.held_few (J := J) once⟩ indexed
    (fun _ => Proof.opens keeper formed _) fun h => Proof.complete keeper formed _ h _
  have pastes (made : Y.Made) kit := let A := (sets kit).setup 0; let c := Final.Proof.checked A.accepted
    Keyed.Once.Proof.fewPastesBy (x := A.kernel.ownNames) (n := (sets kit).fronts 0) (made kit) c.1.passes c.2.1 ((formed.2.1 kit).2 0).1.2.1
  have remade kit := (Keyed.Once.Proof.fewOnce ((formed.2.1 kit).2 0).1.2.1 ((sets kit).setup 0).onceFrame).1
  have wide : (last + 1) * 2 ^ 49 ≤ 2 ^ 54 := by have := renews.1; omega
  refine Many.Once.secure (Y := Y) (provider := P) (key := key) (index := I) (other := fun _ => P.idle) (ε := indexedError) same few.1 ⟨Beside.make_few (J := J) once kits, Beside.make_plain (J := J) once⟩ short j bound
    (fun q => (Keyed.Beside.Proof.collide (J := J) (k := 1) guards (q := q) (n := 2 ^ 54 + (q + 2 ^ 47) + 2 ^ 48) (m := q + 2 ^ 55) (by omega)).trans_eq (by rw [Nat.cast_one, one_mul, indexedError]))
    (Proof.hidden keeper formed _ (q := 2 ^ 64 + turns * 2 ^ 50 + 2 ^ 56) renews ⟨by omega, by omega, by omega⟩) (fun q le => ?_)
    (fun made => ⟨fun c π => (Each.few (c := 2 ^ 49) fun kit => FewAlg.bind (remade kit) (fun y _ => ((pastes made kit y).1 (c kit) (π kit)).mono (fun _ => id) (by norm_num)) (by norm_num)).mono (fun _ => id) wide,
      fun c π => (Each.few (c := 2 ^ 49) fun kit => FewAlg.bind (remade kit) (fun y _ => ((pastes made kit y).2 (c kit) (π kit)).mono (fun _ => id) (by norm_num)) (by norm_num)).mono (fun _ => id) wide⟩) complete
    (Kits.Outers.soundness j honest game (fun _ => rfl) (Holds := Valid sets) (Tells := IsVerdict sets) (Admits := Admits keeper) (fun _ _ _ _ _ => id) (fun _ _ _ _ _ _ _ => id) fun h name => (indexed h name).taken)
    (Kits.Outers.members j honest game)
  have : turns * (4 + (2 ^ 49 + 4 + 2 ^ 47)) ≤ turns * 2 ^ 50 := Nat.mul_le_mul_left _ (by norm_num)
  rw [if_pos (add_le_add (add_le_add (add_le_add le le_rfl) this) le_rfl |>.trans (by omega))]
  exact Proof.small few.2
end KL.Keyed.OneCopy.Once
namespace KL.Keyed.Once.ManySafeguards
open KL.Klv KL.Final FlashProve FlashProve.Compiler VerifiableInference
open CommitAndProve.Preprocessing (Named Scheme)
open Keyed.ManySafeguards (Planner PublicParameters claims)
open scoped ENNReal Classical
variable [Lifetime]
/-- **The indexer's check**: that of KL/KeyedManyTop, the form that keys ask of batch and one-time programs, and up to 32 rooms in all. -/
structure Passes (pp : PublicParameters) : Prop extends pp.Passes where
  formed : Sets.AllFormedOnce each.sets
  rooms : ∑ kit, ((pp.kit kit).last + 1) ≤ 32
def named (rule : Keyed.ManySafeguards.Rule) (pp : PublicParameters) : Named 256 pp.Key pp.Model pp.Safeguards Request Unit :=
  .ifPasses (Passes pp) fun passes => OneCopy.Once.named (rule pp passes.toPasses).1 passes.formed pp.key ⟨pp.par.links, pp.par.requests⟩ pp.par.turns
/-- **The scheme**, for any planner and any rule. -/
def scheme (planner : Planner) (rule : Keyed.ManySafeguards.Rule) : Scheme.WithLinks 256 claims := Named.scheme planner.derive (named rule) SeveralKits.Par.requests SeveralKits.Par.links SeveralKits.Par.turns
/-- **The single theorem with a key for each commitment**, for one copy under several safeguards. No verifier holds an index. Weaker form: the simulator reads the rule's tables. -/
theorem isPreprocessingArgument (planner : Planner) (rule : Keyed.ManySafeguards.Rule) :
    (scheme planner rule).IsSecure (fun spec par => Passes (planner.derive spec par)) (fun pp => (named rule pp).extractor) (fun pp => (named rule pp).simulator) 0
      (fun a b => indexedError (a + b)) (fun a b => indexedError (a + b)) fun queries => if queries ≤ 2 ^ 64 then 1 / 2 ^ 128 + 1 / 2 ^ 144 else 1 :=
  Named.scheme_isSecure (fun _ _ => Named.ifPasses_secure fun passes => by
      have k := OneCopy.Once.secure (rule _ passes.toPasses).1 passes.formed (PublicParameters.key _) passes.rooms passes.kept (rule _ passes.toPasses).2.2 passes.turns
      rw [← Keyed.ManySafeguards.Proof.relation_eq passes.toPasses] at k; exact k) fun _ _ passes =>
    ⟨(Named.ifPasses_givesKeys fun _ => Keyed.Many.Once.givesKeys).2 passes, ⟨(⟨0, (passes.each 0).first⟩, 0)⟩, (passes.each 0).requests.1⟩
end KL.Keyed.Once.ManySafeguards
