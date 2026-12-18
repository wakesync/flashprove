-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/PickedKitsFalls.lean: kits under commit keys fall to games on digests. After KL/PickedAhead and KL/KeyedOnceKitsGame. -/
import KL.PickedKitsServes
noncomputable section
namespace KL.Picked
open FlashProve FlashProve.Compiler VerifiableInference Paths Counted KL.Keyed
open CommitAndProve CommitAndProve.Preprocessing
open Keyed.Proof.Sound Keyed.Indexed.Proof Keyed.Kits.Outers Keyed.Kits.Outers.Proof
open Keyed.Once.Proof (loneFile)
open scoped ENNReal Classical
local notation "Det" => DeterministicOracleAlgorithm
section
variable {K : Keyed.Kits} {Y : K.Outers} {provider : Y.Made → K.Provider} {Key : Type} {key : Key → Y.seals.Place × ℕ} {index : Det (Key → Paths.Indexed Y.Tag)} {model safeguards inner count}
theorem index_kits : (Y.ahead provider key index).argument.index = (Indexed.reading endRule (Once.both index Y.make)).bind fun made =>
    .pure (some ((Y.ahead provider key index).keys (Keyed.Kits.Seals.Proof.keys Y.seals _ key index endRule made.1) (Y.keysOf made.2))) := by
  simp only [CommitKeys.argument, Keyed.Kits.Seals.argumentBy, Keyed.Kits.Outers.ahead, Once.both, Once.Proof.reading_bind, Preprocessing.Proof.bind_assoc, Preprocessing.Proof.pure_bind]; rfl
/-- The message goes to a kit at which nothing is extracted, if there is one, and else to the kit of the key. -/
theorem fallsKits {e e' takes X W W' most loud all} {Ok : Hash → Prop} {Bad Other Other'} (joins : K.Joins e e' model safeguards) (has : ∀ kit, (K.modes kit).safeguard = some (K.part kit)) (honest : Y.Honest takes)
    (taken : ∀ hash name, let made := index.evaluate hash name; Check.at hash ((Y.outer (key name).1.1).inner.take ((key name).1.2, made.tag) made.sealed) = some ()) (pays : Pays (Indexed.reading endRule (Once.both index Y.make)) loud all) (few : K.guards + 1 ≤ most)
    {Valid : ∀ kit, Y.Mode kit → K.Weights kit → List Token → List Token → Prop} {IsVerdict : ∀ kit, Y.Mode kit → K.Weights kit → K.Safeguard kit → List Token → List Token → ℕ → Prop} {Admits}
    (wrap : ∀ kit, Commitment × Commitment → _ → Option X)
    (wins : ∀ h, Ok h → ∀ kit told c log m, c.1 ∈ told ∧ c.2 ∈ told → (Y.outer kit).Wrong (takes kit) (K.part kit) (e kit) (e' kit) (Valid kit) (IsVerdict kit) (endRule.on h) c log m → ∃ y ∈ wrap kit c m, Bad h told log y)
    (open₁ : _ → _ → Option W) (other : ∀ h, Ok h → ∀ told log w r, let c := ((K.modes 0).model.commit (K.modes 0).randomString w r).evaluate (endRule.on h); c ∈ told → e 0 c log ≠ some w → ∃ y ∈ open₁ w r, Other h told log y)
    (open₂ : ∀ kit, _ → _ → Option W') (other' : ∀ h, Ok h → ∀ kit told log s r, let c := ((K.part kit).commit (K.modes kit).randomString s r).evaluate (endRule.on h); c ∈ told → e' kit c log ≠ some s → ∃ y ∈ open₂ kit s r, Other' h told log y) :
    Falls (madeKits Y provider key index model safeguards inner count) (relation key (fun m w => Valid m.1 m.2 (K.weights w m.1)) (fun m w s => IsVerdict m.1 m.2 (K.weights w m.1) (K.safeguard s m.1)) Admits) most loud all Ok Bad Other Other' := by
  have made {hash x} (m : x ∈ ((Indexed.reading endRule (Once.both index Y.make)).run hash).support) : x = (index.evaluate (endRule.on hash), fun kit => (Y.outer kit).make.evaluate (endRule.on hash)) := by
    rwa [run_reading, PMF.mem_support_pure_iff, Once.Proof.both_eq, make_eq] at m
  have sure {hash} {a : OracleAlgorithm 256 Bool} {b} (e : a.run hash = .pure b) (m : true ∈ (a.run hash).support) : b = true := by rw [e, PMF.mem_support_pure_iff] at m; exact m.symm
  let name (c c' : K.Kit → Keyed.Sealed) : List Commitment := (c 0).1 :: List.ofFn fun j => (c' (K.keeper j)).1
  let pair (c c' : K.Kit → Keyed.Sealed) (kit : K.Kit) : Commitment × Commitment := ((c 0).1, (c' (K.leader kit)).1)
  have among c c' kit : (pair c c' kit).1 ∈ name c c' ∧ (pair c c' kit).2 ∈ name c c' := ⟨.head _, .tail _ (List.mem_ofFn.2 ⟨_, rfl⟩)⟩
  let one (m : Y.Made) (c c' : K.Kit → Keyed.Sealed) (log : QueryLog) (π : K.Kit → Bytes) := let kit := Classical.epsilon fun kit => e kit (c 0).1 log = none; wrap kit (pair c c' kit) (.inl (m kit, some ((c kit).2 ++ π kit), none))
  let two (m : Y.Made) (c c' : K.Kit → Keyed.Sealed) (log : QueryLog) (π : K.Kit → Bytes) := let kit := Classical.epsilon fun kit => e' kit (c' (K.leader kit)).1 log = none; wrap kit (pair c c' kit) (.inl (m kit, none, some ((c' kit).2 ++ π kit)))
  have first hash (ok : Ok hash) c c' log π : let m kit := (Y.outer kit).make.evaluate (endRule.on hash)
      Check.at (endRule.on hash) (checkModel (fun kit => ((Y.keysOf m).1 kit).1) c π) = some () → (∃ kit, e kit (c 0).1 log = none) → ∃ y ∈ one m c c' log π, Bad hash (name c c') log y := fun yes no => by
    have k := model_iff.1 yes (Classical.epsilon fun kit => e kit (c 0).1 log = none); have u := loneFile k.2; rw [k.1] at u
    exact wins hash ok _ _ _ log _ (among ..) ⟨⟨(honest ..).2, u, rfl⟩, fun v => (Option.isSome_iff_ne_none.1 (v.1 rfl)) (Classical.epsilon_spec no)⟩
  have second hash (ok : Ok hash) c c' log π : let m kit := (Y.outer kit).make.evaluate (endRule.on hash)
      Check.at (endRule.on hash) (checkSafeguards (fun kit => ((Y.keysOf m).2 kit).1) c' π) = some () → (∃ kit, e' kit (c' (K.leader kit)).1 log = none) → ∃ y ∈ two m c c' log π, Bad hash (name c c') log y := fun yes no => by
    have k := safeguards_iff.1 yes (Classical.epsilon fun kit => e' kit (c' (K.leader kit)).1 log = none); have u := loneFile k.2; rw [k.1] at u
    exact wins hash ok _ _ _ log _ (among ..) ⟨⟨(honest ..).2, rfl, u⟩, fun v => (Option.isSome_iff_ne_none.1 (v.2 rfl)) (Classical.epsilon_spec no)⟩
  let master (c' : K.Kit → Keyed.Sealed) (log : QueryLog) (s : K.Safeguards) := @Classical.epsilon _ ⟨K.guardOf 0⟩ fun j => e' _ (c' (K.keeper j)).1 log ≠ some (K.safeguard s (K.keeper j))
  refine ⟨_, _, _, index_kits, pays, name, fun _ _ => le_of_eq_of_le (congrArg (· + 1) List.length_ofFn) few, ⟨⟨fun m => one m.2, ?_⟩, fun m => two m.2, ?_⟩,
    ⟨⟨fun _ _ _ _ x => open₁ (K.weights x.1 0) x.2, ?_⟩, fun _ _ c' log x => open₂ _ (K.safeguard x.1 _) (x.2 (master c' log x.1)), ?_⟩,
    fun m c c' log (x : Key × ((K.Kit → Bytes) × (K.Kit → Bytes)) × Option Request × (Keyed.Kits.Proof.Links K ⊕ (Option (Keyed.Kits.Proof.Links K) × Keyed.Proof))) =>
      if ∃ kit, e kit (c 0).1 log = none then one m.2 c c' log x.2.1.1 else if ∃ kit, e' kit (c' (K.leader kit)).1 log = none then two m.2 c c' log x.2.1.2 else
      let kit := (key x.1).1.1; let own := m.1 x.1; let r := x.2.2.1.getD ⟨[], [], none⟩; let π := Keyed.Proof.Sound.given (Keyed.Kits.Proof.narrow kit x.2.2.2)
      wrap kit (pair c c' kit) (.inr ((key x.1).2 :: r.words, r.reply, (((key x.1).1.2, own.tag), (Y.outer kit).pack (key x.1).1.2 own.sealed (m.2 kit), whole (c kit, x.2.1.1 kit) (c' kit, x.2.1.2 kit) π.2, linkFiles π.1), π.2.evidence)), ?_⟩ <;>
    rintro hash ok _ m _ ⟨⟩ cm cm' log x yes no <;> obtain rfl := made m
  · refine first hash ok cm cm' log x (isSome_unit.1 (sure (run_decides ..) yes)) (not_forall_not.1 fun all => ?_)
    obtain ⟨w, u, -⟩ := joins.allWeights _ _ all; cases u.symm.trans no
  · refine second hash ok cm cm' log x (isSome_unit.1 (sure (run_decides ..) yes)) (not_forall_not.1 fun all => ?_)
    obtain ⟨w, u, -⟩ := joins.allSafeguards (fun j => (cm' (K.keeper j)).1) _ all; cases u.symm.trans no
  · replace yes := sure (run_decides ..) yes
    simp only [isSome_unit, Check.at_bind, Check.at_liftM, Option.bind_some, Check.at_guard, Option.ite_none_right_eq_some] at yes
    have k := other hash ok (name cm cm') log (K.weights x.1 0) x.2; dsimp only at k; rw [yes.1] at k
    exact k (.head _) fun m => no (joins.oneModel _ _ _ m)
  · have yes := Keyed.Proof.at_forM.1 (isSome_unit.1 (sure (run_decides ..) yes)) (master cm' log x.1) (List.mem_finRange _)
    simp only [Check.at_bind, Check.at_liftM, Option.bind_some, Check.at_guard, Option.ite_none_right_eq_some] at yes
    have k := other' hash ok _ (name cm cm') log (K.safeguard x.1 _) (x.2 (master cm' log x.1)); dsimp only at k; rw [yes.1] at k
    exact k (.tail _ (List.mem_ofFn.2 ⟨_, rfl⟩)) (Classical.epsilon_spec (not_forall.1 (mt (joins.oneSafeguards (fun j => (cm' (K.keeper j)).1) _ _) no)))
  obtain ⟨name', ⟨π, π'⟩, request, proof⟩ := x
  replace yes := sure (run_acceptsAll hash (run_decides ..) (run_decides ..) (Keyed.Kits.Outers.Proof.run_verify ..)) yes
  simp only [Bool.and_eq_true, isSome_unit] at yes
  obtain ⟨⟨once, once'⟩, last⟩ := yes
  dsimp only
  split; · exact first hash ok cm cm' log π once ‹_›
  split; · exact second hash ok cm cm' log π' once' ‹_›
  rename_i a b
  obtain ⟨w, u, all⟩ := joins.allWeights (cm 0).1 log fun kit no => a ⟨kit, no⟩
  obtain ⟨s, v, all'⟩ := joins.allSafeguards (fun j => (cm' (K.keeper j)).1) log fun kit no => b ⟨kit, no⟩
  rcases request with _ | r; · exact (no ⟨w, u, s, v, nofun⟩).elim
  let kit := (key name').1.1
  have c := model_iff.1 once kit; have c' := safeguards_iff.1 once' kit
  obtain _ | ⟨link, z⟩ := proof; · cases last
  obtain ⟨linked, last⟩ := (Once.Proof.lastStep_iff (link := link.map fun l => (l.1 kit, l.2 kit)) (proof := z)).1 (Keyed.Kits.Outers.Proof.lastStep_at last)
  refine wins hash ok kit _ _ log _ (among ..) ?_
  have k := Once.Proof.wrong_of (Y := Y.outer kit) (key := fun _ : Unit => ((key name').1.2, (key name').2)) (name := ()) (Admits := fun _ _ => True) (takes := takes kit) (model := e kit) (safeguard := e' kit) (Valid := Valid kit) (IsVerdict := IsVerdict kit) (log := log)
    (has kit) ((honest _ kit).1.own (_, _) _ (taken _ name')) (taken _ name') ⟨c.2, c'.2⟩ linked last fun ⟨w', a', s', b', k⟩ => by
      rw [c.1, all] at a'; rw [c'.1] at b'; cases a'; cases b'.symm.trans (all' kit)
      exact no ⟨w, u, s, v, by rintro _ ⟨⟩; exact k⟩
  rw [show pair cm cm' kit = ((cm kit).1, (cm' kit).1) from Prod.ext c.1.symm c'.1.symm]; exact k
end
end KL.Picked
