-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/KeyedGOwnServes.lean: what the checks of KL/KeyedGOwnSteps say, and their completeness and zero knowledge from those of the argument below. -/
import KL.KeyedGOwnSteps
import KL.KeyedGRelay
import KL.KeyedOnceKitsSteps
noncomputable section
namespace KL.Keyed.Kits.Outers.Own.Proof
open FlashProve FlashProve.Compiler VerifiableInference Paths
open CommitAndProve (OracleAlgorithm prob)
open CommitAndProve.Preprocessing
open scoped ENNReal Classical
open Keyed.Proof Keyed.Proof.Sound
local notation "Det" => DeterministicOracleAlgorithm
variable {K : Kits} {Y : K.Outers} {provider : Y.Made → K.Provider} {Key : Type} {key : Key → Y.seals.Place × ℕ} {index : Det (Key → Paths.Indexed Y.Tag)} {h : Hash}
theorem eachGiven_iff {α} {files : K.Kit → Option α} {check} : Check.at h (eachGiven files check) = some () ↔ (∃ kit, (files kit).isSome) ∧ ∀ kit, ∀ x ∈ files kit, Check.at h (check kit x) = some () := by
  simp only [eachGiven, forAll, Check.at_bind, Check.at_guard, Option.bind_eq_some_iff, Option.ite_none_right_eq_some, at_forM, List.mem_finRange, forall_true_left]
  refine ⟨fun ⟨_, ⟨a, _⟩, b⟩ => ⟨a, fun kit x m => by have := b kit; rwa [m] at this⟩, fun ⟨a, b⟩ => ⟨(), ⟨a, trivial⟩, fun kit => ?_⟩⟩
  cases e : files kit; exacts [rfl, b kit _ e]
theorem only_iff {α} {kit : K.Kit} {x : α} {check} : Check.at h (eachGiven (only kit x) check) = some () ↔ Check.at h (check kit x) = some () := by
  refine eachGiven_iff.trans ⟨fun k => k.2 kit x (if_pos rfl), fun k => ⟨⟨kit, by rw [only, if_pos rfl]; rfl⟩, fun j y m => ?_⟩⟩
  obtain ⟨rfl, ⟨⟩⟩ := Option.ite_none_right_eq_some.1 m; exact k
theorem checkAt_iff {vk : VerifierKey Y} {c c' heads request proof} : Check.at h (checkAt vk c c' heads request proof) = some () ↔ let kit := vk.1.1.1.1; let model := (modelOf kit c proof.1.1).1; let safeguard := (safeguardOf kit c' proof.1.2).1
    (Check.at h (checkModelAt kit vk.2.1 c proof.1.1) = some () ∧ Check.at h (checkSafeguardAt kit vk.2.2 c' proof.1.2) = some ()) ∧
    Check.at h (Indexed.checkRequest (Y.outer kit).inner (K.part kit) (K.Fits kit) (vk.1.1.1.2, vk.1.2.1) vk.1.2.2 vk.1.1.2 (model.1, heads.elim model.2 (·.1)) (safeguard.1, heads.elim safeguard.2 (·.2)) request proof.2) = some () := by
  simp only [checkAt, Check.at_bind, Option.bind_eq_some_iff]
  exact ⟨fun ⟨_, a, _, b, c⟩ => ⟨⟨a, b⟩, c⟩, fun ⟨⟨a, b⟩, c⟩ => ⟨_, a, _, b, c⟩⟩
abbrev Links (K : Kits) : Type := (K.Kit → Option (Bytes × Bytes)) × (K.Kit → Bytes × Bytes)
def checkLinks (keys : Held K × Held K) (c c' : Digests) (link : Links K) : Check Unit := eachGiven link.1 fun kit heads =>
  Once.checkLinks (K.part kit) (keys.1 kit, keys.2 kit) (modelDigest c, []) (masterDigest c' (K.guardOf kit), []) heads (link.2 kit)
/-- What step 7 with links says. -/
def lastStep (h : Hash) (keys : Held K × Held K) (vk : VerifierKey Y) (c c' : Digests) : Option Request → Links K ⊕ (Option (Links K) × (Bytes × Bytes) × Keyed.Proof) → Bool
  | none, .inl link => (Check.at h (checkLinks keys c c' link)).isSome
  | some request, .inr (none, proof) => (Check.at h (checkAt vk c c' none request proof)).isSome
  | some request, .inr (some link, proof) => (Check.at h (checkLinks keys c c' link)).isSome && (Check.at h ((link.1 vk.1.1.1.1).elim failure fun heads => checkAt vk c c' (some heads) request proof)).isSome
  | _, _ => false
theorem run_verify (hash : Hash) (keys vk c c') : ∀ request proof, ((linking Y provider key index).argument.verify (keys, vk) c c' request proof).run hash =
    PMF.pure (lastStep (endRule.on hash) (fun kit => (keys.1.2 kit).1, fun kit => (keys.2.2 kit).1) vk c c' request proof)
  | none, .inl _ | some _, .inr (none, _) => run_decides ..
  | some _, .inr (some _, _) => by
    refine (CommitAndProve.run_bind ..).trans ((congrArg (PMF.bind · _) (run_decides ..)).trans ((PMF.pure_bind ..).trans ?_))
    exact (CommitAndProve.run_bind ..).trans ((congrArg (PMF.bind · _) (run_decides ..)).trans (PMF.pure_bind ..))
  | none, .inr _ | some _, .inl _ => rfl
theorem lastStep_iff {keys} {vk : VerifierKey Y} {c c' request link proof} : lastStep h keys vk c c' (some request) (.inr (link, proof)) = true ↔ let kit := vk.1.1.1.1
    (∀ l ∈ link, Check.at h (checkLinks keys c c' l) = some () ∧ (l.1 kit).isSome) ∧ Check.at h (checkAt vk c c' (link.bind (·.1 kit)) request proof) = some () := by
  obtain _ | l := link
  · exact isSome_unit.trans ⟨fun k => ⟨nofun, k⟩, And.right⟩
  simp only [lastStep, Bool.and_eq_true, isSome_unit, Option.mem_def, Option.some.injEq, forall_eq', Option.bind_some]
  cases l.1 vk.1.1.1.1
  · exact iff_of_false (fun k => by cases k.2) fun k => by cases k.1.2
  · exact ⟨fun k => ⟨⟨k.1, rfl⟩, k.2⟩, fun k => ⟨k.1.1, k.2⟩⟩
variable (Y provider key index) in
def allKeys (made : (Key → Paths.Indexed Y.Tag) × Y.Made) : (linking Y provider key index).argument.Keys :=
  Argument.Keys.withCommitKeys (A := argument Y provider key index) (keys Y provider key index ((Y.ahead provider key index).keys (Seals.Proof.keys Y.seals _ key index endRule made.1) (Y.keysOf made.2)))
theorem index_eq : (linking Y provider key index).argument.index = (Indexed.reading endRule (Once.both index Y.make)).bind fun made => .pure (some (allKeys Y provider key index made)) := by
  simp only [Linking.argument, argument, CommitKeys.argument, Seals.argumentBy, ahead, Once.both, Once.Proof.reading_bind, CommitAndProve.Preprocessing.Proof.bind_assoc, CommitAndProve.Preprocessing.Proof.pure_bind]; rfl
theorem index_run (f) : (linking Y provider key index).argument.index.run f = .pure (some (allKeys Y provider key index ((Once.both index Y.make).evaluate (endRule.on f)))) := by
  rw [index_eq]; erw [CommitAndProve.run_bind, Indexed.Proof.run_reading, PMF.pure_bind]; rfl
theorem below_run (f) : (Y.ahead provider key index).linking.argument.index.run f = .pure (some (Outers.Proof.allKeys Y provider key index ((Once.both index Y.make).evaluate (endRule.on f)))) := by
  rw [Outers.Proof.index_eq]; erw [CommitAndProve.run_bind, Indexed.Proof.run_reading, PMF.pure_bind]; rfl
theorem givesKeys (below : (Y.ahead provider key index).argument.GivesKeys) : (argument Y provider key index).GivesKeys := fun f =>
  (CommitAndProve.Preprocessing.Proof.PrCoins_map f _ (Option.map _) _).trans ((congrArg _ (Set.ext fun | none => ⟨fun _ => rfl, fun _ => rfl⟩ | some _ => ⟨nofun, nofun⟩)).trans (below f))
def given (l : Kits.Proof.Links K) : Links K := ((some <| l.1 ·), l.2)
variable (Y provider key index) in
def relays : Relays (Y.ahead provider key index).linking.argument (linking Y provider key index).argument where
  keys below := Argument.Keys.withCommitKeys (A := argument Y provider key index) (keys Y provider key index (CommitAndProve.Preprocessing.Proof.downKeys _ below))
  published p := (([(p.1.1 0).1], (some <| joined p.1.1 p.1.2 ·)), .ofFn fun master => (p.2.1 (K.keeper master)).1, (some <| joined p.2.1 p.2.2 ·))
  proof p name := Sum.map given (Prod.map (Option.map given) ((joined p.1.1 p.1.2 (key name).1.1, joined p.2.1 p.2.2 (key name).1.1), ·))
  state p s := (s.1.map given, (joined p.1.1 p.1.2, joined p.2.1 p.2.2), s.2)
theorem runs (f) : (relays Y provider key index).Runs f (Outers.Proof.allKeys Y provider key index ((Once.both index Y.make).evaluate (endRule.on f))) := by
  refine ⟨below_run f, index_run f, fun model guard => ?_, fun p s name request => ?_⟩
  · simp only [Argument.commits, Linking.argument, argument, CommitAndProve.run_bind, OracleAlgorithm.run, PMF.bind_bind, PMF.pure_bind, PMF.map_bind, PMF.pure_map]; rfl
  · cases request <;> simp only [Linking.argument, linking, argument, CommitAndProve.run_bind, OracleAlgorithm.run, PMF.bind_bind, PMF.pure_bind, PMF.map_bind, PMF.pure_map] <;> rfl
def simulates (S : (Y.ahead provider key index).linking.Simulator Unit) : (relays Y provider key index).Simulates S.linked (simulator Y provider key index S).linked where
  state p s := (s.1.map given, (joined p.1.1 p.1.2, joined p.2.1 p.2.2), s.2)
  start := by
    simp only [Linking.Simulator.linked, simulator, PMF.map_comp]
    exact congrArg (PMF.map · _) (funext fun | none => rfl | some _ => rfl)
  answer _ _ _ := by simp only [Linking.Simulator.linked, simulator, PMF.map_comp]; rfl
  prove _ _ x shown := by obtain ⟨_, _ | _⟩ := x <;> cases shown <;> simp only [Linking.Simulator.linked, simulator, PMF.map_comp] <;> rfl
variable {R : Relation Key K.Model K.Safeguards (Option Request) (Option Unit)} {budget}
theorem zeroKnowledge {S : (Y.ahead provider key index).linking.Simulator Unit} {ζ} (below : ZeroKnowledge R (Y.ahead provider key index).linking.argument budget S.linked ζ) :
    ZeroKnowledge R (linking Y provider key index).argument budget (simulator Y provider key index S).linked ζ := Relays.zeroKnowledge (fun f => ⟨_, runs f⟩) (simulates S) below
theorem master_ofFn (d : Fin K.guards → Commitment) : masterDigest (.ofFn d) = d := funext fun j => by
  rw [masterDigest, List.getD_eq_getElem?_getD, List.getElem?_ofFn, dif_pos j.2]; rfl
theorem cut_joined {n} {sealed : Sealed} {π c} (same : sealed.1 = c) (long : sealed.2.length = n) : cut n (c, sealed.2 ++ π) = (sealed, π) := by
  subst same; rw [cut, List.take_left' long, List.drop_left' long]
theorem completeness (keeps : ∀ master, K.guardOf (K.keeper master) = master) {α} (below : Completeness R (Y.ahead provider key index).linking.argument budget α) : Completeness R (linking Y provider key index).argument budget α := by
  refine Relays.completeness below fun f => ⟨_, runs f, fun model guard => ?_, fun p => ?_⟩
  · simp only [Argument.opens, Linking.argument, argument, CommitAndProve.run_bind, OracleAlgorithm.run, PMF.bind_bind, PMF.pure_bind, master_ofFn]
    refine congrArg _ (funext fun a => congrArg _ (funext fun b => congrArg _ (funext fun x => congrArg (PMF.bind · _) ?_)))
    simp only [CommitKeys.argument, Seals.argumentBy, Kits.argument, keeps]
  intro q keys a b
  replace a := Outers.Proof.model_iff.1 (CommitKeys.decides_iff.1 a); replace b := Outers.Proof.safeguards_iff.1 (CommitKeys.decides_iff.1 b)
  have e kit : modelOf kit q.1.1 (joined p.1.1 p.1.2 kit) = (p.1.1 kit, p.1.2 kit) := cut_joined (a kit).1 (Once.Proof.under_iff.1 (a kit).2).1.2
  have d kit : masterDigest q.2.1 (K.guardOf kit) = (p.2.1 kit).1 := (congrFun (master_ofFn _) _).trans (b kit).1.symm
  have e' kit : safeguardOf kit q.2.1 (joined p.2.1 p.2.2 kit) = (p.2.1 kit, p.2.2 kit) := cut_joined (d kit).symm (Once.Proof.under_iff.1 (b kit).2).1.2
  have u kit : Check.at (endRule.on f) (checkModelAt kit (keys.1.1.2 kit).1 q.1.1 (joined p.1.1 p.1.2 kit)) = some () := by rw [checkModelAt, e]; exact (a kit).2
  have v kit : Check.at (endRule.on f) (checkSafeguardAt kit (keys.1.2.2 kit).1 q.2.1 (joined p.2.1 p.2.2 kit)) = some () := by rw [checkSafeguardAt, e']; exact (b kit).2
  refine ⟨⟨CommitKeys.decides_iff.2 (eachGiven_iff.2 ⟨⟨0, rfl⟩, by rintro kit _ ⟨⟩; exact u kit⟩), CommitKeys.decides_iff.2 (eachGiven_iff.2 ⟨⟨0, rfl⟩, by rintro kit _ ⟨⟩; exact v kit⟩)⟩, fun name request π yes => ?_⟩
  replace yes := (Indexed.Proof.passes_iff (Outers.Proof.run_verify ..)).1 yes
  refine (Indexed.Proof.passes_iff (run_verify ..)).2 ?_
  have links {held l} (k : Check.at (endRule.on f) (Outers.checkLinks held p.1.1 p.2.1 (Prod.fst l) l.2) = some ()) : Check.at (endRule.on f) (checkLinks held q.1.1 q.2.1 (given l)) = some () :=
    eachGiven_iff.2 ⟨⟨0, rfl⟩, by
      rintro kit _ ⟨⟩; have := Outers.Proof.links_iff.1 k kit
      rw [d, show modelDigest q.1.1 = (p.1.1 kit).1 from (a kit).1.symm]; exact this⟩
  match request, π, yes with
  | none, .inl _, yes => exact isSome_unit.2 (links (isSome_unit.1 yes))
  | some _, .inr (link, _), yes =>
    obtain ⟨x, y⟩ := Outers.Proof.lastStep_iff.1 yes
    refine lastStep_iff.2 ⟨fun _ m => ?_, checkAt_iff.2 ⟨⟨u _, v _⟩, ?_⟩⟩
    · obtain ⟨l, z, rfl⟩ := Option.map_eq_some_iff.1 m; exact ⟨links (x l z), rfl⟩
    · erw [e, e']; cases link <;> exact y
end KL.Keyed.Kits.Outers.Own.Proof
