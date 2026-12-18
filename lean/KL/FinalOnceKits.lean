-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalOnceKits.lean: statements 4 and 5 for kits on common masters, under keys for the batches and for the one-time files, for files as they are and for sealed ones. After KL/FinalKeyedKitsRoutine and KL/FinalKeyedKitsSealed. -/
import KL.OnceKits
import KL.OnceAsRun
noncomputable section
namespace KL.Final.Beside
open KL.Klv KL.Bridge KL.Cards KL.Paths FlashProve FlashProve.Compiler VerifiableInference
open scoped ENNReal Classical
variable (J : Beside)
/-- Batches and one-time programs of all kits have the form that keys ask. -/
def FormedOnce : Prop := ∀ kit, (J.sets kit).FormedOnce
abbrev Made : Type := Fin (J.last + 1) → KL.Stamps
/-- The bytes that the files hold. -/
def own : J.Seal := ⟨fun kit => (J.sets kit).own, fun kit => ⟨congrArg (·.2.2.2) (J.alike kit).1, congrArg (·.2.2.2) (J.alike kit).2.1⟩⟩
/-- **The first step** makes the indexes of each kit's one-time programs. -/
def making : DeterministicOracleAlgorithm J.Made := .each fun kit => (J.sets kit).outer.make
def ownStamps (made : J.Made) : J.Stamps := fun kit => (J.sets kit).outer.stamp (made kit)
/-- The indexers' hashes lie ahead of all copies. -/
def onceError [Lifetime] : ℝ≥0∞ := J.keyedError + J.copies ^ 2 * (J.last + 2) / 2 ^ 160
variable {J}
/-- The bytes with the tags behind the first bytes of the one-time programs. -/
def stamped (bytes : J.Seal) (made : J.Made) : J.Seal := ⟨fun kit => (J.sets kit).stamped (bytes.1 kit) (made kit), bytes.2⟩
def makingUnder (bytes : J.Seal) : DeterministicOracleAlgorithm J.Made := .each fun kit => ((J.sets kit).outerUnder (bytes.1 kit)).make
/-- For sealed files the first step makes the bytes before. -/
def makingAfter (sealer : RandomizedOracleAlgorithm J.Seal) : RandomizedOracleAlgorithm (J.Seal × J.Made) := sealer.bind fun bytes => (makingUnder bytes).asExperimentStep.bind fun made => .done (bytes, made)
def stampsUnder (y : J.Seal × J.Made) : J.Stamps := fun kit => ((J.sets kit).outerUnder (y.1.1 kit)).stamp (y.2 kit)
section
variable (x : J.Secrets) (sealer : RandomizedOracleAlgorithm J.Seal) (provers : J.Seal → Service J.taggedFace) (tables : J.Tables)
def onceKeying : Service J.keyedInterface := keyingBehind J.making.asExperimentStep (stamped J.own) J.ownStamps (fun _ => id) x provers
def sealedOnceKeying : Service (J.keyedInterface.also J.Seal) := keyingBehind (makingAfter sealer) (fun y => stamped y.1 y.2) stampsUnder (fun y p => (p, y.1)) x provers
/-- **The simulators** run the first step and add the same, on their own answers. -/
def onceSimulator : ServiceSimulator J.keyedInterface (J.interface.Mode × List (Option ℕ) × Option (List Bool × List ℕ)) (Option (List ℕ)) := simulatorBehind J.making.asExperimentStep (stamped J.own) J.ownStamps (fun _ => id) tables x
def sealedOnceSimulator : ServiceSimulator (J.keyedInterface.also J.Seal) (J.interface.Mode × List (Option ℕ) × Option (List Bool × List ℕ)) (Option (List ℕ)) :=
  simulatorBehind (makingAfter sealer) (fun y => stamped y.1 y.2) stampsUnder (fun y p => (p, y.1)) tables x
/-- As KeyedServed, by the checks that also take the one-time files under keys. -/
def OnceServed (hash : Hash) (view : ServiceView J.keyedInterface) : Prop :=
  ((∀ kit, (J.site kit).provider.AsRunBy (J.site kit).budget (x kit).2 (x kit).1 hash (J.sets kit).outer (Final.Provider.Opens (setup := (J.sets kit).setup 0) (x kit).2 (x kit).1 hash) (ServiceView.only (I := keyedTurns Unit) (asRun view) kit)) ∧ OneId view.published) ∧
  ∀ shown ∈ view.batches, ⟨shown.2.1.1.1, (J.member _).standsFor shown.2.1.1.2⟩ = shown.1
def OnceServedUnder (bytes : J.Seal) (hash : Hash) (view : ServiceView J.keyedInterface) : Prop :=
  ((∀ kit, (J.site kit).provider.AsRunBy (J.site kit).budget (x kit).2 (x kit).1 hash ((J.sets kit).outerUnder (bytes.1 kit)) (((J.sets kit).sealed (bytes.1 kit) 0).Opens (x kit).2 (x kit).1 hash) (ServiceView.only (I := keyedTurns Unit) (asRun view) kit)) ∧ OneId view.published) ∧
  ∀ shown ∈ view.batches, ⟨shown.2.1.1.1, (J.member _).standsFor shown.2.1.1.2⟩ = shown.1
end
namespace Routines
variable {x : J.Secrets} (routines : Routines x) (sealer : RandomizedOracleAlgorithm J.Seal)
def onceUnruled : Service J.keyedInterface := onceKeying x routines.besideTagged
def sealedOnceUnruled : Service (J.keyedInterface.also J.Seal) := sealedOnceKeying x sealer routines.besideTagged
/-- **The service under keys.** It first makes the indexes of all one-time programs; the second seals the files before, and publishes the bytes. -/
def onceService : Service J.keyedInterface := routines.onceUnruled.underRule endRule
def sealedOnceService : Service (J.keyedInterface.also J.Seal) := (routines.sealedOnceUnruled sealer).underRule endRule
end Routines

/-! ## Proofs -/

namespace Proof
variable {x : J.Secrets} {tables : J.Tables} {sealer : RandomizedOracleAlgorithm J.Seal} (formed : J.FormedOnce)
theorem onceSmall [Lifetime] (room : J.HasRoom) {n} (le : n ≤ (J.last + 2) * 2 ^ 42) : J.errorBehind n + 1 / 2 ^ 250 ≤ J.onceError := by
  have few : J.last + 2 ≤ 2 ^ 17 := by have := fewKits room; omega
  have a : ((J.copies * J.copies * n * 2 ^ 54 : ℕ) : ℝ≥0∞) * (1 / 2 ^ 256) ≤ J.copies ^ 2 * (J.last + 2) / 2 ^ 160 := by
    grw [le]; refine le_of_eq ?_
    rw [← ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)]
    simp (disch := finiteness) only [ENNReal.toReal_add, ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.toReal_pow, ENNReal.toReal_ofNat, ENNReal.toReal_one, ENNReal.toReal_natCast]
    push_cast; ring
  have b : (J.copies * (9 * Lifetime.turns) / 2 ^ 160 + (1 / 2 ^ 249 + n * (n * (1 / 2 ^ 256))) + 1 / 2 ^ 250 : ℝ≥0∞) ≤ J.keyedError := by
    grw [le.trans (Nat.mul_le_mul_right _ few)]; rw [keyedError]; over_turns
  exact le_of_eq_of_le (by rw [errorBehind]; ring) (add_le_add b a)
set_option maxHeartbeats 800000 in
attribute [local irreducible] ZeroKnowledgeBy Service.AsksAtMost in
theorem behindTables [Lifetime] {X P : Type} {first : RandomizedOracleAlgorithm X} {bytes : X → J.Seal} {z : X → J.Stamps} {kept : X → J.interface.Published → P} (f : J.Formed) {n} (few : first.QueryBound n) (le : n ≤ (J.last + 2) * 2 ^ 42)
    (adds : ∀ y i, (stampingAt (bytes y) (z y) i).Asks (2 ^ 54) (5 * 2 ^ 47 + 4)) (room : J.HasRoom) (s : J.StandIn) {others : J.Others} {x : J.Secrets} {Served : Hash → ServiceView (naming (J.showing P)) → Prop}
    (blind : ∀ hash view log, Served hash view → Served hash { view with queryLog := log })
    (found : ∀ t, Tied (J := J.runBy others) t x → HoldsInEveryRun (keyingBehind (J := J.runBy others) first bytes z kept x (taggedBesideUnder t · x)) J.limits fun h view => SearchesFind h → ∀ hash, endRule.on hash = h → Served hash view) :
    let Serves service error := HoldsInEveryRun (I := naming (J.showing P)) service J.limits Served ∧ ZeroKnowledgeBy (simulatorBehind first bytes z kept s.tables s.secrets) service (leak (J := J.runBy others) x) J.limits error
    let unruled (tables : (J.runBy others).Tables) : Service (naming (J.showing P)) := keyingBehind (J := J.runBy others) first bytes z kept x (taggedBesideUnder tables · x)
    (∀ tables : (J.runBy others).Tables, Tied tables x → Serves ((unruled tables).underRule endRule) J.onceError) ∧ ∀ count (tables : Fin (count + 1) → (J.runBy others).Tables), (∀ c, Tied (tables c) x) → ∀ keys,
      Serves (Service.underRule endRule <| fromKeys keys <| drawnService fun c => unruled (tables c)) (J.onceError + if keys.isSome then Lifetime.square / 2 ^ 195 else 0) := by
  intro Serves s'
  let K := J.runBy others; have := fewKits room; have small := onceSmall room le
  have hides {t} (k : Tied (J := K) t x) : ZeroKnowledgeBy _ (s' t) _ J.limits _ := hidesBehind (kept := kept) f few (by omega) adds room s k
  have asks t : (s' t).AsksAtMost (2 ^ 72) (2 ^ 54 + 2 ^ 50) 0 := asksBehind (J := K) (first := first) (bytes := bytes) (z := z) (kept := kept) f few (by omega) adds (roomBy room others) t x
  replace found t (k : Tied (J := K) t x) : HoldsInEveryRun (s' t) J.limits _ := found t k
  clear_value s'
  exact ⟨fun t k => ⟨fun run h view seen => Compiler.Proof.underRule_of_found (found _ k) (fun _ _ _ y _ e => blind _ _ _ (y _ e)) run h view seen h rfl, ((hides k).underRule endRule_rare).mono' small⟩,
    fun n t k keys => ⟨keyed_holds keys blind fun c => found _ (k c), undrawn (keyed_hides keys (fun i => ⟨asks _, hides (k i)⟩) small (Lifetime.price_le (a := 2 ^ 64 + 2 ^ 72) (b := 2 ^ 54 + 2 ^ 50) (by omega) (by omega)))⟩⟩
set_option maxHeartbeats 800000 in
attribute [local irreducible] ZeroKnowledgeBy Service.AsksAtMost in
theorem behindServe [Lifetime] {X P : Type} {first : RandomizedOracleAlgorithm X} {bytes : X → J.Seal} {z : X → J.Stamps} {kept : X → J.interface.Published → P} (f : J.Formed) {n} (few : first.QueryBound n) (le : n ≤ (J.last + 2) * 2 ^ 42)
    (adds : ∀ y i, (stampingAt (bytes y) (z y) i).Asks (2 ^ 54) (5 * 2 ^ 47 + 4)) (room : J.HasRoom) (s : J.StandIn) {others : J.Others} {x : J.Secrets} {Served : Hash → ServiceView (naming (J.showing P)) → Prop}
    (blind : ∀ hash view log, Served hash view → Served hash { view with queryLog := log })
    (found : ∀ t, Tied (J := J.runBy others) t x → HoldsInEveryRun (keyingBehind (J := J.runBy others) first bytes z kept x (taggedBesideUnder t · x)) J.limits fun h view => SearchesFind h → ∀ hash, endRule.on hash = h → Served hash view) :
    let Serves service error := HoldsInEveryRun (I := naming (J.showing P)) service J.limits Served ∧ ZeroKnowledgeBy (simulatorBehind first bytes z kept s.tables s.secrets) service (leak (J := J.runBy others) x) J.limits error
    let unruled (routines : Routines (J := J.runBy others) x) := keyingBehind (J := J.runBy others) first bytes z kept x routines.besideTagged
    (∀ routines, routines.Fit → Serves ((unruled routines).underRule endRule) J.onceError) ∧ ∀ count (routines : Fin (count + 1) → Routines (J := J.runBy others) x), (∀ c, (routines c).Fit) → ∀ keys,
      Serves (Service.underRule endRule <| fromKeys keys <| drawnService fun c => unruled (routines c)) (J.onceError + if keys.isSome then Lifetime.square / 2 ^ 195 else 0) := by
  intro Serves unruled
  have k := behindTables f few le adds room s blind found
  have e (r : Routines (J := J.runBy others) x) (fit : r.Fit) : unruled r = keyingBehind (J := J.runBy others) first bytes z kept x (taggedBesideUnder (adopting r fit) · x) := congrArg (keyingBehind (J := J.runBy others) first bytes z kept x) (funext fun b => sameTagged r b fit)
  clear_value unruled
  exact ⟨fun r fit => by rw [e r fit]; exact k.1 _ (tiedAdopting r fit), fun n r fit keys => by simp only [fun c => e (r c) (fit c)]; exact k.2 n _ (fun c => tiedAdopting (r c) (fit c)) keys⟩
theorem opensOwn {kinds} {rooms : Rooms kinds} {made s w h cs} (k : (rooms.sealed (rooms.stamped rooms.own made) 0).Opens s w h cs) : Final.Provider.Opens (setup := rooms.setup 0) s w h cs := ((rooms.setup 0).opens_stamped (rooms.setup 0).own made ..).1 k
theorem made {h y} (m : y ∈ ((makingAfter sealer).run h).support) : y.1 ∈ (sealer.run h).support ∧ ∀ i, y.2 i = ((J.sets i).outerUnder (y.1.1 i)).make.evaluate h := by
  obtain ⟨b, u, m⟩ := Ride.mem_bind m; obtain ⟨_, v, rfl⟩ := Ride.mem_map_run m
  rw [Ride.run_step, PMF.mem_support_pure_iff] at v
  exact ⟨u, congrFun (v.trans (DeterministicOracleAlgorithm.evaluate_each ..))⟩
include formed
theorem formedOfOnce : J.Formed := fun kit => (formed kit).1
theorem bridgedOwn (h) : ∀ y ∈ (J.making.asExperimentStep.run h).support, ∀ i, (J.sets i).outer.Bridges ((J.sets i).sealingUnder ((stamped J.own y).1 i)) (J.ownStamps y i) h := fun y m i => by
  rw [Ride.run_step, PMF.mem_support_pure_iff] at m
  obtain rfl := m.trans (DeterministicOracleAlgorithm.evaluate_each ..); exact Rooms.bridged (formed i) h
theorem bridgedAfter (h) : ∀ y ∈ ((makingAfter sealer).run h).support, ∀ i, ((J.sets i).outerUnder (y.1.1 i)).Bridges ((J.sets i).sealingUnder ((stamped y.1 y.2).1 i)) (stampsUnder y i) h := fun y m i => by
  have k := Rooms.bridgedUnder (formed i) h (y.1.1 i); dsimp only at k; rw [← (made m).2 i] at k; exact k
theorem cheapOwn : J.making.asExperimentStep.QueryBound ((J.last + 1) * 2 ^ 42) ∧ ∀ y i cs files, ((J.ownStamps y i).paste cs files).asExperimentStep.QueryBound (2 ^ 49) :=
  ⟨DeterministicOracleAlgorithm.each_asks fun i => (Rooms.cheap (formed i)).1, fun _ i => (Rooms.cheap (formed i)).2 _⟩
theorem cheapAfter {n} (few : sealer.QueryBound n) : (makingAfter sealer).QueryBound (n + (J.last + 1) * 2 ^ 42) ∧ ∀ y i cs files, ((stampsUnder (J := J) y i).paste cs files).asExperimentStep.QueryBound (2 ^ 49) :=
  ⟨ManyProofsKit.qb_bind few fun _ => qb_done (DeterministicOracleAlgorithm.each_asks fun i => (Rooms.cheapUnder (formed i) _).1) _, fun _ i => (Rooms.cheapUnder (formed i) _).2 _⟩
theorem stampedAdds (b : J.Seal) {u : J.Stamps} (once : ∀ i cs files, ((u i).paste cs files).asExperimentStep.QueryBound (2 ^ 49)) (i) : (stampingAt b u i).Asks (2 ^ 54) (5 * 2 ^ 47 + 4) :=
  have k := Sealing.stamped_asks (Rooms.Keyed.Proof.addsAll (b.1 i) (formed i).1) (once i); ⟨fun c p => ManyProofsKit.qb_mono (by norm_num) (k.1 c p), k.2⟩
set_option maxHeartbeats 800000 in
theorem onceFound [Lifetime] (k : Tied tables x) : HoldsInEveryRun (onceKeying x (taggedBesideUnder tables · x)) J.limits fun h view => SearchesFind h → ∀ hash, endRule.on hash = h → OnceServed x hash view := by
  have all := servesBehind (bytes := stamped J.own) (z := J.ownStamps) (kept := fun _ => id) (Y := fun _ i => (J.sets i).outer) (formedOfOnce formed) k (bridgedOwn formed)
  rintro run _ view seen finds hash rfl
  obtain ⟨⟨y, -, _, rfl, a, b⟩, c⟩ := all run _ view seen
  exact ⟨⟨fun i => ((J.site i).provider.taking (tables i)).asRunBy (fun _ _ o => opensOwn (Rooms.Proof.opens_under (staff tables i) _ o)) (b finds i), a⟩, c⟩
set_option maxHeartbeats 800000 in
theorem sealedFound [Lifetime] (k : Tied tables x) : HoldsInEveryRun (sealedOnceKeying x sealer (taggedBesideUnder tables · x)) J.limits fun h view => SearchesFind h → ∀ hash, endRule.on hash = h →
    UnderTheSeal (sealer.underRule endRule) (OnceServedUnder x) hash view := by
  have all := servesBehind (first := makingAfter sealer) (bytes := fun y => stamped y.1 y.2) (z := stampsUnder) (kept := fun y p => (p, y.1)) (Y := fun y i => (J.sets i).outerUnder (y.1.1 i)) (formedOfOnce formed) k (bridgedAfter formed)
  rintro run _ view seen finds hash rfl
  obtain ⟨⟨y, m, p, e, a, b⟩, c⟩ := all run _ view seen
  obtain ⟨_, ⟨_, _⟩, _, _, _, _⟩ := view; cases e
  exact ⟨run_underRule .. ▸ (made m).1, ⟨fun i => ((J.site i).provider.taking (tables i)).asRunBy (fun _ _ o => (Rooms.opens_stamped _ _ _ _ _ _).1 (Rooms.Proof.opens_under (staff tables i) _ o)) (b finds i), a⟩, c⟩
end Proof

/-! ## The statements -/

variable (formed : J.FormedOnce) (room : J.HasRoom) (standIn : J.StandIn) {others others' : J.Others} {x x' : J.Secrets}
include formed room
attribute [local irreducible] ZeroKnowledgeBy HoldsInEveryRun in
/-- **Statements 4 and 5 for kits under keys**, with routines that are fixed or drawn, by one simulator. The leak is that without keys. -/
theorem onceRoutinesServe [Lifetime] :
    let Serves service error := HoldsInEveryRun (I := J.keyedInterface) service J.limits (OnceServed (J := J.runBy others) x) ∧
      ZeroKnowledgeBy (onceSimulator standIn.secrets standIn.tables) service (leak (J := J.runBy others) x) J.limits error
    (∀ routines : Routines (J := J.runBy others) x, routines.Fit → Serves routines.onceService J.onceError) ∧
    ∀ count (routines : Fin (count + 1) → Routines (J := J.runBy others) x), (∀ c, (routines c).Fit) → ∀ keys,
      Serves (Service.underRule endRule <| fromKeys keys <| drawnService fun c => (routines c).onceUnruled) (J.onceError + if keys.isSome then Lifetime.square / 2 ^ 195 else 0) :=
  have c := Proof.cheapOwn formed
  Proof.behindServe (Proof.formedOfOnce formed) c.1 (by omega) (fun y => Proof.stampedAdds formed (stamped J.own y) (c.2 y)) room standIn (fun _ _ _ => id) fun _ k => Proof.onceFound (J := J.runBy others) formed k
attribute [local irreducible] ZeroKnowledgeBy HoldsInEveryRun in
/-- **Statements 4 and 5 for sealed kits under keys.** Whatever makes the bytes within 2^32 queries, all are served under them, and corrupted clients and the verifier learn these bytes and the leak alone. -/
theorem onceRoutinesServeSealedFiles [Lifetime] (sealer : RandomizedOracleAlgorithm J.Seal) (few : sealer.QueryBound (2 ^ 32)) :
    let Serves service error := HoldsInEveryRun (I := J.keyedInterface.also J.Seal) service J.limits (UnderTheSeal (sealer.underRule endRule) (OnceServedUnder (J := J.runBy others) x)) ∧
      ZeroKnowledgeBy (sealedOnceSimulator standIn.secrets sealer standIn.tables) service (leak (J := J.runBy others) x) J.limits error
    (∀ routines : Routines (J := J.runBy others) x, routines.Fit → Serves (routines.sealedOnceService sealer) J.onceError) ∧
    ∀ count (routines : Fin (count + 1) → Routines (J := J.runBy others) x), (∀ c, (routines c).Fit) → ∀ keys,
      Serves (Service.underRule endRule <| fromKeys keys <| drawnService fun c => (routines c).sealedOnceUnruled sealer) (J.onceError + if keys.isSome then Lifetime.square / 2 ^ 195 else 0) :=
  have c := Proof.cheapAfter formed few
  Proof.behindServe (Proof.formedOfOnce formed) c.1 (by omega) (fun y => Proof.stampedAdds formed (stamped y.1 y.2) (c.2 y)) room standIn (fun _ _ _ => id) fun _ k => Proof.sealedFound (J := J.runBy others) formed k
attribute [local irreducible] ZeroKnowledgeBy HoldsInEveryRun in
/-- **The same with tables**, for files as they are and for sealed ones. -/
theorem onceServe [Lifetime] : let K := J.runBy others; let price {I : Interface} (keys : Option (KeyPlan I.Call)) : ℝ≥0∞ := if keys.isSome then Lifetime.square / 2 ^ 195 else 0
    (let Serves service error := HoldsInEveryRun (I := J.keyedInterface) service J.limits (OnceServed (J := K) x) ∧ ZeroKnowledgeBy (onceSimulator standIn.secrets standIn.tables) service (leak (J := K) x) J.limits error
      let unruled (tables : K.Tables) := onceKeying (J := K) x (taggedBesideUnder tables · x)
      (∀ tables : K.Tables, Tied tables x → Serves ((unruled tables).underRule endRule) J.onceError) ∧ ∀ count (tables : Fin (count + 1) → K.Tables), (∀ c, Tied (tables c) x) → ∀ keys,
        Serves (Service.underRule endRule <| fromKeys keys <| drawnService fun c => unruled (tables c)) (J.onceError + price keys)) ∧
    ∀ sealer : RandomizedOracleAlgorithm J.Seal, sealer.QueryBound (2 ^ 32) →
      let Serves service error := HoldsInEveryRun (I := J.keyedInterface.also J.Seal) service J.limits (UnderTheSeal (sealer.underRule endRule) (OnceServedUnder (J := K) x)) ∧
        ZeroKnowledgeBy (sealedOnceSimulator standIn.secrets sealer standIn.tables) service (leak (J := K) x) J.limits error
      let unruled (tables : K.Tables) := sealedOnceKeying (J := K) x sealer (taggedBesideUnder tables · x)
      (∀ tables : K.Tables, Tied tables x → Serves ((unruled tables).underRule endRule) J.onceError) ∧ ∀ count (tables : Fin (count + 1) → K.Tables), (∀ c, Tied (tables c) x) → ∀ keys,
        Serves (Service.underRule endRule <| fromKeys keys <| drawnService fun c => unruled (tables c)) (J.onceError + price keys) :=
  have c := Proof.cheapOwn formed
  ⟨Proof.behindTables (Proof.formedOfOnce formed) c.1 (by omega) (fun y => Proof.stampedAdds formed (stamped J.own y) (c.2 y)) room standIn (fun _ _ _ => id) fun _ k => Proof.onceFound (J := J.runBy others) formed k,
  fun _ few => have c := Proof.cheapAfter formed few;
    Proof.behindTables (Proof.formedOfOnce formed) c.1 (by omega) (fun y => Proof.stampedAdds formed (stamped y.1 y.2) (c.2 y)) room standIn (fun _ _ _ => id) fun _ k => Proof.sealedFound (J := J.runBy others) formed k⟩
end KL.Final.Beside
