-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import KL.FinalBitsJoin
import Proofs.Services.Routed

/-! Sites that join on the way, alone, beside roots, and in several branches. -/

noncomputable section
open scoped ENNReal Classical
namespace TwoParty
open KL KL.Klv KL.Paths KL.Final FlashProve FlashProve.Compiler VerifiableInference
namespace Joins
open Joining
variable {J : Joining} (x : J.Secrets)
def batch : J.Mode → List ClientRequest → Option Graded := Sum.elim (fun m => OneSet.batch (J.site m.1).provider (x.at _).2 (x.at _).1 m.2) fun _ _ => none
/-- A turn has the values of its site. To join reveals nothing but the name. -/
def claims : Claims J.interface J.Mode := ⟨route x, fun ran file => file.1 = ran, batch x⟩
/-- The turns of a site from its first on. -/
def own (r : Record J.interfaceAsRun) (i) (first : Commitment × List ProofFiles) : Record (keyedTurns (J.sets i).Places) := ⟨first.1, first.2, (ownTurns r.turns i).filterMap id, []⟩
/-- A site is taken just if it fits; before that its turns are refused. From then on it serves as alone, on the one commitment to the weights and on that of its safeguard, and its verifier accepts on the files that it showed. -/
def Served (hash : Hash) (asked : Record J.interface) : Prop := let r := asked.asRun
  ((∀ t i f p, r.turns[t]? = some (.inr i, f, p) → ∃ y, f = .inr y ∧ (y.isSome ↔ J.Fits ((joined (r.turns.take t)).map (·.1) ++ [i]))) ∧
  (∀ t m f p, r.turns[t]? = some (.inl m, f, p) → f.isLeft ∧ (m.1 ∉ (joined (r.turns.take t)).map (·.1) → f = .inl none)) ∧
  (∀ y ∈ joined r.turns, OneSet.AsRunBy (J.site y.1).provider (x.at y.1).1 (J.site y.1).budget (J.sets y.1).outer (Provider.Opens (setup := (J.sets y.1).setup 0) (x.at y.1).2 (x.at y.1).1 hash) hash (own r y.1 y.2) ∧
    ∀ z ∈ joined r.turns, y.2.1 = z.2.1 ∧ (J.ward y.1 = J.ward z.1 → y.2.2.map (·.safeguardCommitment) = z.2.2.map (·.safeguardCommitment))) ∧
  ∀ shown ∈ asked.turns, shown.2.1.1.map (fun m => ⟨m.1, (J.member _).standsFor m.2⟩) id = shown.1) ∧
  ∀ y ∈ joined (asked.turns.map fun turn => (turn.2.1.1, turn.2.1.2, [])), let provider := (J.site y.1).provider
    TwoParty.Accepted fileInTurn (fun _ file => batchOf y.1 file.1 file.2) (provider.score (x.at y.1).1 ·.1.1) (OneSet.TakenBy provider (x.at y.1).2 (x.at y.1).1 (J.sets y.1).outer hash y.2.1 y.2.2) (Rooms.SlotTakenBy (J.sets y.1).outer hash y.2.1 y.2.2) asked.handed
variable (R : J.Roots)
def claimsBesideRoots : Claims R.interface J.Mode := ⟨route x, fun ran file => file.1 = ran, batch x⟩
/-- Without roots and twins. -/
def bare (r : Record R.interface) : Record J.interface := let cut (b : Turn R.interface) : Turn J.interface := (b.1, (b.2.1.1, b.2.1.2.1), b.2.2); ⟨r.commitment, (), r.turns.map cut, r.handed.map (Prod.map cut id)⟩
/-- All is served as without roots. A site that is taken shows just the twins on its copy, and each passes on its first files and the files of its root. -/
def ServedBesideRoots (hash : Hash) (r : Record R.interface) : Prop := Served x hash (bare R r) ∧ ∀ t b, r.turns[t]? = some b → ∀ e,
  let ahead := (joined ((bare R r).asRun.turns.take t)).length
  (joined [(b.2.1.1, b.2.1.2.1, [])]).head?.elim (b.2.1.2.2 e = none) fun y => if R.slot e = ahead then
    ∃ files file, y.2.2 = [files] ∧ b.2.1.2.2 e = some file ∧ R.Takes e hash r.published.2 (Star.filed false y.2.1 files (r.published.1 (R.rootOf e)) file) else b.2.1.2.2 e = none
end Joins
namespace Branches
open Branching
variable {G : Branching} (x : G.Secrets)
/-- A turn has the values of its branch. -/
def claims : Claims G.interface G.Mode := ⟨route x, fun ran file => file.1 = ran, fun m => Joins.batch (x m.1) m.2⟩
def ownTurn (j) (b : Turn G.interface) : Option (Turn (G.branch j).interface) := if e : b.1.1 = j ∧ b.2.1.1.1 = j then some (e.1 ▸ b.1.2, (e.2 ▸ b.2.1.1.2, b.2.1.2.1), b.2.2) else none
/-- Each turn runs in the branch that it names, and each branch serves as alone. A site that is taken shows just the twins on its copy, and each passes on its first files and the files of its root. -/
def Served (hash : Hash) (r : Record G.interface) : Prop := (∀ b ∈ r.turns, b.2.1.1.1 = b.1.1) ∧ (∀ j, Joins.Served (x j) hash (r.passing (ownTurn j) ())) ∧ ∀ t b, r.turns[t]? = some b → ∀ e, let j := G.branchOf e
  (joined j [b]).head?.elim (b.2.1.2.2 e = none) fun y => if G.slot e = (joined j (r.turns.take t)).length then
    ∃ files file, y.2.2 = [files] ∧ b.2.1.2.2 e = some file ∧ G.Takes e hash (r.published.2 j) (Star.filed false y.2.1 files (r.published.1 (G.rootOf e)) file) else b.2.1.2.2 e = none
end Branches

/-! ## Proofs -/
namespace Carry
section
open Joining
variable {J : Joining} (x : J.Secrets)
def FittingAt : J.Mode → List ClientRequest → Prop := Sum.elim (fun m => Provability (J.site m.1).provider (x.at _).2 (x.at _).1 m.2) fun _ _ => True
theorem fittingAt [Lifetime] : ∀ m l, J.limits.admits m l → FittingAt x m l | .inl _, _, a => fitting _ _ a | .inr _, _, _ => trivial
theorem keptAt [Lifetime] (asked : J.WhereAsked) (routines : Routines x) : ∀ m l, J.tryLimits.admits m l ∧ routines.Keeps m l → FittingAt x m l
  | .inl m, l, a => (congrArg (Provability · _ _ m.2 l) (asked m.1)).mpr (keptFitting (routines m.1) _ _ a) | .inr _, _, _ => trivial
theorem carriesJoins : Carries (Joins.claims x) (FittingAt x) () openingAt seatInTurn (Joining.Served x) (Joins.Served x) := fun h u v hd k shows items => by
  refine ⟨⟨k.1, k.2.1, fun y m => ⟨asRunBy (k.2.2.1 y m).1, (k.2.2.1 y m).2⟩, k.2.2.2⟩, fun y m => accepted (Openable.accepted Openable.seatsInTurn (Openable.asRun (pick := batchOf y.1) ?_) shows) items ?_⟩
  · have own := openRooms (k.2.2.1 y (by
      obtain ⟨_, a, b⟩ := List.mem_filterMap.1 m; obtain ⟨s, c, rfl⟩ := List.mem_map.1 a
      exact List.mem_filterMap.2 ⟨_, List.mem_map_of_mem (List.mem_map_of_mem c), by obtain ⟨_, ⟨_ | _, _ | _ | _⟩, _⟩ := s <;> exact b⟩)).1
    rintro t (⟨i, move⟩ | _) (f | _) l e z q all p; rotate_left; iterate 3 cases q
    obtain rfl : i = y.1 := by by_contra c; simp only [Joining.batchOf, ownTurn, dif_neg c] at q; cases q
    simp only [Joining.batchOf, ownTurn, dif_pos, Option.bind_some] at q
    have at' : (ownTurns (asRun u).batches y.1)[t]? = some (some (move, f, l)) := by
      have c : y.1 ∈ (joined ((asRun u).batches.take t)).map (·.1) := by_contra fun c => by cases (k.2.1 t _ _ l e).2 c; cases move <;> cases q
      simp only [ownTurns, List.getElem?_mapIdx]; erw [e]; simp only [Option.map_some, if_pos c, ownTurn, dif_pos]; rfl
    have w := Bits.kept_at (g := id) (l := ownTurns (asRun u).batches y.1) (t := t) (if_pos (by rw [List.getElem?_map, at']; rfl))
    simp only [← List.map_take, List.count_eq_countP, List.countP_map, Function.comp_def, beq_true, id, at', Option.bind_some] at w
    exact own _ move f l w z q all (List.mem_filterMap.2 ⟨_, p, if_pos (by rw [at']; rfl)⟩)
  rintro (⟨i, a⟩ | _) l ⟨_, f | f⟩ ok ⟨⟩ b c _ _ e _ _ t; rotate_left; iterate 3 cases c
  obtain rfl : i = y.1 := by by_contra n; simp only [Joining.batchOf, Joins.claims, route, ownTurn, dif_neg n] at c; cases c
  simp only [Joining.batchOf, Joins.claims, route, ownTurn, dif_pos, Option.bind_some] at c
  generalize ran : Member.route _ _ a l = d at c
  obtain _ | d := d; · cases c
  obtain _ | f | f := f <;> cases c
  exact setTie ok ran.symm e (takesSays t)
abbrev isBatchAt (d : J.Mode) : Bool := d.elim (·.2.isSome) fun _ => false
theorem leakJoins : ∀ m members, let l := members.map (·.1); let b : VerifiableInference.Batch _ := ⟨m, members⟩; let c := Joins.batch x m l; isBatchAt (route x m l) = c.isSome ∧
    ∃ y, leak x b = .pure ((route x m l, b.corrupted.map fun r => c.bind (·.score r), c.map fun c => (b.corrupted.map c.served, Provider.numbers b)), y) ∧ ∀ slot, bitsInTurn y slot = c.map (·.bits slot)
  | .inl m, members => let ⟨a, y, e, b⟩ := leakRooms (provider := (J.site m.1).provider) (s := (x.at _).2) (w := (x.at _).1) m.2 members; ⟨a, y, (congrArg (PMF.map _) e).trans (PMF.pure_map ..), b⟩
  | .inr _, _ => ⟨rfl, _, rfl, fun _ => rfl⟩
abbrev joinReads (J : Joining) := inTurnsReads (M := J.Mode) (fun _ d => isBatchAt (J := J) d) fun _ => Prod.mk
theorem tellsJoins : Tells (Joins.claims x) (joinReads J) (servedSlots ·.2.2) bitsInTurn (leak x) := tellsInTurns (claims := Joins.claims x) (told := fun a : _ × _ × _ => a.2.2) (fun _ _ _ => rfl) (leakJoins x)
variable (R : J.Roots)
theorem tellsRoots : Tells (Joins.claimsBesideRoots x R) (joinReads J) (servedSlots ·.2.2) bitsInTurn (leak x) := tellsJoins x
theorem carriesRoots : Carries (Joins.claimsBesideRoots x R) (FittingAt x) () openingAt seatInTurn (R.Served x) (Joins.ServedBesideRoots x R) := fun h u v hd k shows items =>
  ⟨carriesJoins x h _ _ _ k.1 (Bits.Shows.mapped (I := J.interface) shows (fun m _ => m) (fun _ f => (f.1, f.2.1)) fun _ => ()) (List.forall_mem_map.2 fun y m =>
    let ⟨⟨t, l, e, a⟩, b⟩ := items y m; ⟨⟨t, l, List.getElem?_map.trans (congrArg _ e), a⟩, b⟩), k.2⟩
end
section
open Branching
variable {G : Branching} (x : G.Secrets)
abbrev branchReads (G : Branching) := inTurnsReads (M := G.Mode) (fun _ (d : G.Mode) => isBatchAt d.2) fun _ => Prod.mk
theorem tellsBranches : Tells (Branches.claims x) (branchReads G) (servedSlots ·.2.2) bitsInTurn (leak x) :=
  tellsInTurns (claims := Branches.claims x) (told := fun a : _ × _ × _ => a.2.2) (fun _ _ _ => rfl) fun m members => let ⟨a, y, e, b⟩ := leakJoins (x m.1) m.2 members; ⟨a, y, (congrArg (PMF.map _) e).trans (PMF.pure_map ..), b⟩
theorem carriesBranches : Carries (Branches.claims x) (fun m => FittingAt (x m.1) m.2) () openingAt seatInTurn (G.Served x) (Branches.Served x) := fun h below view hd k shows items => by
  refine ⟨k.1, fun j => carriesJoins (x j) h _ (onlyWithBits view j) _ (k.2.1 j) (Bits.Shows.passed (I := (G.branch j).interface) shows _ _ (fun s o => ?_) (fun m _ => m.1 = j) (fun s m => ?_) (congrArg (·.1, ()) shows.1) ⟨rfl, rfl⟩
    ⟨congrArg (List.filterMap · _) (funext fun a => ?_), rfl⟩) fun y i => ?_, k.2.2⟩
  · simp only [Bits.joined]; split <;> rfl
  · by_cases c : s.1.1 = j <;> simp [k.1 s m, c]
  · simp only [Kits.placed, List.getElem?_map, ← List.map_take, List.count_eq_countP, List.countP_map, Function.comp_def, beq_true]
    cases below.batches[a.1]? <;> simp [apply_ite, BEq.beq]
  obtain ⟨⟨⟨⟨a, m⟩, ⟨⟨b, d⟩, f⟩, p⟩, c, o⟩, n, w⟩ := List.mem_filterMap.1 i
  obtain ⟨z, w', rfl⟩ := Option.map_eq_some_iff.1 w
  obtain ⟨⟨e₁, e₂⟩, e₃⟩ := Option.dite_none_right_eq_some.1 w'
  obtain rfl : b = j := e₂; obtain rfl : b = a := e₁.symm; cases e₃
  obtain ⟨⟨t, l, e, u⟩, v⟩ := items _ n
  obtain ⟨j, q, r⟩ := passedAt (view := view) (v := onlyWithBits view b) _ (·.1.1 = b) (fun s m => by
    obtain ⟨t, e⟩ := List.getElem?_of_mem m; obtain ⟨⟨y, g, g', g'', -⟩, -⟩ := noSeat shows e; have := k.1 y (List.mem_of_getElem? g); rw [g', g''] at this
    by_cases c : s.1.1 = b <;> simp [this, c]) rfl e (dif_pos ⟨rfl, rfl⟩)
  refine ⟨⟨j, _, q, ?_⟩, fun c w => ?_⟩
  · obtain c | c := c; exacts [u, List.mem_filterMap.2 ⟨_, u, congrArg (Option.map _) r⟩]
  obtain ⟨l, a, y, z⟩ := v c w; exact ⟨l, a, eq_of_heq (Sigma.mk.inj y).2, z⟩
end
end Carry
open Carry

/-! ## The statements -/
namespace Joins
open Joining
variable {J : Joining} [Lifetime] (N : Type) (formed : J.Formed) {opens serves : ℕ} (room : J.HasRoom opens serves) {standIn : J.Secrets} (quiet : J.Quiet standIn)
include formed room quiet
/-- **Completeness and zero knowledge for sites that join**, with routines that are fixed or drawn. -/
theorem routinesServe : ∃ simulator : BitsSimulator J.interface N J.Mode, ∀ (others : J.Others) (x : (J.runBy others).Secrets),
    let Serves (service : Service J.interface) error := Serves (Service.handsBitsInTurns service) J.limits (claims x :) (Served x :) simulator (error + Lifetime.turns / 2 ^ 166)
    (∀ routines : Routines x, routines.Fit → Serves routines.service (J.error serves)) ∧ ∀ count (routines : Fin (count + 1) → Routines x), (∀ c, (routines c).Fit) → ∀ keys,
      Serves (Service.underRule endRule <| fromKeys keys <| drawnService fun c => (routines c).unruled) (J.error serves + if keys.isSome then Lifetime.square / 2 ^ 195 else 0) :=
  ⟨_, fun _ x => have k := routinesServeWithBits (x := x) formed room quiet
    have c {T ε} := servesRouted (M := J.Mode) (N := N) (T := T) (ε := ε) (limits := J.limits) (g := joinReads J) (count := Lifetime.turns) (opens := opensSlots standIn formed) (tellsJoins x) ((carriesJoins x).mono (fittingAt x)) (fun _ _ _ => id) rfl
    ⟨fun r p => c.1 _ (k.1 r p), fun n r p keys => c.2 _ _ _ (fun _ => (claims x).declared) (fun _ _ _ => rfl) (k.2 n r p keys)⟩⟩
/-- **Alike** at equal instances. -/
theorem routinesLookAlike {others others' : J.Others} {x : (J.runBy others).Secrets} {x' : (J.runBy others').Secrets} {routines : Routines x} {routines' : Routines x'} (fit : routines.Fit ∧ routines'.Fit) :
    let error := J.error serves + Lifetime.turns / 2 ^ 166
    Alike (I := J.interface) (Service.handsBitsInTurns routines.service) (Service.handsBitsInTurns routines'.service) J.limits (claims x :) (claims x' :) N (error + error) :=
  let ⟨_, k⟩ := routinesServe N formed room quiet; servesAlike ((k _ x).1 _ fit.1) ((k _ x').1 _ fit.2)
/-- **With tries of programs that may refuse a batch.** -/
theorem triesServe : ∃ simulator : BitsSimulator (trying J.interface) N (Option J.Mode), ∀ (others : J.Others) (x : (J.runBy others).Secrets), (J.runBy others).WhereAsked → ∀ routines : Routines x, routines.Fit →
    let Serves service error := ServesByTries (I := J.interface) (Served x :) () openingAt seatInTurn J.tryLimits (claims x :) (J.runBy others).AtFirst routines.Keeps simulator service (error + Lifetime.turns / 2 ^ 166)
    (∀ attempt, Tries routines.unruled attempt J.tryLimits.admits routines.Keeps → Serves ((byTries _ attempt).underRule endRule) (J.error serves)) ∧
    ((∀ i, (routines i).Even) → ∀ keys, Serves (Service.underRule endRule <| fromKeys (some keys) <| byTries routines.unruled (inFull _ routines.test)) (J.error serves + Lifetime.square / 2 ^ 195)) :=
  ⟨_, fun _ x asked r fit => have k := triesServeWithBits formed room quiet asked r fit
    have c {T ε may s a} := triesRouted (M := J.Mode) (N := N) (T := T) (ε := ε) (may := may) (limits := J.tryLimits) (g := joinReads J) (count := Lifetime.turns) (opens := opensSlots standIn formed) (tellsJoins x) ((carriesJoins x).mono (keptAt x asked r)) (fun _ _ _ => id) rfl (s := s) (attempt := a)
    ⟨fun a t => c t none (k.1 a t), fun even keys => c (inFull_tries fun
        | h, .inl m, l, a => Rooms.Once.Proof.tests (r m.1) (even _) h _ l a | _, .inr _, _, _ => iff_of_true rfl trivial) _ (k.2 even keys)⟩⟩
attribute [local irreducible] Serves ServesWithBits Carry.Tells Carry.Carries
/-- **Beside secret roots.** -/
theorem servesBesideRoots {R : J.Roots} (stands : R.Hands standIn) {shows} (space : R.HasRoom opens serves shows) : ∃ simulator : BitsSimulator R.interface N J.Mode, ∀ (others : J.Others) (x : (J.runBy others).Secrets),
    let Serves (service : Service R.interface) error := Serves (Service.handsBitsInTurns service) J.limits (claimsBesideRoots x (R.runBy others) :) (ServedBesideRoots x (R.runBy others) :) simulator (error + Lifetime.turns / 2 ^ 166)
    (∀ hands : (R.runBy others).Hands x, Serves (Roots.service (R := R.runBy others) hands) (J.rootedError serves)) ∧ ∀ count (tables : Fin (count + 1) → (J.runBy others).Tables) (hands : Fin (count + 1) → (R.runBy others).Hands x) keys,
      Serves (Roots.drawn (J := J.runBy others) tables hands keys) (J.rootedError serves + if keys.isSome then Lifetime.square / 2 ^ 190 else 0) :=
  ⟨_, fun others x => have k := Roots.rootedWithBits (x := x) formed stands room space quiet
    have c {T ε} := servesRouted (M := J.Mode) (N := N) (T := T) (ε := ε) (limits := J.limits) (g := joinReads J) (count := Lifetime.turns) (opens := Roots.opensSlots formed stands) (tellsRoots x (R.runBy others)) ((carriesRoots x _).mono (fittingAt x)) (fun _ _ _ => id) rfl
    ⟨fun r => c.1 _ (k.1 r), fun n t r keys => c.2 _ _ _ (fun i => route (J := (J.runBy others).runBy ((J.runBy others).taking (t i))) x) (fun | _, .inl _, _ | _, .inr _, _ => rfl) (k.2 n t r keys)⟩⟩
end Joins
attribute [local irreducible] Serves ServesWithBits Carry.Tells Carry.Carries
open Branching in
/-- **Several such groups under common roots.** -/
theorem Branches.serve {G : Branching} [Lifetime] (N : Type) (formed : G.Formed) {standIn : G.Secrets} (stands : G.Hands standIn) {opens batches shows most} (room : G.HasRoom opens batches shows most) (quiet : ∀ j, (G.branch j).Quiet (standIn j)) :
    ∃ simulator : BitsSimulator G.interface N G.Mode, ∀ (others : G.Others) (x : (G.runBy others).Secrets),
    let Serves (service : Service G.interface) error := Serves (Service.handsBitsInTurns service) G.limits (Branches.claims x :) (Branches.Served x :) simulator (error + Lifetime.turns / 2 ^ 166)
    (∀ hands : (G.runBy others).Hands x, Serves (service (G := G.runBy others) hands) (G.error batches most)) ∧ ∀ count (tables : Fin (count + 1) → (G.runBy others).Tables) (hands : Fin (count + 1) → (G.runBy others).Hands x) keys,
      Serves (drawn (G := G.runBy others) tables hands keys) (G.error batches most + if keys.isSome then Lifetime.square / 2 ^ 190 else 0) :=
  ⟨_, fun others x => have k := servesWithBits (x := x) formed stands room quiet
    have c {T ε} := servesRouted (M := G.Mode) (N := N) (T := T) (ε := ε) (limits := G.limits) (g := branchReads G) (count := Lifetime.turns) (opens := opensSlots formed stands) (tellsBranches x) ((carriesBranches x).mono fun m => fittingAt (x m.1) m.2) (fun _ _ _ => id) rfl
    ⟨fun r => c.1 _ (k.1 r), fun n t r keys => c.2 _ _ _ (fun i => route (G := (G.runBy others).runBy fun j => ((G.runBy others).branch j).taking (t i j)) x) (fun | _, ⟨_, .inl _⟩, _ | _, ⟨_, .inr _⟩, _ => rfl) (k.2 n t r keys)⟩⟩
end TwoParty
