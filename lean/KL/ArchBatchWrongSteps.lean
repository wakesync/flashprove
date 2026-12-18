-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/ArchBatchWrongSteps.lean: zero knowledge alone, with any declared value, through the steps of batches: seals, commit keys, rooms, and the step to KL/ArchBatch. The clause for clients who send any request. General steps. -/
import KL.ArchBatchWrongHides
import KL.ArchBatchAnyLate
import KL.ArchBatchMoved
import KL.ArchBatchFrom
import KL.ArchBatchTold
noncomputable section
open scoped ENNReal Classical
namespace CommitAndProve.Architecture
variable {lam : ℕ} {C : Claims} {D : C.OnBatches} (X : WithBatches lam D) (T : C.PublicParameters → Type)
/-- Simulators that are told another value. -/
structure WithBatches.Hearing where
  simulator : ∀ pp, Simulator (X.batching pp).argument (T pp)
  linkedSimulator : ∀ pp, Simulator (((X.batching pp).links (X.links pp)).argument (X.group pp)) (Option (T pp))
variable {T} (declared : ∀ pp, C.Key pp → (∀ part, C.Data pp part) → BatchOf (C.Request pp) → T pp)
variable (D) in
/-- Any batch that the key has room for, right or wrong. The declared value may read the marks. -/
def Claims.OnBatches.any (pp) : Relation (C.Key pp) (C.Data pp) (BatchOf (C.Request pp)) (T pp) := ⟨fun _ _ _ => True, fun key batch => D.room pp key batch.requests, declared pp⟩
/-- **Zero knowledge when corrupted clients send any request**, without links and with them; the simulators read marked requests alone. -/
def WithBatches.HidesFromAnyClients (S : X.Hearing T) (ζ : ℕ → ℝ≥0∞) : Prop := ∀ spec par, let pp := X.derive spec par; let B := X.batching pp; let R := D.any declared pp
  (ZeroKnowledge R B.argument (S.simulator pp) ζ ∧ ZeroKnowledge R.withLinks ((B.links (X.links pp)).argument (X.group pp)) (S.linkedSimulator pp) ζ) ∧
    (S.simulator pp).ReadsOnly BatchOf.marked ∧ (S.linkedSimulator pp).ReadsOnly (Option.map BatchOf.marked)
theorem ZeroKnowledge.toldLess {blocks} {Key Request Shown Less : Type} {Data : Part blocks → Type} {A : Argument lam Key Data Request} {R : Relation Key Data Request Shown} {R' : Relation Key Data Request Less} {more : Key → Less → Option Shown}
    (fair : ∀ key data x, R'.holds key data x ∧ R'.takes key x → R.holds key data x ∧ R.takes key x) (same : ∀ key data x, R.takes key x → more key (R'.shown key data x) = some (R.shown key data x)) {S ζ} (k : ZeroKnowledge R A S ζ) :
    ZeroKnowledge R' A (S.toldLess more) ζ := fun data t V Z y b => by
  have fair : Fair R A data Z := fun v x e => fair _ _ _ (y v x e)
  have loop (U : AdvVerifier lam (Key × Request) (Option A.Proof)) : ∀ v st, idealLoop A (S.toldLess more) (fun x => R'.shown x.1 data x.2) Z U v st = idealLoop A S (fun x => R.shown x.1 data x.2) Z U v st := by
    induction U with
    | halt => exact fun _ _ => rfl
    | query q n ih => exact fun v st => congrArg (PMF.bind _) (funext fun _ => ih ..)
    | sample m n ih => exact fun v st => congrArg (PMF.bind _) (funext fun _ => ih ..)
    | request n ih =>
      intro v st; simp only [idealLoop]
      cases e : Z v with
      | none => rfl
      | some x => simp only [Simulator.toldLess, same _ data _ (fair v x e).2, Option.elim_some]; exact congrArg (PMF.bind _) (funext fun _ => ih ..)
  have e : idealExp R' A (S.toldLess more) data V Z = idealExp R A S data V Z := congrArg (PMF.bind _) (funext fun | none => rfl | some (_, _) => congrArg (PMF.map some) (loop ..))
  exact e ▸ k data t V Z fair b
section
variable {X} {Less : C.PublicParameters → Type} (less : ∀ pp, C.Key pp → (∀ part, C.Data pp part) → BatchOf (C.Request pp) → Less pp)
variable (D) in
def Claims.OnBatches.moreOfAny (pp) (key : C.Key pp) (told : Less pp) : Option (T pp) :=
  if some' : ∃ x : (∀ part, C.Data pp part) × BatchOf (C.Request pp), D.room pp key x.2.requests ∧ less pp key x.1 x.2 = told then some (declared pp key some'.choose.1 some'.choose.2) else none
/-- The simulators are told the smaller value alone, and pick any batch and data with it. -/
def WithBatches.Hearing.toldLess (S : X.Hearing T) : X.Hearing Less :=
  ⟨fun pp => (S.simulator pp).toldLess (D.moreOfAny declared less pp), fun pp => (S.linkedSimulator pp).toldLess fun key told => told.elim (some none) fun t => (D.moreOfAny declared less pp key t).map some⟩
variable {declared less}
theorem WithBatches.HidesFromAnyClients.toldLess {S : X.Hearing T} {ζ} (k : X.HidesFromAnyClients declared S ζ)
    (fixed : ∀ pp key data data' b b', D.room pp key b.requests → D.room pp key b'.requests → less pp key data b = less pp key data' b' → declared pp key data b = declared pp key data' b') : X.HidesFromAnyClients less (S.toldLess declared less) ζ := fun spec par => by
  have found pp key data b (room : D.room pp key b.requests) : D.moreOfAny declared less pp key (less pp key data b) = some (declared pp key data b) := by
    have some' : ∃ x : (∀ part, C.Data pp part) × BatchOf (C.Request pp), D.room pp key x.2.requests ∧ less pp key x.1 x.2 = less pp key data b := ⟨(data, b), room, rfl⟩
    exact (dif_pos some').trans (congrArg some (fixed _ _ _ _ _ _ some'.choose_spec.1 room some'.choose_spec.2))
  obtain ⟨⟨a, b⟩, c, d⟩ := k spec par
  let R := D.any declared (X.derive spec par); let R' := D.any less (X.derive spec par)
  refine ⟨⟨ZeroKnowledge.toldLess (R := R) (R' := R') (fun _ _ _ => id) (fun key data x => found _ key data x) a, ZeroKnowledge.toldLess (R := R.withLinks) (R' := R'.withLinks)
    (more := fun key told => told.elim (some none) fun t => (D.moreOfAny declared less _ key t).map some) (fun _ _ _ => id) (fun key data x t => ?_) b⟩, c.toldLess, d.toldLess⟩
  cases x with
  | none => rfl
  | some x => exact congrArg (Option.map some) (found _ key data _ (t x rfl))
end
end CommitAndProve.Architecture
namespace CommitAndProve.Preprocessing
open Proof Moves Drawing
variable {lam : ℕ} {Key M G Rq Sh Told Room Asked Group : Type}
/-- Zero knowledge alone is the primitive at errors that say nothing. -/
theorem ZeroKnowledge.alone {A : Argument lam Key M G Rq} {R : Relation Key M G Rq Sh} {budget S ζ} (E) (k : ZeroKnowledge R A budget S ζ) : IsArgument R A budget E S ⊤ (fun _ _ => ⊤) (fun _ _ => ⊤) ζ :=
  ⟨⟨fun _ _ => le_top, fun _ _ _ _ _ _ => le_top⟩, ⟨fun _ _ _ _ _ _ _ => le_top, fun _ _ _ _ _ _ _ => le_top, fun _ _ _ _ _ _ _ => le_top, fun _ _ _ _ _ _ _ => le_top⟩, fun _ _ _ _ _ _ _ => le_top, k⟩
/-- Zero knowledge reads no step 7. -/
theorem ZeroKnowledge.anyCheck {A : Argument lam Key M G Rq} {R : Relation Key M G Rq Sh} {budget ζ} {S : Simulator A Sh} (verify) (k : ZeroKnowledge R A budget S ζ) :
    ZeroKnowledge R { A with verify } budget ⟨S.State, S.start, S.answer, S.prove⟩ ζ := fun m g t V Z fair bound => by
  have real : (fun T => Pr (realExp { A with verify } m g V Z) fun _ => T) = fun T => Pr (realExp A m g V Z) fun _ => T := funext fun T => MeasureTheory.lintegral_congr fun f => congrArg (prob · T) (by
    simp only [realExp, Argument.withKeys, run_bind]
    refine congrArg _ (funext fun | none => rfl | some _ => ?_)
    simp only [bind, run_bind, real_loop]; rfl)
  have ideal : idealExp R { A with verify } ⟨S.State, S.start, S.answer, S.prove⟩ m g V Z = idealExp R A S m g V Z := by
    simp only [idealExp, ideal_loop]; exact congrArg _ (funext fun | none => rfl | some (_, _) => rfl)
  rw [real, ideal]; exact k m g t V Z fair bound
namespace Seats
variable (Q : Seats Key Rq Room Asked) (R : Relation Key M G (BatchOf Rq) Told)
/-- The keys that may be drawn, each with what is told under it. -/
def told (ρ : Room) (m : M) (g : G) (b : BatchOf Asked) : List (Key × Told) := (List.range (Q.draws ρ b.requests + 1)).map fun r => (Q.seat ρ b.requests r, R.shown (Q.seat ρ b.requests r) m g (b.map (Prod.map Q.request id)))
def any (room : Key → List Rq → Prop) : Relation Room M G (BatchOf Asked) (List (Key × Told)) := ⟨fun _ _ _ _ => True, fun ρ b => Q.takes room ρ b.requests, Q.told R⟩
end Seats
open Seats in
/-- **Through rooms.** -/
theorem BatchedByKey.moved_hides [Inhabited Told] {X : BatchedByKey lam Key M G Rq Told Group} {Q : Seats Key Rq Room Asked} {P : RoomKeys X.argument Q.room} (faithful : P.Faithful) {R : Relation Key M G (BatchOf Rq) Told} {room}
    (all : ∀ key m g b, room key b.requests → R.holds key m g b ∧ R.takes key b) {group : Room → Group} {N links : Group → ℕ} {turns ζ}
    (hides : ZeroKnowledge R.withLinks (X.named.linking.argument (group <| Q.room ·)) (byGroup (group <| Q.room ·) turns fun g => renewing (links g) (N g) turns) (X.named.simulator.linked _) ζ) : let Y := (X.moved Q P).named
    ZeroKnowledge (Q.any R room).withLinks (Y.linking.argument group) (byGroup group turns fun g => renewing (links g) (N g) turns) (Y.simulator.linked group) ζ := by
  let Q' : Seats Key Rq Room Asked := { Q with allows := fun _ _ => True }
  have stays ρ l r : Q.room (Q'.seat ρ l r) = ρ := Q.stays ..
  refine ZeroKnowledge.anyCheck (A := (X.moved Q' P).named.linking.argument group) (S := (X.moved Q' P).simulator.linked group) ((X.moved Q P).named.linking.argument group).verify
    (Overlay.Through.isArgument (X := Seats.through (Q := Q') (B := X.batching) (L := X.linking) faithful) (S' := (X.moved Q' P).simulator.linked group) (tag := fun y => (group (Q.room y.1), y.2.isSome)) (tag' := fun x => (group x.1, x.2.isSome))
    ⟨fun _ _ _ _ _ _ _ _ _ => trivial, ?_, fun served served' x y same now k => ?_⟩ ⟨id, ?_, fun _ _ => (PMF.map_id _).symm, ?_⟩ (hides.alone (X.named.linking.extractor _ X.named.extractor))).zeroKnowledge
  · rintro ⟨ρ, _ | b⟩ m g x y r le
    · exact ⟨⟨nofun, nofun⟩, congrArg (group ·, false) (Q.stays ..), fun | .inl _ => .inl rfl | .inr _ => .inr fun _ _ _ => rfl⟩
    have k := all (Q.seat ρ b.requests r) m g (b.map (Prod.map Q.request id)) ((congrArg (room _) (BatchOf.requests_map ..)).mpr (y b rfl r le))
    refine ⟨⟨?_, ?_⟩, congrArg (group ·, true) (Q.stays ..), fun | .inl _ => .inr fun _ _ _ => rfl | .inr _ => .inl ((if_pos fun member mem => ⟨Q.stays .., trivial⟩).trans ?_)⟩
    · rintro _ ⟨⟩; exact k.1
    · rintro _ ⟨⟩; exact k.2
    · exact congrArg (fun key => some ((key, _), _)) (if_pos (Q.stays ..))
  · rw [byGroup_iff Option.isSome (Q := fun g kinds now => kinds.length < turns ∧ if now then (kinds.reverse.takeWhile id).length < N g else kinds.countP (!·) < links g) fun _ _ _ => renewing_iff] at k ⊢
    rwa [same, (Prod.mk.inj now).1, (Prod.mk.inj now).2]
  · exact (PMF.map_comp ..).trans (Eq.trans (congrArg (PMF.map · _) (funext fun o => by cases o <;> rfl)) (PMF.map_comp ..).symm)
  · rintro m g ⟨ρ, _ | b⟩ x y s
    · refine Eq.trans ?_ (once _).symm
      simp only [Seats.through, LinkingByKey.Simulator.linked, Relation.withLinks, Option.elim, Option.map, stays]; exact Eq.symm (PMF.map_comp ..)
    · let told := Q.told R ρ m g b
      have long : told.length - 1 = Q.draws ρ b.requests := by simp [told, Seats.told]
      have at' r (lt : r < Q.draws ρ b.requests + 1) d : told.getD r d = (Q.seat ρ b.requests r, R.shown (Q.seat ρ b.requests r) m g (b.map (Prod.map Q.request id))) := by simp [told, Seats.told, lt]
      have draw {α} (p : ℕ → PMF α) {a b : ℕ} (e : a = b) : (PMF.uniformOfFintype (Fin (a + 1))).bind (p ·) = (PMF.uniformOfFintype (Fin (b + 1))).bind (p ·) := e ▸ rfl
      let p (r : ℕ) := let one := told.getD r (Q.seat ρ [] 0, default); (X.simulator.prove s.2 (one.1, b.map (Prod.map Q.request id)) one.2).map fun out => (((one.1, out.1.1), out.1.2), out.2)
      have e : (X.moved Q' P).simulator.prove s.2 (ρ, b) told = _ := draw p long
      refine (congrArg (PMF.map _) e).trans ((PMF.map_bind ..).trans (congrArg (PMF.bind _) (funext fun r => ?_)))
      simp only [p, at' r r.2, Seats.through, LinkingByKey.Simulator.linked, Relation.withLinks, Seats.any, Option.elim, Option.map, stays, BatchOf.requests_map]; exact (PMF.map_comp ..).trans (Eq.symm (PMF.map_comp ..))
/-- Links that serve all keys. -/
theorem Batched.byKey_hides {X : Batched lam Key M G Rq Told} {R : Relation Key M G (BatchOf Rq) Told} {N links turns ζ} (k : ZeroKnowledge R.withLinks X.named.linking.argument (renewing links N turns) X.named.simulator.linked ζ) : let Y := X.byKey.named
    ZeroKnowledge R.withLinks (Y.linking.argument fun _ => ()) (byGroup (fun _ => ()) turns fun _ => renewing links N turns) (Y.simulator.linked _) ζ := by
  have k := (ByKey.linked_iff.2 (k.alone (X.named.linking.extractor X.named.extractor))).zeroKnowledge
  rwa [← ByKey.oneGroup (turns := turns) (budget := renewing links N turns) fun _ _ k => k.1] at k
namespace BatchedByKey
variable {T : Type}
abbrev Hearing (X : BatchedByKey lam Key M G Rq Told Group) (T : Type) := (X.batching.linkingByKey X.linking).Simulator T
/-- The same steps with this simulator. -/
abbrev hearing (X : BatchedByKey lam Key M G Rq Told Group) (S : X.Hearing T) : BatchedByKey lam Key M G Rq T Group := { X with simulator := S }
def ifPassesHearing {Passes : Prop} {keyed : Passes → BatchedByKey lam Key M G Rq Told Group} (S : ∀ passes, (keyed passes).Hearing T) : (ifPasses Passes keyed).Hearing T :=
  if passes : Passes then cast (congrArg (Hearing · T) (dif_pos passes).symm) (S passes) else cast (congrArg (Hearing · T) (by unfold ifPasses; rw [dif_neg passes] : refusing = ifPasses Passes keyed)) ⟨⟨Empty, .pure none, nofun, nofun⟩, fun _ => nofun⟩
/-- Hiding with links, by a simulator that reads marked requests alone. -/
def Hides (X : BatchedByKey lam Key M G Rq Told Group) (S : X.Hearing T) (R : Relation Key M G (BatchOf Rq) T) (group : Key → Group) (N links : Group → ℕ) (turns : ℕ) (ζ : ℕ → ℝ≥0∞) : Prop := let Y := (X.hearing S).named
  ZeroKnowledge R.withLinks (Y.linking.argument group) (byGroup group turns fun g => renewing (links g) (N g) turns) (Y.simulator.linked group) ζ ∧ S.toSimulator.ReadsOnly BatchOf.marked
theorem ifPasses_hides {Passes : Prop} {keyed : Passes → BatchedByKey lam Key M G Rq Told Group} {S : ∀ passes, (keyed passes).Hearing T} {R group N links turns ζ} (k : ∀ passes, (keyed passes).Hides (S passes) R group N links turns ζ) :
    (ifPasses Passes keyed).Hides (ifPassesHearing S) R group N links turns ζ := by
  have move {X Y : BatchedByKey lam Key M G Rq Told Group} (e : X = Y) {S : X.Hearing T} (k : X.Hides S R group N links turns ζ) : Y.Hides (cast (congrArg (Hearing · T) e) S) R group N links turns ζ := by cases e; exact k
  unfold ifPassesHearing; split <;> rename_i p
  · exact move (dif_pos p).symm (k p)
  · exact move (X := refusing) (by unfold ifPasses; rw [dif_neg p]) ⟨(Proof.without_keys (E := ⟨fun _ _ _ => none, fun _ _ _ => none⟩) (α := 0) (β := 0) (ε := 0) rfl (PMF.pure_map _ _)).zeroKnowledge, nofun⟩
end BatchedByKey
end CommitAndProve.Preprocessing
namespace CommitAndProve.Architecture.FromKeyed
variable {lam : ℕ} {C : Preprocessing.Claims} {D : (claims C).OnBatches} {derive : C.Spec → C.Par → C.PublicParameters} {Group : C.PublicParameters → Type} {group : ∀ pp, C.Key pp → Group pp}
  {X : ∀ pp, Preprocessing.BatchedByKey lam (C.Key pp) (C.Model pp) (C.Safeguards pp) (C.Request pp) (D.Told pp) (Group pp)} {N most : ∀ pp, Group pp → ℕ} {turns : C.PublicParameters → ℕ} {T : C.PublicParameters → Type}
def hearing (S : ∀ pp, (X pp).Hearing (T pp)) : (byKeyInBatches D derive group X N most turns).Hearing T := ⟨fun pp => batchSimulator _ _ _ (X pp).linking (S pp), fun pp => linkedBatchSimulator _ _ _ (X pp).linking (S pp)⟩
theorem byKeyInBatches_hides {S : ∀ pp, (X pp).Hearing (T pp)} {declared ζ}
    (k : ∀ spec par, let pp := derive spec par; (X pp).Hides (S pp) ⟨fun _ _ _ _ => True, fun key batch => D.room pp key batch.requests, fun key m s => declared pp key (both m s)⟩ (group pp) (N pp) (most pp) (turns pp) ζ) :
    (byKeyInBatches D derive group X N most turns).HidesFromAnyClients declared (hearing S) ζ := fun spec par => by
  refine ⟨?_, readsOnly _ _ (k spec par).2⟩
  have y := isArgument_inBatches _ _ _ _ (Preprocessing.IsArgumentWithLinksByKey.of_linked ((k spec par).1.alone (((X _).batching.linkingByKey (X _).linking).extractor _ ((X _).batching.extractor (X _).extractor))))
  have e : relation (⟨fun _ _ _ _ => True, fun key batch => D.room _ key batch.requests, fun key m s => declared _ key (both m s)⟩ : Preprocessing.Relation _ _ _ _ _) = D.any declared (derive spec par) :=
    congrArg (Relation.mk _ _) (funext₂ fun _ data => congrArg (declared _ _ ·) (both_eq data))
  exact ⟨e ▸ y.1.zeroKnowledge, e ▸ y.2.zeroKnowledge⟩
end CommitAndProve.Architecture.FromKeyed
namespace KL.Keyed.InBatches
open FlashProve FlashProve.Compiler VerifiableInference Paths Counted
open CommitAndProve (OracleAlgorithm prob PrCoins BatchOf)
open CommitAndProve.Preprocessing
open Keyed.Proof.Sound Indexed.Proof
variable {M Mode Tag Weights Safeguard Key T : Type} {modes : Modes M Weights Safeguard ℕ} {place : Mode × Tag → M}
def toldWithTags {Rq : Type} (Tag : Type) (R : Relation Key Weights Safeguard Rq T) : Relation (Key × Tag) Weights Safeguard Rq T := ⟨(R.holds ·.1), (R.takes ·.1), (R.shown ·.1)⟩
section
variable (X : Sealing (Indexed.paired modes place)) (part : Committed modes.Name Safeguard) (Fits : M → List Token → List Token → Prop)
  (provider : Provider M Weights Safeguard modes.model.Randomness part.Randomness) (key : Key → Mode) (index : DeterministicOracleAlgorithm (Key → Paths.Indexed Tag))
open CommitAndProve.Preprocessing.Wrap (on) in
def indexedTelling {rule} (S : ((directBatches modes part Fits provider (tagged place key)).linking (directLinks modes part Fits provider (tagged place key))).Simulator T) :
    ((indexedBatchesBy X part Fits provider key index rule).linking (indexedLinksBy X part Fits provider key index rule)).Simulator T where
  State := (Key → Paths.Indexed Tag) × (Sealed × Sealed) × S.State
  start := S.start.bind fun started => started.elim (.pure none) fun ((_, files), st) => (on S.answer index st).map fun (made, _, st) =>
    some (((((), ()), fun name => ((key name, made name), key name, (made name).tag, (made name).sealed)), files), made, (files.1.1, files.2.1), st)
  answer := fun (made, heads, st) input => (S.answer st input).map fun out => (out.1, made, heads, out.2)
  prove := fun (made, heads, st) (name, batch) told => (S.prove st ((name, (made name).tag), batch) told).bind fun out =>
    (on S.answer (pasted X part (key name) (made name) heads.1 heads.2 out.1.1) out.2).map fun (shared, _, st) => ((shared, out.1.2), made, heads, st)
  renew := fun (made, heads, st) => (S.renew st).map fun out => (out.1, made, ((heads.1.1, out.1.1.1), (heads.2.1, out.1.1.2)), out.2)
variable {X part Fits provider key index}
namespace Proof
variable {rule : HashRule} {first each turns links N : ℕ} (brief : Brief X index (part := part) rule first each) {R : Relation Key Weights Safeguard (BatchOf Asked) T}
theorem carriesTold : (wraps Fits provider key brief turns).Carries (toldWithTags Tag R).withLinks R.withLinks (renewing links N turns) (renewing links N turns) := by
  refine ⟨fun _ _ _ _ _ => id, fun _ _ _ => id, fun _ _ _ _ r => by cases r <;> rfl, fun all served x serves => ?_⟩
  obtain ⟨_, request⟩ := x
  simp only [renewing, List.length_map, List.countP_map, ← List.map_reverse, List.takeWhile_map, Function.comp_def, Prod.map_snd, id] at serves ⊢
  exact ⟨serves, serves.1⟩
def simulatesTold (brief : Brief X index (part := part) plainly first each) (S : (directLinked modes part Fits provider (tagged place key)).Simulator T) :
    (wraps Fits provider key brief turns).Simulates S.linked (indexedTelling X part Fits provider key index S).linked where
  state made files st := (st.1, made, heads files st.1, st.2)
  start := by
    have k s := on_map (answer := S.answer) (answer' := S.linked.answer) (none, ·) (fun _ _ => rfl) id index s
    simp only [id, bind_done] at k
    simp only [Linking.Simulator.linked, indexedTelling, wraps, plainly_eq, PMF.map_bind, PMF.bind_map, Function.comp_def] at k ⊢
    refine congrArg _ (funext fun | none => PMF.pure_map .. | some _ => ?_)
    simp only [Option.map_some, Option.elim_some, k, PMF.map_comp]; rfl
  answer _ _ _ _ := by simp only [Linking.Simulator.linked, indexedTelling, PMF.map_comp]; rfl
  prove made files st x shown := by
    have (d : DeterministicOracleAlgorithm Shared) (own : List Own) (s) := on_map (answer := S.answer) (answer' := S.linked.answer) (st.1, ·) (fun _ _ => rfl) (fun shared => (.inr (st.1, shared, own) : Link ⊕ (Option Link × Shared × List Own))) d s
    obtain ⟨name, _ | request⟩ := x <;> cases shown <;>
      simp only [Linking.Simulator.linked, indexedTelling, wraps, plainly_eq, PMF.map_bind, PMF.bind_map, PMF.map_comp, Function.comp_def, Wrap.on, PMF.pure_map] at this ⊢
    iterate 3 rfl
    refine congrArg _ (funext fun o => ?_)
    erw [this, PMF.map_comp]; rfl
theorem ideal_sameTold (rule rule') (S : (directLinked modes part Fits provider (tagged place key)).Simulator T) (model guard V Z) :
    idealExp R.withLinks (indexedLinked X part Fits provider key index rule).argument (indexedTelling X part Fits provider key index S).linked model guard V Z =
      idealExp R.withLinks (indexedLinked X part Fits provider key index rule').argument (indexedTelling X part Fits provider key index S).linked model guard V Z := by
  simp only [idealExp, Wraps.ideal_loop]
  refine congrArg (PMF.bind _) (funext fun | none => rfl | some (_, s) => congrArg (PMF.map some) (congrArg (fun g => Wrap.loop ⟨_, _, g⟩ Z _ _ s) (funext₂ fun _ ⟨_, x⟩ => ?_)))
  cases x <;> simp only [Linking.Simulator.linked, Relation.withLinks, Option.map] <;> rfl
end Proof
open KL.Keyed.InBatches.Proof
variable {first each turns links N : ℕ} {R : Relation Key Weights Safeguard (BatchOf Asked) T}
  (short : FewAlg index first Any ∧ ∀ mode made model safeguard proof, FewAlg (Indexed.pasted X part mode made model safeguard proof) each Any)
include short
attribute [local irreducible] endRule realExp idealExp in
theorem indexedHidesTold {S : (directLinked modes part Fits provider (tagged place key)).Simulator T} {ζ} (below : ZeroKnowledge (toldWithTags Tag R).withLinks (directLinked modes part Fits provider (tagged place key)).argument (renewing links N turns) S.linked ζ) :
    ZeroKnowledge R.withLinks (indexedLinked X part Fits provider key index endRule).argument (renewing links N turns) (indexedTelling X part Fits provider key index S).linked
      fun queries => ζ (queries + turns * each + first) + 1 / 2 ^ 250 := by
  obtain ⟨brief, brief'⟩ := brief_of short
  intro model guard t V Z fair bound
  obtain ⟨near, once⟩ := (wraps Fits provider key brief turns).zeroKnowledge (carriesTold brief) (simulatesTold brief S) below model guard t V Z fair bound
  rw [ideal_sameTold endRule plainly]
  exact ⟨near_ruled (fun h e => real_same brief brief' e.symm model guard V Z) near, once⟩
end
variable (Y : Outer (Indexed.paired modes place)) (part : Committed modes.Name Safeguard) (Fits : M → List Token → List Token → Prop)
  (provider : (Bool → Paths.Indexed Tag) → Provider M Weights Safeguard modes.model.Randomness part.Randomness) (key : Key → Mode) (index : DeterministicOracleAlgorithm (Key → Paths.Indexed Tag))
/-- As batched, with the simulator that hears. -/
def heard (model : Commitment → QueryLog → Option Weights) (safeguard : Commitment → QueryLog → Option Safeguard) (inner : BySlot M) (turns : ℕ) : Batched 256 Key Weights Safeguard Asked Heard := let P := Once.serving Y part provider
  (ahead Y part Fits provider key index).batched (belowBatches Y part Fits provider key index) ⟨fun _ sealed => model sealed.1, fun _ sealed => safeguard sealed.1⟩
    (indexedTelling Y.inner part Fits P key index (hearingSimulator modes part Fits P (tagged place key) inner turns))
variable {Y part Fits provider key index} {R : Relation Key Weights Safeguard (BatchOf Asked) Heard} {model : Commitment → QueryLog → Option Weights} {safeguard : Commitment → QueryLog → Option Safeguard} {inner : BySlot M} {n m first each links N turns : ℕ}
open Keyed.Once in
theorem hidesAhead (once : FewAlg Y.make n Any ∧ Y.make.underRule endRule = Y.make)
    (pastes : ∀ made own : Bool → Paths.Indexed Tag, (∀ c π, FewAlg (Once.pasted modes.model modes.randomString ((Y.keys made).1, own false) c π) m Any) ∧ ∀ c π, FewAlg (Once.pasted part modes.randomString ((Y.keys made).2, own true) c π) m Any)
    {ζ ζ'} (hidden : ZeroKnowledge (toldWithTags Tag R).withLinks (directLinked modes part Fits (serving Y part provider) (tagged place key)).argument (renewing links N turns)
      (hearingSimulator modes part Fits (serving Y part provider) (tagged place key) inner turns).linked ζ)
    (short : FewAlg index first Any ∧ ∀ mode made model safeguard proof, FewAlg (Indexed.pasted Y.inner part mode made model safeguard proof) each Any)
    (small : ∀ q ≤ 2 ^ 64, ζ (q + (n + 2 * (n + m)) + turns * each + first) + 1 / 2 ^ 250 + 1 / 2 ^ 250 ≤ ζ') : let X := (heard Y part Fits provider key index model safeguard inner turns).named
    ZeroKnowledge R.withLinks X.linking.argument (renewing links N turns) X.simulator.linked fun queries => if queries ≤ 2 ^ 64 then ζ' else 1 := by
  rw [heard, CommitKeys.batched_named]
  refine fun w s t V Z fair few => (CommitKeys.zeroKnowledge (O := atop Y part Fits provider key index) (fun f => ⟨_, Proof.index_runs f⟩) (Proof.brief once pastes) (indexedHidesTold short hidden) w s t V Z fair few).imp_left fun near => ?_
  dsimp only; split; · exact near.trans (small _ ‹_›)
  exact iSup_le fun T => max_le (tsub_le_self.trans (CommitAndProve.Pr_le_one ..)) (tsub_le_self.trans (CommitAndProve.prob_le_one ..))
theorem heardBlind : (heard Y part Fits provider key index model safeguard inner turns).simulator.toSimulator.ReadsOnly BatchOf.marked := by
  rintro ⟨made, heads, state, log, turn⟩ name x x' _ e
  simp only [heard, CommitKeys.batched, CommitKeys.simulator, indexedTelling, hearingSimulator, e]
namespace Late
open Keyed.Once Keyed.Once.Proof InBatches.Proof
section
variable (X : Sealing (Indexed.paired modes place)) (part : Committed modes.Name Safeguard) (Fits : M → List Token → List Token → Prop)
  (provider : Provider M Weights Safeguard modes.model.Randomness part.Randomness) (key : Key → Mode)
open CommitAndProve.Preprocessing.Wrap (on) in
def telling {rule} (S : (directLinked modes part Fits provider (tagged place key)).Simulator T) : (linkedBy X part Fits provider key rule).Simulator T where
  State := (Sealed × Sealed) × S.State
  start := S.start.map (Option.map fun ((_, files), st) => (((((), ()), fun name => (key name, key name)), files), (files.1.1, files.2.1), st))
  answer := fun (heads, st) input => (S.answer st input).map fun out => (out.1, heads, out.2)
  prove := fun (heads, st) (name, batch) told => (on S.answer (X.make (key name)) st).bind fun (made, _, st) => (S.prove st ((name, made.tag), batch) told).bind fun out =>
    (on S.answer (pasted X part (key name) made heads.1 heads.2 out.1.1) out.2).map fun (shared, _, st) => ((((made.tag, made.sealed), shared), out.1.2), heads, st)
  renew := fun (heads, st) => (S.renew st).map fun out => (out.1, ((heads.1.1, out.1.1.1), (heads.2.1, out.1.1.2)), out.2)
variable {X part Fits provider key}
namespace Proof
variable {tag : Tag} {rule : HashRule} {first each turns links N : ℕ} {R : Relation Key Weights Safeguard (BatchOf Asked) T}
theorem carriesTold (brief : Brief X (part := part) rule first each) : (lazily Fits provider key tag brief turns).Carries (toldWithTags Tag R).withLinks R.withLinks (renewing links N turns) (renewing links N turns) := by
  refine ⟨fun _ _ _ _ _ => id, fun _ _ _ => id, fun _ _ _ _ r => by cases r <;> rfl, fun all served x serves => ?_, fun _ _ serves => serves.1⟩
  obtain ⟨_, request⟩ := x
  simp only [renewing, List.length_map, List.countP_map, ← List.map_reverse, List.takeWhile_map, Function.comp_def, Prod.map_snd, id] at serves ⊢
  exact serves
def simulatesTold (brief : Brief X (part := part) plainly first each) (S : (directLinked modes part Fits provider (tagged place key)).Simulator T) :
    (lazily Fits provider key tag brief turns).Simulates R.withLinks S.linked (telling X part Fits provider key S).linked where
  state files st := (st.1, heads files st.1, st.2)
  start := by simp only [Linking.Simulator.linked, telling, PMF.map_comp]; exact congrArg (PMF.map · _) (funext fun | none => rfl | some _ => rfl)
  answer _ _ _ := by simp only [Linking.Simulator.linked, telling, PMF.map_comp]; rfl
  prove files st x _ _ := by
    have k {α β} (g : α → β) (d : DeterministicOracleAlgorithm α) (s) := on_map (answer := S.answer) (answer' := S.linked.answer) (st.1, ·) (fun _ _ => rfl) g d s
    have j (d : DeterministicOracleAlgorithm (Paths.Indexed Tag)) (s) := k id d s
    simp only [id, bind_done] at j
    obtain ⟨name, _ | request⟩ := x <;>
      simp only [Relation.withLinks, Option.map_none, Option.map_some, Linking.Simulator.linked, telling, lazily, plainly_eq, PMF.map_bind, PMF.bind_map, PMF.map_comp, Function.comp_def, Wrap.on, PMF.pure_map, Option.elim, PMF.pure_bind] at k j ⊢
    · rfl
    erw [j, PMF.bind_map]
    refine congrArg _ (funext fun a => congrArg _ (funext fun o => ?_))
    erw [k, PMF.map_comp]; rfl
theorem ideal_sameTold (rule rule') (S : (directLinked modes part Fits provider (tagged place key)).Simulator T) (model guard V Z) :
    idealExp R.withLinks (linkedBy X part Fits provider key rule).argument (telling X part Fits provider key S).linked model guard V Z =
      idealExp R.withLinks (linkedBy X part Fits provider key rule').argument (telling X part Fits provider key S).linked model guard V Z := by
  simp only [idealExp, Wraps.ideal_loop]
  refine congrArg (PMF.bind _) (funext fun | none => rfl | some (_, s) => congrArg (PMF.map some) (congrArg (fun g => Wrap.loop ⟨_, _, g⟩ Z _ _ s) (funext₂ fun _ ⟨_, x⟩ => ?_)))
  cases x <;> simp only [Linking.Simulator.linked, Relation.withLinks, Option.map] <;> rfl
end Proof
open KL.Keyed.InBatches.Late.Proof
variable {first each turns links N : ℕ} {R : Relation Key Weights Safeguard (BatchOf Asked) T} (tag : Tag)
  (short : (∀ mode, FewAlg (X.make mode) first Any) ∧ ∀ mode made model safeguard proof, FewAlg (Indexed.pasted X part mode made model safeguard proof) each Any)
include tag short
attribute [local irreducible] endRule realExp idealExp in
theorem hidesTold {S : (directLinked modes part Fits provider (tagged place key)).Simulator T} {ζ} (below : ZeroKnowledge (toldWithTags Tag R).withLinks (directLinked modes part Fits provider (tagged place key)).argument (renewing links N turns) S.linked ζ) :
    ZeroKnowledge R.withLinks (linkedBy X part Fits provider key endRule).argument (renewing links N turns) (telling X part Fits provider key S).linked fun queries => ζ (queries + turns * (each + first)) + 1 / 2 ^ 250 := by
  have brief := (Late.Proof.brief_of short).1
  intro model guard t V Z fair bound
  obtain ⟨near, once⟩ := (lazily Fits provider key tag brief turns).zeroKnowledge (Late.Proof.carriesTold brief) (Late.Proof.simulatesTold brief S) below model guard t V Z fair bound
  rw [Late.Proof.ideal_sameTold endRule plainly]
  exact ⟨near_ruled (fun h e => Late.Proof.real_same plainly endRule e.symm model guard V Z) near, once⟩
end
variable (Y part Fits provider key model safeguard inner turns) in
/-- As Late.batched, with the simulator that hears. -/
def heard : Batched 256 Key Weights Safeguard Asked Heard := let P := serving Y part provider
  (late Y part Fits provider key).batched (batchesBy Y.inner part Fits P key endRule) ⟨fun _ sealed => model sealed.1, fun _ sealed => safeguard sealed.1⟩
    (telling Y.inner part Fits P key (hearingSimulator modes part Fits P (tagged place key) inner turns))
theorem hidesLate (tag : Tag) (once : FewAlg Y.make n Any ∧ Y.make.underRule endRule = Y.make)
    (pastes : ∀ made own : Bool → Paths.Indexed Tag, (∀ c π, FewAlg (Once.pasted modes.model modes.randomString ((Y.keys made).1, own false) c π) m Any) ∧ ∀ c π, FewAlg (Once.pasted part modes.randomString ((Y.keys made).2, own true) c π) m Any)
    {ζ ζ'} (hidden : ZeroKnowledge (toldWithTags Tag R).withLinks (directLinked modes part Fits (serving Y part provider) (tagged place key)).argument (renewing links N turns)
      (hearingSimulator modes part Fits (serving Y part provider) (tagged place key) inner turns).linked ζ)
    (short : (∀ mode, FewAlg (Y.inner.make mode) first Any) ∧ ∀ mode made model safeguard proof, FewAlg (Indexed.pasted Y.inner part mode made model safeguard proof) each Any)
    (small : ∀ q ≤ 2 ^ 64, ζ (q + (n + 2 * (n + m)) + turns * (each + first)) + 1 / 2 ^ 250 + 1 / 2 ^ 250 ≤ ζ') : let X := (heard Y part Fits provider key model safeguard inner turns).named
    ZeroKnowledge R.withLinks X.linking.argument (renewing links N turns) X.simulator.linked fun queries => if queries ≤ 2 ^ 64 then ζ' else 1 := by
  rw [heard, CommitKeys.batched_named]
  let O := atop Y part Fits provider key
  have brief : FewAlg O.index n fun made => (∀ c π, FewAlg (O.pasteModel made.1 c π) (n + m) Any) ∧ ∀ c π, FewAlg (O.pasteSafeguards made.2 c π) (n + m) Any :=
    FewAlg.bind once.1 (fun x _ => ⟨fun _ _ => FewAlg.bind once.1 (fun y _ => ((pastes x y).1 ..).mono (fun _ => id) (by omega)) le_self_add, fun _ _ => FewAlg.bind once.1 (fun y _ => ((pastes x y).2 ..).mono (fun _ => id) (by omega)) le_self_add⟩) le_rfl
  refine fun w s t V Z fair few => (CommitKeys.zeroKnowledge (O := O) (fun _ => ⟨Late.Proof.lateNames Y.inner part Fits (serving Y part provider) key endRule, rfl⟩) brief (hidesTold tag short hidden) w s t V Z fair few).imp_left fun near => ?_
  dsimp only; split; · exact near.trans (small _ ‹_›)
  exact iSup_le fun T => max_le (tsub_le_self.trans (CommitAndProve.Pr_le_one ..)) (tsub_le_self.trans (CommitAndProve.prob_le_one ..))
theorem heardBlind : (heard Y part Fits provider key model safeguard inner turns).simulator.toSimulator.ReadsOnly BatchOf.marked := by
  rintro ⟨heads, state, log, turn⟩ name x x' _ e
  simp only [heard, CommitKeys.batched, CommitKeys.simulator, telling, hearingSimulator, e]
end Late
end KL.Keyed.InBatches
