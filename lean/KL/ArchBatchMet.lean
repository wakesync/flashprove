-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/ArchBatchMet.lean: the tops for batches aren't empty. One rule of the places follows the sizes, draws nothing and takes the batches that have room; providers exist for every form, with keys too; and tries are kept.
Limits. With shared slots the rule takes lists of valid requests and empty entries, which stand at the numbers that a longer request covers. That the checks pass behind the programs' yeses, with right and wrong requests: KL/ArchRequestMet. -/
import KL.ArchBatchSizes
import KL.FinalBatches
noncomputable section
open scoped ENNReal Classical
namespace KL.Arch.InBatches
open KL.Klv hiding turns Asked
open KL.Final FlashProve FlashProve.Compiler VerifiableInference CommitAndProve.Preprocessing
open CommitAndProve (BatchOf)
open KL.Keyed.InBatches (Asked)
open KL.Keyed.InOrder (itsFirst)
open Keyed.InOrder.OwnCounts (Order)
open Arch.Shared (Room room)
/-- The requests as the files read them. -/
abbrev clients (l : List Request) : List ClientRequest := l.map fun x => Keyed.alone x.score x.below
/-- With shared slots each entry is a valid request, or empty. -/
def Plain (files : PublicFiles) (l : List Request) : Prop := files.shared → ∀ x ∈ l, size x = 0 ∨ (Ends.request x.text x.reply).Valid files.schedules.terms
/-- One request in so many numbers, with empty entries between. -/
def spacedOut (width : ℕ) (l : List Request) : List Request := l.flatMap (· :: List.replicate (width - 1) ⟨[], [], fun _ => 0, 0, 0, 0⟩)
/-- **What a room takes**: each plain batch that some of its places admit; each well-formed request that it takes alone; with whole slots any such requests, up to the number of slots;
with slots shared by spans a well-formed request in each slot, of which there are at least eight; and with a classifier well-formed requests up to half the slots. -/
def TakesAll (files : PublicFiles) (total : Prop) (one : Request → Prop) (takes : List Request → Prop) : Prop := let slots := files.schedules.slots; let spans := files.schedules.spans
  (total → ∀ places l, Plain files l → files.Admitted places (clients l) → takes l) ∧ (∀ x, files.WellFormed x.text x.reply → one x → takes [x]) ∧ (¬files.shared → ∀ l, l ≠ [] → l.length ≤ slots → (∀ x ∈ l, one x) → takes l) ∧
    (total → files.shared → (spans ≠ 0 → spans * 8 ≤ slots) ∧ ∀ l, (∀ x ∈ l, files.WellFormed x.text x.reply) → if spans = 0 then l.length ≤ slots / 2 → takes l else spans * l.length ≤ slots → takes (spacedOut spans l))
namespace Proof
theorem length_eq (x : Request) : (Ends.request x.text x.reply).length = size x := by simp [Ends.request, Ends.Request.length, Request.text, Request.words, List.ofFn_succ, size]
/-- Places that admit a plain batch admit each batch of its sizes that has room somewhere. -/
theorem swap {files : PublicFiles} {m m' l l'} (e : sizes files l' = sizes files l) (plain : Plain files l') (k' : files.Admitted m (clients l')) (k : files.Admitted m' (clients l)) : files.Admitted m (clients l) := by
  obtain ⟨_, _, _ | _⟩ := files; · exact k
  refine ⟨k.1, ?_⟩
  have a := k.2; have b := k'.2
  unfold Says.Further.placed at a b ⊢
  split <;> rename_i z
  · rwa [if_pos z] at a
  rw [if_neg z] at b
  intro i t mem r valid
  simp only [System.texts, clients, List.getElem?_map, Option.mem_def, Option.map_eq_some_iff] at mem
  obtain ⟨_, ⟨x, at', rfl⟩, rfl⟩ := mem
  have same : (l'.map size)[i]? = .some (size x) := by rw [show l'.map size = l.map size from e, List.getElem?_map, at']; rfl
  obtain ⟨y, at'', long⟩ := Option.map_eq_some_iff.1 (List.getElem?_map.symm.trans same)
  have u : r.length = size x := length_eq x
  have fine := (plain rfl y (List.mem_of_getElem? at'')).resolve_left (by have := valid.2.1; omega)
  have := b i (y.text, y.reply) (by simp only [System.texts, clients, List.getElem?_map, at'']; rfl) fine
  rwa [length_eq, long, ← u] at this
theorem placedBy {Mode Room : Type} {room : Mode → Room} (onto : room.Surjective) (files : Room → PublicFiles) (Admits : Mode → List ClientRequest → Prop)
    (swap : ∀ m m' l l', room m = room m' → sizes (files (room m')) l' = sizes (files (room m')) l → Plain (files (room m')) l' → Admits m (clients l') → Admits m' (clients l) → Admits m (clients l)) :
    ∃ placing : Placing room, (placing.draws = 0 ∧ placing.Follows fun ρ => sizes (files ρ)) ∧ ∀ mode l, Plain (files (room mode)) l → Admits mode (clients l) → placing.takes Admits (room mode) l := by
  let Some ρ told mode := room mode = ρ ∧ ∃ l, sizes (files ρ) l = told ∧ Plain (files ρ) l ∧ Admits mode (clients l)
  let pick ρ told := if some : ∃ mode, Some ρ told mode then some.choose else (onto ρ).choose
  refine ⟨⟨0, fun ρ l _ => pick ρ (sizes (files ρ) l), fun ρ l _ => by dsimp only [pick]; split <;> rename_i k; exacts [k.choose_spec.1, (onto ρ).choose_spec]⟩, ⟨rfl, fun ρ _ _ e => ⟨rfl, congrArg (fun t _ => pick ρ t) e⟩⟩, fun mode l p k _ _ => ?_⟩
  have some : ∃ other, Some (room mode) (sizes (files (room mode)) l) other := ⟨mode, rfl, l, rfl, p, k⟩
  obtain ⟨a, l', b, c, d⟩ := some.choose_spec
  exact (congrArg (Admits · _) (dif_pos some)).mpr (swap _ _ _ _ a b c d k)
theorem whole {files : PublicFiles} (no : ¬files.shared) (places) {l : List Request} (few : l.length ≤ files.schedules.slots) (each : ∀ x ∈ l, ∃ other, files.Admitted other (clients [x])) : files.Admitted places (clients l) := by
  obtain ⟨_, _, _ | _⟩ := files; swap; · exact absurd rfl no
  exact ⟨(List.length_map _).trans_le few, List.forall_mem_map.2 fun x m => let ⟨_, k⟩ := each x m; k.2 _ (.head _)⟩
theorem takesAll (setup : Setup) {total : Prop} {one takes} (all : total → ∀ places l, Plain setup l → setup.Admitted places (clients l) → takes l) (alone : ∀ x, one x → total ∧ ∃ places, setup.Admitted places (clients [x])) : TakesAll setup total one takes := by
  have valid (x : Request) (fit : setup.WellFormed x.text x.reply) : (Ends.request x.text x.reply).Valid setup.schedules.terms := fit.2.2.more (Final.Proof.facts setup).2.2.2.1.2.1
  refine ⟨all, fun x fit k => let ⟨t, places, y⟩ := alone x k; all t places _ (fun _ => List.forall_mem_singleton.2 (.inr (valid x fit))) y, fun no l some few each => ?_, fun t shared => ⟨fun nz => ?_, fun l each => ?_⟩⟩
  · obtain ⟨x, m⟩ := List.exists_mem_of_ne_nil l some
    obtain ⟨t, places, -⟩ := alone x (each x m)
    exact all t places l (absurd · no) (whole no _ few fun y m => (alone y (each y m)).2)
  · exact let ⟨_, a, b⟩ := (fullBatchesHavePlaces setup shared nz).1; Nat.le_of_dvd b a
  split <;> rename_i z <;> intro few
  · obtain ⟨places⟩ := (Final.Proof.facts setup).2.1
    refine all t places l (fun _ x m => .inr (valid x (each x m))) ?_
    obtain ⟨⟨_, _, _ | _⟩, _⟩ := setup; · cases shared
    exact ⟨(List.length_map _).trans_le (few.trans (Nat.div_le_self ..)), (if_pos z).mpr ⟨by simpa [System.texts] using few, List.forall_mem_map.2 (List.forall_mem_map.2 fun x m => valid x (each x m))⟩⟩
  obtain ⟨places, y⟩ := (fullBatchesHavePlaces setup shared z).2 _ (Keyed.alone (0 : Fin 42) (Request.below ⟨[], [], fun _ => 0, 0, 0, 0⟩)) (clients l) (fun v => absurd v.1 (Nat.lt_irrefl 0)) (by simpa using few) (.inl ⟨rfl, List.forall_mem_map.2 each⟩)
  refine all t places _ (fun _ x m => ?_) (by simpa only [spacedOut, spaced, clients, List.map_flatMap, List.flatMap_map, List.map_cons, List.map_replicate] using y)
  obtain ⟨x', m', e⟩ := List.mem_flatMap.1 m
  exact (List.mem_cons.1 e).elim (fun e => .inr (e ▸ valid x' (each x' m'))) fun e => .inl (List.eq_of_mem_replicate e ▸ rfl)
variable [Lifetime]
theorem inKits (pp : Keyed.OwnCounts.PublicParameters) (each : ∀ kit, (pp.kit kit).Passes) : ∃ placing : Placing (room (pp := pp)), (placing.draws = 0 ∧ placing.Follows fun ρ => sizes ((pp.kit ρ.1).room ρ.2)) ∧
    ∀ ρ : Room pp, TakesAll ((pp.kit ρ.1).room ρ.2) (¬(pp.kit ρ.1).first ρ.2) (fun x => ∃ places, (pp.kit ρ.1).Admitted ⟨ρ.2, places⟩ (clients [x])) (placing.takes (fun place => (pp.kit place.1).Admitted place.2) ρ) := by
  obtain ⟨placing, a, k⟩ := placedBy (room := room (pp := pp)) (fun ρ => ⟨⟨ρ.1, Arch.Rooms.home (each ρ.1) ρ.2⟩, rfl⟩) (fun ρ => (pp.kit ρ.1).room ρ.2) (fun place => (pp.kit place.1).Admitted place.2)
    (by rintro ⟨_, _, _⟩ ⟨_, _, _⟩ l l' ⟨⟩ b c d e; exact ⟨e.1, swap b c d.2 e.2⟩)
  exact ⟨placing, a, fun ρ => takesAll ((each ρ.1).rooms.setup ρ.2) (fun t places l p y => k ⟨ρ.1, ρ.2, places⟩ l p ⟨t, y⟩) fun _ ⟨places, y⟩ => ⟨y.1, places, y.2⟩⟩
/-- A room whose first program takes each of its batches that it has slots for. -/
theorem tried' {pp : Keyed.Rooms.PublicParameters} (passes : pp.Passes) (klr : Keyed.InOrder.Rostered passes.toAreRooms) (w s i) (first : pp.first i) : ∃ asked : pp.Mode, (itsFirst pp asked).1 = i ∧ (∀ spot, ⟨asked.1, spot⟩ = asked) ∧
    (∀ l : List Request, l.length ≤ (pp.room i).schedules.slots → pp.Admitted asked (clients l) → (pp.room (itsFirst pp asked).1).Admitted (itsFirst pp asked).2 (clients l)) ∧ 0 < (pp.room i).schedules.slots ∧ 0 < (pp.room asked.1).schedules.slots ∧
    ∀ (c : Fin 42), ∀ heat ≤ 320, ∃ x : Request, (x.score = c ∧ x.temperature = heat) ∧ pp.relation.holds (asked, c) w s x.below ∧ ∀ n ≤ (pp.room asked.1).schedules.slots, pp.Admitted asked (clients (List.replicate n x)) := by
  obtain ⟨asked, ran, one, each⟩ := Arch.Proof.triedCool passes klr w s i first
  have no := Keyed.InOrder.wholeBesideFirst passes ⟨i, first⟩
  have k {a b : PublicFiles} (x : ¬a.shared) (y : ¬b.shared) (e : b.schedules.terms = a.schedules.terms) {m m' l} (n : List.length l ≤ b.schedules.slots) (v : a.Admitted m l) : b.Admitted m' l := by
    obtain ⟨_, _, _ | _⟩ := a <;> obtain ⟨_, _, _ | _⟩ := b <;> first | exact ⟨n, e ▸ v.2⟩ | exact absurd rfl x | exact absurd rfl y
  obtain ⟨_, -, ⟨-, u⟩, v⟩ := each 0 0 (Nat.zero_le _)
  refine ⟨asked, ran, one, fun l few y => k (no _) (no _) ((klr.ordered passes).1.terms _) (by rw [List.length_map, ran]; exact few) y.2, ran ▸ Keyed.AsRun.Proof.short v, Keyed.AsRun.Proof.short u.2, fun c heat mild => ?_⟩
  obtain ⟨x, ⟨rfl, e⟩, ⟨right, taken⟩, -⟩ := each c heat mild
  exact ⟨x, ⟨rfl, e⟩, right, fun n few => ⟨taken.1, whole (no _) _ (by simpa using few) fun y m => (List.eq_of_mem_replicate m).symm ▸ ⟨_, taken.2⟩⟩⟩
omit [Lifetime] in
theorem atPlace {pp : Keyed.OwnCounts.PublicParameters} (placing : Placing (room (pp := pp))) {kit} {asked : (pp.kit kit).Mode} (one : ∀ spot, ⟨asked.1, spot⟩ = asked) (l r) : placing.place ⟨kit, asked.1⟩ l r = ⟨kit, asked⟩ := by
  obtain ⟨i, spot⟩ := asked
  have at' := placing.stays ⟨kit, i⟩ l r
  generalize placing.place ⟨kit, i⟩ l r = m at at' ⊢
  obtain ⟨_, _, p⟩ := m; cases at'; exact congrArg _ (one p)
end Proof
variable [Lifetime] {copies : ℕ}

/-! ## Laws of the places -/

/-- **One rule meets all premises**: it draws nothing, follows the sizes, and takes what has room. For kits, alone means admitted alone at some places of the room. -/
theorem lawsExist :
    (∃ placings : OneSetup.Placings, (placings.BySizes ∧ ∀ pp passes, (placings pp passes).draws = 0) ∧ ∀ (pp : Keyed.OneSetup.PublicParameters) (_ : pp.Passes),
      TakesAll pp.files True ((Arch.OneSetup.relation Arch.OneSetup.alone pp).takes ()) ((OneSetup.onBatches placings).room pp ())) ∧
    (∃ placings : Rooms.Placings, (placings.BySizes ∧ ∀ pp passes, (placings pp passes).draws = 0) ∧ ∀ (pp : Keyed.Rooms.PublicParameters) (_ : pp.Passes) ρ,
      TakesAll (pp.room ρ) (¬pp.first ρ) ((Arch.Rooms.relation Arch.Rooms.alone pp).takes ρ) ((Rooms.onBatches placings).room pp ρ)) ∧
    (∃ placings : Any.Placings, (placings.BySizes ∧ ∀ pp passes, (placings pp passes).draws = 0) ∧ ∀ (pp : Keyed.Any.PublicParameters) (_ : pp.Passes) (ρ : pp.Name),
      TakesAll (pp.publicFiles ρ) (¬pp.first ρ) ((Arch.Any.relation Arch.Any.alone pp).takes ρ) ((Any.onBatches placings).room pp ρ)) ∧
    (∃ placings : Shared.Placings copies, (placings.BySizes ∧ ∀ pp passes, (placings pp passes).draws = 0) ∧ ∀ kept (pp : Keyed.OwnCounts.PublicParameters) (_ : pp.Passes copies) (ρ : Room pp),
      TakesAll ((pp.kit ρ.1).room ρ.2) (¬(pp.kit ρ.1).first ρ.2) (fun x => ∃ places, (pp.kit ρ.1).Admitted ⟨ρ.2, places⟩ (clients [x])) ((Shared.onBatches placings kept).room pp ρ)) ∧
    ∃ placings : Rooted.Placings copies, (placings.BySizes ∧ ∀ pp passes, (placings pp passes).draws = 0) ∧ ∀ kept (pp : Keyed.OwnRoot.PublicParameters) (_ : pp.Passes copies) (ρ : Room pp.kits),
      TakesAll ((pp.kits.kit ρ.1).room ρ.2) (¬(pp.kits.kit ρ.1).first ρ.2) (fun x => ∃ places, (pp.kits.kit ρ.1).Admitted ⟨ρ.2, places⟩ (clients [x])) ((Rooted.onBatches kept placings).room pp ρ) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · choose placings a k using fun (pp : Keyed.OneSetup.PublicParameters) (passes : pp.Passes) => Proof.placedBy (room := fun _ : pp.files.Places => ()) (fun _ => ⟨passes.first, rfl⟩) (fun _ => pp.files) pp.files.Admitted fun _ _ _ _ _ => Proof.swap
    exact ⟨placings, ⟨fun pp passes => (a pp passes).2, fun pp passes => (a pp passes).1⟩, fun pp passes => Proof.takesAll passes.setup (fun _ places l p y => ⟨passes, k pp passes places l p y⟩) fun x ⟨_, places, _, y⟩ => ⟨trivial, places, y⟩⟩
  · choose placings a k using fun (pp : Keyed.Rooms.PublicParameters) (passes : pp.Passes) => Proof.placedBy (room := fun mode : pp.Mode => mode.1) (fun ρ => ⟨Arch.Rooms.home passes ρ, rfl⟩) pp.room pp.Admitted
      (by rintro ⟨_, _⟩ ⟨_, _⟩ l l' ⟨⟩ b c d e; exact ⟨e.1, Proof.swap b c d.2 e.2⟩)
    refine ⟨placings, ⟨fun pp passes => (a pp passes).2, fun pp passes => (a pp passes).1⟩, fun pp passes ρ => Proof.takesAll (passes.rooms.setup ρ) (fun t places l p y => ⟨passes, k pp passes ⟨ρ, places⟩ l p ⟨t, y⟩⟩) ?_⟩
    rintro x ⟨-, ⟨_, places⟩, rfl, y⟩; exact ⟨y.1, places, y.2⟩
  · choose placings a k using fun (pp : Keyed.Any.PublicParameters) (passes : pp.Passes) => Proof.placedBy (room := fun mode : pp.Mode => mode.1) (fun ρ => ⟨Arch.Any.home passes ρ, rfl⟩) (fun ρ => pp.publicFiles ρ) pp.Admitted
      (by rintro ⟨_, _⟩ ⟨_, _⟩ l l' ⟨⟩ b c d e; exact ⟨e.1, Proof.swap b c d.2 e.2⟩)
    refine ⟨placings, ⟨fun pp passes => (a pp passes).2, fun pp passes => (a pp passes).1⟩, fun pp passes ρ => Proof.takesAll (passes.keys.setup ρ) (fun t places l p y => ⟨passes, k pp passes ⟨ρ, places⟩ l p ⟨t, y⟩⟩) ?_⟩
    rintro x ⟨-, ⟨_, places⟩, rfl, y⟩; exact ⟨y.1, places, y.2⟩
  · choose placings a k using fun (pp : Keyed.OwnCounts.PublicParameters) (passes : pp.Passes copies) => Proof.inKits pp passes.each
    exact ⟨placings, ⟨fun pp passes => (a pp passes).2, fun pp passes => (a pp passes).1⟩, fun _ pp passes ρ => by simp only [Shared.onBatches, exists_prop_of_true passes]; exact k pp passes ρ⟩
  · choose placings a k using fun (pp : Keyed.OwnRoot.PublicParameters) (passes : pp.Passes copies) => Proof.inKits pp.kits passes.each
    exact ⟨placings, ⟨fun pp passes => (a pp passes).2, fun pp passes => (a pp passes).1⟩, fun _ pp passes ρ => by simp only [Rooted.onBatches, exists_prop_of_true passes]; exact k pp passes ρ⟩

/-! ## Providers -/

open Keyed.InBatches in
/-- **Providers exist for every form.** For kits they keep a try exactly where a first program has tables for the batch, with fresh draws and with keys. -/
theorem providersExist (order : Order) :
    ((Nonempty Keyed.OneSetup.Rules ∧ Nonempty (∀ (pp : Keyed.OneSetup.PublicParameters) (passes : pp.Passes), OneSetup.Run passes)) ∧ (Nonempty Keyed.Rooms.Rule ∧ Nonempty (∀ (pp : Keyed.Rooms.PublicParameters) (passes : pp.Passes), Rooms.Run passes)) ∧
      Nonempty Keyed.Any.Rule ∧ Nonempty (∀ (pp : Keyed.Any.PublicParameters) (passes : pp.Passes), Any.Run passes)) ∧
    (∃ kept, ∃ (fresh : Joined.Provider copies order kept) (keyed : Joined.WithKeys.Provider copies order kept), ∀ pp (passes : pp.Passes copies) place w s l,
      (kept pp place w s l ↔ Joined.FirstFits passes (fresh.rules pp passes) (Joined.tried order place) w s l) ∧ (kept pp place w s l ↔ Joined.FirstFits passes (keyed.rules pp passes) (Joined.tried order place) w s l)) ∧
    ∃ kept, ∃ fresh keyed : UnderRoot.Provider copies order kept, ∀ pp (passes : pp.Passes copies), (fresh.keys pp passes = none ∧ (keyed.keys pp passes).isSome) ∧ ∀ place rows s l,
      (kept pp place rows s l ↔ UnderRoot.FirstFits passes (fresh.runs pp passes) (Joined.tried order place) rows s l) ∧ (kept pp place rows s l ↔ UnderRoot.FirstFits passes (keyed.runs pp passes) (Joined.tried order place) rows s l) := by
  obtain ⟨rules⟩ := Keyed.Once.OneSetup.notEmpty.1; obtain ⟨rule⟩ := Keyed.Once.Rooms.notEmpty.1; obtain ⟨any⟩ := Keyed.Any.rulesExist
  refine ⟨⟨⟨⟨rules⟩, ⟨fun pp passes => ⟨0, fun _ => rules pp passes, .sample _ (fun _ => []) fun _ => []⟩⟩⟩, ⟨⟨rule⟩, ⟨fun pp passes => ⟨0, fun _ => rule pp passes, .sample _ (fun _ => []) fun _ => []⟩⟩⟩,
    ⟨any⟩, ⟨fun pp passes => ⟨0, fun _ => any pp passes, .sample _ (fun _ => []) fun _ => []⟩⟩⟩, ?_, ?_⟩
  · obtain ⟨rule⟩ := Keyed.OwnCounts.Proof.rulesExist (copies := copies)
    refine ⟨_, Joined.keeping order (count := 0) fun pp passes _ => rule pp passes, Joined.WithKeys.keeping order _ fun _ _ => .sample _ (fun _ => []) fun _ => [], fun pp passes _ _ _ _ => ?_⟩
    exact and_self_iff.2 (decide_eq_true_iff.trans (exists_prop_of_true passes))
  · obtain ⟨runs⟩ := UnderRoot.rulesExist (copies := copies)
    exact ⟨_, UnderRoot.keeping order runs fun _ _ => none, UnderRoot.keeping order runs fun _ _ => some (.sample _ (fun _ => []) fun _ => []), fun pp passes => ⟨⟨rfl, rfl⟩, fun _ _ _ _ => and_self_iff.2 (decide_eq_true_iff.trans (exists_prop_of_true passes))⟩⟩
/-- **A try is kept**: the room asked and its first program have slots; each batch that the room takes and the first program has slots for is kept; and at each allowed score and temperature there is a right request whose copies, up to the room's slots, the room takes. -/
def KeptIn (files first : PublicFiles) (right : Request → Prop) (takes : List Request → Prop) (bit : List Request → Bool) : Prop :=
  (0 < files.schedules.slots ∧ 0 < first.schedules.slots) ∧ (∀ l, l.length ≤ first.schedules.slots → takes l → bit l) ∧ ∀ (score : Fin 42) temperature, files.schedules.scores.testBit score → temperature ≤ min files.schedules.hottest 320 →
    ∃ x, (x.score = score ∧ x.temperature = temperature) ∧ right x ∧ ∀ n ≤ files.schedules.slots, takes (List.replicate n x)
open Keyed.InBatches in
/-- **Tries are kept.** There are providers, with fresh draws and with keys, that under every law of the places keep tries in each first room behind klr, for some weights and all safeguards. -/
theorem triesAreKept : let order : Order := fun pp kit => itsFirst (pp.kit kit)
    (∃ kept, (Nonempty (Joined.Provider copies order kept) ∧ Nonempty (Joined.WithKeys.Provider copies order kept)) ∧ ∀ (placings : Shared.Placings copies) pp (passes : pp.Passes copies),
      (∀ kit, Keyed.InOrder.Rostered (passes.each kit).toAreRooms) → ∃ weights, ∀ safeguards kit room, (pp.kit kit).first room → ∃ asked, (∀ places, (order pp kit ⟨asked, places⟩).1 = room) ∧
        KeptIn ((pp.kit kit).room asked) ((pp.kit kit).room room) ((Arch.Shared.relation pp).holds ⟨kit, asked⟩ weights safeguards) ((Shared.onBatches placings kept).room pp ⟨kit, asked⟩) (Shared.bit placings kept pp ⟨kit, asked⟩ weights safeguards)) ∧
    ∃ kept, (∃ fresh keyed : UnderRoot.Provider copies order kept, ∀ pp passes, fresh.keys pp passes = none ∧ (keyed.keys pp passes).isSome) ∧ ∀ (placings : Rooted.Placings copies) pp (passes : pp.Passes copies),
      (∀ kit, Keyed.InOrder.Rostered (passes.each kit).toAreRooms) → ∃ rows, ∀ safeguards kit room, (pp.kits.kit kit).first room → ∃ asked, (∀ places, (order pp.kits kit ⟨asked, places⟩).1 = room) ∧
        KeptIn ((pp.kits.kit kit).room asked) ((pp.kits.kit kit).room room) ((Arch.Rooted.relation pp).holds ⟨kit, asked⟩ rows safeguards) ((Rooted.onBatches kept placings).room pp ⟨kit, asked⟩) (Rooted.bit placings kept pp ⟨kit, asked⟩ rows safeguards) := by
  intro order
  have e (l : List Request) : (l.map asked).map Keyed.InBatches.Asked.client = clients l := List.map_map
  constructor
  · obtain ⟨rule⟩ := Keyed.OwnCounts.Proof.rulesExist (copies := copies)
    refine ⟨_, ⟨⟨Joined.keeping order (count := 0) fun pp passes _ => rule pp passes⟩, ⟨Joined.WithKeys.keeping order _ fun _ _ => .sample _ (fun _ => []) fun _ => []⟩⟩, fun placings pp passes klr => ?_⟩
    obtain ⟨w, quiet⟩ := Final.Beside.someQuiet passes.oneFrame
    refine ⟨w, fun s kit i first => ?_⟩
    obtain ⟨asked, ran, one, fits, a, b, each⟩ := Proof.tried' (passes.each kit) (klr kit) (w.1 kit) (s.1 kit) i first
    refine ⟨asked.1, fun spot => (one spot).symm ▸ ran, ⟨b, a⟩, fun l few ⟨_, takes⟩ => decide_eq_true ⟨passes, ?_⟩, fun c heat listed mild => ?_⟩
    · have y := takes 0 (Nat.zero_le _)
      rw [Proof.atPlace _ one] at y ⊢; cases ran
      exact decide_eq_true ⟨passes, first, fun _ => (congrFun₂ (Keyed.InOrder.Rooms.Proof.adopts _) ..).mp (Final.Rooms.Proof.fitted _ _ (w.1 kit, s.1 kit) _ (fun _ => quiet s.1 kit _ first) (e l ▸ fits l few y))⟩
    obtain ⟨x, ⟨rfl, rfl⟩, right, taken⟩ := each c heat (le_min_iff.1 mild).2
    exact ⟨x, ⟨rfl, rfl⟩, (Arch.Proof.sharedHolds ⟨kit, asked⟩ ..).2 ⟨Arch.Proof.allowed (le_min_iff.1 mild).1 listed, right⟩, fun n few => ⟨passes, fun r _ => by rw [Proof.atPlace _ one]; exact taken n few⟩⟩
  · have each (q : Keyed.OwnRoot.PublicParameters) (y : q.Passes copies) : ∃ (rule : y.tree.Rule) (rows : _), ∀ s, Final.Beside.Quiet (Final.Beside.secrets s (rule.weights rows)) := by
      obtain ⟨w, quiet⟩ := Final.Beside.someQuiet y.oneFrame; obtain ⟨rows, equal⟩ := Keyed.Tree.someRows (T := y.tree) w; obtain ⟨base⟩ := (Keyed.Beside.rules y.common fun _ _ _ _ _ => rfl).1
      obtain ⟨rule, -, b⟩ := Keyed.Tree.rules (T := y.tree) base (fun r => if r = rows then w else r.2.choose) fun r => by split <;> rename_i e; exacts [e ▸ equal, r.2.choose_spec]
      exact ⟨rule, rows, by rw [show rule.weights rows = w from (congrFun b rows).trans (if_pos rfl)]; exact quiet⟩
    choose rule rows quiet using each
    let runs (pp : Keyed.OwnRoot.PublicParameters) (P : pp.Passes copies) : OnTree.Rules P.tree := ⟨0, fun _ => (rule pp P).kits, (rule pp P).weights, (rule pp P).hand, (rule pp P).rows⟩
    refine ⟨_, ⟨UnderRoot.keeping order runs fun _ _ => none, UnderRoot.keeping order runs fun _ _ => some (.sample _ (fun _ => []) fun _ => []), fun _ _ => ⟨rfl, rfl⟩⟩, fun placings pp P klr => ⟨rows pp P, fun s kit i first => ?_⟩⟩
    let w := (rule pp P).weights (rows pp P)
    obtain ⟨asked, ran, one, fits, a, b, each⟩ := Proof.tried' (P.each kit) (klr kit) (w.1 kit) (s.1 kit) i first
    refine ⟨asked.1, fun spot => (one spot).symm ▸ ran, ⟨b, a⟩, fun l few ⟨_, takes⟩ => decide_eq_true ⟨P, ?_⟩, fun c heat listed mild => ?_⟩
    · have y := takes 0 (Nat.zero_le _)
      rw [Proof.atPlace _ one] at y ⊢; cases ran
      exact decide_eq_true ⟨P, first, fun _ => (congrFun₂ (Keyed.InOrder.Rooms.Proof.adopts _) ..).mp (Final.Rooms.Proof.fitted _ _ (w.1 kit, s.1 kit) _ (fun _ => quiet pp P s.1 kit _ first) (e l ▸ fits l few y))⟩
    obtain ⟨x, ⟨rfl, rfl⟩, right, taken⟩ := each c heat (le_min_iff.1 mild).2
    exact ⟨x, ⟨rfl, rfl⟩, (Arch.Proof.rootedHolds ⟨kit, asked⟩ ..).2 ⟨Arch.Proof.allowed (le_min_iff.1 mild).1 listed, (Keyed.OwnRoot.holds_atWeights P.toAreTwins ((rule pp P).of _) ..).2 right⟩,
      fun n few => ⟨P, fun r _ => by rw [Proof.atPlace _ one]; exact taken n few⟩⟩
end KL.Arch.InBatches
