-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/ArchBatchSizes.lean: batches that show their sizes alone, and for kits one bit. The tops for batches with sizes declared: all forms of KL/ArchBatchTop, ArchBatchAnyTop and ArchBatchSharedTop at their errors, with the telling of the spec; kits with one count are in KL/ArchBatchOneCountSizes. Built, not claimed.
Under a law of the places that reads a batch only through its sizes, the simulators are told the marked requests with their places and: with shared slots the number and lengths of all requests, with whole slots nothing. For kits also one bit a batch, whether the first program's try was kept; a kit shows the bit or the sizes, never both.
Limits. Those at the heads of the files above. The sizes bound what shows: they fix the table of places, which may tell less. With shared slots they are exact lengths, more than the places of 5. Corrupted clients' requests hold. The bit follows the secrets and all requests of the batch. A marked place p still shows that more than p requests stand in the list. No program is tied to the law. -/
import KL.ArchBatchTold
import KL.ArchBatchSharedTop
import KL.ArchBatchAnyTop
import KL.ArchRequestMet
import KL.ArchSpec
noncomputable section
open scoped ENNReal Classical
namespace KL.Arch.InBatches
open KL.Klv hiding turns Asked
open KL.Final FlashProve FlashProve.Compiler VerifiableInference CommitAndProve.Preprocessing
open CommitAndProve (BatchOf)
open CommitAndProve.Architecture (TellsTheSpec WithBatches)
open KL.Keyed.InBatches (Asked)
open Keyed.InOrder.OwnCounts (Order)
open Arch.Shared (Room room)
/-- The tokens of prompt and reply together. -/
def size (x : Request) : ℕ := x.prompt.length + x.reply.length
/-- **The sizes of a batch**: with shared slots the length of each request in its order, with whole slots nothing. -/
def sizes (files : PublicFiles) (l : List Request) : List ℕ := if files.shared then l.map size else []
/-- **The law reads a batch only through this value.** -/
def Placing.Follows {Mode Room T : Type} {room : Mode → Room} (placing : Placing room) (told : Room → List Request → T) : Prop :=
  ∀ ρ l l', told ρ l = told ρ l' → placing.draws ρ l = placing.draws ρ l' ∧ placing.place ρ l = placing.place ρ l'
variable [Lifetime] {copies : ℕ} {order : Order}
abbrev OneSetup.Placings.BySizes (placings : OneSetup.Placings) : Prop := ∀ pp passes, (placings pp passes).Follows fun _ => sizes pp.files
abbrev Rooms.Placings.BySizes (placings : Rooms.Placings) : Prop := ∀ pp passes, (placings pp passes).Follows fun ρ => sizes (pp.room ρ)
abbrev Any.Placings.BySizes (placings : Any.Placings) : Prop := ∀ pp passes, (placings pp passes).Follows fun ρ => sizes (pp.publicFiles ρ)
abbrev Shared.Placings.BySizes (placings : Shared.Placings copies) : Prop := ∀ pp passes, (placings pp passes).Follows fun ρ => sizes ((pp.kit ρ.1).room ρ.2)
abbrev Rooted.Placings.BySizes (placings : Rooted.Placings copies) : Prop := ∀ pp passes, (placings pp passes).Follows fun ρ => sizes ((pp.kits.kit ρ.1).room ρ.2)
/-- The schemes that declare the sizes. Steps and extractor stay. -/
def OneSetup.bySizes (providers placings planner) := (OneSetup.scheme providers placings planner).declaring fun (pp : Keyed.OneSetup.PublicParameters) _ _ => sizes pp.files
def Rooms.bySizes (providers placings planner) := (Rooms.scheme providers placings planner).declaring fun (pp : Keyed.Rooms.PublicParameters) ρ _ => sizes (pp.room ρ)
def Any.bySizes (providers placings planner) := (Any.scheme providers placings planner).declaring fun (pp : Keyed.Any.PublicParameters) (ρ : pp.Name) _ => sizes (pp.publicFiles ρ)
/-- **The one bit of a batch**: that of the places of draw 0. -/
def Shared.bit (placings : Shared.Placings copies) (kept : Keyed.InBatches.Joined.Bit) (pp : Keyed.OwnCounts.PublicParameters) (ρ : Room pp) (weights : pp.Model) (safeguards : pp.Safeguards) (l : List Request) : Bool :=
  ∃ passes, kept pp ((placings pp passes).place ρ l 0) weights safeguards (l.map asked)
def Rooted.bit (placings : Rooted.Placings copies) (kept : Keyed.InBatches.UnderRoot.Bit) (pp : Keyed.OwnRoot.PublicParameters) (ρ : Room pp.kits) (rows : pp.Model) (safeguards : pp.kits.Safeguards) (l : List Request) : Bool :=
  ∃ passes, kept pp ((placings pp passes).place ρ l 0) rows safeguards (l.map asked)
def Shared.bySizes (order steps) (placings : Shared.Placings copies) (kept planner) := (Shared.scheme order steps placings kept planner).declaring
  fun (pp : Keyed.OwnCounts.PublicParameters) (ρ : Room pp) data l => (sizes ((pp.kit ρ.1).room ρ.2) l, Shared.bit placings kept pp ρ (data none) (data (.some (0 : Fin 1))) l)
def Rooted.bySizes {kept} (provider : Keyed.InBatches.UnderRoot.Provider copies order kept) (placings planner) := (Rooted.scheme provider placings planner).declaring
  fun (pp : Keyed.OwnRoot.PublicParameters) (ρ : Room pp.kits) data l => (sizes ((pp.kits.kit ρ.1).room ρ.2) l, Rooted.bit placings kept pp ρ (data none) (data (.some (0 : Fin 1))) l)
namespace Proof
/-- Beside a first room each room has one choice of places, and without one no try is kept. -/
theorem evenInKits {pp : Keyed.OwnCounts.PublicParameters} (each : ∀ kit, (pp.kit kit).Passes) (placing : Placing (room (pp := pp))) {kept : pp.Place → List Asked → Bool}
    (first : ∀ place l, Keyed.InBatches.Joined.hasRoom pp place l → kept place l → (pp.kit place.1).first (order pp place.1 place.2).1) {ρ l} (takes : placing.takes (fun place => (pp.kit place.1).Admitted place.2) ρ l) :
    (∀ r ≤ placing.draws ρ l, kept (placing.place ρ l r) (l.map asked) = kept (placing.place ρ l 0) (l.map asked)) ∧ (sizes ((pp.kit ρ.1).room ρ.2) l = [] ∨ kept (placing.place ρ l 0) (l.map asked) = false) := by
  by_cases some : ∃ room, (pp.kit ρ.1).first room
  · have whole := Keyed.InOrder.wholeBesideFirst (each _) some
    have one (m m' : pp.Place) (e : room m = ρ) (e' : room m' = ρ) : m = m' := by
      obtain ⟨_, _, p⟩ := m; obtain ⟨_, _, q⟩ := m'; cases e; cases e'
      cases (Arch.Proof.onePlace _ (whole _)).elim p q; rfl
    exact ⟨fun r _ => by rw [one _ _ (placing.stays ρ l r) (placing.stays ρ l 0)], .inl (if_neg (whole _))⟩
  · have k r (le : r ≤ placing.draws ρ l) : kept (placing.place ρ l r) (l.map asked) = false := Bool.eq_false_iff.2 fun y =>
      some (congrArg Sigma.fst (placing.stays ρ l r) ▸ (⟨_, first _ _ (by rw [Keyed.InBatches.Joined.hasRoom, List.map_map]; exact takes r le) y⟩ : ∃ room, (pp.kit (placing.place ρ l r).1).first room) :)
    exact ⟨fun r le => (k r le).trans (k 0 (Nat.zero_le _)).symm, .inr (k 0 (Nat.zero_le _))⟩
omit [Lifetime] in
theorem unmarked {X} (l : List X) : BatchOf.requests (l.map (·, false)) = l ∧ BatchOf.marked (l.map (·, false)) = [] := by
  refine ⟨by simp [BatchOf.requests, Function.comp_def], ?_⟩
  simp only [BatchOf.marked, List.map_eq_nil_iff, List.filter_eq_nil_iff]
  intro m mem; obtain ⟨_, -, e⟩ := List.mem_map.1 (List.fst_mem_of_mem_zipIdx mem); simp [← e]
omit [Lifetime] in
theorem keptFirst {X} {Right : X → Prop} {P : List X → Prop} (k : ∀ batch : BatchOf X, (∀ m ∈ batch.marked, Right m.1) → P batch.requests) (l) : P l :=
  (unmarked l).1 ▸ k _ (by rw [(unmarked l).2]; exact nofun)
omit [Lifetime] in
theorem table {Mode Room T B} {room : Mode → Room} {placing : Placing room} {told : Room → List Request → T} (law : placing.Follows told) {ρ l l'} (e : told ρ l = told ρ l') {bit bit' : Mode → B}
    (even : ∀ r ≤ placing.draws ρ l, bit (placing.place ρ l r) = bit (placing.place ρ l 0)) (even' : ∀ r ≤ placing.draws ρ l', bit' (placing.place ρ l' r) = bit' (placing.place ρ l' 0)) (same : bit (placing.place ρ l 0) = bit' (placing.place ρ l' 0)) :
    ((List.range (placing.draws ρ l + 1)).map fun r => (placing.place ρ l r, bit (placing.place ρ l r))) = (List.range (placing.draws ρ l' + 1)).map fun r => (placing.place ρ l' r, bit' (placing.place ρ l' r)) := by
  obtain ⟨a, b⟩ := law ρ l l' e
  rw [← a] at even' ⊢
  exact List.map_congr_left fun r m => have le := Nat.le_of_lt_succ (List.mem_range.1 m); Prod.ext (congrFun b r) ((even r le).trans (same.trans (even' r le).symm))
/-- What every provider with tries has. -/
abbrev KeepsFirst (order : Order) (copies : ℕ) (kept : Keyed.InBatches.Joined.Bit) : Prop := ∀ pp (_ : pp.Passes copies) w s place l, Keyed.InBatches.Joined.hasRoom pp place l → kept pp place w s l → (pp.kit place.1).first (order pp place.1 place.2).1
theorem fresh {kept} (provider : Keyed.InBatches.Joined.Provider copies order kept) : KeepsFirst order copies kept := fun pp passes w s place =>
  keptFirst fun batch a b c => (provider.fits pp passes place w s batch a b c).1
theorem withKeys {kept} (provider : Keyed.InBatches.Joined.WithKeys.Provider copies order kept) : KeepsFirst order copies kept := fun pp passes w s place =>
  keptFirst fun batch a b c => (provider.fits pp passes place w s batch a b c).1
theorem sharedEven {kept} (k : KeepsFirst order copies kept) (placings : Shared.Placings copies) (pp ρ data l) (room : (Shared.onBatches placings kept).room pp ρ l) : let bit := Shared.bit placings kept pp ρ (data none) (data (.some (0 : Fin 1))) l
    (∀ told ∈ show List (_ × Bool) from (Shared.onBatches placings kept).shown pp ρ data l, told.2 = bit) ∧ (sizes ((pp.kit ρ.1).room ρ.2) l = [] ∨ bit = false) := by
  obtain ⟨passes, takes⟩ := room
  obtain ⟨a, b⟩ := evenInKits passes.each _ (k pp passes (data none) (data (.some (0 : Fin 1)))) takes
  simp only [Shared.onBatches, Shared.bit, dif_pos passes, exists_prop_of_true passes, Bool.decide_eq_true, List.forall_mem_map, List.mem_range]
  exact ⟨fun r lt => a r (Nat.le_of_lt_succ lt), b⟩
theorem rootedEven {kept} (provider : Keyed.InBatches.UnderRoot.Provider copies order kept) (placings : Rooted.Placings copies) (pp ρ data l) (room : (Rooted.onBatches kept placings).room pp ρ l) : let bit := Rooted.bit placings kept pp ρ (data none) (data (.some (0 : Fin 1))) l
    (∀ told ∈ show List (_ × Bool) from (Rooted.onBatches kept placings).shown pp ρ data l, told.2 = bit) ∧ (sizes ((pp.kits.kit ρ.1).room ρ.2) l = [] ∨ bit = false) := by
  obtain ⟨passes, takes⟩ := room
  obtain ⟨a, b⟩ := evenInKits (order := order) passes.each _ (kept := fun place => kept pp place (data none) (data (.some (0 : Fin 1)))) (fun place => keptFirst fun batch a b c => (provider.fits pp passes place _ _ batch a b c).1) takes
  simp only [Rooted.onBatches, Rooted.bit, dif_pos passes, exists_prop_of_true passes, Bool.decide_eq_true, List.forall_mem_map, List.mem_range]
  exact ⟨fun r lt => a r (Nat.le_of_lt_succ lt), b⟩
theorem sharedFixed {kept} (k : KeepsFirst order copies kept) {placings : Shared.Placings copies} (law : placings.BySizes) :
    (Shared.onBatches placings kept).FixedBy fun (pp : Keyed.OwnCounts.PublicParameters) (ρ : Room pp) data l => (sizes ((pp.kit ρ.1).room ρ.2) l, Shared.bit placings kept pp ρ (data none) (data (.some (0 : Fin 1))) l) := by
  rintro pp ρ data data' l l' ⟨passes, a⟩ ⟨_, b⟩ e
  obtain ⟨u, v⟩ := Prod.mk.inj e
  simp only [Shared.bit, exists_prop_of_true passes, Bool.decide_eq_true] at v
  simp only [Shared.onBatches, dif_pos passes]
  exact table (bit := fun place => kept pp place _ _ _) (bit' := fun place => kept pp place _ _ _) (law pp passes) u (evenInKits passes.each _ (k pp passes _ _) a).1 (evenInKits passes.each _ (k pp passes _ _) b).1 v
theorem rootedFixed {kept} (provider : Keyed.InBatches.UnderRoot.Provider copies order kept) {placings : Rooted.Placings copies} (law : placings.BySizes) :
    (Rooted.onBatches kept placings).FixedBy fun (pp : Keyed.OwnRoot.PublicParameters) (ρ : Room pp.kits) data l => (sizes ((pp.kits.kit ρ.1).room ρ.2) l, Rooted.bit placings kept pp ρ (data none) (data (.some (0 : Fin 1))) l) := by
  rintro pp ρ data data' l l' ⟨passes, a⟩ ⟨_, b⟩ e
  obtain ⟨u, v⟩ := Prod.mk.inj e
  have k w s {l} (t) := (evenInKits (order := order) (ρ := ρ) (l := l) passes.each (placings pp passes) (kept := fun place => kept pp place w s) (fun place => keptFirst fun batch a b c => (provider.fits pp passes place _ _ batch a b c).1) t).1
  simp only [Rooted.bit, exists_prop_of_true passes, Bool.decide_eq_true] at v
  simp only [Rooted.onBatches, dif_pos passes]
  exact table (bit := fun place => kept pp place _ _ _) (bit' := fun place => kept pp place _ _ _) (law pp passes) u (k _ _ a) (k _ _ b) v
end Proof

/-! ## What is declared -/

/-- **Under a law that follows the sizes, they fix the declared table of places**, for a setup, rooms and any keys. -/
theorem showsOnlySizes : (∀ placings : OneSetup.Placings, placings.BySizes → (OneSetup.onBatches placings).FixedBy fun (pp : Keyed.OneSetup.PublicParameters) _ _ => sizes pp.files) ∧
    (∀ placings : Rooms.Placings, placings.BySizes → (Rooms.onBatches placings).FixedBy fun (pp : Keyed.Rooms.PublicParameters) ρ _ => sizes (pp.room ρ)) ∧
    ∀ placings : Any.Placings, placings.BySizes → (Any.onBatches placings).FixedBy fun (pp : Keyed.Any.PublicParameters) (ρ : pp.Name) _ => sizes (pp.publicFiles ρ) := by
  refine ⟨fun placings law => ?_, fun placings law => ?_, fun placings law => ?_⟩ <;> rintro pp ρ _ _ l l' ⟨passes, -⟩ - e <;> obtain ⟨a, b⟩ := law pp passes ρ l l' e <;>
    simp only [OneSetup.onBatches, Rooms.onBatches, Any.onBatches, dif_pos passes, a, b]
/-- **One bit a batch, under every law.** On a batch that its room takes, the bit is the same at all places that may be drawn; and the slots are whole, or no try is kept. -/
theorem oneBit :
    (∀ {kept}, Nonempty (Keyed.InBatches.Joined.Provider copies order kept) ∨ Nonempty (Keyed.InBatches.Joined.WithKeys.Provider copies order kept) → ∀ (placings : Shared.Placings copies) pp ρ data l, (Shared.onBatches placings kept).room pp ρ l →
      let bit := Shared.bit placings kept pp ρ (data none) (data (.some (0 : Fin 1))) l; (∀ told ∈ show List (_ × Bool) from (Shared.onBatches placings kept).shown pp ρ data l, told.2 = bit) ∧ (sizes ((pp.kit ρ.1).room ρ.2) l = [] ∨ bit = false)) ∧
    ∀ {kept} (_ : Keyed.InBatches.UnderRoot.Provider copies order kept) (placings : Rooted.Placings copies) pp ρ data l, (Rooted.onBatches kept placings).room pp ρ l →
      let bit := Rooted.bit placings kept pp ρ (data none) (data (.some (0 : Fin 1))) l; (∀ told ∈ show List (_ × Bool) from (Rooted.onBatches kept placings).shown pp ρ data l, told.2 = bit) ∧ (sizes ((pp.kits.kit ρ.1).room ρ.2) l = [] ∨ bit = false) :=
  ⟨fun some => Proof.sharedEven (some.elim (fun ⟨p⟩ => Proof.fresh p) fun ⟨p⟩ => Proof.withKeys p), Proof.rootedEven⟩

/-! ## The tops. Each has a form for tables filled by a rule or drawn afresh, and one for all draws from keys, which add turns^2 / 2^195. -/

/-- **One setup.** The sizes are declared as shown. -/
theorem bySizes (planner : Keyed.OneSetup.Planner) (placings : OneSetup.Placings) (law : placings.BySizes) :
    let derive spec par : Keyed.OneSetup.PublicParameters := ⟨planner spec par, spec, par⟩; let Admits spec par := Keyed.Once.OneSetup.Passes (derive spec par); let ε a b := indexedError (a + b)
    (∀ rules, (OneSetup.bySizes (OneSetup.byRule rules) placings planner).IsSecure Admits 0 ε ε fun queries => if queries ≤ 2 ^ 64 then Lifetime.error (25 * 2 ^ 47) else 1) ∧
    (∀ runs, (OneSetup.bySizes (OneSetup.fromKeys runs) placings planner).IsSecure Admits 0 ε ε fun queries => if queries ≤ 2 ^ 64 then Lifetime.error (25 * 2 ^ 47) + Lifetime.square / 2 ^ 195 else 1) ∧
    TellsTheSpec (C := (OneSetup.onBatches placings).claims) derive Admits (fun pp _ => stated pp.files) (fun pp _ spec => NamesDigests spec pp.par.text) ∧ ∀ spec par, Admits spec par → Arch.OneSetup.HoldsAsTheSpec Arch.OneSetup.alone (derive spec par) :=
  ⟨fun _ => (isSecure ..).declaring (showsOnlySizes.1 _ law), fun _ => (isSecure_fromKeys ..).declaring (showsOnlySizes.1 _ law), tells_forASetup _ planner⟩
/-- **Rooms.** -/
theorem bySizes_forRooms (planner : Keyed.Rooms.Planner) (placings : Rooms.Placings) (law : placings.BySizes) : let Admits spec par := Keyed.Once.Rooms.Passes (planner.derive spec par); let ε a b := indexedError (a + b)
    (∀ rule, (Rooms.bySizes (Rooms.byRule rule) placings planner).IsSecure Admits 0 ε ε fun queries => if queries ≤ 2 ^ 64 then Lifetime.error (25 * 2 ^ 47) else 1) ∧
    (∀ runs, (Rooms.bySizes (Rooms.fromKeys runs) placings planner).IsSecure Admits 0 ε ε fun queries => if queries ≤ 2 ^ 64 then Lifetime.error (25 * 2 ^ 47) + Lifetime.square / 2 ^ 195 else 1) ∧
    TellsTheSpec (C := (Rooms.onBatches placings).claims) planner.derive Admits (fun pp room => stated (pp.room room)) (fun pp _ spec => NamesDigests spec pp.par.text) ∧ ∀ spec par, Admits spec par → Arch.Rooms.HoldsAsTheSpec Arch.Rooms.alone (planner.derive spec par) :=
  ⟨fun _ => (isSecure_forRooms ..).declaring (showsOnlySizes.2.1 _ law), fun _ => (isSecure_forRooms_fromKeys ..).declaring (showsOnlySizes.2.1 _ law), tells_forRooms _ planner⟩
/-- **Any keys.** -/
theorem bySizes_forAnyKeys (planner : Keyed.Any.Planner) (placings : Any.Placings) (law : placings.BySizes) : let Admits spec par := Keyed.Once.Any.Passes (planner.derive spec par); let ε a b := indexedError (a + b)
    (∀ rule, (Any.bySizes (Any.byRule rule) placings planner).IsSecure Admits 0 ε ε fun queries => if queries ≤ 2 ^ 64 then Lifetime.error (25 * 2 ^ 47) else 1) ∧
    (∀ runs, (Any.bySizes (Any.fromKeys runs) placings planner).IsSecure Admits 0 ε ε fun queries => if queries ≤ 2 ^ 64 then Lifetime.error (25 * 2 ^ 47) + Lifetime.square / 2 ^ 195 else 1) ∧
    TellsTheSpec (C := (Any.onBatches placings).claims) planner.derive Admits (fun pp name => stated (pp.publicFiles name)) (fun pp name spec => NamesDigests (spec name.1) (pp.par.texts name.1)) ∧ ∀ spec par, Admits spec par → Arch.Any.HoldsAsTheSpec Arch.Any.alone (planner.derive spec par) :=
  ⟨fun _ => (isSecure_forAnyKeys ..).declaring (showsOnlySizes.2.2 _ law), fun _ => (isSecure_forAnyKeys_fromKeys ..).declaring (showsOnlySizes.2.2 _ law), tells_forAnyKeys _ planner⟩
/-- **Kits that share a commitment.** The sizes and one bit are declared as shown. The relation doesn't read the bit. -/
theorem bySizes_forSharedCommitments {kept} (planner : Keyed.OwnCounts.Planner) (placings : Shared.Placings copies) (law : placings.BySizes) :
    let Admits spec par := Keyed.InOrder.OwnCounts.Passes copies order (planner.derive spec par); let ε a b := indexedError (a + b); let ζ : ℝ≥0∞ := (copies + 1) * (9 * Lifetime.turns) / 2 ^ 160 + Lifetime.square / 2 ^ 181 + copies ^ 2 / 2 ^ 155
    (∀ provider : Keyed.InBatches.Joined.Provider copies order kept, (Shared.bySizes order (Shared.fresh provider) placings kept planner).IsSecure Admits 0 ε ε fun queries => if queries ≤ 2 ^ 64 then ζ else 1) ∧
    (∀ provider : Keyed.InBatches.Joined.WithKeys.Provider copies order kept, (Shared.bySizes order (Shared.fromKeys provider) placings kept planner).IsSecure Admits 0 ε ε fun queries => if queries ≤ 2 ^ 64 then ζ + Lifetime.square / 2 ^ 195 else 1) ∧
    TellsTheSpec (C := (Shared.onBatches placings kept).claims) planner.derive Admits (fun pp room => stated ((pp.kit room.1).room room.2)) (fun pp room (spec : List Dsl.Files) told => ∃ own ∈ spec[room.1.1]?, NamesDigests own (pp.kit room.1).par.text told) ∧
      ∀ bit spec par, Admits spec par → Arch.Shared.HoldsAsTheSpec bit (planner.derive spec par) :=
  ⟨fun p => (isSecure_forSharedCommitments p ..).declaring (Proof.sharedFixed (Proof.fresh p) law), fun p => (isSecure_forSharedCommitments_fromKeys p ..).declaring (Proof.sharedFixed (Proof.withKeys p) law),
    (tells_forSharedCommitments (fun _ _ _ _ _ => false) planner order).1, fun bit => (tells_forSharedCommitments bit planner order).2⟩
/-- **The same under a pinned root.** -/
theorem bySizes_underAPinnedRoot {kept} (provider : Keyed.InBatches.UnderRoot.Provider copies order kept) (planner : Keyed.OwnRoot.Planner) (placings : Rooted.Placings copies) (law : placings.BySizes) :
    let X := Rooted.bySizes provider placings planner; let Admits spec par := Keyed.Joined.UnderRoot.Passes copies order (planner.derive spec par); let ε a b := Keyed.UnderRoot.Pinned.rootError (a + b)
    let ζ : ℝ≥0∞ := (copies + 1) * Lifetime.turns / 2 ^ 156 + Lifetime.square / 2 ^ 182
    ((∀ pp passes, provider.keys pp passes = none) → X.IsSecure Admits 0 ε ε fun queries => if queries ≤ 2 ^ 64 then ζ else 1) ∧
    ((∀ pp passes, (provider.keys pp passes).isSome) → X.IsSecure Admits 0 ε ε fun queries => if queries ≤ 2 ^ 64 then ζ + Lifetime.square / 2 ^ 195 else 1) ∧
    TellsTheSpec (C := (Rooted.onBatches kept placings).claims) planner.derive Admits (fun pp room => stated ((pp.kits.kit room.1).room room.2)) (fun pp room (spec : List Dsl.Files) told => ∃ own ∈ spec[room.1.1]?, NamesDigests own (pp.kits.kit room.1).par.text told) ∧
      ∀ bit spec par, Admits spec par → Arch.Rooted.HoldsAsTheSpec bit (planner.derive spec par) :=
  have k := isSecure_underAPinnedRoot provider planner placings
  ⟨fun y => (k.1 y).declaring (Proof.rootedFixed provider law), fun y => (k.2 y).declaring (Proof.rootedFixed provider law), (tells_underAPinnedRoot (fun _ _ _ _ _ => false) planner order).1, fun bit => (tells_underAPinnedRoot bit planner order).2⟩
end KL.Arch.InBatches
