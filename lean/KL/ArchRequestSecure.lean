-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/ArchRequestSecure.lean: the step of KL/ArchRequestCore at the schemes of KL/ArchRequestScheme. Proofs. -/
import KL.ArchRequestScheme
import KL.ArchRequestCore
noncomputable section
open scoped ENNReal Classical
namespace KL.Arch.Proof
open KL.Klv hiding turns
open KL.Final FlashProve FlashProve.Compiler VerifiableInference CommitAndProve.Preprocessing
open CommitAndProve (OracleAlgorithm)
local notation "Det" => DeterministicOracleAlgorithm
instance : Nonempty Request := ⟨⟨[], [], default, 0, 0, 0⟩⟩

/-! ## Relations -/

section
variable {Mode Room W S : Type} {room : Mode → Room} {allows : Room → List Token → Bool} {Valid : Room → W → List Token → List Token → Prop} {IsVerdict : Room → W → S → List Token → List Token → ℕ → Prop}
theorem holds_iff {Takes ρ w s x} : (relation allows Valid IsVerdict Takes).holds ρ w s x ↔ allows ρ x.text ∧ Valid ρ w x.text x.reply ∧ ∀ bits ∈ x.below.bits, IsVerdict ρ w s x.text x.reply bits := by
  simp [relation, Request.below]
theorem carries {Sh} {R : Relation (Mode × Fin 42) W S Keyed.Request Sh} {R' : Relation Room W S Request Sh} (placing : Placing room R.takes)
    (same : ∀ mode w s x, R'.holds (room mode) w s x ↔ allows (room mode) x.text ∧ R.holds (mode, x.score) w s x.below) (takes : ∀ ρ x, R'.takes ρ x → SomePlaces room R.takes ρ x)
    (even : ∀ ρ w s x, R'.holds ρ w s x → R'.takes ρ x → ∀ r ≤ placing.draws ρ x, R.shown (placing.place ρ x r, x.score) w s x.below = R'.shown ρ w s x) : (placing.moves allows).Carries R R' :=
  ⟨fun mode x w s a b => (same mode w s x).2 ⟨a, b⟩, fun ρ x w s a b => have k r := (same (placing.place ρ x r) w s x).1 ((placing.stays ..).symm ▸ a)
    ⟨placing.stays ρ x 0 ▸ (k 0).1, fun r le => ⟨(k r).2, placing.fits ρ x (takes _ _ b) r le, even ρ w s x a b r le⟩⟩⟩
theorem placed {Takes} (onto : room.Surjective) : ∃ placing : Placing room Takes, placing.draws = 0 :=
  ⟨⟨0, fun ρ x _ => if some : SomePlaces room Takes ρ x then some.choose else (onto ρ).choose, fun ρ x _ => by split <;> rename_i k; exacts [k.choose_spec.1, (onto ρ).choose_spec],
    fun ρ x k _ _ => by rw [dif_pos k]; exact k.choose_spec.2⟩, rfl⟩
/-- Where nothing is shown. -/
theorem carriesAlike {R : Relation (Mode × Fin 42) W S Keyed.Request Unit} {R' : Relation Room W S Request Unit} (placing : Placing room R.takes)
    (same : ∀ mode w s x, R'.holds (room mode) w s x ↔ allows (room mode) x.text ∧ R.holds (mode, x.score) w s x.below) (takes : ∀ ρ x, R'.takes ρ x → SomePlaces room R.takes ρ x) : (placing.moves allows).Carries R R' :=
  carries placing same takes fun _ _ _ _ _ _ _ _ => rfl
end

/-! ## Keys -/

section
variable {Key M G Rq Room : Type} {room : Key → Room}
theorem faithful_of {A : Argument 256 Key M G Rq} {P : RoomKeys A room} (run : ∀ f, ∃ keys, A.index.run f = .pure (some keys) ∧ ∀ name, (P.prover name (P.made keys (room name)).1, P.verifier name (P.made keys (room name)).2) = keys.2 name) : P.Faithful := fun f keys mem => by
  obtain ⟨_, e, k⟩ := run f; rw [e] at mem; cases (PMF.mem_support_pure_iff ..).1 mem; exact k
theorem tried {R} {A : Argument 256 Key M G Rq} {P : RoomKeys A room} (faithful : P.Faithful) (T : Try R A) (next : Key → Key) : (P.tried T next).Faithful := fun f keys mem name => by
  erw [CommitAndProve.run_bind] at mem; obtain ⟨_ | below, a, b⟩ := (PMF.mem_support_bind_iff ..).1 mem <;> cases (PMF.mem_support_pure_iff ..).1 b
  have k bit := faithful f below a (ranAt next name bit)
  exact Prod.ext (Prod.ext rfl (funext fun bit => congrArg Prod.fst (k bit))) (funext fun bit => congrArg Prod.snd (k bit))
theorem inRooms {kinds} (rooms : Final.Rooms kinds) (at' : Key → rooms.Room) (h) {a b} (e : at' a = at' b) : (Keyed.Indexed.Rooms.index rooms at').evaluate h a = (Keyed.Indexed.Rooms.index rooms at').evaluate h b := by
  simp only [Keyed.Indexed.Rooms.index, evaluate_bind, evaluate_pure, e]
theorem inKits (J : Final.Beside) (at' : Key → Σ kit, (J.sets kit).Room) (h) {a b} (e : at' a = at' b) : (Keyed.Beside.index J at').evaluate h a = (Keyed.Beside.index J at').evaluate h b := by
  simp only [Keyed.Beside.index, evaluate_bind, evaluate_pure]; rw [e]
open Keyed in
theorem aheadOfFiles {M Mode Tag W S : Type} {modes : Modes M W S ℕ} {place : Mode × Tag → M} {Y : Paths.Outer (Indexed.paired modes place)} {part Fits provider} {key : Key → Mode × ℕ} {index : Det (Key → Paths.Indexed Tag)} {home : Room → Key}
    (alike : ∀ h name, index.evaluate h (home (room name)) = index.evaluate h name) :
    (RoomKeys.unnamed (A := (Once.ahead Y part Fits provider key index).argument) (room := room) (Index := Paths.Indexed Tag) (Seal := Tag × Bytes) home key (.refl _) (.refl _)).Faithful :=
  faithful_of fun _ => ⟨_, CommitKeys.index_run ((CommitAndProve.run_bind ..).trans ((congrArg (PMF.bind · _) (Indexed.Proof.run_reading ..)).trans (PMF.pure_bind ..))), fun name => congrArg (fun made : Paths.Indexed Tag => ((key name, made), key name, made.tag, made.sealed)) (alike ..)⟩
open Keyed in
theorem late {M Mode Tag W S : Type} {modes : Modes M W S ℕ} {place : Mode × Tag → M} {Y : Paths.Outer (Indexed.paired modes place)} {part Fits provider} {key : Key → Mode × ℕ} :
    RoomKeys.Faithful (A := (Once.late Y part Fits provider key).argument) (room := room) ⟨fun _ => Unit, fun _ => Unit, fun _ _ => ((), ()), fun name _ => key name, fun name _ => key name⟩ :=
  faithful_of fun _ => ⟨_, CommitKeys.index_run rfl, fun _ => rfl⟩
open Keyed in
theorem aheadOfKits {K : Keyed.Kits} {Y : K.Outers} {provider} {key : Key → Y.seals.Place × ℕ} {index : Det (Key → Paths.Indexed Y.Tag)} {home : Room → Key}
    (alike : ∀ h name, index.evaluate h (home (room name)) = index.evaluate h name) :
    (RoomKeys.unnamed (A := (Y.ahead provider key index).argument) (room := room) (Index := Paths.Indexed Y.Tag) (Seal := Y.Tag × Bytes) home key (.refl _) (.refl _)).Faithful :=
  faithful_of fun f => ⟨_, CommitKeys.index_run (Keyed.Kits.Outers.Proof.index_run f), fun name => congrArg (fun made : Paths.Indexed Y.Tag => ((key name, made), key name, made.tag, made.sealed)) (alike ..)⟩
end
variable [Lifetime] {copies : ℕ}
theorem inSetup {pp : Keyed.OneSetup.PublicParameters} {passes : pp.Passes} (h a b) : (Keyed.Indexed.OneSetup.index passes).evaluate h a = (Keyed.Indexed.OneSetup.index passes).evaluate h b := by rw [Keyed.Indexed.OneSetup.index, through_evaluate_bind]; rfl
theorem setupKeys {pp : Keyed.OneSetup.PublicParameters} {passes : pp.Passes} (rule : Keyed.OneSetup.Rule passes) : (OneSetup.roomKeys rule).Faithful := aheadOfFiles fun _ _ => inSetup ..
theorem setupKeysAsRun {pp : Keyed.OneSetup.PublicParameters} {passes : pp.Passes} {seating} (run : Keyed.AsRun.OneSetup.Run passes seating) : (OneSetup.roomKeysAsRun run).Faithful := aheadOfFiles fun _ _ => inSetup ..
theorem roomsKeys {pp : Keyed.Rooms.PublicParameters} {passes : pp.Passes} (rule : passes.Rule) : (Rooms.roomKeys rule).Faithful := aheadOfFiles fun _ _ => inRooms passes.rooms _ _ (by rfl)
theorem roomsKeysAsRun {pp : Keyed.Rooms.PublicParameters} {passes : pp.Passes} {seating} (run : Keyed.AsRun.Rooms.Run passes seating) : (Rooms.roomKeysAsRun run).Faithful := aheadOfFiles fun _ _ => inRooms passes.rooms _ _ (by rfl)
theorem anyKeys {pp : Keyed.Any.PublicParameters} {passes : pp.Passes} (rule : passes.Rule) : (Any.roomKeys rule).Faithful := late
theorem anyKeysAsRun {pp : Keyed.Any.PublicParameters} {passes : pp.Passes} {seating} (run : Keyed.AsRun.Any.Run passes seating) : (Any.roomKeysAsRun run).Faithful := late
theorem kitsKeys {pp : Keyed.SeveralKits.PublicParameters} (passes : pp.Passes copies) (rule : Keyed.Beside.Rule passes.beside) : (Kits.roomKeys passes rule).Faithful := aheadOfKits fun _ _ => inKits passes.beside _ _ (by rfl)
theorem sharedKeys {pp : Keyed.OwnCounts.PublicParameters} {seatings order kept} (provider : Keyed.Joined.WithKeys.Provider copies seatings order kept) (passes : pp.Passes copies) : (Shared.roomKeys provider passes).Faithful := by
  let J := passes.beside; let Y := Keyed.Beside.outers J; let P := (provider.runs pp passes).provider; let I := Keyed.Joined.index passes
  refine faithful_of fun f => ⟨_, (CommitAndProve.run_bind ..).trans ((congrArg (PMF.bind · _) (Keyed.CommitKeys.index_run (O := Y.ahead P pp.key I) (Keyed.Kits.Outers.Proof.index_run f))).trans (PMF.pure_bind ..)), fun name => ?_⟩
  exact congrArg (fun made : Paths.Indexed Tag => ((pp.key name, made), (⟨(pp.key name, made.tag, made.sealed), _⟩ : Keyed.Kits.Outers.Own.VerifierKey Y))) (inKits J _ _ rfl)
theorem rootedKeys {pp : Keyed.OwnRoot.PublicParameters} {seatings order kept} (provider : Keyed.Joined.UnderRoot.WithKeys.Provider copies seatings order kept) (passes : pp.Passes copies) : (Rooted.roomKeys provider passes).Faithful := by
  let T := passes.tree; let Y := Keyed.Beside.outers T.beside; let I := Keyed.Beside.index T.beside (Keyed.Beside.roomOf pp.kits.key)
  refine faithful_of fun f => ⟨_, (CommitAndProve.run_bind ..).trans ((congrArg (PMF.bind · _) (Keyed.CommitKeys.index_run (O := Keyed.Kits.Root.ahead (R := T.rooted) (Y := Y) T.under.twinOnce (provider.runs pp passes).providers pp.kits.key I)
    ((CommitAndProve.run_bind ..).trans ((congrArg (PMF.bind · _) (Keyed.Indexed.Proof.run_reading ..)).trans (PMF.pure_bind ..))))).trans (PMF.pure_bind ..)), fun name => ?_⟩
  exact congrArg (fun made : Paths.Indexed Tag => ((name, pp.kits.key name, made), (⟨(pp.kits.key name, made.tag, made.sealed), _⟩ : Keyed.Kits.Outers.Own.VerifierKey Y), _)) (inKits T.beside _ _ rfl)
omit [Lifetime]
theorem sharedHolds {pp : Keyed.OwnCounts.PublicParameters} (mode w s x) : (Shared.relation pp).holds (Shared.room mode) w s x ↔ ((pp.kit mode.1).room mode.2.1).allows x.text ∧ pp.relation.holds (mode, x.score) w s x.below := holds_iff
theorem rootedHolds {pp : Keyed.OwnRoot.PublicParameters} (mode rows s x) :
    (Rooted.relation pp).holds (Shared.room mode) rows s x ↔ ((pp.kits.kit mode.1).room mode.2.1).allows x.text ∧ (Keyed.Joined.UnderRoot.relation pp).holds (mode, x.score) rows s x.below :=
  and_congr_right fun a => forall₂_congr fun _ _ => (sharedHolds ..).trans (and_iff_right a)
variable [Lifetime] {N links turns : ℕ} {α : ℝ≥0∞} {β ε : ℕ → ℕ → ℝ≥0∞} {ζ : ℕ → ℝ≥0∞}

/-! ## All four -/

theorem setupSecure {pp : Keyed.OneSetup.PublicParameters} {passes : pp.Passes} {rule : Keyed.OneSetup.Rule passes} {placing} (k : (Keyed.Once.OneSetup.keyed rule).Secure pp.relation N links turns α β ε ζ) :
    (OneSetup.keyed rule placing).Secure (OneSetup.relation OneSetup.alone pp) N links turns α β ε ζ := Named.moved_secure (setupKeys rule) (carriesAlike placing (fun _ _ _ _ => holds_iff) fun _ _ => And.right) k
theorem setupSecureAsRun {pp : Keyed.OneSetup.PublicParameters} {passes : pp.Passes} {seating} {run : Keyed.AsRun.OneSetup.Run passes seating} {placing} (k : (Keyed.AsRun.OneSetup.keyed run).Secure (Keyed.AsRun.OneSetup.relation pp) N links turns α β ε ζ) :
    (OneSetup.keyedAsRun run placing).Secure (OneSetup.relation OneSetup.among pp) N links turns α β ε ζ := Named.moved_secure (setupKeysAsRun run) (carriesAlike placing (fun _ _ _ _ => holds_iff) fun _ _ => And.right) k
theorem roomsSecure {pp : Keyed.Rooms.PublicParameters} {passes : pp.Passes} {rule : passes.Rule} {placing} (k : (Keyed.Once.Rooms.keyed passes rule).Secure pp.relation N links turns α β ε ζ) :
    (Rooms.keyed rule placing).Secure (Rooms.relation Rooms.alone pp) N links turns α β ε ζ := Named.moved_secure (roomsKeys rule) (carriesAlike placing (fun _ _ _ _ => holds_iff) fun _ _ => And.right) k
theorem roomsSecureAsRun {pp : Keyed.Rooms.PublicParameters} {passes : pp.Passes} {seating} {run : Keyed.AsRun.Rooms.Run passes seating} {placing} (k : (Keyed.AsRun.Rooms.keyed run).Secure (Keyed.AsRun.Rooms.relation pp) N links turns α β ε ζ) :
    (Rooms.keyedAsRun run placing).Secure (Rooms.relation Rooms.among pp) N links turns α β ε ζ := Named.moved_secure (roomsKeysAsRun run) (carriesAlike placing (fun _ _ _ _ => holds_iff) fun _ _ => And.right) k
theorem anySecure {pp : Keyed.Any.PublicParameters} {passes : pp.Passes} {rule : passes.Rule} {placing} (k : (Keyed.Once.Any.keyed passes rule).Secure pp.relation N links turns α β ε ζ) :
    (Any.keyed rule placing).Secure (Any.relation Any.alone pp) N links turns α β ε ζ := Named.moved_secure (anyKeys rule) (carriesAlike placing (fun _ _ _ _ => holds_iff) fun _ _ => And.right) k
theorem anySecureAsRun {pp : Keyed.Any.PublicParameters} {passes : pp.Passes} {seating} {run : Keyed.AsRun.Any.Run passes seating} {placing} (k : (Keyed.AsRun.Any.keyed run).Secure (Keyed.AsRun.Any.relation pp) N links turns α β ε ζ) :
    (Any.keyedAsRun run placing).Secure (Any.relation Any.among pp) N links turns α β ε ζ := Named.moved_secure (anyKeysAsRun run) (carriesAlike placing (fun _ _ _ _ => holds_iff) fun _ _ => And.right) k
theorem kitsSecure {pp : Keyed.SeveralKits.PublicParameters} {passes : pp.Passes copies} {rule : Keyed.Beside.Rule passes.beside} {placing} (k : (Keyed.Once.Kits.keyed passes rule).Secure pp.relation N links turns α β ε ζ) :
    (Kits.keyed passes rule placing).Secure (Kits.relation pp) N links turns α β ε ζ := Named.moved_secure (kitsKeys passes rule) (carriesAlike placing (fun _ _ _ _ => holds_iff) fun _ _ => And.right) k
theorem sharedSecure {pp : Keyed.OwnCounts.PublicParameters} {seatings order kept} {provider : Keyed.Joined.WithKeys.Provider copies seatings order kept} {passes : pp.Passes copies} {placing bit N links}
    (even : Placing.Even placing ((Shared.relation pp).showing bit) (kept pp)) (k : (Keyed.Joined.WithKeys.keyed provider passes).Secure ((Keyed.AsRun.Kits.relation pp).showing (kept pp)) pp.kitOf N links turns α β ε ζ) :
    (Shared.keyed provider passes placing).Secure ((Shared.relation pp).showing bit) (·.1) N links turns α β ε ζ :=
  NamedByKey.moved_secure (group := fun ρ : Shared.Room pp => ρ.1) (tried (sharedKeys provider passes) _ _) (carries (R := (Keyed.AsRun.Kits.relation pp).showing (kept pp)) placing sharedHolds (fun _ _ => And.right) even) k
theorem rootedSecure {pp : Keyed.OwnRoot.PublicParameters} {seatings order kept} {provider : Keyed.Joined.UnderRoot.WithKeys.Provider copies seatings order kept} {passes : pp.Passes copies} {placing bit N links}
    (even : Placing.Even placing ((Rooted.relation pp).showing bit) (kept pp)) (k : (Keyed.Joined.UnderRoot.WithKeys.keyed provider passes).Secure ((Keyed.Joined.UnderRoot.relation pp).showing (kept pp)) pp.kits.kitOf N links turns α β ε ζ) :
    (Rooted.keyed provider passes placing).Secure ((Rooted.relation pp).showing bit) (·.1) N links turns α β ε ζ :=
  NamedByKey.moved_secure (group := fun ρ : Shared.Room pp.kits => ρ.1) (tried (rootedKeys provider passes) _ _) (carries (R := (Keyed.Joined.UnderRoot.relation pp).showing (kept pp)) placing rootedHolds (fun _ _ => And.right) even) k
end KL.Arch.Proof
