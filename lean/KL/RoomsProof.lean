-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/RoomsProof.lean: lemmas under KL/FinalRooms. -/
import KL.RoomsSystem
import KL.RoomsKit
import KL.FinalLater
namespace KL.Final
open KL.Klv KL.Bridge KL.Ends FlashProve FlashProve.Compiler VerifiableInference HashCore.F128
open scoped ENNReal NNRat Classical
noncomputable def Proof.kernelOf (T : Papers) (M : Meaning) (s : Bool) : Spun p128 := let C := bif s then T.packed M else T.guarded M
  { T.guarded M with Mode := C.Mode, describe := C.describe, batchData := C.batchData, inputs := C.inputs, unveil := C.unveil, claim := fun _ => M.claim, IsRight := fun _ => M.IsRight }
theorem Files.Alike.kernelOf {a b : Files} (h : a.Alike b) {M N : Meaning} (z : M.Format = N.Format ∧ M.Shaped = N.Shaped) (s t) :
    let A := Proof.kernelOf a.schedules M s; let B := Proof.kernelOf b.schedules N t; B.swap A.shift = A := by
  cases M; cases N; obtain ⟨⟨⟩, ⟨⟩⟩ := z
  have k := h.programs.2.2; have x := congrArg (·.labels) k; have y := congrArg (·.carried) k; have z := congrArg (·.spare) k; clear k
  obtain ⟨⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, ⟨⟩⟩⟩ := a; obtain ⟨⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, ⟨⟩⟩⟩ := b
  obtain ⟨⟨⟨⟩, ⟨⟩, -⟩, -⟩ := h; cases x; cases y; cases z; cases s <;> rfl
theorem Files.Alike.kernel {a b : Files} (h : a.Alike b) {x y} (e : Option.map Prod.fst x = Option.map Prod.fst y) (s t) : let A := PublicFiles.kernel ⟨a, x, s⟩; let B := PublicFiles.kernel ⟨b, y, t⟩; B.swap A.shift = A :=
  h.kernelOf (h.secrets e s t).2 s t
namespace Rooms.Proof
variable {kinds : ℕ → Bool} (rooms : Rooms kinds)
noncomputable def cast : Cast p128 rooms.Room := ⟨(rooms.setup 0).kernel, fun i => (rooms.setup i).kernel.shift⟩
theorem room_eq (i) : (cast rooms).room i = (rooms.setup i).kernel := (rooms.alike i).kernel (rooms.settings i) ..
theorem kernel_is (f : PublicFiles) : f.kernel.index = f.schedules.index ∧ f.kernel.certs = f.schedules.certs ∧ f.kernel.gen = f.schedules.kinds.gen p128 := ⟨rfl, rfl, rfl⟩
theorem shares (i) : ((cast rooms).room i).Shares (cast rooms).S := Papers.shares (rooms.alike i).programs (rooms.alike i).matrices (room_eq rooms i ▸ kernel_is _) (kernel_is _) rfl fun g l _ => by cases g <;> cases l <;> rfl
theorem passes : (cast rooms).S.passes := (Final.Proof.checked (rooms.accepted 0)).1.passes
/-- At a good hash function the matrices of all rooms have their distance. -/
theorem far {f} (good : Listed.Good f) : (cast rooms).Far ((drawString (cast rooms).S.index.pieces).evaluate f) := fun i => by
  obtain ⟨R, h⟩ := Option.isSome_iff_exists.1 (rooms.accepted i); rw [Final.Proof.ahead_eq] at h
  have far : (rooms.setup i).kernel.Far _ := Listed.far_ok (rooms.setup i).meaning (before_ok h).2.2.2.1 (rooms.listed i).1 good
  rw [room_eq, show (cast rooms).S.index.pieces = (rooms.files i).schedules.index.pieces from (congrArg Index.pieces (rooms.alike i).programs.2.2.symm :)]; exact far
theorem rare : chance (List.range (cast rooms).S.index.counts.sum) (¬ (cast rooms).Far ·) ≤ up strung :=
  (string_rare (Guarded.pieces_ok (passes rooms)) fun _ => far rooms).trans (Listed.rare.trans (setup_le_string.trans_eq up_strung.symm))
noncomputable abbrev family := (cast rooms).S.oneTime.family fun m : rooms.Places => (rooms.setup m.1).kernel.strings.batch m.2
noncomputable abbrev laid := (cast rooms).S.oneTime.layout fun m : rooms.Places => (rooms.setup m.1).kernel.spun.batch m.2
/-- At each room the checks are the room's own. -/
theorem once {α} (f : ∀ {P Q : _ → Prop}, Once (Subtype P) (Subtype Q) → α) (i) : f (rooms.setup i).kernel.oneTime = f (rooms.setup 0).kernel.oneTime :=
  (congrArg (fun S : Guarded _ => f S.oneTime) (room_eq rooms i)).symm.trans (congrArg f ((cast rooms).S.swap_once _ (shares rooms i) (passes rooms)).1)
theorem sees (i) : (rooms.setup i).kernel.oneTime.sees = (rooms.setup 0).kernel.oneTime.sees := once rooms Once.sees i
theorem finds (i c log) : (rooms.setup i).extractor c log = (rooms.extractor c log).map (·.at i) ∧ (rooms.setup i).safeguardExtractor c log = (rooms.safeguardExtractor c log).map (·.at i) :=
  ⟨Option.map_injective Subtype.val_injective ((once rooms (fun O => (O.finds c log).1.map Subtype.val) i).trans (Option.map_map Subtype.val (Weights.at · i) _).symm),
    Option.map_injective Subtype.val_injective ((once rooms (fun O => (O.finds c log).2.map Subtype.val) i).trans (Option.map_map Subtype.val (Safeguard.at · i) _).symm)⟩
theorem check_eq (c p o) (π : rooms.Proof) : rooms.check c p o π = (rooms.setup π.1.1).check c p o (π.1.2, π.2) :=
  congrArg (fun (x : Check Unit) => (do pure (← x.run).isSome : DeterministicOracleAlgorithm Bool)) (congrArg (·.1 c p o π.2) (congrFun₂ (sees rooms π.1.1) ((family rooms).batch π.1) ((laid rooms).batch π.1))).symm
theorem bitCheck_eq (h cc) (π : rooms.Proof) : let own := (rooms.setup π.1.1).bitCheck
    (∀ p o, rooms.bitCheck.check cc p o π = own.check cc p o (π.1.2, π.2)) ∧ ∀ evidence, (rooms.bitCheck.read cc π evidence).evaluate h = fun slot => ((own.read cc (π.1.2, π.2) evidence).evaluate h slot).map fun r => (π.1, r.2) := by
  have k := congrFun₂ (sees rooms π.1.1) ((family rooms).batch π.1) ((laid rooms).batch π.1)
  refine ⟨fun p o => congrArg (DeterministicOracleAlgorithm.underRule endRule) (congrArg (·.2.1 cc p o π.2) k).symm, fun l => ?_⟩
  have e := (evaluate_bind ..).symm.trans ((congrArg (·.2.2 cc π.2 l |>.evaluate (endRule.on h)) k).trans (evaluate_bind ..))
  refine ((evaluate_underRule ..).trans (evaluate_bind ..)).trans (funext fun slot => .symm ((congrArg (Option.map _) (congrFun ((evaluate_underRule ..).trans (evaluate_bind ..)) slot)).trans ((Option.map_map ..).trans ?_)))
  exact (Option.map_map (fun r : Unit × ℕ => (π.1, r.2)) (fun x => ((), x)) _).symm.trans ((congrArg (fun r : ℕ → Option (Unit × ℕ) => (r slot).map fun r : Unit × ℕ => (π.1, r.2)) e).trans (Option.map_map ..))

theorem near (i j) : (rooms.files i).layout.lineup.core = (rooms.files j).layout.lineup.core := Lineup.bytes_inj ((rooms.alike i).function.1.trans (rooms.alike j).function.1.symm)
variable {rooms}
theorem any {i j} {α : Type} {f : Player → α} (k : ∀ {x s r q}, let U := (rooms.files i).layout.lineup; let V := (rooms.files j).layout.lineup; (U.members x ⟨U.cards, s, r, false⟩ q).map f = (V.members x ⟨V.cards, s, r, false⟩ q).map f)
    (h : ∀ {x c s s' r r'}, let U := (rooms.files j).layout.lineup; let q := (rooms.files j).schedules.terms.toManner; (U.members x ⟨c, s, r, false⟩ q).map f = (U.members x ⟨c, s', r', false⟩ q).map f) (w : rooms.Weights) :
    (w.at i).function.map f = (w.at j).function.map f ∧ ∀ kind s, (rooms.files i).layout.at kind w.1 s = (rooms.files j).layout.at kind w.1 s := by
  have y := (rooms.alike i).layout.trans (rooms.alike j).layout.symm
  refine ⟨List.getElem?_map.symm.trans (.trans (congrArg₂ (·[·]?) (k.trans ?_) (congrArg (Layout.branch · w.1) y)) List.getElem?_map), fun _ _ => by rw [y]⟩
  show ((rooms.files j).layout.lineup.members ((rooms.files i).layout.laid.length == 3) ⟨(rooms.files j).layout.lineup.cards, _, _, false⟩ (rooms.files i).schedules.terms.toManner).map f = _
  rw [(rooms.alike i).function.2.trans (rooms.alike j).function.2.symm, y]; exact h
set_option maxHeartbeats 400000 in
theorem agree (i j) (w : rooms.Weights) : (rooms.setup i).nextToken (w.at i) = (rooms.setup j).nextToken (w.at j) ∧
    (∀ p o, (rooms.setup j).WellFormed p o → (rooms.setup i).ValidOutput (w.at i) p o → (rooms.setup j).ValidOutput (w.at j) p o) ∧
    ((rooms.files j).schedules.terms.marked → ∀ (s : rooms.Safeguard) p o v, ((rooms.further j).isSome → (rooms.setup j).WellFormed p o) → (rooms.setup i).IsVerdict (w.at i) (s.at i) p o v → (rooms.setup j).IsVerdict (w.at j) (s.at j) p o v) := by
  have core {α : Type} (g : _ → α) {x s r q} := Lineup.core_cards (three := x) (s := s) (r := r) (q := q) (near rooms i j) g
  obtain ⟨e, t⟩ := any (core (·.2.2.1.2)) (Lineup.same_samplers ⟨rfl, rfl⟩ id) w
  have t' : (w.at i).tensors = (w.at j).tensors := t _ _
  refine ⟨funext fun l => ?_, fun p o fit ⟨_, P, m, c⟩ => ?_, fun k s p o v fit ⟨_, n, c, u⟩ => ?_⟩
  · show (w.at i).function.map _ = (w.at j).function.map _
    rw [t']; revert e; cases (w.at i).function <;> cases (w.at j).function <;> simp +contextual [Player.sampled]
  · obtain ⟨P', m', e⟩ := Option.map_eq_some_iff.1 (e.symm.trans (congrArg (Option.map _) m))
    exact ⟨fit, P', m', by rwa [show P'.sampler = P.sampler from e, ← t']⟩
  have plain : (rooms.setup j).classifier = (rooms.setup i).classifier := by
    have := (rooms.settings i).trans (rooms.settings j).symm; have q := congrArg (·.prompted) ((rooms.alike i).function.2.trans (rooms.alike j).function.2.symm)
    simp only [setup, PublicFiles.classifier]; revert this; rcases rooms.further i with _ | _ <;> rcases rooms.further j with _ | _ <;> simp_all
  obtain ⟨P, m, c⟩ := c
  have a := (any (i := i) (j := j) (f := fun P => (P.ends.many, P.ends.flags, P.ends.number, P.ends.question, P.ends.differs)) (by
    have := near rooms i j; revert this; rcases (rooms.files i).layout.lineup with _ | _ | ⟨_, _, _, _, ⟨⟩⟩ | _ | ⟨⟨_, _⟩⟩ | _ <;> rcases (rooms.files j).layout.lineup with _ | _ | ⟨_, _, _, _, ⟨⟩⟩ | _ | ⟨⟨_, _⟩⟩ | _ <;> rintro ⟨⟩ _ _ _ _ <;> rfl) (Lineup.map_members _) w).1
  have e := (any (core (·.2.2.2.2)) (by revert k; generalize (rooms.files j).schedules.terms.toManner = q; cases q; rintro ⟨⟩; exact Lineup.map_members _) w).1
  obtain ⟨P', m', e⟩ := Option.map_eq_some_iff.1 (e.symm.trans (congrArg (Option.map _) m))
  have same n : (Behind.sense n P'.ends P'.branch).IsRight = (Behind.sense n P.ends P.branch).IsRight := by
    rw [m, m'] at a; simp only [Option.map, Option.some.injEq, Prod.mk.injEq] at a; cases n; exact e; simp only [Behind.sense, Option.elim, Behind.ninth, Behind.marked, a, show P'.branch.IsRight = P.branch.IsRight from e]
  have z : (rooms.setup i).shown n = (rooms.setup j).shown n := by
    have := (rooms.settings i).trans (rooms.settings j).symm; simp only [setup, PublicFiles.shown]; revert this; rcases rooms.further i with _ | ⟨_, _⟩ <;> rcases rooms.further j with _ | ⟨_, _⟩ <;> rintro ⟨⟩ <;> rfl
  exact ⟨fun y => (fit y).2.2.more (Final.Proof.facts (rooms.setup j)).2.2.2.1.2.1, n, ⟨P', m', by rwa [plain, same, ← t', ← show (s.at i).tensors (w.at i) = (s.at j).tensors (w.at j) from t _ _]⟩, u.trans z⟩
theorem valid {i p o} {w : rooms.Weights} (v : (rooms.setup i).ValidOutput (w.at i) p o) : rooms.ValidOutput w p o := ⟨⟨i, v.1⟩, fun j fit => (agree i j w).2.1 p o fit v⟩

variable (rooms)
theorem apart : Function.Injective fun m : rooms.Places => (rooms.setup m.1).kernel.describe m.2 := by
  have starts {f : PublicFiles} (m : f.Places) : ∃ x, f.kernel.describe m = f.schedules.describe ++ x ∧ (f.shared ∨ x = []) := by
    obtain ⟨_, _, _ | _⟩ := f; exacts [⟨_, (List.append_nil _).symm, .inr rfl⟩, ⟨_, rfl, .inl rfl⟩]
  have one {i j : rooms.Room} {x y} (a : kinds i ∨ x = []) (e : (rooms.files i).schedules.describe ++ x = (rooms.files j).schedules.describe ++ y) (k : (rooms.files i).schedules.describe <+: (rooms.files j).schedules.describe) : i = j :=
    rooms.apart i j (a.symm.imp (fun z => k.eq_of_length_le (by have := congrArg List.length e; simp [z] at this; omega)) (⟨·, k⟩))
  rintro ⟨i, m⟩ ⟨j, n⟩ h
  obtain ⟨x, e, a⟩ := starts m; obtain ⟨y, e', b⟩ := starts n; have k := e.symm.trans (h.trans e')
  cases (List.prefix_or_prefix_of_prefix ⟨_, k⟩ ⟨_, rfl⟩).elim (one a k) fun z => (one b k.symm z).symm
  exact congrArg _ (Final.Proof.apart _ h)
theorem tight : Nonempty (Tight (T := typesBy (cast rooms).S.model.Weights rooms.Places) (family rooms) (laid rooms) (cast rooms).Far (fun m w => (rooms.setup m.1).kernel.relation (Weights.at w m.1) m.2)
    (fun m w s => (rooms.setup m.1).meaning.IsRight w.1 s.1) (1 / 2 ^ 128) perCheck (2 ^ 48) fun x t => (cast rooms).S.Counted x t ∧ ∀ i, ((cast rooms).room i).Counted x t) :=
  have k (m : rooms.Places) := Guarded.batch_congr (room_eq rooms m.1).symm (m := m.2) (m' := m.2) .rfl
  Cast.tight (C := cast rooms) (J := rooms.Places) id (Final.Proof.checked (rooms.accepted 0)).1 (fun i => room_eq rooms i ▸ (Final.Proof.checked (rooms.accepted i)).1) (shares rooms) (rare rooms) (by simpa using rooms.few)
    (apart rooms) (fun _ _ => id) (Final.Proof.apart _) (Final.Proof.facts _).2.1.some (fun i => room_eq rooms i ▸ (Final.Proof.checked (rooms.accepted i)).2.1) (funext (k · |>.1)) (funext (k · |>.2))
theorem gives (m : rooms.Places) (w : rooms.Weights) (p o) (h : (rooms.setup m.1).kernel.relation (w.at m.1) m.2 p o) : rooms.ValidOutput w p o := valid ((Final.Proof.relation_iff ..).1 h)
theorem more {x y z : ℝ≥0∞} {q n a : ℕ} (h : a ≤ 2 ^ 49) (k : x + z ≤ y) : x + 2 * collisionError (q + n * a) + z ≤ y + collisions q n := by
  rw [add_right_comm]; unfold collisions collisionError; gcongr
theorem many (prover : rooms.Prover) (variants) (few : ∀ prompt, (variants prompt).length ≤ 42) : SoundAdaptiveAtEachWith (rooms.system prover) rooms.extractor rooms.ValidOutput variants errorForMany :=
  let ⟨t⟩ := tight rooms
  fun u v n w x y z k => (many_ruled endRule_rare (t.many (fun _ => 0, fun _ => []) CodeToy.Argument.noFiles _ prover.1 _ prover.2 (gives rooms) few) u v n w x y z k).trans (more (by omega) (Cards.Thin.many_wider (by omega)))
end Rooms.Proof
end KL.Final
