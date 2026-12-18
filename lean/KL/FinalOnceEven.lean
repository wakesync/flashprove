-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalOnceEven.lean: when a first room's refusal doesn't follow the string. -/
import KL.FinalOnceWholeInOrder
import KL.StringFree
noncomputable section
open FlashProve FlashProve.Compiler VerifiableInference in
theorem KL.Troupe.met_room {p} [Big p] {I} {C : Troupe p I} {i s} {x : C.Secrets} {r : ((C.room i).at s).safe.Weights} (e : r.1 = (C.W.load s x).2.1) (V : ((C.room i).at s).Witnesses) {m l} (plan : C.plan i = C.plans i)
    (b : V.model.branch x.1 = C.W.model.branch x.1) (v : V.verdict m (x.1, r) = C.verdict ⟨i, m⟩ x) (t : V.batch m (x.1, r) (System.texts l) = C.tables s ⟨i, m⟩ x (System.texts l)) :
    (C.crew s x).Met (C.W.load s x) ⟨i, m⟩ l ↔ ((C.room i).at s).Met (C.plans i) V (x.1, r) m l := by
  unfold Crew.Met Guarded.Met; rw [show Crew.plan _ i = C.plans i from plan]; simp only [Guarded.tables, Guarded.verdictAt, b, v, t, e]; rfl
namespace KL.Final.Rooms
open KL.Klv KL.Cards HashCore.F128 FlashProve FlashProve.Compiler VerifiableInference
variable {kinds : ℕ → Bool} {rooms : Rooms kinds} {staff : rooms.Staff} {safeguard weights} (routine : Routine staff safeguard weights)
/-- The room's rules read the safeguard's own rows alone, and not its index. A test on the texts, which no program runs. -/
def Staff.ReadsBare (staff : rooms.Staff) (room : rooms.Room) : Prop := let S := (rooms.files room).schedules.pair; ((staff.plans room).core S).readsBare S
namespace Proof
def Free (S : Spun p128) (m : S.Mode) (H : PairPlans) (f : Fill) : Prop := ∀ s s' (V : (S.at s).Witnesses) (V' : (S.at s').Witnesses) (w : S.model.Weights) (r : (S.at s).safe.Weights) (r' : (S.at s').safe.Weights) l,
  clip S.toPair.bare r.1 = clip S.toPair.bare r'.1 → V.model.branch w = 0 → V'.model.branch w = 0 → V'.batch m (w, r') (System.texts l) = V.batch m (w, r) (System.texts l) → V'.verdict m (w, r') = V.verdict m (w, r) →
  S.Keeps s' r'.1 (f.held S.toPair) → (S.at s).Met H V (w, r) m l → (S.at s').Met H V' (w, r') m l
theorem free_eq {S S' : Guarded p128} (e : S = S') {m m'} (h : m ≍ m') : Free S m = Free S' m' := by cases e; cases h; rfl
def constant {p} [Big p] {I} (C : Troupe p I) (ω : Leaves (ZMod p)) : Troupe p I := { C with tables := fun _ _ _ _ => ω }
theorem met_eq {p} [Big p] {I} (C : Troupe p I) (x s m l ω) (e : ω = C.tables s m x (System.texts l)) : let D := constant C ω
    (D.crew s x).Met (D.W.load s x) m l ↔ (C.crew s x).Met (C.W.load s x) m l := by subst e; rfl
theorem fits_const {p} [Big p] {I} (C : Troupe p I) (x m l ω) (k : ∀ s, let D := constant C ω; (D.crew s x).Met (D.W.load s x) m l) : C.Fits x m l := ⟨fun _ => ω, k⟩
theorem spread {p} [Big p] {I} (C : Troupe p I) (x m l) (k : ∀ ω s s', let D := constant C ω; (D.crew s x).Met (D.W.load s x) m l → (D.crew s' x).Met (D.W.load s' x) m l)
    (fill : (∀ s s', C.tables s = C.tables s') ∨ (C.Fits x m l → C.Met x m l)) (s s') (met : (C.crew s x).Met (C.W.load s x) m l) : (C.crew s' x).Met (C.W.load s' x) m l :=
  have all t := k _ s t ((met_eq C x s m l _ rfl).2 met)
  fill.elim (fun e => (met_eq C x s' m l _ (by rw [e s s'])).1 (all s')) fun able => able (fits_const C x m l _ all) s'
theorem elsewhere {m : rooms.Places} (bare : staff.ReadsBare m.1) {l s s'} (ω) : let C := constant routine.troupe ω; let x : C.Secrets := (weights, safeguard)
    (C.crew s x).Met (C.W.load s x) m l → (C.crew s' x).Met (C.W.load s' x) m l := by
  intro C x met
  have each := (sizes staff.accepted).2; obtain ⟨one, hon, fill⟩ := parts (each 0).2; obtain ⟨one', hon', fill'⟩ := parts (each m.1).2; obtain ⟨m₀⟩ := (Final.Proof.facts (rooms.setup 0)).2.1
  have zero : C.W.model.branch weights = 0 := Nat.lt_one_iff.1 (routine.meets.1.1.1.trans_eq ((List.length_map _).trans one))
  have lt {i} (one) (hon : honest (rooms.files i).schedules (staff.plans i) (rooms.files i).certificates (2 ^ 51)) : 0 < (rooms.files i).schedules.part.rules.length :=
    ((of_decide_eq_true (honest_plain (S := (rooms.setup i).kernel) hon rfl rfl rfl).1.1).2.1.symm.trans one).symm ▸ one_pos
  have k : Free (rooms.setup m.1).kernel m.2 (staff.planned m.1) ((staff.plans m.1).fills.getD 0 {}) := fun _ _ _ _ _ _ _ _ a b c d e held =>
    Spun.met_other (vouched m.1).passes (vouched m.1).granted fill' bare a (c.trans b.symm) (b.trans_lt (lt one' hon')) d e (b ▸ held)
  erw [← free_eq (own staff m.1) (m := m.2) (m' := m.2) .rfl] at k
  have held := Spun.keeps_of_met (S := (rooms.setup 0).kernel) (vouched 0).passes (vouched 0).granted fill (zero.trans_lt (lt one hon)) (routine.meets.2 s' m₀ [] (.inr rfl))
  obtain ⟨r, e, ⟨Z⟩, -⟩ := Troupe.atRoom (C := C) (shares rooms m.1) (passes rooms) s x
  obtain ⟨r', e', ⟨Z'⟩, keeps, -⟩ := Troupe.atRoom (C := C) (shares rooms m.1) (passes rooms) s' x
  let V t (Z : Witness ((C.room m.1).at t).safe) : ((C.room m.1).at t).Witnesses := ⟨{ branch := fun _ => 0, once := 0, batch := fun _ _ _ => 0, admits := fun _ _ => True, blank := x.1 }, Z, fun _ _ _ => ω, fun _ _ => True, fun u _ => C.verdict ⟨m.1, u⟩ x⟩
  refine (Troupe.met_room (C := C) e' (V s' Z') (each m.1).1.1 zero.symm rfl rfl).2 (k s s' (V s Z) (V s' Z') x.1 r r' l ?_ rfl rfl rfl rfl (keeps _ _ held fun q n => ?_) ((Troupe.met_room (C := C) e (V s Z) (each m.1).1.1 zero.symm rfl rfl).1 met))
  · exact (congrArg (clip _) e).trans ((Guarded.bare_full (S := C.S) x.2 _).trans ((Guarded.bare_full (S := C.S) x.2 _).symm.trans (congrArg (clip _) e'.symm)))
  erw [show (C.W.at s' x).model.branch (C.W.load s' x).1 = 0 from zero]
  exact List.mem_append.2 ((em _).imp_right fun u => List.mem_of_mem_filter ((each m.1).1.2.2 (List.mem_filter.2 ⟨(List.mem_append.1 n).resolve_left u, decide_eq_true u⟩)))
end Proof
/-- **A refusal doesn't follow the string** where first rooms read the safeguard's own rows alone, if the routine's batch tables don't read the string, or meet the rules wherever some tables do. -/
theorem Routine.even_ofTheTexts (bare : ∀ room, staff.first room → staff.ReadsBare room)
    (fill : (∀ string other, routine.fill string = routine.fill other) ∨ ∀ places requests, routine.troupe.Fits (weights, safeguard) places requests → routine.troupe.Met (weights, safeguard) places requests) :
    routine.Even ∧ ∀ places, staff.first places.1 → routine.EvenAt places := by
  have k {places : rooms.Places} {l s s'} (f : staff.first places.1) : let C := routine.troupe; let x : C.Secrets := (weights, safeguard); (C.crew s x).Met (C.W.load s x) places l → (C.crew s' x).Met (C.W.load s' x) places l := by
    intro C x
    have a ω s s' : let D := Proof.constant C ω; (D.crew s x).Met (D.W.load s x) places l → (D.crew s' x).Met (D.W.load s' x) places l := Proof.elsewhere (m := places) (l := l) (s := s) (s' := s') routine (bare _ f) ω
    have b : (∀ s s', C.tables s = C.tables s') ∨ (C.Fits x places l → C.Met x places l) := fill.imp (fun e => e) fun able => able places l
    exact Proof.spread C x places l a b s s'
  exact ⟨fun _ _ _ _ f _ => k f, fun _ f _ _ _ y => ⟨y.1, k f y.2⟩⟩
/-- Such a routine exists at all secrets. -/
theorem evenRoutine_exists (bare : ∀ room, staff.first room → staff.ReadsBare room) (safeguard weights) : ∃ routine : Routine staff safeguard weights, routine.Even ∧ ∀ places, staff.first places.1 → routine.EvenAt places :=
  let routine : Routine staff safeguard weights := ⟨staff.tables, (staff.meets.at _).less nofun, staff.troupe.best.tables⟩; ⟨routine, routine.even_ofTheTexts bare (.inr fun _ _ => Troupe.Fits.met (C := staff.troupe))⟩
end KL.Final.Rooms
