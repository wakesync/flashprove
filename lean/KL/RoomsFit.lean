-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/RoomsFit.lean: the plans of several rooms give one honest side. -/
import KL.RoomsProvider
import KL.RoomsProof
namespace KL.Final.Rooms.Proof
open KL.Klv KL.Bridge KL.Ends FlashProve FlashProve.Compiler VerifiableInference HashCore.F128
open Cards.Rooms (passing firm guess_atLink)
open scoped ENNReal NNRat Classical
/-- At such weights and any index that keeps the fill's claims, some tables meet the batch. -/
def Able (S : Spun p128) (m : S.Mode) (H : PairPlans) (f : Fill) (requests : List ClientRequest) (P : (w g : List ℕ → ZMod p128) → Prop) (said : (w g : List ℕ → ZMod p128) → (List (List Token × List Token) → ℕ → ℕ) → Prop) : Prop :=
  ∀ s (w : S.model.Weights) (r : (S.at s).safe.Weights) (_ : Witness (S.at s).safe), P w.1 (clip S.toPair.bare r.1) → S.Keeps s r.1 (f.held S.toPair) →
    ∃ V : (S.at s).Witnesses, (S.at s).Met H V (w, r) m requests ∧ V.model.branch w = 0 ∧ said w.1 (clip S.toPair.bare r.1) (V.verdict m (w, r))
theorem _root_.KL.Troupe.atRoom {p} [Big p] {I} {C : Troupe p I} {i} (k : (C.room i).Shares C.S) (yes : C.S.passes) (s) (x : C.Secrets) : ∃ r : ((C.room i).at s).safe.Weights, r.1 = (C.W.load s x).2.1 ∧ Nonempty (Witness ((C.room i).at s).safe) ∧
    (∀ l l', Spun.Keeps C.S s (C.W.load s x).2.1 l → l' ⊆ l → Spun.Keeps (C.room i) s r.1 l') ∧ ∀ (V : ((C.room i).at s).Witnesses) m l, C.plan i = C.plans i → ((C.room i).at s).Met (C.plans i) V (x.1, r) m l →
      V.model.branch x.1 = C.W.model.branch x.1 → V.verdict m (x.1, r) = C.verdict ⟨i, m⟩ x → (C.crew s x).Fits (C.W.load s x) ⟨i, m⟩ l :=
  let r : ((C.room i).at s).safe.Weights := ⟨(C.W.load s x).2.1, (C.W.load s x).2.2.1, (congrFun (k.shaped yes s) _).mpr (C.W.load s x).2.2.2⟩
  ⟨r, rfl, ⟨{ branch := 0, once := 0, batch := nofun, admits := nofun, blank := r }⟩, fun _ _ held sub σ a b q n => held σ a (fun i y => (b i y).trans (k.feeds s i ((of_decide_eq_true (of_decide_eq_true yes).2.2.2.1.2).2.2.2.2.2.1.2 y))) q (sub n),
    fun V m l e met b v => ⟨V.batch m (x.1, r) (System.texts l), by
      unfold Crew.Met Guarded.Met; rw [show Crew.plan _ i = C.plans i from e]; simp only [Guarded.Met, Guarded.tables, Guarded.verdictAt, b, v] at met; exact met⟩⟩
/-- A narrow batch of a text without further parts. -/
def Narrowed (s : PublicFiles) (w g : List ℕ → ZMod p128) (l : List ClientRequest) : Prop := (s.further = none ∧ s.schedules.part.door.lets True) ∧ narrowBatch s.schedules s.layout w g (System.texts l)
theorem able_eq {S S' : Guarded p128} (e : S = S') {m m'} (h : m ≍ m') : Able S m = Able S' m' := by cases e; cases h; rfl
section
variable {files : Files} {x : Option (Says.Further × String)} {shared first : Bool} {X most} (ok : passing files.schedules files.certificates files.layout files.oneTimeNames files.batchNames X most shared first (x.map (·.1)))
include ok
theorem parts : files.schedules.model.part.rules.length = 1 ∧ honest files.schedules X files.certificates most ∧ (X.core files.schedules.pair).fills files.schedules.pair X.fills := by
  obtain ⟨a, b⟩ := of_decide_eq_true ok
  refine ⟨a, ?_⟩; cases x; swap
  · cases first; exacts [(Bool.and_eq_true_iff.1 b).imp_right fun c => (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 c).1).1, let b := of_decide_eq_true b; ⟨b.1, b.2.1⟩]
  replace b := of_decide_eq_true b; cases first; swap; · exact ⟨b.1, b.2.1⟩
  cases shared <;> exact (Bool.and_eq_true_iff.1 b).imp_right fun c => (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 c).1).1
variable (yes : PublicFiles.Accepted ⟨files, x, shared⟩)
include yes
set_option maxHeartbeats 1600000 in
theorem able : let s : PublicFiles := ⟨files, x, shared⟩; let quiet w := first → files.layout.lineup.hushed (files.layout.at .weight w w)
    (first → ∃ w : s.Weights, quiet w.1) ∧ ∀ m l, s.Admitted m l →
      Able s.kernel m (X.plans files.schedules.pair) (X.fills.getD 0 {}) l (fun w g => quiet w ∨ Narrowed s w g l) fun w g v => ∀ (w' : s.Weights) (g' : s.Safeguard), w'.1 = w → g'.1 = g → v = fun texts slot => s.shownAt slot (s.wholeVerdict m w' g' texts slot) := by
  have plain := Final.Proof.unclassifiedAt yes
  have at' {α : Type} {o : Option α} {x} (m : x ∈ o) (f : α → ℕ) : f x = o.elim 0 f := by cases m; rfl
  obtain ⟨one, hon, fill⟩ := parts ok; have c := (Final.Proof.checked yes).1; replace ok := (of_decide_eq_true ok).2
  have lt : 0 < files.schedules.part.rules.length := ((of_decide_eq_true (honest_plain (S := PublicFiles.kernel ⟨files, x, shared⟩) hon rfl rfl rfl).1.1).2.1.symm.trans one).symm ▸ one_pos
  obtain ⟨T, proofs, L, once, batch⟩ := files
  obtain _ | ⟨F, text⟩ := x; swap
  · cases first; swap
    · replace ok := of_decide_eq_true ok; cases shared; swap; · exact absurd rfl ok.2.2.1
      obtain ⟨R, h⟩ := Option.isSome_iff_exists.1 yes
      have r := (before_ok h).2.2.2.2; simp only [Bool.and_eq_true, List.isEmpty_iff] at r; obtain ⟨⟨few, -⟩, r, -⟩ := r; replace few := (of_decide_eq_true few).2.2
      have met s V w r m l (z : Witness.branch (Guarded.Witnesses.model V) w = 0) held Z := Spun.met_of_plain (S := F.spunOf T L) (s := s) c.passes c.granted fill (A := T.unfed.part.data) (A' := T.unfed.guard.part.data) (B := T.unfed.pair.guard.batch)
        (D := (Klv.pairOf T.unfed L).batchData) (D' := (Klv.pairOf T.unfed L).guardData) (I := {}) (V := V) (fun j n => (unfed_base n).imp_right fun e _ => e _) w r (z.trans_lt lt) held (mode := m) (requests := l) Z fun _ _ => False
      have way := Says.Further.hush_total (T := T.unfed) ((F.thin_faults T L _ _ false).symm.trans r) ok.2.2.2; rw [Says.Further.unfed_meaning] at way; obtain ⟨-, ⟨x, hx⟩, tables⟩ := way
      refine ⟨fun _ => ⟨x, fun _ => hx⟩, fun m l v s w g Z quiet held => ?_⟩
      obtain ⟨ω, found, q⟩ := tables ⟨g.1, g.2.1, g.2.2.1⟩ w (quiet.resolve_right (nomatch ·.1.1) rfl); obtain ⟨hv, u⟩ := Option.isSome_iff_exists.1 found
      let V : (T.unfed.guarded (F.meaning T L)).Witnesses := ⟨{ branch := fun _ => 0, once := 0, batch := fun _ _ _ => 0, admits := fun _ _ => True, blank := w },
        { branch := fun _ => 0, once := 0, batch := fun _ _ _ => 0, admits := fun _ _ => True, blank := ⟨g.1, g.2.1, g.2.2.1⟩ }, fun _ _ => ω, fun _ _ => True,
        fun _ y texts slot => F.share F.place (hv.verdict (L.at .weight y.1.1 y.1.1) (L.at .guard y.1.1 y.2.1) (texts.getD slot ([], [])))⟩
      refine ⟨_, met s V w g m l rfl held Z (q V rfl rfl (fun _ _ => ⟨hv, u, rfl⟩) l v.1 v.2), rfl, fun w' g' a b => funext₂ fun texts slot => ?_⟩
      cases Subtype.ext a
      exact (congrArg (F.share F.place) ((congrArg (hv.verdict _ · _) ((guard_clip few _ _ g.2.1).symm.trans (congrArg _ b.symm))).trans (at' u (·.verdict _ _ _)))).trans (congrFun (PublicFiles.shownAt_eq _ (plain nofun) _) _).symm
    replace ok : F.planned T L once batch proofs X shared most := ok
    simp only [Says.Further.planned, Says.Further.back, Bool.and_eq_true, List.isEmpty_iff, List.append_eq_nil_iff] at ok
    obtain ⟨R, h⟩ := Option.isSome_iff_exists.1 yes
    have r := (before_ok h).2.2.2.2; simp only [Bool.and_eq_true, List.isEmpty_iff] at r; obtain ⟨⟨few, -⟩, r, -⟩ := r; replace few := (of_decide_eq_true few).2.2
    refine ⟨nofun, fun m l v s w g Z _ held => ?_⟩; cases shared
    · have met s V w r m l (z : Witness.branch (Guarded.Witnesses.model V) w = 0) held Z := Spun.met_of_plain (S := F.spunOf T L) (s := s) c.passes c.granted fill (A := T.unfed.part.data) (A' := T.unfed.guard.part.data) (B := T.unfed.pair.guard.batch)
        (D := (Klv.pairOf T.unfed L).batchData) (D' := (Klv.pairOf T.unfed L).guardData) (I := {}) (V := V) (fun j n => (unfed_base n).imp_right fun e _ => e _) w r (z.trans_lt lt) held (mode := m) (requests := l) Z fun _ _ => False
      have way := Says.Further.total (T := T.unfed) ((F.thin_faults T L _ _ false).symm.trans r) ok.2.2.1.1; rw [Says.Further.unfed_meaning] at way
      obtain ⟨V, meets, takes, tells⟩ := way (w, ⟨g.1, g.2.1, g.2.2.1⟩)
      have z : V.model.branch w = 0 := Nat.lt_one_iff.1 ((meets.1 _).1.trans_eq ((List.length_map _).trans one))
      refine ⟨_, met s V w g m l z (by rw [z]; exact held) Z (meets.2.2 _ m l (.inl ((takes ..).2 v))), z, fun w' g' a b => funext₂ fun texts slot => ?_⟩
      obtain ⟨_, u, q⟩ := tells m (w, ⟨g.1, g.2.1, g.2.2.1⟩) texts slot; cases Subtype.ext a
      exact q.trans ((congrArg (F.share F.place) (.trans (congrArg (Spec.Branch.Honest.verdict _ _ · _) ((guard_clip few _ _ g.2.1).symm.trans (congrArg _ b.symm))) (at' u (·.verdict _ _ _)))).trans (congrFun (PublicFiles.shownAt_eq _ (plain nofun) _) _).symm)
    have met s V w r m l (z : Witness.branch (Guarded.Witnesses.model V) w = 0) held Z := Spun.met_of_plain (S := F.sharedOf T L) (s := s) c.passes c.granted fill (A := T.unfed.part.data) (A' := T.unfed.guard.part.data) (B := T.unfed.pair.guard.batch)
        (D := (Cards.Thin.Packed.spunOf T.unfed L).batchData) (D' := (Klv.pairOf T.unfed L).guardData) (I := {}) (V := V) (fun j n => (unfed_base n).imp_right fun k _ => (k _).trans rfl) w r (z.trans_lt lt) held (mode := m) (requests := l) Z fun _ _ => False
    have way := Says.Further.shared_total (T := T.unfed) ((F.thin_faults T L _ _ true).symm.trans r) ok.2.2.1.1; rw [Says.Further.unfed_meaning] at way
    obtain ⟨V, meets, takes, tells⟩ := way (w, ⟨g.1, g.2.1, g.2.2.1⟩)
    have z : V.model.branch w = 0 := Nat.lt_one_iff.1 ((meets.1 _).1.trans_eq ((List.length_map _).trans one))
    refine ⟨_, met s V w g m l z (by rw [z]; exact held) Z (meets.2.2 _ m l (.inl ((takes ..).2 v))), z, fun w' g' a b => funext₂ fun texts slot => ?_⟩
    obtain ⟨y, u, q⟩ := tells m (w, ⟨g.1, g.2.1, g.2.2.1⟩); cases Subtype.ext a
    exact (congrFun₂ q ..).trans (congrArg (F.shownAt T slot) (.trans (congrArg (y _ · texts slot) ((guard_clip few _ _ g.2.1).symm.trans (congrArg _ b.symm))) (at' u (· _ _ texts slot))))
  replace ok := of_decide_eq_true ok
  cases shared <;> obtain ⟨R, h⟩ := Option.isSome_iff_exists.1 yes <;> obtain ⟨few, r⟩ := Bool.and_eq_true_iff.1 (before_ok h).2.2.2.2 <;> replace few := (of_decide_eq_true few).2.2 <;>
    replace r := List.isEmpty_iff.1 (Bool.and_eq_true_iff.1 r).1
  · have met s V w r m l (z : Witness.branch (Guarded.Witnesses.model V) w = 0) held Z := Spun.met_of_plain (S := Cards.Thin.spunOf T L) (s := s) c.passes c.granted fill (A := T.unfed.part.data) (A' := T.unfed.guard.part.data) (B := T.unfed.pair.guard.batch)
      (D := (Klv.pairOf T.unfed L).batchData) (D' := (Klv.pairOf T.unfed L).guardData) (I := {}) (V := V) (fun j n => (unfed_base n).imp_right fun e _ => e _) w r (z.trans_lt lt) held (mode := m) (requests := l) Z fun _ _ => False
    cases first
    · refine ⟨nofun, fun m l v s w g Z _ held => ?_⟩
      obtain ⟨V, meets, takes, tells⟩ := (pair_total T.unfed L r (List.append_eq_nil_iff.1 (List.isEmpty_iff.1 (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 ok).2).2)).1).2 (w, ⟨g.1, g.2.1, g.2.2.1⟩)
      have z : V.model.branch w = 0 := Nat.lt_one_iff.1 ((meets.1 _).1.trans_eq ((List.length_map _).trans one))
      refine ⟨_, met s V w g m l z (by rw [z]; exact held) Z (meets.2.2 _ m l (.inl ((takes ..).2 v))), z, fun w' g' a b => funext₂ fun texts slot => ?_⟩
      obtain ⟨_, u, q⟩ := tells m (w, ⟨g.1, g.2.1, g.2.2.1⟩) texts slot; cases Subtype.ext a
      exact q.trans (.trans (congrArg (Spec.Branch.Honest.verdict _ _ · _) ((guard_clip few _ _ g.2.1).symm.trans (congrArg _ b.symm))) (at' u (·.verdict _ _ _)))
    obtain ⟨-, ⟨x, hx⟩, tables⟩ := hush_total T.unfed L r ok.2.2.2
    refine ⟨fun _ => ⟨x, fun _ => hx⟩, fun m l v s w g Z quiet held => ?_⟩
    obtain ⟨ω, found, q⟩ := quiet.elim (fun k => (tables ⟨g.1, g.2.1, g.2.2.1⟩ w (k rfl)).imp fun _ => .imp_right fun q W a b c => q W a b c l) fun k =>
      narrow_total T.unfed L k.1.2 ok.2.2.2 ⟨g.1, g.2.1, g.2.2.1⟩ w l (k.2.imp fun _ => .imp_right (congrArg (Far.Whole.Narrow _ _ · _) (guard_clip few _ _ g.2.1)).mp)
    obtain ⟨hv, u⟩ := Option.isSome_iff_exists.1 found
    let V : (T.unfed.guarded (pairMeaning T.unfed L)).Witnesses := ⟨{ branch := fun _ => 0, once := 0, batch := fun _ _ _ => 0, admits := fun _ _ => True, blank := w },
      { branch := fun _ => 0, once := 0, batch := fun _ _ _ => 0, admits := fun _ _ => True, blank := ⟨g.1, g.2.1, g.2.2.1⟩ }, fun _ _ => ω, fun _ _ => True,
      fun _ y texts slot => hv.verdict (L.at .weight y.1.1 y.1.1) (L.at .guard y.1.1 y.2.1) (texts.getD slot ([], []))⟩
    refine ⟨_, met s V w g m l rfl held Z (q V rfl rfl (fun _ _ => ⟨hv, u, rfl⟩) v.1 v.2), rfl, fun w' g' a b => funext₂ fun texts slot => ?_⟩
    cases Subtype.ext a
    exact (congrArg (hv.verdict _ · _) ((guard_clip few _ _ g.2.1).symm.trans (congrArg _ b.symm))).trans (at' u (·.verdict _ _ _))
  have met s V w r m l (z : Witness.branch (Guarded.Witnesses.model V) w = 0) held Z := Spun.met_of_plain (S := Cards.Thin.Packed.spunOf T L) (s := s) c.passes c.granted fill (A := T.unfed.part.data) (A' := T.unfed.guard.part.data) (B := T.unfed.pair.guard.batch)
    (D := (Cards.Thin.Packed.spunOf T.unfed L).batchData) (D' := (Klv.pairOf T.unfed L).guardData) (I := {}) (V := V) (fun j n => (unfed_base n).imp_right fun k _ => (k _).trans rfl)
    w r (z.trans_lt lt) held (mode := m) (requests := l) Z fun _ _ => False
  cases first
  · refine ⟨nofun, fun m l v s w g Z _ held => ?_⟩
    obtain ⟨V, meets, takes, tells⟩ := (shared_total T.unfed L r (List.append_eq_nil_iff.1 (List.isEmpty_iff.1 (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 ok).2).2)).1).2.2 (w, ⟨g.1, g.2.1, g.2.2.1⟩)
    have nz : T.spans ≠ 0 := by have := (Single.sized_shared yes).2.1; dsimp only at this; omega
    replace v := v.imp_right (if_neg nz).mp
    have z : V.model.branch w = 0 := Nat.lt_one_iff.1 ((meets.1 _).1.trans_eq ((List.length_map _).trans one))
    refine ⟨_, met s V w g m l z (by rw [z]; exact held) Z (meets.2.2 _ m l (.inl ((takes ..).2 v))), z, fun w' g' a b => funext₂ fun texts slot => ?_⟩
    obtain ⟨y, u, q⟩ := tells m (w, ⟨g.1, g.2.1, g.2.2.1⟩); cases Subtype.ext a
    exact (congrFun₂ q ..).trans (.trans (congrArg (y _ · texts slot) ((guard_clip few _ _ g.2.1).symm.trans (congrArg _ b.symm))) (at' (o := (Says.Further.wholes T L m)[L.branch w.1]?) ((congrArg (·[L.branch w.1]?) (Says.Further.wholes_eq L nz m)).trans u) (· (L.at .weight w.1 w.1) (L.at .guard w.1 g'.1) texts slot)))
  exact absurd rfl ok.2.2.1
end
theorem total (s : Setup) (some : s.Unfixed 0 ∨ Nonempty s.Weights) {X most} (ok : passing s.schedules s.certificates s.layout s.oneTimeNames s.batchNames X most s.shared false (s.further.map (·.1))) :
    2 ^ 13 ≤ X.serves s.schedules.pair ∧ (∃ W, s.kernel.Meets (X.plans s.schedules.pair) W) ∧ ∃ m, ∀ p o, s.WellFormed p o → s.Admitted m [⟨0, p, o⟩] := by
  have any (w : s.Weights) {m} (k : ∀ p o, s.ValidOutput w p o → s.Admitted m [⟨0, p, o⟩]) (p o) (fit : s.WellFormed p o) : s.Admitted m [⟨0, p, o⟩] := by
    obtain _ | ⟨d, p⟩ := p; · exact absurd fit.2.2.1 (by simp [request])
    exact Final.Proof.classes _ _ [⟨0, p, o⟩] (fun _ => 20) (fun _ => d) (k _ o ((Final.Proof.files s).weakest w.plain ⟨by simp [request], fit.2⟩))
  have rel := Final.Proof.relation_iff s; obtain ⟨-, -, -, sized⟩ := Final.Proof.facts s
  have slots := (of_decide_eq_true (Bool.and_eq_true_iff.1 (parts ok).2.1).2).1.1; replace ok := (of_decide_eq_true ok).2
  obtain ⟨⟨⟨T, proofs, L, once, batch⟩, _ | ⟨F, _⟩, shared⟩, yes, listed⟩ := s; swap
  · obtain ⟨w⟩ := some.elim (fun u => (F.blank T L (List.append_eq_nil_iff.1 (List.isEmpty_iff.1 (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 ok).2).2)).2 0 Lineup.length_members.1 (u _ rfl)).nonempty) id
    refine ⟨of_decide_eq_true (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 ok).2).1).2, ?_⟩; cases shared
    · obtain ⟨-, -, ⟨g⟩, -, k⟩ := F.serves _ _ _ _ _ _ _ yes ok
      exact ⟨(k (w, g)).imp fun _ => And.left, (), fun _ _ v => ⟨slots, List.forall_mem_singleton.2 (v.2.2.more sized.1.2.1)⟩⟩
    obtain ⟨⟨-, ⟨g⟩, -⟩, k, -⟩ := F.serves_shared _ _ _ _ _ _ _ yes ok; obtain ⟨W, ⟨m, alone⟩, a, b, -⟩ := k (w, g)
    exact ⟨⟨W, a⟩, m, any w fun p o v => (b ..).1 (alone _ p o ((rel _ m p o).2 v))⟩
  replace ok := of_decide_eq_true ok; cases shared
  · obtain ⟨-, -, -, W, a, -⟩ := Cards.Thin.serves _ _ _ _ _ _ yes ok
    exact ⟨Cards.Thin.floor ok, ⟨W, a⟩, (), fun _ _ v => ⟨slots, List.forall_mem_singleton.2 (v.2.2.more sized.1.2.1)⟩⟩
  obtain ⟨-, ⟨W, ⟨m, alone⟩, a, b, -⟩, -⟩ := Cards.Thin.Packed.serves _ _ _ _ _ _ yes ok
  exact ⟨Cards.Thin.Packed.floor ok, ⟨W, a⟩, m, any W.model.blank fun p o v => ((b ..).1 (alone _ p o ((rel _ m p o).2 v))).imp_right 
    (if_neg (show T.spans ≠ 0 by have := (Single.sized_shared yes).2.1; dsimp only at this; omega)).mpr⟩
variable {kinds : ℕ → Bool} {rooms : Rooms kinds}
theorem within (X F i) : (rooms.kit X F i).within rooms.ground = (rooms.files i).schedules ∧ (rooms.kit X F i).set rooms.ground = (rooms.files i).layout := by
  obtain ⟨⟨a, b, -⟩, -, e, -⟩ := rooms.alike i
  simp only [Cards.Rooms.Kit.within, Cards.Rooms.Kit.set, ground, kit, ← a, ← b, ← e, and_self]
theorem sizes {X F} (ok : rooms.Planned X F) : let H i := (X i).plans (rooms.files i).schedules.pair; let knows i := ((X i).fills.getD 0 {}).knows.filter (· ∉ (rooms.files 0).schedules.index.here.claims)
    ¬F 0 ∧ ∀ i, ((H i).fit (H 0) = H i ∧ (H i).opens ≤ (H 0).opens ∧ knows i ⊆ knows 0) ∧ let f := rooms.files i; passing f.schedules f.certificates f.layout f.oneTimeNames f.batchNames (X i) (2 ^ 51) (kinds i) (F i) ((rooms.further i).map (·.1)) := by
  have := ok.1.sizes; simp only [Cards.Rooms.plans, within] at this
  exact this.imp_right fun k i => (k i).imp_right fun h => (ok.2 i).2 ▸ h
variable (staff : rooms.Staff)
theorem own (i) : staff.troupe.room i = (rooms.setup i).kernel := room_eq rooms i
theorem vouched (i) : type_of% (Final.Proof.checked (rooms.accepted i)).1 := (Final.Proof.checked (rooms.accepted i)).1
theorem fitted_if (m : rooms.Places) (x : staff.troupe.Secrets) (l) (quiet : (staff.first m.1 → (rooms.files m.1).layout.lineup.hushed ((rooms.files m.1).layout.at .weight x.1.1 x.1.1)) ∨ Narrowed (rooms.setup m.1).toPublicFiles x.1.1 x.2.1 l) (v : (rooms.setup m.1).Admitted m.2 l) : staff.troupe.Fits x m l := by
  have each := (sizes staff.accepted).2; obtain ⟨one, hon, fill⟩ := parts (each 0).2; let W := staff.tables; obtain ⟨m₀⟩ := (Final.Proof.facts (rooms.setup 0)).2.1
  have zero (x) : W.model.branch x = 0 := Nat.lt_one_iff.1 ((staff.meets.1 x).1.trans_eq ((List.length_map _).trans one))
  have lt : 0 < (rooms.files 0).schedules.part.rules.length := ((of_decide_eq_true (honest_plain (S := (rooms.setup 0).kernel) hon rfl rfl rfl).1.1).2.1.symm.trans one).symm ▸ one_pos
  have k := (able (each m.1).2 (rooms.accepted m.1)).2 m.2 l v
  erw [← able_eq (own staff m.1) (m := m.2) (m' := m.2) .rfl] at k
  have at' (s) : (staff.troupe.crew s x).Fits (W.load s x) m l := by
    have held := Spun.keeps_of_met (S := (rooms.setup 0).kernel) (vouched 0).passes (vouched 0).granted fill ((zero _).trans_lt lt) (staff.meets.2.2 s x m₀ [] (.inr rfl))
    obtain ⟨r, e, ⟨Z⟩, keeps, fits⟩ := Troupe.atRoom (C := staff.troupe) (shares rooms m.1) (passes rooms) s x
    obtain ⟨V, met, z, u⟩ := k s x.1 r Z (quiet.imp_right (congrArg (Narrowed _ _ · _) ((Guarded.bare_full x.2 _).symm.trans (congrArg (clip _) e.symm))).mp) (keeps _ _ held fun q n => by
      rw [show (W.at s x).model.branch (W.load s x).1 = 0 from zero _]
      exact List.mem_append.2 ((em _).imp_right fun u => List.mem_of_mem_filter ((each m.1).1.2.2 (List.mem_filter.2 ⟨(List.mem_append.1 n).resolve_left u, decide_eq_true u⟩))))
    exact fits V _ _ (each m.1).1.1 met (z.trans (zero _).symm) (u (Weights.at x.1 m.1) (Safeguard.at x.2 m.1) rfl ((Guarded.bare_full x.2 _).symm.trans (congrArg (clip _) e.symm)))
  choose ω met using at'
  exact ⟨ω, met⟩
theorem fitted (m : rooms.Places) (x : staff.troupe.Secrets) (l) (quiet : staff.first m.1 → (rooms.files m.1).layout.lineup.hushed ((rooms.files m.1).layout.at .weight x.1.1 x.1.1)) (v : (rooms.setup m.1).Admitted m.2 l) : staff.troupe.Fits x m l :=
  fitted_if staff m x l (.inl quiet) v
theorem quiet : ∃ w : rooms.Weights, ∀ i, staff.first i → (rooms.files i).layout.lineup.hushed ((rooms.files i).layout.at .weight w.1 w.1) := by
  refine (em (∃ j, staff.first j)).elim (fun ⟨j, k⟩ => ?_) fun no => ⟨staff.tables.model.blank, fun i k => absurd ⟨i, k⟩ no⟩
  obtain ⟨w, q⟩ := (able ((sizes staff.accepted).2 j).2 (rooms.accepted j)).1 k; have e := (rooms.alike j).secrets (rooms.settings j) false false
  refine ⟨⟨w.1, (congrArg (clip · _) e.1.1).symm.trans w.2.1, (congrFun e.2.1 _).mp w.2.2⟩, fun i _ => ?_⟩
  replace q := q k; unfold Lineup.hushed at q ⊢; rwa [near rooms i j, (rooms.alike i).layout.trans (rooms.alike j).layout.symm]
theorem somewhere : ∃ x, ∀ (m : rooms.Places) l, (rooms.setup m.1).Admitted m.2 l → staff.troupe.Fits x m l := by
  obtain ⟨w, quiet⟩ := quiet staff
  exact ⟨(w, staff.tables.blank), fun m l => fitted staff m _ l (quiet _)⟩
set_option maxHeartbeats 800000 in
theorem steady : let C := staff.troupe; let links i := (staff.plans i).links (rooms.files i).schedules.pair
    (C.best.Steady (2 ^ 24) (2 ^ 51) (2 ^ 24) (1 / 2 ^ 381) (1 / 2 ^ 180) ∧ (C.best.atLink (links 0) links).Steady (2 ^ 24) (2 ^ 51) (2 ^ 24) (1 / 2 ^ 381) (1 / 2 ^ 180)) ∧
    (links 0).passes C.S.toPair C.H ∧ C.S.toPair.sizes.start ≤ 2 ^ 48 ∧ (Spun.atLink C.S).toPair.sizes.start ≤ 2 ^ 48 := by
  intro C links; have each := (sizes staff.accepted).2; have h := staff.meets
  have hon i := (parts (each i).2).2.1; have more i := (staff.accepted.2 i).1
  have c i : (C.room i).Vouched _ _ := own staff i ▸ vouched i
  have same i : (C.room i).toPair = (rooms.files i).schedules.pair := congrArg (·.toPair) (own staff i)
  have gen i : (C.room i).gen = (rooms.files i).schedules.kinds.gen p128 := congrArg (·.gen) (own staff i)
  have p i := honest_plain (S := C.room i) (hon i) (same i) rfl (gen i)
  have q i := (links_plain (S := C.room i) (hon i) (more i) (same i) rfl (gen i) (budget := ⟨0, 0⟩) (Nat.zero_le _) 0 0).1
  have wide i := (of_decide_eq_true (Bool.and_eq_true_iff.1 (more i)).2).2.2
  simp only [← same] at wide
  have sizes i := (of_decide_eq_true (Bool.and_eq_true_iff.1 (hon i)).2).1.1
  have some := Spun.some_rule (S := C.S) (p 0).1.1 h
  have total := Spun.atLink_meets (S := C.S) (L := links 0) h
  have r : C.best.Steady (2 ^ 24) (2 ^ 51) (2 ^ 24) (1 / 2 ^ 381) (1 / 2 ^ 180) := by
    refine ⟨fun s x => ⟨⟨firm (c 0) s, _, _, ⟨(p 0).1.1, (p 0).1.2.1, (p 0).1.2.2.1, ⟨h.1, h.2.1 s⟩, (p 0).1.2.2.2⟩, (p 0).2.1⟩, fun i => (firm (c i) s).moved ((shares rooms i).shaped (passes rooms) s).symm fun j m => ((shares rooms i).feeds s j m).symm, fun i => ?_, (p 0).2.2.2.1, fun i => ?_⟩, fun i => (c i).blind⟩ <;>
      rw [show (C.best.crew s x).plan i = _ from (each i).1.1]
    · exact ⟨(p i).1.1, (p i).1.2.2.1, _, _, (p i).1.2.1, (p i).1.2.2.2, (p i).2.1⟩
    · exact ⟨⟨⟨sizes i, (p i).2.2.2.2.1⟩, (p i).2.2.2.1, Nat.zero_le _⟩, (p i).2.2.2.2.2.2, (p i).2.2.1, (each i).1.2.1⟩
  have firm' (i s) : ((Spun.atLink (C.room i)).at s).Firm := have a := Spun.atLink_settled (Spun.settled (c i)) s
    ⟨Pair.atLink_passes (c i).passes fun g => by cases g; exacts [some false, some true], a.1, a.2, ((c i).forces s).2.2⟩
  have r' : (C.best.atLink (links 0) links).Steady (2 ^ 24) (2 ^ 51) (2 ^ 24) (1 / 2 ^ 381) (1 / 2 ^ 180) := by
    refine ⟨fun s x => ⟨⟨firm' 0 s, _, _, ⟨(of_decide_eq_true (q 0).2.1).1, (q 0).2.2.1, (q 0).2.2.2.1, ⟨total.1, total.2.1 s⟩, (p 0).1.2.2.2⟩, (q 0).2.2.2.2.2⟩, fun i => (firm' i s).moved ((shares rooms i).shaped (passes rooms) s).symm fun j m => ((shares rooms i).feeds s j m).symm, fun i => ?_, (wide 0).1, fun i => ?_⟩, fun i => (c i).blind⟩ <;>
      rw [show ((C.best.atLink (links 0) links).crew s x).plan i = _ from congrArg (PairPlans.atLink (C.room i).toPair · (links i)) (each i).1.1]
    · exact ⟨(of_decide_eq_true (q i).2.1).1, (q i).2.2.2.1, _, _, (q i).2.2.1, (p i).1.2.2.2, (q i).2.2.2.2.2⟩
    · exact ⟨⟨⟨sizes i, (p i).2.2.2.2.1⟩, (wide i).1, Nat.zero_le _⟩, (p i).2.2.2.2.2.2, (guess_atLink («S» := C.room i)).trans_le (p i).2.2.1, (each i).1.2.1⟩
  exact ⟨⟨r, r'⟩, (q 0).2.1, (p 0).2.2.2.2.2.1, (wide 0).2⟩
end KL.Final.Rooms.Proof
