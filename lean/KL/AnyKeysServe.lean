-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/AnyKeysServe.lean: lemmas under KL/FinalAnyKeys, the honest side. After KL/RoomsProof, KL/RoomsFit and KL/RoomsServe. -/
import KL.AnyKeys
import KL.GlueRooms
namespace KL.Final.Keys.Proof
open KL.Klv KL.Bridge KL.Ends FlashProve FlashProve.Compiler VerifiableInference HashCore.F128
open scoped ENNReal NNRat Classical
open Counted
open Cards.Rooms (passing firm guess_atLink)
open Rooms.Proof (Able able_eq able total linkedBy linked_by)
variable {Name : Type} (keys : Keys Name)
noncomputable def cast : Cast p128 Name := ⟨(keys.setup keys.base).kernel, fun i => (keys.setup i).kernel.shift⟩
theorem room_eq (i) : (cast keys).room i = (keys.setup i).kernel := (keys.alike i).kernel (keys.settings i) ..
theorem kernel_is (f : PublicFiles) : f.kernel.index = f.schedules.index ∧ f.kernel.certs = f.schedules.certs ∧ f.kernel.gen = f.schedules.kinds.gen p128 := ⟨rfl, rfl, rfl⟩
theorem shares (i) : ((cast keys).room i).Shares (cast keys).S := Papers.shares (keys.alike i).programs (keys.alike i).matrices (room_eq keys i ▸ kernel_is _) (kernel_is _) rfl fun g l _ => by cases g <;> cases l <;> rfl
theorem passes : (cast keys).S.passes := (Final.Proof.checked (keys.accepted keys.base)).1.passes
/-- At each key the checks are the key's own. -/
theorem once {α} (f : ∀ {P Q : _ → Prop}, Once (Subtype P) (Subtype Q) → α) (i) : f (keys.setup i).kernel.oneTime = f (keys.setup keys.base).kernel.oneTime :=
  (congrArg (fun S : Guarded _ => f S.oneTime) (room_eq keys i)).symm.trans (congrArg f ((cast keys).S.swap_once _ (shares keys i) (passes keys)).1)
theorem finds (i c log) : (keys.setup i).extractor c log = (keys.extractor c log).map (·.at i) ∧ (keys.setup i).safeguardExtractor c log = (keys.safeguardExtractor c log).map (·.at i) :=
  ⟨Option.map_injective Subtype.val_injective ((once keys (fun O => (O.finds c log).1.map Subtype.val) i).trans (Option.map_map Subtype.val (Weights.at · i) _).symm),
    Option.map_injective Subtype.val_injective ((once keys (fun O => (O.finds c log).2.map Subtype.val) i).trans (Option.map_map Subtype.val (Safeguard.at · i) _).symm)⟩

theorem near (i j) : (keys.files i).layout.lineup.core = (keys.files j).layout.lineup.core := Lineup.bytes_inj ((keys.alike i).function.1.trans (keys.alike j).function.1.symm)
variable {keys}
theorem any {i j} {α : Type} {f : Player → α} (k : ∀ {x s r q}, let U := (keys.files i).layout.lineup; let V := (keys.files j).layout.lineup; (U.members x ⟨U.cards, s, r, false⟩ q).map f = (V.members x ⟨V.cards, s, r, false⟩ q).map f)
    (h : ∀ {x c s s' r r'}, let U := (keys.files j).layout.lineup; let q := (keys.files j).schedules.terms.toManner; (U.members x ⟨c, s, r, false⟩ q).map f = (U.members x ⟨c, s', r', false⟩ q).map f) (w : keys.Weights) :
    (w.at i).function.map f = (w.at j).function.map f ∧ ∀ kind s, (keys.files i).layout.at kind w.1 s = (keys.files j).layout.at kind w.1 s := by
  have y := (keys.alike i).layout.trans (keys.alike j).layout.symm
  refine ⟨List.getElem?_map.symm.trans (.trans (congrArg₂ (·[·]?) (k.trans ?_) (congrArg (Layout.branch · w.1) y)) List.getElem?_map), fun _ _ => by rw [y]⟩
  show ((keys.files j).layout.lineup.members ((keys.files i).layout.laid.length == 3) ⟨(keys.files j).layout.lineup.cards, _, _, false⟩ (keys.files i).schedules.terms.toManner).map f = _
  rw [(keys.alike i).function.2.trans (keys.alike j).function.2.symm, y]; exact h
set_option maxHeartbeats 400000 in
theorem agree (i j) (w : keys.Weights) : (keys.setup i).nextToken (w.at i) = (keys.setup j).nextToken (w.at j) ∧
    (∀ p o, (keys.setup j).WellFormed p o → (keys.setup i).ValidOutput (w.at i) p o → (keys.setup j).ValidOutput (w.at j) p o) ∧
    ((keys.files j).schedules.terms.marked → ∀ (s : keys.Safeguard) p o v, ((keys.further j).isSome → (keys.setup j).WellFormed p o) → (keys.setup i).IsVerdict (w.at i) (s.at i) p o v → (keys.setup j).IsVerdict (w.at j) (s.at j) p o v) := by
  have core {α : Type} (g : _ → α) {x s r q} := Lineup.core_cards (three := x) (s := s) (r := r) (q := q) (near keys i j) g
  obtain ⟨e, t⟩ := any (core (·.2.2.1.2)) (Lineup.same_samplers ⟨rfl, rfl⟩ id) w
  have t' : (w.at i).tensors = (w.at j).tensors := t _ _
  refine ⟨funext fun l => ?_, fun p o fit ⟨_, P, m, c⟩ => ?_, fun k s p o v fit ⟨_, n, c, u⟩ => ?_⟩
  · show (w.at i).function.map _ = (w.at j).function.map _
    rw [t']; revert e; cases (w.at i).function <;> cases (w.at j).function <;> simp +contextual [Player.sampled]
  · obtain ⟨P', m', e⟩ := Option.map_eq_some_iff.1 (e.symm.trans (congrArg (Option.map _) m))
    exact ⟨fit, P', m', by rwa [show P'.sampler = P.sampler from e, ← t']⟩
  have plain : (keys.setup j).classifier = (keys.setup i).classifier := by
    have := (keys.settings i).trans (keys.settings j).symm; have q := congrArg (·.prompted) ((keys.alike i).function.2.trans (keys.alike j).function.2.symm)
    simp only [setup, PublicFiles.classifier]; revert this; rcases keys.further i with _ | _ <;> rcases keys.further j with _ | _ <;> simp_all
  obtain ⟨P, m, c⟩ := c
  have a := (any (i := i) (j := j) (f := fun P => (P.ends.many, P.ends.flags, P.ends.number, P.ends.question, P.ends.differs)) (by
    have := near keys i j; revert this; rcases (keys.files i).layout.lineup with _ | _ | ⟨_, _, _, _, ⟨⟩⟩ | _ | ⟨⟨_, _⟩⟩ | _ <;> rcases (keys.files j).layout.lineup with _ | _ | ⟨_, _, _, _, ⟨⟩⟩ | _ | ⟨⟨_, _⟩⟩ | _ <;> rintro ⟨⟩ _ _ _ _ <;> rfl) (Lineup.map_members _) w).1
  have e := (any (core (·.2.2.2.2)) (by revert k; generalize (keys.files j).schedules.terms.toManner = q; cases q; rintro ⟨⟩; exact Lineup.map_members _) w).1
  obtain ⟨P', m', e⟩ := Option.map_eq_some_iff.1 (e.symm.trans (congrArg (Option.map _) m))
  have same n : (Behind.sense n P'.ends P'.branch).IsRight = (Behind.sense n P.ends P.branch).IsRight := by
    rw [m, m'] at a; simp only [Option.map, Option.some.injEq, Prod.mk.injEq] at a; cases n; exact e; simp only [Behind.sense, Option.elim, Behind.ninth, Behind.marked, a, show P'.branch.IsRight = P.branch.IsRight from e]
  have z : (keys.setup i).shown n = (keys.setup j).shown n := by
    have := (keys.settings i).trans (keys.settings j).symm; simp only [setup, PublicFiles.shown]; revert this; rcases keys.further i with _ | ⟨_, _⟩ <;> rcases keys.further j with _ | ⟨_, _⟩ <;> rintro ⟨⟩ <;> rfl
  exact ⟨fun y => (fit y).2.2.more (Final.Proof.facts (keys.setup j)).2.2.2.1.2.1, n, ⟨P', m', by rwa [plain, same, ← t', ← show (s.at i).tensors (w.at i) = (s.at j).tensors (w.at j) from t _ _]⟩, u.trans z⟩
theorem valid {i p o} {w : keys.Weights} (v : (keys.setup i).ValidOutput (w.at i) p o) : keys.ValidOutput w p o := ⟨⟨i, v.1⟩, fun j fit => (agree i j w).2.1 p o fit v⟩

theorem sizes {X F} (ok : keys.Planned X F) : type_of% ok.1 := ok.1
variable (staff : keys.Staff)
theorem own (i) : staff.troupe.room i = (keys.setup i).kernel := room_eq keys i
theorem vouched (i) : type_of% (Final.Proof.checked (keys.accepted i)).1 := (Final.Proof.checked (keys.accepted i)).1
theorem fitted (m : keys.Places) (x : staff.troupe.Secrets) (l) (quiet : staff.first m.1 → (keys.files m.1).layout.lineup.hushed ((keys.files m.1).layout.at .weight x.1.1 x.1.1)) (v : (keys.setup m.1).Admitted m.2 l) : staff.troupe.Fits x m l := by
  have each := (sizes staff.accepted).2; obtain ⟨one, hon, fill⟩ := Rooms.Proof.parts (each keys.base).2; let W := staff.tables; obtain ⟨m₀⟩ := (Final.Proof.facts (keys.setup keys.base)).2.1
  have zero (x) : W.model.branch x = 0 := Nat.lt_one_iff.1 ((staff.meets.1 x).1.trans_eq ((List.length_map _).trans one))
  have lt : 0 < (keys.files keys.base).schedules.part.rules.length := ((of_decide_eq_true (honest_plain (S := (keys.setup keys.base).kernel) hon rfl rfl rfl).1.1).2.1.symm.trans one).symm ▸ one_pos
  have k := (able (each m.1).2 (keys.accepted m.1)).2 m.2 l v
  erw [← able_eq (own staff m.1) (m := m.2) (m' := m.2) .rfl] at k
  have at' (s) : (staff.troupe.crew s x).Fits (W.load s x) m l := by
    have held := Spun.keeps_of_met (S := (keys.setup keys.base).kernel) (vouched keys.base).passes (vouched keys.base).granted fill ((zero _).trans_lt lt) (staff.meets.2.2 s x m₀ [] (.inr rfl))
    obtain ⟨r, e, ⟨Z⟩, keeps, fits⟩ := Troupe.atRoom (C := staff.troupe) (shares keys m.1) (passes keys) s x
    obtain ⟨V, met, z, u⟩ := k s x.1 r Z (.inl quiet) (keeps _ _ held fun q n => by
      rw [show (W.at s x).model.branch (W.load s x).1 = 0 from zero _]
      exact List.mem_append.2 ((em _).imp_right fun u => List.mem_of_mem_filter ((each m.1).1.2.2 (List.mem_filter.2 ⟨(List.mem_append.1 n).resolve_left u, decide_eq_true u⟩))))
    exact fits V _ _ (each m.1).1.1 met (z.trans (zero _).symm) (u (Weights.at x.1 m.1) (Safeguard.at x.2 m.1) rfl ((Guarded.bare_full x.2 _).symm.trans (congrArg (clip _) e.symm)))
  choose ω met using at'
  exact ⟨ω, met⟩
theorem quiet : ∃ w : keys.Weights, ∀ i, staff.first i → (keys.files i).layout.lineup.hushed ((keys.files i).layout.at .weight w.1 w.1) := by
  refine (em (∃ j, staff.first j)).elim (fun ⟨j, k⟩ => ?_) fun no => ⟨staff.tables.model.blank, fun i k => absurd ⟨i, k⟩ no⟩
  obtain ⟨w, q⟩ := (able ((sizes staff.accepted).2 j).2 (keys.accepted j)).1 k; have e := (keys.alike j).secrets (keys.settings j) false false
  refine ⟨⟨w.1, (congrArg (clip · _) e.1.1).symm.trans w.2.1, (congrFun e.2.1 _).mp w.2.2⟩, fun i _ => ?_⟩
  replace q := q k; unfold Lineup.hushed at q ⊢; rwa [near keys i j, (keys.alike i).layout.trans (keys.alike j).layout.symm]
theorem somewhere : ∃ x, ∀ (m : keys.Places) l, (keys.setup m.1).Admitted m.2 l → staff.troupe.Fits x m l := by
  obtain ⟨w, quiet⟩ := quiet staff
  exact ⟨(w, staff.tables.blank), fun m l => fitted staff m _ l (quiet _)⟩
set_option maxHeartbeats 800000 in
theorem steady : let C := staff.troupe; let links i := (staff.plans i).links (keys.files i).schedules.pair
    (C.best.Steady (2 ^ 24) (2 ^ 51) (2 ^ 24) (1 / 2 ^ 381) (1 / 2 ^ 180) ∧ (C.best.atLink (links keys.base) links).Steady (2 ^ 24) (2 ^ 51) (2 ^ 24) (1 / 2 ^ 381) (1 / 2 ^ 180)) ∧
    (links keys.base).passes C.S.toPair C.H ∧ C.S.toPair.sizes.start ≤ 2 ^ 48 ∧ (Spun.atLink C.S).toPair.sizes.start ≤ 2 ^ 48 := by
  intro C links; have each := (sizes staff.accepted).2; have h := staff.meets
  have hon i := (Rooms.Proof.parts (each i).2).2.1; have more i := staff.accepted.2 i
  have c i : (C.room i).Vouched _ _ := own staff i ▸ vouched i
  have same i : (C.room i).toPair = (keys.files i).schedules.pair := congrArg (·.toPair) (own staff i)
  have gen i : (C.room i).gen = (keys.files i).schedules.kinds.gen p128 := congrArg (·.gen) (own staff i)
  have p i := honest_plain (S := C.room i) (hon i) (same i) rfl (gen i)
  have q i := (links_plain (S := C.room i) (hon i) (more i) (same i) rfl (gen i) (budget := ⟨0, 0⟩) (Nat.zero_le _) 0 0).1
  have wide i := (of_decide_eq_true (Bool.and_eq_true_iff.1 (more i)).2).2.2
  simp only [← same] at wide
  have sizes i := (of_decide_eq_true (Bool.and_eq_true_iff.1 (hon i)).2).1.1
  have some := Spun.some_rule (S := C.S) (p keys.base).1.1 h
  have total := Spun.atLink_meets (S := C.S) (L := links keys.base) h
  have r : C.best.Steady (2 ^ 24) (2 ^ 51) (2 ^ 24) (1 / 2 ^ 381) (1 / 2 ^ 180) := by
    refine ⟨fun s x => ⟨⟨firm (c keys.base) s, _, _, ⟨(p keys.base).1.1, (p keys.base).1.2.1, (p keys.base).1.2.2.1, ⟨h.1, h.2.1 s⟩, (p keys.base).1.2.2.2⟩, (p keys.base).2.1⟩, fun i => (firm (c i) s).moved ((shares keys i).shaped (passes keys) s).symm fun j m => ((shares keys i).feeds s j m).symm, fun i => ?_, (p keys.base).2.2.2.1, fun i => ?_⟩, fun i => (c i).blind⟩ <;>
      rw [show (C.best.crew s x).plan i = _ from (each i).1.1]
    · exact ⟨(p i).1.1, (p i).1.2.2.1, _, _, (p i).1.2.1, (p i).1.2.2.2, (p i).2.1⟩
    · exact ⟨⟨⟨sizes i, (p i).2.2.2.2.1⟩, (p i).2.2.2.1, Nat.zero_le _⟩, (p i).2.2.2.2.2.2, (p i).2.2.1, (each i).1.2.1⟩
  have firm' (i s) : ((Spun.atLink (C.room i)).at s).Firm := have a := Spun.atLink_settled (Spun.settled (c i)) s
    ⟨Pair.atLink_passes (c i).passes fun g => by cases g; exacts [some false, some true], a.1, a.2, ((c i).forces s).2.2⟩
  have r' : (C.best.atLink (links keys.base) links).Steady (2 ^ 24) (2 ^ 51) (2 ^ 24) (1 / 2 ^ 381) (1 / 2 ^ 180) := by
    refine ⟨fun s x => ⟨⟨firm' keys.base s, _, _, ⟨(of_decide_eq_true (q keys.base).2.1).1, (q keys.base).2.2.1, (q keys.base).2.2.2.1, ⟨total.1, total.2.1 s⟩, (p keys.base).1.2.2.2⟩, (q keys.base).2.2.2.2.2⟩, fun i => (firm' i s).moved ((shares keys i).shaped (passes keys) s).symm fun j m => ((shares keys i).feeds s j m).symm, fun i => ?_, (wide keys.base).1, fun i => ?_⟩, fun i => (c i).blind⟩ <;>
      rw [show ((C.best.atLink (links keys.base) links).crew s x).plan i = _ from congrArg (PairPlans.atLink (C.room i).toPair · (links i)) (each i).1.1]
    · exact ⟨(of_decide_eq_true (q i).2.1).1, (q i).2.2.2.1, _, _, (q i).2.2.1, (p i).1.2.2.2, (q i).2.2.2.2.2⟩
    · exact ⟨⟨⟨sizes i, (p i).2.2.2.2.1⟩, (wide i).1, Nat.zero_le _⟩, (p i).2.2.2.2.2.2, (guess_atLink («S» := C.room i)).trans_le (p i).2.2.1, (each i).1.2.1⟩
  exact ⟨⟨r, r'⟩, (q keys.base).2.1, (p keys.base).2.2.2.2.2.1, (wide keys.base).2⟩
theorem relation_iff (w : keys.Weights) (i) (y : (keys.setup i).Places) (p o) : (staff.troupe.room i).relation w y p o ↔ (keys.setup i).ValidOutput (w.at i) p o :=
  (iff_of_eq (congrFun₂ (Rooms.Proof.same (own staff i) (m := y) (m' := y) .rfl (w := w) (w' := w.at i) rfl).1 p o)).trans (Final.Proof.relation_iff ..)
theorem score_eq (w : keys.Weights) (i) (y : (keys.setup i).Places) : (staff.troupe.room i).scoreFrom staff.firstClass w y = staff.score w i := by
  funext r; simp only [Guarded.scoreFrom, Staff.score, relation_iff, show (staff.troupe.room i).classes = 42 from (Final.Proof.facts (keys.setup i)).1]
theorem tag_eq (w : keys.Weights) (i) (y : (keys.setup i).Places) : (Cards.Rooms.scores staff.troupe staff.firstClass w).tag (some ⟨i, y⟩) = fun r => withClass ((staff.score w i r).getD 0) r := by rw [← score_eq staff w i y]; rfl
theorem idle : ∀ m, staff.troupe.Fits staff.blank m [] :=
  have none {f : PublicFiles} (m : f.Places) : f.Admitted m [] := by obtain ⟨_, _, _ | _⟩ := f <;> refine ⟨Nat.zero_le _, ?_⟩; exact nofun; unfold Says.Further.placed roomy; split; exacts [⟨Nat.zero_le _, nofun⟩, fun _ => nofun]
  Classical.epsilon_spec (p := fun x => ∀ m, staff.troupe.Fits x m []) ((somewhere staff).imp fun _ h m => h m [] (none _))
theorem fits (w s m l) (h : staff.Admitted m l) : staff.Fits w s m l := fitted staff m (w, s) _ (absurd · h.1) (Final.Proof.classes _ _ l (fun _ => 0) _ h.2)
theorem claimed (w i) (y : (keys.setup i).Places) (r : ClientRequest) : let c := (staff.score w i r).getD 0
    if (keys.setup i).WellFormed (0 :: r.prompt) r.output then c ∈ staff.score w i r ∧ (staff.troupe.room i).relation w y (c :: r.prompt) r.output else ¬(staff.troupe.room i).relation w y (c :: r.prompt) r.output := by
  dsimp only; split <;> rename_i fit
  · obtain ⟨c, e⟩ := Option.isSome_iff_exists.1 (show (staff.score w i r).isSome from List.find?_isSome.2 ⟨20, List.mem_rotate.2 (by decide), decide_eq_true ((Final.Proof.files (keys.setup i)).weakest (w.at i).plain ⟨by simp [request], fit.2⟩)⟩)
    rw [e]; exact ⟨rfl, (relation_iff ..).2 (by simpa using List.find?_some e)⟩
  · exact fun v => fit ⟨by simp [request], ((relation_iff ..).1 v).1.2⟩
omit staff
variable (provider : keys.Provider)
variable (budget) (renews : provider.Renews budget) (s w) {admits : _ → _ → Prop} (ok : ∀ i l, admits i l → provider.Fits w s (provider.pick w s i l) l ∧ provider.standsFor (provider.pick w s i l) = i)
include renews ok
omit renews ok
theorem leak_eq : routedLeak (I := keys.interfaceAsRun) (provider.route s w) ((Cards.Rooms.scores provider.troupe provider.firstClass w).leak (leakWithLinks (provider.troupe.best.tells (w, s)))) = provider.leak s w := by
  funext ⟨m, members⟩; cases m; · exact (congrArg (PMF.map _) (PMF.pure_map ..)).trans (PMF.pure_map ..)
  simp only [routedLeak, rerouted, Provider.route, Provider.leak, Option.map_some]; generalize provider.pick .. = i; obtain ⟨i, y⟩ := i
  have t (r : ClientRequest) : decide (provider.troupe.best.relation w ⟨i, y⟩ ((provider.score w i r).getD 0 :: r.prompt) r.output) = (provider.score w i r).isSome := by
    have := Guarded.scoreFrom_iff (S := provider.troupe.room i) provider.firstClass (w := w) (mode := y) (request := r); rw [score_eq] at this; exact Bool.eq_iff_iff.2 (decide_eq_true_iff.trans this)
  have u : (Cards.Rooms.scores provider.troupe provider.firstClass w).label (some ⟨i, y⟩) = provider.score w i := score_eq ..
  have v texts : provider.troupe.best.verdict ⟨i, y⟩ (w, s) texts = fun slot => (keys.setup i).shownAt slot ((keys.setup i).wholeVerdict y (w.at i) (s.at i) texts slot) := rfl
  simp only [Labels.leak, Labels.batch]; erw [tag_eq, u]
  simp only [leakWithLinks, Troupe.tells, Troupe.reports, System.texts, PMF.pure_map, List.map_map, Function.comp_def, Final.Provider.numbers, List.zipIdx_map, List.filter_map, Prod.map, withClass, id]
  erw [v]; refine congrArg (fun l => PMF.pure ((_, _, some (l, _)), _)) ((List.map_congr_left fun x _ => t x.1.1).trans ?_)
  conv_rhs => rw [VerifiableInference.Batch.corrupted, ← List.zipIdx_map_fst 0 members]
  simp only [List.filter_map, List.map_map, Function.comp_def]
include renews ok
omit renews ok
noncomputable section
variable {staff : keys.Staff} {s w} (routine : Routine staff s w)
theorem oneBranch (staff : keys.Staff) : (keys.setup keys.base).kernel.model.batch.rules.length = 1 := (List.length_map _).trans (Rooms.Proof.parts ((sizes staff.accepted).2 keys.base).2).1
def adopting : keys.Staff := { staff with tables := routine.tables.adopt staff.tables (w, s), meets := Spun.adopt_meets (oneBranch staff) routine.meets staff.meets, fill := routine.fill }
end
end KL.Final.Keys.Proof
