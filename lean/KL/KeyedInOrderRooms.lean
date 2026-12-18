-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/KeyedInOrderRooms.lean: the single theorem for rooms, where the provider first tries a first program. Inputs, planner, keys and claims are those of KL/OnceSchemeRooms. -/
import KL.KeyedInOrder
import KL.KeyedFitting
import KL.OnceSchemeTie
noncomputable section
open scoped ENNReal Classical
namespace KL.Final.Rooms
open KL.Klv KL.Bridge KL.Ends FlashProve FlashProve.Compiler VerifiableInference
variable {kinds : ℕ → Bool} {rooms : Rooms kinds}
open Rooms.Proof in
/-- **Rooms on the same terms claim the same**: replies and verdicts, with or without marks. -/
theorem sameTerms_sameClaims {i j} (terms : (rooms.files i).schedules.terms = (rooms.files j).schedules.terms) (w : rooms.Weights) (p o) : ((rooms.setup i).ValidOutput (w.at i) p o → (rooms.setup j).ValidOutput (w.at j) p o) ∧
    ∀ (s : rooms.Safeguard) v, (rooms.setup i).IsVerdict (w.at i) (s.at i) p o v → (rooms.setup j).IsVerdict (w.at j) (s.at j) p o v := by
  have rows : Single.rows (rooms.files i).schedules (rooms.files i).layout = Single.rows (rooms.files j).schedules (rooms.files j).layout := by simp only [Single.rows, terms, (rooms.alike i).long.trans (rooms.alike j).long.symm]
  refine ⟨fun v => (Rooms.Proof.agree i j w).2.1 p o (by have := v.1; simp only [PublicFiles.WellFormed, setup, rows, terms] at this ⊢; exact this) v, fun s v ⟨fit, n, ⟨P, m, c⟩, u⟩ => ?_⟩
  have far : Bridge.reach (rooms.files i).schedules (rooms.files i).layout = Bridge.reach (rooms.files j).schedules (rooms.files j).layout := by
    have a := Final.Proof.reaches (rooms.setup i); have b := Final.Proof.reaches (rooms.setup j); simp only [setup] at a b; omega
  have y := (rooms.alike i).layout.trans (rooms.alike j).layout.symm; have set := (rooms.settings i).trans (rooms.settings j).symm
  obtain ⟨a, t⟩ := any (i := i) (j := j) (f := fun P => (P.ends.many, P.ends.flags, P.ends.number, P.ends.question, P.ends.differs)) (by
    have := near rooms i j; revert this; rcases (rooms.files i).layout.lineup with _ | _ | ⟨_, _, _, _, ⟨⟩⟩ | _ | ⟨⟨_, _⟩⟩ | _ <;> rcases (rooms.files j).layout.lineup with _ | _ | ⟨_, _, _, _, ⟨⟩⟩ | _ | ⟨⟨_, _⟩⟩ | _ <;> rintro ⟨⟩ _ _ _ _ <;> rfl) (Lineup.map_members _) w
  have e : (w.at i).function.map (·.branch.IsRight) = (w.at j).function.map (·.branch.IsRight) := by
    refine List.getElem?_map.symm.trans (.trans (congrArg₂ (·[·]?) ((Lineup.core_cards (near rooms i j) (·.2.2.2.2)).trans ?_) (congrArg (Layout.branch · w.1) y)) List.getElem?_map)
    show ((rooms.files j).layout.lineup.members ((rooms.files i).layout.laid.length == 3) ⟨(rooms.files j).layout.lineup.cards, _, Bridge.reach (rooms.files i).schedules (rooms.files i).layout, false⟩ (rooms.files i).schedules.terms.toManner).map _ = _
    rw [terms, y, far]; exact Lineup.same_claims (·.2)
  have plain : (rooms.setup j).classifier = (rooms.setup i).classifier := by
    simp only [setup, PublicFiles.classifier, terms]; revert set; rcases rooms.further i with _ | _ <;> rcases rooms.further j with _ | _ <;> simp_all
  obtain ⟨P', m', e⟩ := Option.map_eq_some_iff.1 (e.symm.trans (congrArg (Option.map _) m))
  have same n : (Behind.sense n P'.ends P'.branch).IsRight = (Behind.sense n P.ends P.branch).IsRight := by
    rw [m, m'] at a; simp only [Option.map, Option.some.injEq, Prod.mk.injEq] at a; cases n; exact e; simp only [Behind.sense, Option.elim, Behind.ninth, Behind.marked, a, show P'.branch.IsRight = P.branch.IsRight from e]
  have z : (rooms.setup i).shown n = (rooms.setup j).shown n := by simp only [setup, PublicFiles.shown]; revert set; rcases rooms.further i with _ | ⟨_, _⟩ <;> rcases rooms.further j with _ | ⟨_, _⟩ <;> rintro ⟨⟩ <;> rfl
  refine ⟨fun k => terms ▸ fit (by have := congrArg Option.isSome set; simp only [Option.isSome_map] at this; exact this.trans k), n, ⟨P', m', ?_⟩, u.trans z⟩
  rwa [plain, same, ← show (w.at i).tensors = (w.at j).tensors from t _ _, ← show (s.at i).tensors (w.at i) = (s.at j).tensors (w.at j) from t _ _]
namespace Routine
variable {staff : rooms.Staff} {safeguard weights} (routine : Routine staff safeguard weights) (places : rooms.Places) (scoreClass : ℕ) (request : Keyed.Request)
/-- The room is first, and beside the routine's one-time tables some tables meet its rules on this request, at every string. -/
def FirstFits : Prop := staff.first places.1 ∧ routine.troupe.Fits (weights, safeguard) places [Keyed.alone scoreClass request]
/-- The room is first, and the routine's own tables meet its rules at this string. -/
def FirstMeets (string : List Bytes) : Prop := let C := routine.troupe; let x : C.Secrets := (weights, safeguard)
  staff.first places.1 ∧ (C.crew string x).Met (C.W.load string x) places [Keyed.alone scoreClass request]
/-- Whether they meet them doesn't follow the string. -/
def FirstEven : Prop := ∀ string other, routine.FirstMeets places scoreClass request string → routine.FirstMeets places scoreClass request other
/-- The routine that fills batches by tables that meet the rules, where there are such. -/
def able : Routine staff safeguard weights := { routine with fill := routine.troupe.best.tables }
variable {routine places scoreClass request}
theorem able_meets (first : staff.first places.1) (quiet : (rooms.files places.1).layout.lineup.hushed ((rooms.files places.1).layout.at .weight weights.1 weights.1))
    (room : (rooms.setup places.1).Admitted places.2 [Keyed.alone scoreClass request]) (string) : routine.able.FirstMeets places scoreClass request string :=
  ⟨first, Troupe.Fits.met ((congrFun₂ ((Proof.fits_adopting routine _).trans (if_pos rfl)) ..).mp (Proof.fitted (Proof.adopting routine) places (weights, safeguard) _ (fun _ => quiet) room)) string⟩
end Routine
end KL.Final.Rooms
namespace KL.Keyed.InOrder
open KL.Klv hiding turns
open KL.Final FlashProve FlashProve.Compiler VerifiableInference Counted HashCore.F128
open CommitAndProve.Preprocessing
open Keyed.Rooms (Planner PublicParameters)
open Indexed.Rooms (Tagged place modes)
open Lifetime (turns)
/-- **A public order of tries**: what is tried has the terms of what is asked, and no two total places try the same. Places with nothing to try may name themselves. -/
structure Ordered (pp : PublicParameters) (tried : pp.Mode → pp.Mode) : Prop where
  terms : ∀ asked, (pp.files (tried asked).1).schedules.terms = (pp.files asked.1).schedules.terms
  apart : ∀ asked other, ¬pp.first asked.1 → ¬pp.first other.1 → tried asked = tried other → asked = other
namespace Ordered
variable {pp : PublicParameters} {tried : pp.Mode → pp.Mode} (ordered : Ordered pp tried)
include ordered
/-- **The key tried claims what the key asked claims.** -/
theorem claims (asked scoreClass) : pp.relation.holds (tried asked, scoreClass) = pp.relation.holds (asked, scoreClass) :=
  have k {a b : pp.Mode} (e : (pp.files a.1).schedules.terms = (pp.files b.1).schedules.terms) (w s r) (v : pp.relation.holds (a, scoreClass) w s r) : pp.relation.holds (b, scoreClass) w s r :=
    ⟨v.1.imp fun are => (Final.Rooms.sameTerms_sameClaims (rooms := are.rooms) e w ..).1, fun bits y => (v.2 bits y).imp fun are => (Final.Rooms.sameTerms_sameClaims (rooms := are.rooms) e w ..).2 s _⟩
  funext₃ fun _ _ _ => propext ⟨k (ordered.terms _) _ _ _, k (ordered.terms _).symm _ _ _⟩
theorem back : ∃ asked : pp.Mode → pp.Mode × Bool, ∀ m, ¬pp.first m.1 → asked m = (m, false) ∧ (pp.first (tried m).1 → asked (tried m) = (m, true)) :=
  ⟨fun n => if h : pp.first n.1 ∧ ∃ m, ¬pp.first m.1 ∧ tried m = n then (h.2.choose, true) else (n, false), fun m total => ⟨dif_neg fun h => total h.1, fun y =>
    have h : ∃ n, ¬pp.first n.1 ∧ tried n = tried m := ⟨m, total, rfl⟩; (dif_pos ⟨y, h⟩).trans (congrArg (·, true) (ordered.apart _ _ h.choose_spec.1 total h.choose_spec.2))⟩⟩
end Ordered
/-- **The service's order**: a first room on the same terms, if there is one. -/
def itsFirst (pp : PublicParameters) (asked : pp.Mode) : pp.Mode := if some : ∃ other : pp.Mode, pp.first other.1 ∧ (pp.files other.1).schedules.terms = (pp.files asked.1).schedules.terms then some.choose else asked
/-- klr says yes on each room and on all. -/
structure Rostered {pp : PublicParameters} (are : pp.AreRooms) : Prop where
  yes : ∃ (plans : pp.Room → Option Scrolls) (lines : pp.Room → Klp.Rooms.Line), (∀ room, (are.rooms.setup room).Lined (plans room) (pp.first room) (lines room)) ∧ Klp.Rooms.alike (List.ofFn lines) ∧ Klp.Rooms.fit (List.ofFn lines)
theorem wholeBesideFirst [Lifetime] {pp : PublicParameters} (passes : pp.Passes) : (∃ room, pp.first room) → ∀ room : pp.Room, ¬pp.kinds room := by
  rintro ⟨i, first⟩ j; let rooms := passes.rooms; have ok := ((Final.Rooms.Proof.sizes passes.planned).2 i).2
  obtain ⟨w, q⟩ := (Final.Rooms.Proof.able ok (rooms.accepted i)).1 first
  have whole : ¬(rooms.setup i).shared := by
    replace ok := (of_decide_eq_true ok).2; erw [first] at ok; split at ok <;> exact (of_decide_eq_true ok).2.2.1
  have plain : (rooms.setup j).classifier = (rooms.setup i).classifier := by
    have := (rooms.settings i).trans (rooms.settings j).symm; have q := congrArg (·.prompted) ((rooms.alike i).function.2.trans (rooms.alike j).function.2.symm)
    simp only [Final.Rooms.setup, PublicFiles.classifier]; revert this; rcases rooms.further i with _ | _ <;> rcases rooms.further j with _ | _ <;> simp_all
  refine longIsWhole (rooms.setup j) ?_ (plain.trans (Final.Proof.unclassified _ whole))
  have q := q first; unfold Ends.Lineup.hushed at q; erw [Final.Rooms.Proof.near rooms i j] at q
  show (rooms.files j).layout.lineup.spread; revert q; rcases (rooms.files j).layout.lineup with _ | _ | ⟨_, _, _, _, ⟨⟩⟩ | _ | ⟨⟨_, _⟩⟩ | _ <;> first | exact fun _ => rfl | nofun
theorem Rostered.ordered [Lifetime] {pp : PublicParameters} (passes : pp.Passes) (klr : Rostered passes.toAreRooms) : Ordered pp (itsFirst pp) ∧ ∀ weights safeguard room, pp.first room → ∀ scoreClass : Fin 42, ∃ asked request, let tried := itsFirst pp asked
    (tried.1 = room ∧ request.bits.isSome ∧ pp.relation.holds (asked, scoreClass) weights safeguard request ∧ pp.relation.takes (asked, scoreClass) request) ∧ (pp.room tried.1).Admitted tried.2 [alone scoreClass request] := by
  obtain ⟨_, _, lined, yes⟩ := klr.yes; let rooms := passes.rooms; have each := (roomsChecker_givesStaff rooms lined yes).2
  have terms m : (pp.files (itsFirst pp m).1).schedules.terms = (pp.files m.1).schedules.terms := by unfold itsFirst; split <;> rename_i h; exacts [h.choose_spec.2, rfl]
  refine ⟨⟨terms, fun ⟨i, a⟩ ⟨j, b⟩ x y e => ?_⟩, fun w s i first c => ?_⟩
  · by_cases some : ∃ room, pp.first room; swap
    · have k m : itsFirst pp m = m := dif_neg fun ⟨o, z, _⟩ => some ⟨_, z⟩
      rwa [k, k] at e
    cases (each j).1.2 i ((terms ⟨i, a⟩).symm.trans (e ▸ terms ⟨j, b⟩)) ((Bool.eq_false_iff.2 x).trans (Bool.eq_false_iff.2 y).symm)
    exact congrArg _ (Final.Proof.onePlace (files := pp.room i) (absurd · (wholeBesideFirst passes some i)) a b)
  obtain ⟨t, total, same⟩ := (each i).1.1; obtain ⟨places, takes⟩ := Keyed.Rooms.somePlaces_takeAll passes ⟨w⟩ t total
  obtain ⟨p, o, v, valid, is⟩ := (OneSetup.Proof.both _ _ (Final.Rooms.Safeguard.at (rooms := rooms) s t) ((each t).2.2 (Final.Rooms.Weights.at (rooms := rooms) w t)).2).1 c c.2
  have some : ∃ other : pp.Mode, pp.first other.1 ∧ (pp.files other.1).schedules.terms = (pp.files t).schedules.terms := ⟨⟨i, (Final.Proof.facts (rooms.setup i)).2.1.some⟩, first, same.symm⟩
  have e : itsFirst pp ⟨t, places⟩ = some.choose := dif_pos some
  have taken := takes c ⟨p, o, .some v⟩ valid.1
  refine ⟨⟨t, places⟩, ⟨p, o, .some v⟩, ⟨e ▸ (each i).1.2 _ (some.choose_spec.2.trans same) (some.choose_spec.1.trans first.symm), rfl, ⟨⟨passes.toAreRooms, valid⟩, by rintro _ ⟨⟩; exact ⟨passes.toAreRooms, is⟩⟩, taken⟩, ?_⟩
  have k {a b : PublicFiles} (x : ¬a.shared) (y : ¬b.shared) (e : b.schedules.terms = a.schedules.terms) (n : 0 < b.schedules.slots) {m m' r} (v : a.Admitted m [r]) : b.Admitted m' [r] := by
    obtain ⟨_, _, _ | _⟩ := a <;> obtain ⟨_, _, _ | _⟩ := b <;> first | exact ⟨n, e ▸ v.2⟩ | exact absurd rfl x | exact absurd rfl y
  exact k (wholeBesideFirst passes ⟨i, first⟩ t) (wholeBesideFirst passes ⟨i, first⟩ _) (terms _) (Keyed.Rooms.Proof.slots (passes.staff ⟨w⟩) (itsFirst pp ⟨t, places⟩)).1 taken.2
namespace Rooms
/-- For all places, those that are tried first. It is public, as the planner is. -/
abbrev Order : Type := ∀ pp : PublicParameters, pp.Mode → pp.Mode
/-- **The bit**: whether the try is kept. -/
abbrev Bit : Type := ∀ pp : PublicParameters, pp.Key → pp.Weights → pp.Safeguard → Request → Bool
variable [Lifetime] (order : Order) (kept : Bit)
/-- **The indexer's check**: that of KL/OnceSchemeRooms, and the order's. -/
structure Passes (pp : PublicParameters) : Prop where
  once : Once.Rooms.Passes pp
  ordered : Ordered pp (order pp)
set_option genSizeOf false in
set_option genInjectivity false in
/-- **The provider**: a rule, and a try that is kept only where a first program has tables. -/
structure Provider where
  rule : Keyed.Rooms.Rule
  attempt : ∀ pp (passes : pp.Passes), Try (pp.relation.showing (kept pp)) (Once.Rooms.keyed passes (rule pp passes)).argument
  fits : ∀ pp (passes : pp.Passes) key weights safeguard request, pp.relation.holds key weights safeguard request → pp.relation.takes key request → kept pp key weights safeguard request →
    ((rule pp passes ⟨weights⟩).routine weights safeguard).FirstFits (order pp key.1) key.2 request
def claims : Claims := { Keyed.Rooms.claims with Shown := fun _ => Bool, relation := fun pp => pp.relation.showing (kept pp) }
/-- The bit of the service: the routine's own tables meet the rules of the first program. -/
def ownTables (rule : Keyed.Rooms.Rule) : Bit := fun pp key weights safeguard request => ∃ passes : pp.Passes, ∀ string, ((rule pp passes ⟨weights⟩).routine weights safeguard).FirstMeets (order pp key.1) key.2 request string
variable {order kept} (provider : Provider order kept)
def keyed {pp : PublicParameters} (passes : pp.Passes) : Named 256 pp.Key pp.Weights pp.Safeguard Request Bool := (Once.Rooms.keyed passes (provider.rule pp passes)).inOrder (provider.attempt pp passes) (Prod.map (order pp) id)
def named (pp : PublicParameters) : Named 256 pp.Key pp.Weights pp.Safeguard Request Bool := .ifPasses (Passes order pp) fun passes => keyed provider passes.once.toPasses
/-- **The scheme**, for any planner, order, bit and provider. -/
def scheme (planner : Planner) : Scheme.WithLinks 256 (claims kept) := Named.scheme planner.derive (named provider) Keyed.OneSetup.Par.requests Keyed.OneSetup.Par.links fun _ => turns
namespace Proof
open Once.Rooms Once.Rooms.Proof
open Indexed.Rooms.Proof (told counted)
variable {pp : PublicParameters}
theorem fitting (passes : Once.Rooms.Passes pp) (rule : passes.toPasses.Rule) : let X := Once.Rooms.keyed passes.toPasses rule; let budget := renewing pp.par.links pp.par.requests turns
    let R := (Fitting.relation pp.key pp.Valid pp.IsVerdict fun w s => (Final.Rooms.Proof.adopting ((rule ⟨w⟩).routine w s)).troupe.Fits (w, s)).withLinks
    Completeness R X.linking.argument budget 0 ∧ ZeroKnowledge R X.linking.argument budget X.simulator.linked fun queries => if queries ≤ 2 ^ 64 then Lifetime.error (25 * 2 ^ 47) else 1 := by
  let rooms := passes.rooms; let budget : LinkBudget := ⟨pp.par.links, pp.par.requests⟩; have formed := passes.formed; have := Lifetime.least; have := Lifetime.most
  let P := serving passes.toPasses rule; let part := (pp.room 0).safeguardPart; let Fits (m : Tagged rooms) := (pp.room m.1).WellFormed
  let names (name : pp.Key × Tag) : Tagged rooms × ℕ := (place rooms ((pp.key name.1).1, name.2), (pp.key name.1).2)
  let flat (m : Tagged rooms) : pp.Mode := ⟨m.1, m.2.1⟩
  have e some x : P x = provider (rule some) x := dif_pos some
  have e' some : inner passes.toPasses = _ := dif_pos some
  have renews some : (passes.toPasses.staff some).Renews budget := ⟨passes.links.1, passes.links.2, (le_min_iff.1 passes.requests.2).1⟩
  have begins x : Starts (P x) := fun w => (e ⟨w⟩ x ▸ starts (rule ⟨w⟩) x : Starts (P x)) w
  have first x : FirstSlot (P x) := fun w => (e ⟨w⟩ x ▸ firstSlot_ofHonest fun _ _ _ _ => rfl : FirstSlot (P x)) w
  have opened x : Opens (modes := modes rooms) (part := part) (P x) := fun w => (congrArg (Opens (modes := modes rooms) (part := part)) (e ⟨w⟩ x)).mpr (opens (rule ⟨w⟩) x) w
  let own w s := Final.Rooms.Proof.adopting ((rule ⟨w⟩).routine w s)
  have service x w s : ((P x).service w s).within budget = (own w s).bareAt budget x (w, s) := by rw [e ⟨w⟩, ← Final.Rooms.Once.At.adopted]; rfl
  let admits w s := (own w s).tagged.Fits (w, s)
  have complete x := Fitting.serves (modes := Paths.held (modes rooms) (rooms.outer.direct x)) (part := Paths.Direct.part (rooms.outer.direct x true) part) (provider := P x) (key := names) (Fits := Fits) (Valid := (pp.Valid <| flat ·)) (IsVerdict := (pp.IsVerdict <| flat ·))
    (admits := admits) (budget := budget) (turns := turns) ⟨rfl, id, fun _ _ => rfl⟩ (begins x) (opened x) (first x) ⟨passes.requests.1, by omega⟩
    (fun w s => ⟨(names ((passes.toPasses.first, 0), someTag)).1, (Final.Keyed.Proof.fits formed.1 ..).2 (Final.Rooms.Proof.fitted (own w s) _ (w, s) _ (absurd · (Final.Rooms.Proof.sizes passes.toPasses.planned).1) (Keyed.OneSetup.Proof.idle _))⟩) (fun _ _ _ _ v => v.2.1)
    (fun m w s p o a b v x y => (Final.Proof.oneVerdict (rooms.setup m.1) _ _ v.2.1).unique x.2 y.2) fun w s => by
      rw [running, service]; exact serves (Valid := (pp.Valid <| flat ·)) (IsVerdict := (pp.IsVerdict <| flat ·)) formed x (own w s) (turns + 1) (fun _ _ _ ⟨_, v⟩ => v) fun _ _ _ _ v => ⟨passes.toAreRooms, v⟩
  have hidden := Fitting.hides (modes := modes rooms) (part := part) (provider := .behind rooms.outer.make P) (key := names) (Fits := Fits) (Valid := (pp.Valid <| flat ·)) (IsVerdict := (pp.IsVerdict <| flat ·)) (admits := admits) (budget := budget) (turns := turns)
    (most := Indexed.Proof.most) (inner := inner passes.toPasses) (tells := fun w s => (own w s).tagged.best.tells (w, s)) (Once.Proof.starts begins) (by unfold Indexed.Proof.most; omega)
    (fun w s name request v => (told (own w s) name.1.1 name.2 ((Final.Keyed.Proof.fits formed.1 ..).1 v.2) v.1.1.2).imp fun _ => .imp_right fun k bits asked => k bits (v.1.2 bits asked).2) fun w s => by
      rw [e' ⟨w⟩]
      exact hides formed (own w s) (passes.toPasses.staff ⟨w⟩) rfl (renews ⟨w⟩) _ (funext (service · w s) ▸ Mix.real_within (fun x => (P x).service w s) budget)
  let A := rooms.setup 0; have c := Final.Proof.checked A.accepted; have F := (formed.2 0).1.2.1
  let R := Fitting.relation names (pp.Valid <| flat ·) (pp.IsVerdict <| flat ·) admits; let R' := Fitting.relation pp.key pp.Valid pp.IsVerdict fun w s => (own w s).troupe.Fits (w, s)
  have same name tag : R.holds (name, tag) = R'.holds name ∧ R.takes (name, tag) = R'.takes name := ⟨funext₃ fun w s _ => propext (and_congr .rfl (Final.Keyed.Proof.fits formed.1 (own w s) ..)), rfl⟩
  refine ⟨Fitting.aheadServes (modes := modes rooms) (place := place rooms) (Y := rooms.outer) (part := part) (provider := P) same rfl (honest formed)
      (fun x => ⟨fewIndex formed _, Indexed.Proof.fewPasted (modes := Paths.held (modes rooms) (rooms.outer.direct x)) (place := place rooms) (X := rooms.sealing.held _) (fewHeld formed x)⟩)
      (fun h name => Indexed.Rooms.Proof.honest formed.1 (fun name : pp.Key => name.1.1) h name name.1.2) opened complete,
    Fitting.upTo (Fitting.aheadHides (modes := modes rooms) (place := place rooms) (Y := rooms.outer) (part := part) (provider := P) same (Once.Proof.fewOnce F A.onceFrame).1
      (Once.Proof.fewPastesBy (x := A.kernel.ownNames) (n := rooms.fronts 0) · c.1.passes c.2.1 F) ⟨fewIndex formed _, (counted formed.1 fun name : pp.Key => name.1.1).2⟩ hidden) fun q le => ?_⟩
  rw [if_pos (by have : turns * (4 + (2 ^ 49 + 4 + 2 ^ 47)) ≤ turns * 2 ^ 50 := Nat.mul_le_mul_left _ (by norm_num); unfold Indexed.Proof.most; omega)]
  exact Once.Proof.sums passes.links.2 (.inr rfl)
omit [Lifetime] in
theorem adopts {kinds} {rooms : Final.Rooms kinds} {staff : rooms.Staff} {w s} (routine : Final.Rooms.Routine staff s w) : (Final.Rooms.Proof.adopting routine).troupe.Fits (w, s) = routine.troupe.Fits (w, s) :=
  (Final.Rooms.Proof.fits_adopting routine _).trans (if_pos rfl)
theorem secure (passes : Passes order pp) : (keyed provider passes.once.toPasses).Secure (pp.relation.showing (kept pp)) pp.par.requests pp.par.links turns 0 (fun a b => indexedError (a + b)) (fun a b => indexedError (a + b))
    fun queries => if queries ≤ 2 ^ 64 then Lifetime.error (25 * 2 ^ 47) else 1 := by
  obtain ⟨a, b⟩ := fitting passes.once (provider.rule pp _); obtain ⟨asked, back⟩ := passes.ordered.back
  refine Named.inOrder_secure _ (le_min_iff.1 passes.once.requests.2).2 (Once.Rooms.Proof.secure passes.once _) a b (fun key _ _ _ => (congrFun₃ (passes.ordered.claims key.1 key.2) ..).mp)
    (fun key => (((asked key.1).1, key.2), (asked key.1).2)) fun key w s r right takes => ?_
  have fits := provider.fits pp passes.once.toPasses key w s r right takes; have back := back key.1 takes.1
  revert fits; cases kept pp key w s r <;> intro fits
  · exact ⟨⟨⟨right, Final.Rooms.Proof.fitted _ _ _ _ (absurd · takes.1) takes.2⟩, trivial⟩, congrArg (fun a : _ × Bool => ((a.1, key.2), a.2)) back.1⟩
  · exact ⟨⟨⟨(congrFun₃ (passes.ordered.claims key.1 key.2) ..).mpr right, (congrFun₂ (adopts _) ..).mpr (fits rfl).2⟩, trivial⟩, congrArg (fun a : _ × Bool => ((a.1, key.2), a.2)) (back.2 (fits rfl).1)⟩
end Proof
end Rooms
end KL.Keyed.InOrder
