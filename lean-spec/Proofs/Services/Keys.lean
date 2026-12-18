-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import KL.FinalBitsOneTable
import Proofs.Services.Base

/-! One copy of the weights under several safeguards, and any number of keys. -/

noncomputable section
open scoped ENNReal Classical
namespace TwoParty
open KL KL.Klv KL.Paths KL.Final KL.Final.Sets FlashProve FlashProve.Compiler VerifiableInference
variable {last : ℕ} {kinds : Fin (last + 1) → ℕ → Bool} {sets : ∀ kit, Rooms (kinds kit)} {Name : Type} {keys : Final.Keys Name}

namespace OneCopy
variable (keeper : Keeper sets) (budget : LinkBudget) (safeguards : Safeguards sets) (weights : Weights sets)
/-- Other rules for picking keys, on the same plans and tables. -/
structure Picks where
  standsFor : ∀ kit, (sets kit).Places → (sets kit).Places
  sameTerms : ∀ kit places, ((sets kit).files (standsFor kit places).1).schedules.terms = ((sets kit).files places.1).schedules.terms
  pick : ∀ kit, (sets kit).Weights → (sets kit).Safeguard → (sets kit).Places → List ClientRequest → (sets kit).Places
  picks : ∀ kit weights safeguard asked requests, (keeper.staff kit).Admitted asked requests → let picked := pick kit weights safeguard asked requests
    standsFor kit picked = asked ∧ (picked = asked ∨ (keeper.staff kit).Fits weights safeguard picked requests)
abbrev picking (p : Picks keeper) : Keeper sets := ⟨keeper.one, fun kit => ⟨keeper.staff kit, p.standsFor kit, p.sameTerms kit, p.pick kit, p.picks kit⟩, keeper.deaf⟩
/-- Its own rule is among them. -/
abbrev ownPicks : Picks keeper := ⟨(keeper.provider · |>.standsFor), (keeper.provider · |>.sameTerms), (keeper.provider · |>.pick), (keeper.provider · |>.picks)⟩
abbrev gradedAt (ran : Places sets) := OneSet.gradedAt (keeper.provider ran.1) (safeguards _) (weights.1 _) ran.2
abbrev score (ran : Places sets) := (keeper.provider ran.1).score (weights.1 _) ran.2.1
/-- Set, key and places that prove the batch are declared, and its file names them. -/
def claims (P F : Type) : Claims (alone (Places sets) P (Places sets × F)) (Places sets) :=
  ⟨keeper.route safeguards weights, fun ran file => file.1 = ran, fun asked requests => some (gradedAt keeper safeguards weights (keeper.route safeguards weights asked requests) requests)⟩
def claimsWithLinks (P F : Type) : Claims (inTurns (Option (Places sets)) P (Option (Places sets) × F)) (Option (Places sets)) :=
  ⟨keeper.routeLinked safeguards weights, fun ran file => file.1 = ran, fun asked requests => (keeper.routeLinked safeguards weights asked requests).map (gradedAt keeper safeguards weights · requests)⟩
variable (hash : Hash)
section
variable (commitment : Commitment) (posts : Posts (last := last))
/-- By the verifier of the set that ran, on the first files of the weights and of its safeguard. -/
def Proves (turn : Turn (keyedAsRun sets)) : Prop := let kit := turn.1.1; let provider := keeper.provider kit
  Proved (sets kit).outer (fun places member => ((sets kit).setup (provider.standsFor places).1).WellFormed (0 :: member.prompt) member.output) (fun places => scored (provider.score (weights.1 kit) places.1)) hash commitment
    (firstOf posts kit) (turn.1.2, turn.2)
abbrev TakenBy (batch : Places sets × (keyedAsRun sets).BatchFile) := OneSet.TakenBy (keeper.provider batch.1.1) (safeguards _) (weights.1 _) (sets _).outer hash commitment [firstOf posts batch.1.1] (batch.1.2, batch.2)
omit keeper in
def Opens : Prop := ∀ kit, Provider.Opens (setup := (sets kit).setup 0) (safeguards kit) (weights.1 kit) hash (commitment, (posts.2 kit).1)
end
/-- All commitments open. Each batch carries the published files and is proved, and its requests are accepted as for a setup. -/
def Served (r : Record (keyedInterface sets)) : Prop := ((∀ shown ∈ r.turns, keeper.standsFor shown.2.1.1 = shown.1) ∧ Opens safeguards weights hash r.commitment r.published ∧
    ∀ turn ∈ r.asRun.turns, { turn.2.1.2.1 with batch := [], client := [] } = firstOf r.published turn.1.1 ∧ Proves keeper weights hash r.commitment r.published turn) ∧
  Accepted fileOf (fun _ file => some file) (score keeper weights ·.1) (TakenBy keeper safeguards weights hash r.commitment r.published) (Keeper.TakesSlot hash r.commitment r.published) r.handed
/-- The same for some first files of all safeguards. -/
def ServedLate (r : Record (keyedLateInterface sets)) : Prop := ∃ posts, Served keeper safeguards weights hash { r with published := (r.published, posts) }
/-- With links: each turn within the budget is served, and a batch with an own request lies on the last copies. -/
def ProvedWithLinks (asked : Record (keyedLinked sets)) : Prop := let r := asked.asRun
  (∀ shown ∈ asked.turns, shown.2.1.1.map keeper.standsFor = shown.1) ∧ Opens safeguards weights hash r.commitment r.published ∧ r.ServedWithin budget ∧
  (∀ turn places file own more, r.turns[turn]? = some (some places, some (.inl file), own :: more) → Keys.On ((r.linkBefore turn).getD r.published) places.1 file.2.1) ∧
  ∀ turn ∈ r.withoutLinks.turns, Proves keeper weights hash r.commitment r.published turn
def ServedWithLinks (r : Record (keyedLinked sets)) : Prop := ProvedWithLinks keeper budget safeguards weights hash r ∧
  Accepted fileInTurn (fun _ file => batchIn file.1 file.2) (score keeper weights ·.1) (TakenBy keeper safeguards weights hash r.commitment r.published) (Keeper.TakesSlot hash r.commitment r.published) r.handed
/-- The turns can be completed, at the same modes, to turns that are served with all first files published. A batch shows the first files of its safeguard. -/
def ServedLateWithLinks (r : Record (naming keeper.keyedJoined)) : Prop := (∃ whole : Record (keyedLinked sets), (r.commitment, r.published) = (whole.commitment, whole.published.1) ∧
    List.Forall₂ (keeper.Along whole.published.2) r.asRun.turns whole.asRun.turns ∧ whole.turns.map (·.1) = r.turns.map (·.1) ∧ ProvedWithLinks keeper budget safeguards weights hash whole) ∧
  Accepted (Z := Places sets × Star.Posted × (keyedAsRun sets).BatchFile) fileInTurn (fun _ file => batchIn file.1 file.2) (score keeper weights ·.1)
    (fun z => TakenBy keeper safeguards weights hash r.commitment (r.published, fun _ => z.2.1) (z.1, z.2.2)) (fun z => Keeper.TakesSlot hash r.commitment (r.published, fun _ => z.2.1) (z.1, z.2.2)) r.handed
end OneCopy

namespace AnyKeys
variable (staff : keys.Staff) (budget : LinkBudget) (safeguard : keys.Safeguard) (weights : keys.Weights)
abbrev places (asked : Option keys.Asked) : Option keys.Places := asked.map fun m => (keys.named m).1
/-- Nothing is declared beside the key and places that are asked for. -/
def claims : Claims keys.askedTurns Unit :=
  ⟨fun _ _ => (), fun _ _ => True, fun asked requests => (places asked).map fun m => graded (keys.setup m.1) m.2 (weights.at m.1) (safeguard.at m.1) (staff.score weights m.1) requests⟩
/-- At the indexer's tags, all is served and accepted as for a setup, by the verifier of the key that was asked for. -/
def Served (hash : Hash) (r : Record keys.askedTurns) : Prop := (∀ y ∈ r.turns, ∀ m ∈ y.1, m.2.2 = ((keys.sealing.make (keys.named m).1).evaluate (endRule.on hash)).tag) →
  ServedLinked keys.outer (fun m member => (keys.setup m.1).WellFormed (0 :: member.prompt) member.output) (fun m => scored (staff.score weights m.1)) hash
    (Provider.Opens (setup := keys.setup keys.base) safeguard weights hash) budget ⟨r.commitment, r.published, r.turns.map fun y => (places y.1, y.2), []⟩ ∧
  Accepted fileInTurn (fun asked file => batchIn (places asked) file) (staff.score weights ·.1.1) (Takes keys.outer (fun m => (keys.setup m.1).allows) (fun m => staff.score weights m.1)
    (fun m => (keys.setup m.1).IsVerdict (weights.at m.1) (safeguard.at m.1)) hash r.commitment r.published) (keys.outer.TakesSlot (fun m => (keys.files m.1).schedules.slots) hash r.commitment r.published) r.handed
end AnyKeys

/-! ## Proofs -/
namespace Carry
section
variable {keeper : Keeper sets} {budget : LinkBudget} {s : Safeguards sets} {w : Weights sets} {P F : Type}
theorem copyTie {asked l i r given} (a : (keeper.staff asked.1).Admitted asked.2 l) (e : r ∈ l[i]?) : let m := keeper.route s w asked l
    Says ((sets m.1).setup m.2.1) ((w.1 _).at m.2.1) ((s _).at m.2.1) (OneCopy.score keeper w m) r given → let c := OneCopy.gradedAt keeper s w m l; (if c.served r then c.bits i else none) = given.2 :=
  letI := Lifetime.shortest
  roomTie (Final.Rooms.Proof.picks (keeper.provider asked.1) (s _) (w.1 _) asked.2 l a).1 (fun c u => by have := List.find?_some u; exact of_decide_eq_true this) e
theorem copyProves {h c p t kit places file packages} (k : keeper.Proves s w h kit c (firstOf p kit) (places, file, packages) t) : OneCopy.Proves keeper w h c p (⟨kit, places⟩, file, packages) := by
  intro member slot own a
  obtain ⟨_, _, -, -, all⟩ := k
  have := all member slot own a
  split at this; swap; · exact (if_neg ‹_›).mpr this
  obtain ⟨client, b, c, d, -, check, -, _, -, -, -, u, -⟩ := this
  exact (if_pos ‹_›).mpr ⟨client, b, _, congrArg (Option.map _) d, (checked check).1, (checked check).2, u⟩
theorem tiesCopyLinked {G L T n} (k : ∀ (b : Places sets × G) r c g, T b r c g → Says ((sets _).setup b.1.2.1) ((w.1 _).at b.1.2.1) ((s _).at b.1.2.1) (OneCopy.score keeper w b.1) r g) :
    Ties (OneCopy.claimsWithLinks keeper s w P (Option (G ⊕ L))) (keeper.limitsLinked n).admits (fun _ file => batchIn file.1 file.2) (OneCopy.score keeper w ·.1) T := by
  rintro (_ | m) l ⟨_, _ | f | f⟩ a ⟨⟩ _ ⟨⟩ _ _ e _ _ t; exact ⟨_, rfl, rfl, copyTie a e (k _ _ _ _ t)⟩
theorem openCopy {hash c posts} {view : ServiceView (keyedAsRun sets)} (k : ∀ index kit places file packages, view.batches[index]? = some (⟨kit, places⟩, file, packages) →
    keeper.Proves s w hash kit c (firstOf posts kit) (places, file, packages) fun part => (index, (), part) ∈ view.parts) : Openable fileOf (fun m f => some (m, f)) (OneCopy.TakenBy keeper s w hash c posts) (Keeper.TakesSlot hash c posts) view := by
  rintro turn ⟨kit, places⟩ file l e _ ⟨⟩ all p
  refine ⟨?_, (Keeper.openable k turn _ file l e _ rfl all p).2⟩
  obtain ⟨evidence, reports, parts, -, members⟩ := k turn kit places file l e
  cases parts _ p
  rintro member ⟨slot, _ | client⟩ a _ ⟨⟩
  have g := members member slot _ a
  split at g; swap; · cases g
  obtain ⟨_, ⟨⟩, x, u, -, check, -, ⟨_, bits⟩, -, right, ⟨⟩, own, opens, _, named, is⟩ := g
  cases Bits.Proof.oneIn u right is
  obtain ⟨o, v, y⟩ := Outer.takes check own opens fun m => ((sets kit).setup m.1).allows
  obtain ⟨_, v', y'⟩ := Outer.takes check own opens fun _ _ => true
  cases Option.mem_unique v' v
  exact ⟨(o, reports[slot]?), congrArg (Option.map _) v, ⟨_, rfl, x, u, bits, named, right, y⟩, _, rfl, x, u, bits, named, right, y'⟩
theorem openCopyLinked {hash below} (k : keeper.OnceServedLinked budget s w hash below) :
    Openable fileInTurn batchIn (OneCopy.TakenBy keeper s w hash below.commitment below.published) (Keeper.TakesSlot hash below.commitment below.published) (asRun below) := Openable.withLinks k.2.2.1 (openCopy k.2.2.2.2)
theorem openCopyLate {hash below} (k : keeper.OnceServedLateLinked budget s w hash below) : Openable (Z := Places sets × Star.Posted × (keyedAsRun sets).BatchFile) fileInTurn batchIn
    (fun z => OneCopy.TakenBy keeper s w hash below.commitment (below.published, fun _ => z.2.1) (z.1, z.2.2)) (fun z => Keeper.TakesSlot hash below.commitment (below.published, fun _ => z.2.1) (z.1, z.2.2)) (asRun below) := by
  obtain ⟨whole, ⟨e, along⟩, -, k⟩ := k
  rintro turn (_ | m) (_ | f | f) l u _ ⟨⟩ all p
  obtain ⟨lt, u⟩ := List.getElem?_eq_some_iff.1 u; have lt' := along.length_eq ▸ lt
  have v := (List.forall₂_iff_get.1 along).2 turn lt lt'; erw [List.get_eq_getElem, u] at v
  obtain ⟨c, d, e⟩ : below.commitment = whole.commitment ∧ below.published = whole.published.1 ∧ below.parts = whole.parts := (Prod.mk.inj e).imp_right Prod.mk.inj
  have := openCopyLinked k turn (some m) (some (.inl f.2)) l (List.getElem?_eq_some_iff.2 ⟨lt', Prod.ext v.1.symm (Prod.ext (v.2.2.1 f rfl).1 v.2.1.symm)⟩) _ rfl all (e ▸ p :)
  rw [c, d]; dsimp only; rw [(v.2.2.1 f rfl).2 m v.1.symm]; exact this
theorem carriesCopy {n} : Carries (OneCopy.claims keeper s w _ _) (keeper.limits n).admits () openingAt seatOf (keeper.OnceServed s w) (OneCopy.Served keeper s w) := .of fun h u _ _ _ _ hd k shows items =>
  ⟨⟨k.1, k.2.1, fun ⟨⟨_, _⟩, _, _⟩ m => let ⟨t, e⟩ := List.getElem?_of_mem m; (k.2.2 t _ _ _ _ e).imp_right copyProves⟩,
    accepted ((Openable.asRun (openCopy fun i kit p f l e => (k.2.2 i kit p f l e).2)).accepted Openable.seatsAlone shows) items (by rintro m l ⟨_, f⟩ a ⟨⟩ _ ⟨⟩ _ _ e _ _ t; exact ⟨_, rfl, rfl, copyTie a e (takesSays t)⟩)⟩
theorem carriesCopyLate {n} : Carries (OneCopy.claims keeper s w _ _) (keeper.limits n).admits () openingAt seatOf (keeper.OnceServedLate s w) (OneCopy.ServedLate keeper s w) := fun h u v hd k shows items =>
  k.imp fun posts k => carriesCopy (n := n) h _ { v with published := (v.published, posts) } hd k ⟨congrArg (fun z => (z.1, z.2, posts)) shows.1, shows.2⟩ items
theorem copyLinked {h u hd} (k : keeper.OnceServedLinked budget s w h u) : OneCopy.ProvedWithLinks keeper budget s w h (recorded u hd) :=
  ⟨k.1, k.2.1, k.2.2.1, k.2.2.2.1, fun ⟨⟨_, _⟩, _, _⟩ m => let ⟨t, e⟩ := List.getElem?_of_mem m; copyProves (k.2.2.2.2 t _ _ _ _ e)⟩
theorem carriesCopyLinked {n} : Carries (OneCopy.claimsWithLinks keeper s w _ _) (keeper.limitsLinked n).admits () openingAt seatInTurn (keeper.OnceServedLinked budget s w) (OneCopy.ServedWithLinks keeper budget s w) :=
  .of fun h u _ _ _ _ hd k shows items => ⟨copyLinked k, accepted ((Openable.asRun (openCopyLinked k)).accepted Openable.seatsInTurn shows) items (tiesCopyLinked fun _ _ _ _ => takesSays)⟩
theorem carriesCopyLateLinked {n} : Carries (OneCopy.claimsWithLinks keeper s w _ _) (keeper.limitsLinked n).admits () openingAt seatInTurn (keeper.OnceServedLateLinked budget s w) (OneCopy.ServedLateWithLinks keeper budget s w) :=
  .of fun h u _ _ _ _ hd k shows items => have t := Openable.accepted Openable.seatsInTurn (Openable.asRun (openCopyLate k)) shows; let ⟨whole, a, b, c⟩ := k
    ⟨⟨recorded whole [], congrArg (fun z => (z.1, z.2.1)) a.1, a.2, b, copyLinked c⟩, accepted t items (tiesCopyLinked fun _ _ _ _ => takesSays)⟩
theorem leakCopy (m members) : let l := members.map (·.1); let b : VerifiableInference.Batch _ := ⟨m, members⟩; let d := keeper.route s w m l; let c := OneCopy.gradedAt keeper s w d l
    ∃ y, keeper.leak s w b = .pure ((d, b.corrupted.map c.score, b.corrupted.map c.served, Provider.numbers b), y) ∧ ∀ slot, y[slot]? = c.bits slot :=
  ⟨_, congrArg (fun l => PMF.pure ((_, _, l, _), _)) (List.map_map ..), fun slot => (range_at ..).trans (by simp only [graded, List.map_map]; rfl)⟩
theorem tellsCopy : Tells (OneCopy.claims keeper s w P F) (aloneReads fun _ => Prod.mk) (fun told => servedSlots (some told.2.2)) bitsAt (keeper.leak s w) :=
  tellsAlone (claims := OneCopy.claims keeper s w P F) (told := fun a : _ × _ × _ => a.2.2) fun m members => ⟨_, rfl, rfl, leakCopy m members⟩
theorem tellsCopyLinked : Tells (OneCopy.claimsWithLinks keeper s w P F) (inTurnsReads (fun _ d => d.isSome) fun _ => Prod.mk) (servedSlots ·.2.2) bitsInTurn (keeper.leakLinked s w) :=
  tellsInTurns (claims := OneCopy.claimsWithLinks keeper s w P F) (told := fun a : _ × _ × _ => a.2.2) (fun _ _ _ => rfl) fun
    | none, _ => ⟨rfl, _, rfl, fun _ => rfl⟩
    | some m, members => let ⟨y, e, b⟩ := leakCopy (keeper := keeper) m members; ⟨rfl, some y, (congrArg (PMF.map _) e).trans (PMF.pure_map ..), fun slot => congrArg some (b slot)⟩
end
section
variable [Lifetime] {staff : keys.Staff} {budget : LinkBudget} {s : keys.Safeguard} {w : keys.Weights}
theorem keyTie {m l i r given} (a : staff.Admitted m l) (e : r ∈ l[i]?) (k : Says (keys.setup m.1) (w.at m.1) (s.at m.1) (staff.score w m.1) r given) :
    let c := graded (keys.setup m.1) m.2 (w.at m.1) (s.at m.1) (staff.score w m.1) l; (if c.served r then c.bits i else none) = given.2 := by
  have fits := Final.Keys.Proof.fits staff w s m l a
  have valid c (u : c ∈ staff.score w m.1 r) : (keys.setup m.1).ValidOutput (w.at m.1) (c :: r.prompt) r.output := by have := List.find?_some u; exact of_decide_eq_true this
  have lt := (List.getElem?_eq_some_iff.1 e).1.trans_le ((List.length_map _).ge.trans (fits.met []).1)
  refine graded_ties valid lt (fun c u b v => ?_) k
  have r := (Final.Keys.Proof.steady staff).1.1; have k := r.1 [] (w, s); have c := k.each m.1
  have shown := Guarded.verdict_at _ _ _ c.passes c.rights (k.branch m.1 w) (fits.met []) lt
  have e' := (r.2 m.1 (staff.troupe.S.full s.1 (staff.troupe.W.index [] (w, s))) (clip_clip _ _)).2 m.2 w.1
  erw [Guarded.bare_full (S := staff.troupe.S) s] at e'
  dsimp only at shown; rw [texts_eq, text_at e u] at shown
  cases (if_pos lt).symm.trans v
  exact Keyed.Any.Proof.right staff (Eq.mp (congrFun₃ e' _ _ _).symm (shown ((Final.Keys.Proof.relation_iff staff w m.1 m.2 _ _).2 (valid _ u))))
theorem carriesKeys : Carries (AnyKeys.claims staff s w) staff.askedLimits.admits () openingAt seatInTurn (staff.OnceServed budget s w) (AnyKeys.Served staff budget s w) := fun h u v hd k shows items tags =>
  let ⟨x, m, a, within, b, k⟩ := k tags
  ⟨⟨x, m, a, within, b, proved k⟩, accepted (Openable.accepted Openable.seatsInTurn (fun t y f l e => Openable.withLinks within (openable k m _ fun _ _ _ u _ _ =>
      (Final.Proof.oneVerdict _ _ _ (by have := List.find?_some u; exact (of_decide_eq_true this).1)).unique) t _ f l (List.getElem?_map.trans (congrArg _ e))) shows) items
    (by rintro (_ | m) l (_ | f | f) a - _ ⟨⟩ _ _ e _ _ t; exact ⟨_, rfl, rfl, keyTie a e (takesSays t)⟩)⟩
omit [Lifetime] in
theorem tellsKeys : Tells (AnyKeys.claims staff s w) (inTurnsReads (fun m _ => m.isSome) fun _ _ => id) (servedSlots ·.2) bitsInTurn (staff.askedLeak s w) :=
  tellsInTurns (I := keys.askedTurns) (told := Prod.snd) (fun _ _ _ => rfl) fun
    | none, _ => ⟨rfl, _, PMF.pure_map .., fun _ => rfl⟩
    | some m, members => ⟨rfl, _, (PMF.pure_map ..).trans (congrArg (fun l => PMF.pure ((_, some (l, _)), _)) (List.map_map ..)), fun slot => congrArg some ((range_at ..).trans (by simp only [graded, List.map_map]; rfl))⟩
end
end Carry
open Carry

/-! ## The statements -/
namespace OneCopy
variable (N : Type) (keeper : Keeper sets) (formed : AllFormedOnce sets)
include formed
/-- **Completeness and zero knowledge on one copy**, with all safeguards at the start or each at its first batch. -/
theorem servesAndHides {batches} (room : keeper.Serves batches) : let error : ℝ≥0∞ := 1 / 2 ^ 131 + 1 / 2 ^ 142 + batches / 2 ^ 166
    ∃ simulator simulator', ∀ picks safeguards weights, let keeper := picking keeper picks
      Serves (N := N) (Service.handsBits (keeper.onceService safeguards weights)) (keeper.limits batches) (claims keeper safeguards weights _ _) (Served keeper safeguards weights) simulator error ∧
      Serves (N := N) (Service.handsBits (keeper.onceLateService safeguards weights)) (keeper.limits batches) (claims keeper safeguards weights _ _) (ServedLate keeper safeguards weights) simulator' error :=
  ⟨_, _, fun p s w => have k := (picking keeper p).servesWithBits s w formed room
    ⟨serves (count := batches) (S := (keeper.opensAlone formed).simulator) k.1 tellsCopy carriesCopy ((FilesAll.files routes).underRule _), serves (count := batches) (S := (keeper.opensLate formed).simulator) k.2 tellsCopy carriesCopyLate ((FilesAll.files routes).underRule _)⟩⟩
omit N in
set_option smartUnfolding false in
theorem _root_.TwoParty.Carry.samePicked (budget) (p : Picks keeper) : ((picking keeper p).opensLateLinked budget formed).simulator = ((keeper.opensLateLinked budget formed).simulator :) := by exact id rfl
/-- **With links** of all copies in one turn. -/
theorem servesAndHidesWithLinks (budget) (renews : keeper.Renews budget) {turns} (few : turns ≤ 2 ^ 32) : let error := linkedError turns budget.links + 1 / 2 ^ 142 + turns / 2 ^ 166
    ∃ simulator, ∃ simulator' : BitsSimulator (naming keeper.keyedJoined) N _, ∀ picks safeguards weights, let keeper := picking keeper picks
      Serves (N := N) (Service.handsBitsInTurns (keeper.onceServiceLinked budget safeguards weights)) (keeper.limitsLinked turns) (claimsWithLinks keeper safeguards weights _ _) (ServedWithLinks keeper budget safeguards weights) simulator error ∧
      Serves (N := N) (Service.handsBitsInTurns (keeper.onceLateLinked budget safeguards weights)) (keeper.limitsLinked turns) (claimsWithLinks keeper safeguards weights _ _) (ServedLateWithLinks keeper budget safeguards weights) simulator' error :=
  ⟨_, _, fun p s w => have k := (picking keeper p).servesWithBitsAndLinks budget s w formed renews few
    ⟨serves (count := turns) (S := (keeper.opensLinked budget formed).simulator) k.1 tellsCopyLinked carriesCopyLinked ((FilesAll.files routes).underRule _), serves (count := turns) (S := ((keeper.opensLateLinked budget formed).simulator :)) (samePicked keeper formed budget p ▸ k.2 :) tellsCopyLinked carriesCopyLateLinked ((FilesAll.files routes).underRule _)⟩⟩
/-- **Secrets look alike at equal instances**, in all four forms. -/
theorem lookAlike (safeguards safeguards' weights weights') :
    (∀ batches, keeper.Serves batches → let error : ℝ≥0∞ := 1 / 2 ^ 131 + 1 / 2 ^ 142 + batches / 2 ^ 166
      let Alike {P F} (service : _ → _ → Service (alone _ P (_ × F))) := Alike (service safeguards weights).handsBits (service safeguards' weights').handsBits (keeper.limits batches)
        (claims keeper safeguards weights P F) (claims keeper safeguards' weights' P F) N (error + error)
      Alike keeper.onceService ∧ Alike keeper.onceLateService) ∧
    ∀ budget, keeper.Renews budget → ∀ turns ≤ 2 ^ 32, let error := linkedError turns budget.links + 1 / 2 ^ 142 + turns / 2 ^ 166
      let Alike {P F} (service : _ → _ → Service (inTurns _ P (_ × F))) := Alike (service safeguards weights).handsBitsInTurns (service safeguards' weights').handsBitsInTurns (keeper.limitsLinked turns)
        (claimsWithLinks keeper safeguards weights P F) (claimsWithLinks keeper safeguards' weights' P F) N (error + error)
      Alike (keeper.onceServiceLinked budget) ∧ Alike (keeper.onceLateLinked budget) :=
  ⟨fun _ room => let ⟨_, _, k⟩ := servesAndHides N keeper formed room; have k := k (ownPicks keeper); ⟨(k ..).1.2.alike (k ..).1.2, (k ..).2.2.alike (k ..).2.2⟩,
    fun budget renews _ few => let ⟨_, _, k⟩ := servesAndHidesWithLinks N keeper formed budget renews few; have k := k (ownPicks keeper); ⟨(k ..).1.2.alike (k ..).1.2, (k ..).2.2.alike (k ..).2.2⟩⟩
end OneCopy
/-- **Completeness and zero knowledge under any number of keys.** -/
theorem AnyKeys.routinesServe [Lifetime] (N : Type) (formed : keys.FormedOnce) (other : keys.Staff) (budget : LinkBudget) : ∃ simulator, ∀ staff : keys.Staff, other.plans = staff.plans → staff.Renews budget →
    ∀ safeguard weights (routine : Keys.Routine staff safeguard weights), Serves (N := N) (Service.handsBitsInTurns (routine.onceService budget)) staff.askedLimits (AnyKeys.claims staff safeguard weights)
      (AnyKeys.Served staff budget safeguard weights) simulator (Lifetime.error (2 ^ 52) + Lifetime.turns / 2 ^ 166) :=
  ⟨_, fun staff same renews s w routine => serves (count := Lifetime.turns) (Keys.Once.routinesServeWithBits staff formed budget s w other same renews routine) tellsKeys carriesKeys (FilesAll.files unnamed)⟩
end TwoParty
