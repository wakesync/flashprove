-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/StarAll.lean: several compiled services on one hash function have one simulator. -/
import KL.StarLaid
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
noncomputable section
open scoped ENNReal Classical
namespace FlashProve.Compiler.Star
open VerifiableInference Prob Posting Extending Function
open Ride hiding run_map
open RandomizedOracleAlgorithm (each)
local notation "ROA" => RandomizedOracleAlgorithm
local notation "Batch" => VerifiableInference.Batch
open HashCore (bitsOfBytes bitsOfBytes_injective)
open Counted
local notation "Table" => VerifiableInference.Table
local notation "Seal" => HasUse [6, 23, 24, 26]
variable {Report : Type}
namespace Node
variable (A : Node Report)
abbrev core := A.honest.linkingDrafter A.later
abbrev Own : Type := List Served × A.core.Kept × List (Draft (Σ m, (A.protocol m).Outcome) × Option (List Bytes))
abbrev face := Ride.Linked A.T.Mode Report
def fitted (mode : A.T.Mode) (draft : Draft (Σ m, (A.protocol m).Outcome)) (requests : List ClientRequest) (told : List Bool × List ℕ) : List (ℕ × Option (Bytes × Points)) :=
  ((requests.zip told.1).zip (told.2.filterMap fun slot => if lt : slot < (A.protocol mode).slots then some (⟨slot, lt⟩ : Fin _) else none)).map fun ((request, passes), slot) =>
    (slot.val, if passes then A.core.fit mode draft slot request.prompt request.output else none)
/-- A turn and a bit check of the compiler's simulator, with the seals to lay. -/
def turn (σ : A.Own) (move : Option A.T.Mode) (requests : List ClientRequest) (told : Option (List Bool × List ℕ)) : ROA ((A.face.BatchFile × (ℕ → A.face.Package) × A.Own) × Points) :=
  if A.budget.Allows σ.1 move then match move, told with
    | some mode, some told => (A.core.draft σ.2.1 mode).bind fun draft => let fitted := A.fitted mode draft requests told
      .done ((some (.inl (draft.files, draft.root, fun slot => let leaf := draft.slot slot; (leaf.requestSeal, leaf.nameSeal, leaf.verdictSeal))), fun i => some ((fitted.getD i default).map id (·.map (·.1))),
        σ.1 ++ [.batch], σ.2.1, σ.2.2 ++ [(draft, none)]), (List.range (A.protocol mode).slots).flatMap fun slot => ((fitted.lookup slot).join.map (·.2)).getD [])
    | _, _ => (A.core.link σ.2.1 (σ.1.count .link + 1)).bind fun made => .done ((some (.inr made.1), fun _ => none, σ.1 ++ [.link], made.2, σ.2.2), [])
  else .done ((none, fun _ => none, σ.1 ++ [.refused], σ.2), [])
def bitCheck (σ : A.Own) (t : ℕ) (told : Option (List Report)) : ROA ((Option A.face.Part × A.Own) × Points) := match batchAt σ.1 t, told with
  | some k, some reports => match σ.2.2[k]? with
    | none => .done ((none, σ), [])
    | some (draft, some files) => .done ((some (draft.files, files, reports), σ), [])
    | some (draft, none) => (A.core.salts draft).bind fun z =>
      let opened := (List.range (A.core.bitChecked draft.outcome)).map fun slot => A.core.open draft (z.1 slot) slot (reports[slot]?.bind A.honest.verdictOf)
      .done ((some (draft.files, opened.map (·.1), reports), σ.1, σ.2.1, σ.2.2.set k (draft, some (opened.map (·.1)))), opened.map (·.2) ++ z.2)
  | _, _ => .done ((none, σ), [])
def program : Program A.face (Option (List Bool × List ℕ)) (Option (List Report)) where
  State := Table × A.Own
  laid := (·.1)
  start := A.core.start.bind fun y => .done (y.1, y.2.1, fun _ => none, [], y.2.2, [])
  batch σ move requests told := (A.turn σ.2 move requests told).bind fun y => .done (y.1.1, y.1.2.1, programAll σ.1 y.2, y.1.2.2)
  part σ t _ told := (A.bitCheck σ.2 t told).bind fun y => .done (y.1.1, programAll σ.1 y.2, y.1.2)
abbrev simulator := (A.honest.linkingSimulator A.later fun _ => none).within A.budget
def tells (x : A.Secrets) : Batch (Option A.T.Mode) → Option (List Bool × List ℕ) × Option (List Report)
  | ⟨some mode, members⟩ => (A.told x ⟨mode, members⟩).map some some
  | ⟨none, _⟩ => (none, none)
theorem leak_eq (x) : A.leak x = fun b => PMF.pure (A.tells x b) := funext fun | ⟨some _, _⟩ => PMF.pure_map .. | ⟨none, _⟩ => rfl
theorem turn_eq (σ : A.Own) (T move requests told) : A.simulator.batch (σ.1, T, σ.2) move requests told =
    ((A.turn σ move requests told).answeredBy VerifiableInference.Table.answer T).map fun z => (z.1.1.1, z.1.1.2.1, z.1.1.2.2.1, programAll z.2 z.1.2, z.1.1.2.2.2) := by
  simp only [LinkingSimulator.within, turn]
  split; swap; · exact Eq.symm (PMF.pure_map ..)
  obtain _ | mode := move <;> obtain _ | told := told <;> dsimp only <;> rw [answeredBy_map', PMF.map_comp]
  iterate 3 exact PMF.bind_map ..
  exact (PMF.bind_bind ..).trans (congrArg _ (funext fun _ => PMF.pure_bind ..))
theorem bitCheck_eq (σ : A.Own) (T t told) : A.simulator.part (σ.1, T, σ.2) t () told =
    ((A.bitCheck σ t told).answeredBy VerifiableInference.Table.answer T).map fun z => (z.1.1.1, z.1.1.2.1, programAll z.2 z.1.2, z.1.1.2.2) := by
  simp only [LinkingSimulator.within, bitCheck]
  obtain _ | k := batchAt σ.1 t <;> obtain _ | told := told
  iterate 3 exact Eq.symm (PMF.pure_map ..)
  simp only [Honest.linkingSimulator, LinkingDrafter.simulator, Drafter.simulatorFrom, Drafter.simulator]
  rcases σ.2.2[k]? with _ | ⟨draft, _ | files⟩ <;> dsimp only
  · exact (PMF.pure_map ..).trans (Eq.symm (PMF.pure_map ..))
  · rw [answeredBy_map', PMF.map_comp]; exact (PMF.map_bind ..).trans (congrArg _ (funext fun _ => PMF.pure_map ..))
  · exact (PMF.pure_map ..).trans (Eq.symm (PMF.pure_map ..))
variable {A}
def shut (σ : A.Own) : ℕ := σ.2.2.countP (·.2.isNone)
variable {bounds sizes opens asks} (good : A.Good bounds sizes opens asks)
include good
theorem seats (c : Option (ℕ × A.later.Fresh)) (m x r texts y) {l : List (Seat → Bytes)} (kinds : l ⊆ [(·.replySalt), (·.salt), (·.nameSalt), (·.verdictSalt)]) : eventProbability (lawOf (A.honest.seededTape m))
    {t | ∃ slot < (A.protocol m).slots, ∃ f ∈ l, Heads y (f ((c.elim (A.honest.strategy m x r) (A.later.strategy m x r ·.2) t texts).seat slot))} ≤ (l.length * sizes.slots : ℕ) * (1 / 2 ^ 256) := by
  refine seat_fresh (fun n replace kind => ?_) (good.form.slots m).2 y kinds
  cases c
  exacts [fresh_to (good.form.saltsOnline m x r texts n replace kind) (·.1) (fun _ => rfl) fun _ _ => rfl, good.seats _ _ _ _ _ _ _ kind]
theorem turn_lays (σ move requests told) : Lays (A.turn σ move requests told) (2 * sizes.slots) (shut ·.2.2 ≤ shut σ + 1) ∧ (A.turn σ move requests told).QueryBound asks := by
  obtain ⟨t, ⟨c, r⟩, drafts⟩ := σ
  unfold turn
  split; swap; · exact ⟨.nothing (a := .done ()) (f := fun _ => _) trivial fun _ => by exact Nat.le_succ _, trivial⟩
  split; swap
  · exact ⟨.nothing (asks_map _ (asks_unasked _)) fun _ => Nat.le_succ _,
      qb_done (qb_done (qb_values (Nat.zero_add asks ▸ ManyProofsKit.qb_bind good.draw fun f => qb_done (FewAlg.queryBound (good.turnLater _ r _ f).1) _)) _) _⟩
  rename_i mode told _
  have each (draft slot) : let l := (((A.fitted mode draft requests told).lookup slot).join.map (·.2)).getD []
      l.length ≤ 2 ∧ ∀ x ∈ l, Seal (bitsOfBytes x.1) ∧ (Heads (bitsOfBytes x.1) (draft.slot slot).replySalt ∨ Heads (bitsOfBytes x.1) (draft.slot slot).salt) := by
    cases e : ((A.fitted mode draft requests told).lookup slot).join with
    | none => exact ⟨Nat.zero_le _, nofun⟩
    | some z =>
      obtain ⟨⟨⟨request, passes⟩, s⟩, -, u⟩ := List.mem_map.1 (show (slot, some z) ∈ A.fitted mode draft requests told from let ⟨_, _, u, _⟩ := List.lookup_eq_some_iff.1 (Option.join_eq_some_iff.1 e); by simp [u])
      obtain ⟨rfl, u'⟩ := Prod.mk.inj u
      obtain ⟨_, -, v⟩ := Option.bind_eq_some_iff.1 (Option.ite_none_right_eq_some.1 u').2
      cases v
      refine ⟨le_rfl, ?_⟩
      rintro _ (_ | ⟨_, _ | ⟨_, ⟨⟩⟩⟩)
      exacts [⟨⟨23, by decide, _, rfl⟩, .inl ⟨_, _, rfl⟩⟩, ⟨⟨6, by decide, _, rfl⟩, .inr ⟨6, _, by simp only [List.append_assoc]; rfl⟩⟩]
  refine ⟨⟨asks_map _ (by cases c <;> exact asks_unasked _), fun h z m => ?_, fun h y => ?_⟩, qb_done ?_ _⟩
  · obtain ⟨draft, -, rfl⟩ := mem_map_run m
    refine ⟨by simp [shut], ?_, fun x m => let ⟨s, _, u⟩ := List.mem_flatMap.1 m; ((each draft s).2 x u).1⟩
    rw [List.length_flatMap]
    exact (List.sum_le_card_nsmul _ 2 (List.forall_mem_map.2 fun s _ => (each draft s).1)).trans (by have := (good.form.slots mode).2; simp; omega)
  · refine le_trans ?_ (seats good c mode A.honest.blank r [] y (l := [(·.replySalt), (·.salt)]) (by simp))
    rw [Ride.run_map, event_map', ← PMF.bind_pure (lawOf _), event_bind]
    cases c <;>
    · erw [Ride.run_withValues, Ride.run_bind, run_quiet _ (fun _ _ => false) _ (good.form.draws.2 mode), event_bind]
      refine expect_mono _ fun tape => ?_
      rw [event_eq (PMF.pure _), expect_pure, Set.indicator]
      split; · exact event_le_one ..
      rename_i no
      refine event_none fun draft m k => no ?_
      obtain ⟨_, -, m'⟩ := mem_bind m; obtain ⟨_, -, e⟩ := mem_map_run m'
      obtain ⟨x, u, rfl⟩ := List.mem_map.1 k; obtain ⟨s, v, w⟩ := List.mem_flatMap.1 u
      have := ((each draft s).2 x w).2
      rw [e] at this
      exact ⟨s, List.mem_range.1 v, this.elim (fun k => ⟨(·.replySalt), .head _, k⟩) fun k => ⟨(·.salt), .tail _ (.head _), k⟩⟩
  obtain _ | ⟨j, f⟩ := c <;> refine qb_values (Nat.zero_add asks ▸ ManyProofsKit.qb_bind (good.form.draws.2 mode) fun tape => Nat.zero_add asks ▸ ManyProofsKit.qb_bind (Twin2.drawList_quiet ..) fun _ =>
    qb_done (qb_draft (names := fun _ => []) (FewAlg.queryBound (Q := Any) ?_) (by simp)) _)
  exacts [(good.turn.2 _ r).2 .., (good.turnLater _ r j f).2 ..]
theorem bitCheck_lays (σ t told) : (∃ e, Lays (A.bitCheck σ t told) (e * (2 * sizes.slots)) (shut ·.2 + e ≤ shut σ)) ∧ (A.bitCheck σ t told).QueryBound 0 := by
  have none p : (∃ e, Lays (.done ((p, σ), []) : ROA ((Option A.face.Part × A.Own) × Points)) (e * (2 * sizes.slots)) (shut ·.2 + e ≤ shut σ)) ∧ True := ⟨⟨0, .nothing (a := .done ()) (f := fun _ => _) trivial fun _ => by exact le_rfl⟩, trivial⟩
  unfold bitCheck
  split; swap; · exact none _
  split; iterate 2 exact none _
  rename_i k reports _ _ draft e
  have quiet : (A.core.salts draft).QueryBound 0 := Twin2.quiet_bind (fun _ => qb_done (Twin2.drawList_quiet ..) _) _ (Twin2.drawList_quiet ..)
  have few := (good.form.slots draft.outcome.1).2
  refine ⟨⟨1, Twin2.asksOnly_of_quiet _ _ (qb_done quiet _), fun h z m => ?_, fun h y => ?_⟩, qb_done quiet _⟩
  · obtain ⟨_, u, rfl⟩ := mem_map_run m; obtain ⟨_, -, v⟩ := mem_bind u; obtain ⟨_, -, rfl⟩ := mem_map_run v
    obtain ⟨lt, e⟩ := List.getElem?_eq_some_iff.1 e
    refine ⟨?_, by simp only [List.length_append, List.length_map, List.length_range]; change (A.protocol _).slots + _ ≤ _; omega, List.forall_mem_append.2 ⟨?_, ?_⟩⟩
    · have : 0 < shut σ := List.countP_pos_iff.2 ⟨_, List.getElem_mem lt, by rw [e]; rfl⟩
      simp only [shut, List.countP_set lt, e] at this ⊢; exact (Nat.sub_add_cancel this).le
    · simp only [List.forall_mem_map]; exact fun _ _ => ⟨24, by decide, _, rfl⟩
    · simp only [List.forall_mem_map]; exact fun _ _ => ⟨26, by decide, _, rfl⟩
  let n := (A.protocol draft.outcome.1).slots
  have one (s) (lt : s < n) : eventProbability (lawOf (drawList n 32)) {g | Heads y (g s)} ≤ 1 / 2 ^ 256 := HashCore.Hide.Twin2.drawList_fresh lt fun d a b u v p q =>
    Heads.one (by simpa using p) (by simpa using q) (u.trans v.symm)
  have := union_le (Twin.both (lawOf (drawList n 32)) (lawOf (drawList n 32))) ([true, false] ×ˢ List.range n) (fun z => {g | Heads y ((bif z.1 then g.1 else g.2) z.2)}) fun ⟨b, s⟩ m => by
    have lt := List.mem_range.1 (List.mem_product.1 m).2
    cases b; exacts [le_snd fun _ => one s lt, le_fst fun _ => one s lt]
  refine le_trans ?_ (this.trans (mul_le_mul_left (Nat.cast_le.2 (by simp [List.length_product]; omega)) _))
  rw [← law_pair, Ride.run_map, run_quiet h (fun _ _ => false) _ quiet, show (A.core.salts draft).run (fun _ _ => false) = (lawOf ((drawList n 32).bind fun a => (drawList n 32).bind fun b => .done (a, b))).map
    (fun g => (g.1, (List.range n).map fun s => (tagged 26 (g.2 s ++ littleEndian 32 0), (draft.slot s).nameSeal))) from
      Eq.symm ((Ride.run_map ..).symm.trans (congrArg lawOf ((Ride.assoc ..).trans (congrArg _ (funext fun _ => Ride.assoc ..))))), event_map', event_map']
  refine event_mono _ fun g _ m => ?_
  obtain ⟨x, u, rfl⟩ := List.mem_map.1 m
  obtain u | u := List.mem_append.1 u
  · obtain ⟨_, u', rfl⟩ := List.mem_map.1 u; obtain ⟨s, v, rfl⟩ := List.mem_map.1 u'
    exact ⟨(true, s), List.mem_product.2 ⟨.head _, v⟩, 24, _, rfl⟩
  · obtain ⟨s, v, rfl⟩ := List.mem_map.1 u
    exact ⟨(false, s), List.mem_product.2 ⟨.tail _ (.head _), v⟩, 26, _, rfl⟩
omit good in
theorem lets_off {h} {Z : List BitString} : Lets' h (fun y => ¬ (y ∈ Z ∧ Seal y)) ∧ ∀ y, A.Begins y → ¬ (y ∈ Z ∧ Seal y) := by
  have use {u x} (lt : u < 128) (no : u ∉ [6, 23, 24, 26]) : ¬ (bitsOfBytes (tagged u x) ∈ Z ∧ Seal (bitsOfBytes (tagged u x))) := fun ⟨_, v, m, _, e⟩ =>
    no ((HashCore.Hide.Twin2.tagged_use lt (by clear e; revert v; decide) (bitsOfBytes_injective e)).1 ▸ m)
  refine ⟨⟨fun b even ⟨_, _, _, _, e⟩ => HashCore.Hide.Twin2.tagged_even even (bitsOfBytes_injective e).symm, fun u m _ => use (by revert u; decide) (by revert u; decide),
    fun _ _ _ _ => use (u := 2) (by decide) (by decide), fun _ u m _ => use (by revert u; decide) (by revert u; decide)⟩, ?_⟩
  rintro _ ⟨_, ⟨_, rfl⟩ | ⟨_, -, ⟨_, rfl | ⟨-, rfl⟩⟩ | ⟨_, -, _, rfl | ⟨-, rfl⟩⟩⟩⟩ <;> exact use (u := 2) (by decide) (by decide)
theorem shy (x v N h σ m requests) (cover : Covered v N) : Lift (((A.service x).batch σ m requests).run (hashWithValues v h)) (((A.service x).batch σ m requests).run h) (fun c a b => a = b ∧ c = 0)
    (0 + (4 * sizes.slots * N : ℕ) * (1 / 2 ^ 256)) := by
  obtain ⟨Z, few, cover⟩ := cover; obtain ⟨lets, first⟩ := lets_off (A := A) (h := h) (Z := Z)
  have same {α : Type} {a : ROA α} (k : Avoids h (fun y => ¬ (y ∈ Z ∧ Seal y)) a) : Lift (a.run (hashWithValues v h)) (a.run h) (fun c a b => a = b ∧ c = 0) 0 := by
    rw [k.values fun y o => by_contra fun c => o (cover y c), ← PMF.map_id (a.run h)]; exact .maps fun _ _ => ⟨rfl, rfl⟩
  obtain ⟨t, c, r, a⟩ := σ
  simp only [Node.service, LinkingService.within]
  split; swap; · exact (same (by trivial)).mono le_self_add
  obtain _ | m := m
  · exact (same ((((Avoids.quiet good.draw).bind fun f _ => (Avoids.step (Node.after good lets first x _ r _ f).1).map _).map _).map _)).mono le_self_add
  have rare := (union_le _ Z _ fun y _ => seats good c m x r (requests.map fun request => (request.prompt, request.output)) y (List.Subset.refl _)).trans
    ((mul_assoc ..).symm.trans_le (mul_le_mul_left (show _ ≤ ((4 * sizes.slots * N : ℕ) : ℝ≥0∞) by exact_mod_cast (Nat.mul_comm ..).trans_le (Nat.mul_le_mul_left _ few)) _))
  have miss {β γ δ : Type} {k : A.Tape m → ROA β} {f : β → γ} {g : γ → δ} {bad ε} (rare : eventProbability (lawOf (A.honest.seededTape m)) bad ≤ ε) (o : ∀ t ∉ bad, Avoids h (fun y => ¬ (y ∈ Z ∧ Seal y)) (k t)) :
      let a := (((A.honest.seededTape m).bind k).bind fun x => .done (f x)).bind fun x => .done (g x); Lift (a.run (hashWithValues v h)) (a.run h) (fun c a b => a = b ∧ c = 0) (0 + ε) := by
    simp only [Ride.assoc]
    rw [Ride.run_bind, Ride.run_bind h, run_quiet _ (fun _ _ => false) _ (good.form.draws.2 m), run_quiet h (fun _ _ => false) _ (good.form.draws.2 m)]
    exact .miss rare fun t _ off => same ((o t off).map _)
  obtain _ | ⟨j, f⟩ := c <;> refine miss rare fun tape off => Avoids.map (Avoids.step ?_) _ <;> unfold Strategies.prove <;> refine only_prove' (ok := fun y => ¬ (y ∈ Z ∧ Seal y)) (fun slot lt z k y u => off ⟨_, u.1, slot, by exact lt, ?_⟩) (fun _ => ?_) _
  rotate_left; · exact (Node.before good lets first x m r).2 _ _ _ _
  rotate_left; · exact (Node.after good lets first x m r j f).2 _ _ _ _
  all_goals
    simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left] at k ⊢
    rcases k with rfl | rfl | rfl | rfl
    exacts [.inl ⟨_, _, rfl⟩, .inr (.inl ⟨_, _, rfl⟩), .inr (.inr (.inl ⟨_, _, rfl⟩)), .inr (.inr (.inr ⟨_, _, rfl⟩))]
theorem start_asks (x r) : (A.honest.release A.honest.first x r).asExperimentStep.QueryBound asks := Ride.qb_bind (q := 0) (fun _ => by trivial) _ _ (FewAlg.queryBound (good.turn.2 x r).1.1)
theorem service_asks (x) : (A.service x).start.QueryBound asks ∧ ∀ σ, (∀ m r, ((A.service x).batch σ m r).QueryBound asks) ∧ ∀ t a, ((A.service x).part σ t a).QueryBound 0 := by
  refine ⟨qb_done (qb_done (Nat.zero_add asks ▸ ManyProofsKit.qb_bind good.form.draws.1 fun r => qb_done (start_asks good x r) _) _) _, fun ⟨t, c, s⟩ => ⟨fun m _ => ?_, part_quiet x _⟩⟩
  simp only [Node.service, LinkingService.within]
  split; swap; · trivial
  obtain _ | m := m <;> refine qb_done (qb_done ?_ _) _
  · exact Nat.zero_add asks ▸ ManyProofsKit.qb_bind good.draw fun f => qb_done (FewAlg.queryBound (good.turnLater x s.1 _ f).1) _
  obtain _ | ⟨j, f⟩ := c <;> refine Nat.zero_add asks ▸ ManyProofsKit.qb_bind (good.form.draws.2 m) fun _ => qb_done (FewAlg.queryBound (Q := Any) ?_) _
  exacts [(good.turn.2 x s.1).2 .., (good.turnLater x s.1 j f).2 ..]
def meet (x) {rate} (le : 4 * sizes.slots ≤ rate) (b) : Meet (A.service x) A.program asks rate (4 * sizes.slots * b) b where
  Room k σ := ∃ c, Covered σ.1 c ∧ c + (shut σ.2 + 2 * k) * (2 * sizes.slots) ≤ 4 * sizes.slots * b
  real := service_asks good x
  made := ⟨qb_done (qb_done (qb_values (Nat.zero_add asks ▸ ManyProofsKit.qb_bind good.form.draws.1 fun r => qb_done (start_asks good _ r) _)) _) _,
    fun σ => ⟨fun _ _ _ => qb_done (turn_lays good ..).2 _, fun _ _ _ => qb_done (bitCheck_lays good ..).2 _⟩⟩
  start h y m := by
    obtain ⟨_, -, rfl⟩ := mem_map_run m
    exact ⟨rfl, fun k le => ⟨0, ⟨[], le_rfl, fun _ c => absurd rfl c⟩, by simp only [shut, List.countP_nil]; nlinarith⟩⟩
  less k σ := fun ⟨c, u, v⟩ => ⟨⟨c, u, by nlinarith⟩, fun h m r a y mem => by
    obtain ⟨z, w, rfl⟩ := mem_map_run mem; obtain ⟨p, q, s⟩ := (turn_lays good ..).1.few h z w
    exact ⟨_, u.program s, by have := Nat.mul_le_mul_right (2 * sizes.slots) p; dsimp only; nlinarith⟩⟩
  room k σ := fun ⟨c, u, v⟩ => ⟨let ⟨Z, a, b⟩ := u; ⟨Z, by omega, b⟩, fun h t a x y mem => by
    obtain ⟨z, w, rfl⟩ := mem_map_run mem; obtain ⟨e, lays⟩ := (bitCheck_lays good σ.2 t x).1; obtain ⟨p, q, s⟩ := lays.few h z w
    exact ⟨_, u.program s, by have := Nat.mul_le_mul_right (2 * sizes.slots) p; dsimp only; nlinarith⟩⟩
  blind v N h σ m r a := fun ⟨Z, _, k⟩ => (avoids_of (asks_map _ (turn_lays good ..).1.blind)).values fun y o => by_contra fun c => o (k y c).2
  shy v N h σ m r cover F one := (shy good x v N h σ m r cover F F one (by rintro _ _ _ ⟨rfl, rfl⟩; exact le_self_add)).trans (by rw [zero_add]; gcongr)
omit good in
theorem world_batch {I : Interface} {X Y : Type} (S : ServiceSimulator I X Y) (told : Batch I.Mode → X × Y) (n s l y) : (S.world (fun b => PMF.pure (told b)) n).batch (s, l) y =
    (S.batch s y.mode y.corrupted (told y).1).map fun z => ((y.mode, z.1, y.corrupted.zipIdx.map fun member => (member.1, z.2.1 member.2)), z.2.2, l ++ [(told y).2]) := PMF.pure_bind ..
omit good in
theorem turn_laid (L σ T move requests told) : A.program.simulator.batch ((L, σ), T) move requests told =
    ((A.turn σ move requests told).answeredBy VerifiableInference.Table.answer T).map fun z => (z.1.1.1, z.1.1.2.1, (programAll L z.1.2, z.1.1.2.2), z.2) := (congrArg (PMF.map _) (answeredBy_map' ..)).trans (PMF.map_comp ..)
omit good in
theorem bitCheck_laid (L σ T t told) : A.program.simulator.part ((L, σ), T) t () told =
    ((A.bitCheck σ t told).answeredBy VerifiableInference.Table.answer T).map fun z => (z.1.1.1, (programAll L z.1.2, z.1.1.2), z.2) := (congrArg (PMF.map _) (answeredBy_map' ..)).trans (PMF.map_comp ..)
theorem near {x} (valid : A.honest.Valid x) (b q p) : (A.service x).world.Near (A.program.world (A.tells x)) ⟨A.takes, b, q, p⟩
    (hidingErrorWithLinks bounds sizes 1 A.budget b q + (4 * sizes.slots * b * q : ℕ) * (1 / 2 ^ 256)) := fun run => distance_le fun E => by
  obtain ⟨one, G, has, -⟩ := good.plain A.honest.first
  have zk := (Twin2.atAllL A.honest A.later ⟨A.admits, b, q, p⟩ A.budget good.hides good.form good.hidesLinks good.formLinks good.room (.inr (Option.isSome_of_eq_some has)) x valid run).1
  rw [one.2.2.2] at zk
  refine (tsub_le_iff_left.1 ((le_max_left _ _).trans ((le_iSup _ E).trans zk))).trans ?_
  rw [Program.lazy, add_comm (hidingErrorWithLinks ..), ← add_assoc]
  refine add_le_add_left ?_ _
  rw [show leakWithLinks _ = _ from leak_eq A x]
  generalize e : (q * (((2 * sizes.slots : ℕ) : ℝ≥0∞) * (1 / 2 ^ 256)) : ℝ≥0∞) = δ
  have pay {Z : List BitString} {k n n' m : ℕ} (few : Z.length + k ≤ q) (le : n' + m ≤ n) : n' * δ + Z.length * ((m * (2 * sizes.slots) : ℕ) * (1 / 2 ^ 256)) ≤ n * δ := by
    refine le_trans ?_ (mul_le_mul_left (Nat.cast_le.2 le) _)
    rw [Nat.cast_add, add_mul, Nat.cast_mul m, mul_assoc, mul_left_comm, ← e]
    gcongr; omega
  have swap {α β : Type} {a a' : PMF α} {b b' : PMF β} {R c} (u : a = a') (v : b = b') (k : Lift a' b' R c) : Lift a b R c := u ▸ v ▸ k
  refine Along.experiment (W := A.simulator.world (fun b => PMF.pure (A.tells x b)) run.batchCount) (W' := A.program.simulator.world (fun b => PMF.pure (A.tells x b)) run.batchCount) (R := fun k n c σ σ' => σ = ((σ'.1.1.2.1, onTop σ'.1.1.1 σ'.1.2, σ'.1.1.2.2), σ'.2) ∧ (∀ y, σ'.1.1.1 y ≠ none → Seal y) ∧
    ∃ Z : List BitString, Z.length + n ≤ q ∧ (∀ y, Seal y → σ'.1.2 y ≠ none → y ∈ Z) ∧ ((shut σ'.1.1.2 + 2 * k : ℕ) : ℝ≥0∞) * δ ≤ c) run ⟨fun _ => rfl, ?_, ?_, ?_⟩ ?_ E
  · rintro k n c _ ⟨⟨⟨L, σ⟩, T⟩, l⟩ y ⟨rfl, only, Z, few, known, le⟩
    refine swap (a' := (PMF.uniformOfFintype Digest).map fun w => ((onTop L T y).getD w, (σ.1, (onTop L T).program (y, w), σ.2), l)) ((PMF.map_comp ..).trans ((PMF.map_comp ..).trans (PMF.map_comp ..)))
      (b' := ((ask (L y) y (L, σ)).answeredBy VerifiableInference.Table.answer T).map fun z => (z.1.1, (z.1.2, z.2), l)) (by exact PMF.map_comp ..) ?_
    cases u : L y with
    | some d =>
      refine swap rfl ((PMF.pure_map ..).trans (PMF.map_const (PMF.uniformOfFintype Digest) _).symm) ?_
      have v : onTop L T y = some d := by simp [onTop, u]
      refine .maps fun w _ => ⟨congrArg (Option.getD · _) v, congrArg (fun T => ((_, T, _), _)) (funext fun z => ?_), only, Z, by omega, known, le⟩
      show (onTop L T z).or _ = onTop L T z
      split; exacts [by simp_all, Option.or_none]
    | none =>
      refine swap rfl ((PMF.map_bind ..).trans (PMF.bind_map ..)) (.both fun w _ => swap rfl (PMF.pure_map ..) ?_)
      refine .pure ⟨congrArg (Option.getD · _) (show onTop L T y = T y by simp [onTop, u]), congrArg (fun T => ((_, T, _), _)) (over_program u w), only, y :: Z, by simp; omega, fun z s v => ?_, le⟩
      by_cases c : z = y; · exact c ▸ .head _
      exact .tail _ (known z s fun n => v ((congrArg (Option.or · _) n).trans (if_neg c)))
  · rintro k n c _ ⟨⟨⟨L, σ⟩, T⟩, l⟩ y - ⟨rfl, only, Z, few, known, le⟩
    refine swap ((world_batch ..).trans ((congrArg (PMF.map _) (turn_eq A σ _ _ _ _)).trans (PMF.map_comp ..))) ((world_batch ..).trans ((congrArg (PMF.map _) (turn_laid L σ T _ _ _)).trans (PMF.map_comp ..))) ?_
    let f (z : A.face.BatchFile × (ℕ → A.face.Package) × A.Own) : Shown A.face := (y.mode, z.1, y.corrupted.zipIdx.map fun member => (member.1, z.2.1 member.2))
    refine .mono (Lays.lift (turn_lays good σ y.mode y.corrupted (A.tells x y).1).1 only known (c := (shut σ + 1 + 2 * k : ℕ) * δ) (F := fun z T => (f z, (z.2.2.1, T, z.2.2.2), l ++ [(A.tells x y).2])) (G := fun z L T => (f z, ((L, z.2.2), T), l ++ [(A.tells x y).2]))
      fun x L' T' u v w => ⟨rfl, rfl, v, Z, few, w, by gcongr⟩) (le_trans ?_ le)
    exact Nat.one_mul (2 * sizes.slots) ▸ pay few (by dsimp only; omega)
  · rintro k n c _ ⟨⟨⟨L, σ⟩, T⟩, l⟩ t ⟨⟩ ⟨rfl, only, Z, few, known, le⟩
    simp only [ServiceSimulator.world]
    cases l[t]? with
    | none => exact .pure ⟨rfl, rfl, only, Z, few, known, le⟩
    | some told =>
      obtain ⟨m, lays⟩ := (bitCheck_lays good σ t told).1
      obtain ⟨z, mem⟩ := ((A.bitCheck σ t told).run default).support_nonempty
      have := (lays.few _ z mem).1
      refine swap ((congrArg (PMF.map _) (bitCheck_eq A σ ..)).trans (PMF.map_comp ..)) ((congrArg (PMF.map _) (bitCheck_laid L σ T t told)).trans (PMF.map_comp ..)) ?_
      exact .mono (Lays.lift lays only known (c := (shut σ - m + 2 * k : ℕ) * δ) (F := fun x T => (x.1, (x.2.1, T, x.2.2), l)) (G := fun x L T => (x.1, ((L, x.2), T), l))
        fun x L' T' u v w => ⟨rfl, rfl, v, Z, few, w, by gcongr; exact Nat.le_sub_of_add_le u⟩) (le_trans (pay few (by dsimp only; omega)) le)
  refine swap (a' := (A.core.start.answeredBy VerifiableInference.Table.answer fun _ => none).map fun z => (z.1.1, z.1.2.1, ([], z.2, z.1.2.2, []), [])) ((PMF.map_comp ..).trans (PMF.map_comp ..))
    ((PMF.map_comp ..).trans ((congrArg (PMF.map _) (answeredBy_map' ..)).trans (PMF.map_comp ..))) ?_
  refine .maps fun z m => ⟨rfl, rfl, rfl, fun _ c => absurd rfl c, [], (Nat.zero_add _).le, fun y s c => absurd ((over_answered (L := fun _ => none) (fun _ c => absurd rfl c) _ _ (asks_map _ (asks_unasked _))).2 z m y s) c, ?_⟩
  have : run.batchCount ≤ b := run.few
  rw [← e, ← mul_assoc, ← mul_assoc]
  refine mul_le_mul_left ?_ _
  exact_mod_cast (show (0 + 2 * run.batchCount) * q * (2 * sizes.slots) ≤ _ by nlinarith [Nat.mul_le_mul_right (q * sizes.slots) this])
end Node
end FlashProve.Compiler.Star
