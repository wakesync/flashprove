-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/PickedSetNode.lean: the compiler's simulator with links as a program that sets its seals. After KL/StarAll, AfterStar and KeyedKitsSlot. -/
import KL.PickedSetters
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.ambiguousOpen false
noncomputable section
open scoped ENNReal Classical
namespace FlashProve.Compiler.Star.Node
open VerifiableInference Prob Posting Extending Function Counted
open Ride hiding run_map
open HashCore (bitsOfBytes bitsOfBytes_injective)
open Later (Seated)
local notation "ROA" => RandomizedOracleAlgorithm
local notation "Table" => VerifiableInference.Table
local notation "Seal" => HasUse [6, 23, 24, 26]
variable {Report : Type} {A : Node Report} {most : ℕ}
variable (A most) in
/-- Few slots, with fresh salts before and after links. -/
structure Salted : Prop where
  slots : ∀ m, (A.protocol m).slots ≤ most
  seats : ∀ r m, (Seated (A.honest.seededTape m) fun t => A.honest.strategy m A.honest.blank r t []) ∧ ∀ f, Seated (A.honest.seededTape m) fun t => A.later.strategy m A.honest.blank r f t []
variable (good : A.Salted most)
include good
theorem Salted.heads (c : Option (ℕ × A.later.Fresh)) (m r y) : eventProbability (lawOf (A.honest.seededTape m)) {t | ∃ slot < (A.protocol m).slots, ∃ f ∈ ([(·.replySalt), (·.salt)] : List (Seat → Bytes)),
    Heads y (f ((c.elim (A.honest.strategy m A.honest.blank r) (A.later.strategy m A.honest.blank r ·.2) t []).seat slot))} ≤ (2 * most : ℕ) * (1 / 2 ^ 256) := by
  have k : Seated (A.honest.seededTape m) fun t => c.elim (A.honest.strategy m A.honest.blank r) (A.later.strategy m A.honest.blank r ·.2) t [] := by cases c; exacts [(good.seats r m).1, (good.seats r m).2 _]
  refine le_trans (event_mono _ fun ω _ ⟨slot, lt, f, m, k⟩ => by exact ⟨(f, slot), List.mem_product.2 ⟨m, List.mem_range.2 lt⟩, k⟩) ((union_le _ (([(·.replySalt), (·.salt)] : List (Seat → Bytes)) ×ˢ List.range (A.protocol m).slots)
    (fun z => {t | Heads y (z.1 ((c.elim (A.honest.strategy m A.honest.blank r) (A.later.strategy m A.honest.blank r ·.2) t []).seat z.2))}) fun ⟨f, slot⟩ u => ?_).trans (mul_le_mul_left (Nat.cast_le.2 (by have := good.slots m; simp [List.length_product]; omega)) _))
  obtain ⟨a, b⟩ := k.2 slot (List.mem_range.1 (List.mem_product.1 u).2)
  obtain rfl | rfl := List.mem_pair.1 (List.mem_product.1 u).1
  exacts [heads_fresh b (by norm_num) (fun q => (q.seat slot).replySalt) (fun _ _ => by simp [Later.reseat]) y, heads_fresh a (by norm_num) (fun q => (q.seat slot).salt) (fun _ _ => by simp [Later.reseat]) y]
theorem Salted.turn (σ move requests told) : Lays (A.turn σ move requests told) (2 * most) (shut ·.2.2 ≤ shut σ + 1) := by
  obtain ⟨t, ⟨c, r⟩, drafts⟩ := σ
  unfold Node.turn
  split; swap; · exact .nothing (a := .done ()) (f := fun _ => _) trivial fun _ => by exact Nat.le_succ _
  split; swap
  · exact .nothing (asks_map _ (asks_unasked _)) fun _ => Nat.le_succ _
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
  refine ⟨asks_map _ (by cases c <;> exact asks_unasked _), fun h z m => ?_, fun h y => ?_⟩
  · obtain ⟨draft, -, rfl⟩ := mem_map_run m
    refine ⟨by simp [shut], ?_, fun x m => let ⟨s, _, u⟩ := List.mem_flatMap.1 m; ((each draft s).2 x u).1⟩
    rw [List.length_flatMap]
    exact (List.sum_le_card_nsmul _ 2 (List.forall_mem_map.2 fun s _ => (each draft s).1)).trans (by have := good.slots mode; simp; omega)
  · refine le_trans ?_ (good.heads c mode r y)
    rw [Ride.run_map, event_map', ← PMF.bind_pure (lawOf _), event_bind]
    cases c <;>
    · erw [Ride.run_withValues, Ride.run_bind, run_quiet _ (fun _ _ => false) _ (good.seats r mode).1.1, event_bind]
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
theorem Salted.bitCheck (σ t told) : (∃ e, Lays (A.bitCheck σ t told) (e * (2 * most)) (shut ·.2 + e ≤ shut σ)) ∧ (A.bitCheck σ t told).QueryBound 0 := by
  have none p : (∃ e, Lays (.done ((p, σ), []) : ROA ((Option A.face.Part × A.Own) × Points)) (e * (2 * most)) (shut ·.2 + e ≤ shut σ)) ∧ True := ⟨⟨0, .nothing (a := .done ()) (f := fun _ => _) trivial fun _ => by exact le_rfl⟩, trivial⟩
  unfold Node.bitCheck
  split; swap; · exact none _
  split; iterate 2 exact none _
  rename_i k reports _ _ draft e
  have quiet : (A.core.salts draft).QueryBound 0 := Twin2.quiet_bind (fun _ => qb_done (Twin2.drawList_quiet ..) _) _ (Twin2.drawList_quiet ..)
  have few := good.slots draft.outcome.1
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
set_option maxHeartbeats 800000 in
open Star.At in
/-- **A table that keeps first answers, against a program that sets its seals.** -/
theorem Salted.near [Star.At.Given] {admits b q p} (told : VerifiableInference.Batch A.face.Mode → Option (List Bool × List ℕ) × Option (List Report)) (run : Run A.face ⟨admits, b, q, p⟩) (E) : eventProbability (run.ideal ((A.honest.linkingSimulator A.later table).within A.budget) fun b => .pure (told b)) E ≤
    eventProbability (run.ideal (A.program.simulatorFrom table) fun b => .pure (told b)) E + (4 * most * b * (q + size) : ℕ) * (1 / 2 ^ 256) := by
  generalize e : ((q + size : ℕ) * (((2 * most : ℕ) : ℝ≥0∞) * (1 / 2 ^ 256)) : ℝ≥0∞) = δ
  have pay {Z : List BitString} {k n n' m : ℕ} (few : Z.length + k ≤ q + size) (le : n' + m ≤ n) : n' * δ + Z.length * ((m * (2 * most) : ℕ) * (1 / 2 ^ 256)) ≤ n * δ := by
    refine le_trans ?_ (mul_le_mul_left (Nat.cast_le.2 le) _)
    rw [Nat.cast_add, add_mul, Nat.cast_mul m, mul_assoc, mul_left_comm, ← e]
    gcongr; omega
  have swap {α β : Type} {a a' : PMF α} {b b' : PMF β} {R c} (u : a = a') (v : b = b') (k : Lift a' b' R c) : Lift a b R c := u ▸ v ▸ k
  refine Along.experiment (W := ((A.honest.linkingSimulator A.later table).within A.budget).world (fun b => PMF.pure (told b)) run.batchCount) (W' := (A.program.simulatorFrom table).world (fun b => PMF.pure (told b)) run.batchCount) (R := fun k n c σ σ' => σ = ((σ'.1.1.2.1, onTop σ'.1.1.1 σ'.1.2, σ'.1.1.2.2), σ'.2) ∧ (∀ y, σ'.1.1.1 y ≠ none → Seal y) ∧
    ∃ Z : List BitString, Z.length + n ≤ q + size ∧ (∀ y, Seal y → σ'.1.2 y ≠ none → y ∈ Z) ∧ ((shut σ'.1.1.2 + 2 * k : ℕ) : ℝ≥0∞) * δ ≤ c) run ⟨fun _ => rfl, ?_, ?_, ?_⟩ ?_ E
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
    refine .mono (Lays.lift (good.turn σ y.mode y.corrupted (told y).1) only known (c := (shut σ + 1 + 2 * k : ℕ) * δ) (F := fun z T => (f z, (z.2.2.1, T, z.2.2.2), l ++ [(told y).2])) (G := fun z L T => (f z, ((L, z.2.2), T), l ++ [(told y).2]))
      fun x L' T' u v w => ⟨rfl, rfl, v, Z, few, w, by gcongr⟩) (le_trans ?_ le)
    exact Nat.one_mul (2 * most) ▸ pay few (by dsimp only; omega)
  · rintro k n c _ ⟨⟨⟨L, σ⟩, T⟩, l⟩ t ⟨⟩ ⟨rfl, only, Z, few, known, le⟩
    simp only [ServiceSimulator.world]
    cases l[t]? with
    | none => exact .pure ⟨rfl, rfl, only, Z, few, known, le⟩
    | some later =>
      obtain ⟨m, lays⟩ := (good.bitCheck σ t later).1
      obtain ⟨z, mem⟩ := ((A.bitCheck σ t later).run default).support_nonempty
      have := (lays.few _ z mem).1
      refine swap ((congrArg (PMF.map _) (bitCheck_eq A σ ..)).trans (PMF.map_comp ..)) ((congrArg (PMF.map _) (bitCheck_laid L σ T t later)).trans (PMF.map_comp ..)) ?_
      exact .mono (Lays.lift lays only known (c := (shut σ - m + 2 * k : ℕ) * δ) (F := fun x T => (x.1, (x.2.1, T, x.2.2), l)) (G := fun x L T => (x.1, ((L, x.2), T), l))
        fun x L' T' u v w => ⟨rfl, rfl, v, Z, few, w, by gcongr; exact Nat.le_sub_of_add_le u⟩) (le_trans (pay few (by dsimp only; omega)) le)
  refine swap (a' := (A.core.start.answeredBy VerifiableInference.Table.answer table).map fun z => (z.1.1, z.1.2.1, ([], z.2, z.1.2.2, []), [])) ((PMF.map_comp ..).trans (PMF.map_comp ..))
    ((PMF.map_comp ..).trans ((congrArg (PMF.map _) (answeredBy_map' ..)).trans (PMF.map_comp ..))) ?_
  refine .maps fun z m => ⟨rfl, rfl, rfl, fun _ c => absurd rfl c, _, by rw [List.length_map, Nat.add_comm], fun y s c => held.1 ((over_answered (L := fun _ => none) (fun _ c => absurd rfl c) _ _ (asks_map _ (asks_unasked _))).2 z m y s ▸ c), ?_⟩
  have : run.batchCount ≤ b := run.few
  rw [← e, ← mul_assoc, ← mul_assoc]
  refine mul_le_mul_left ?_ _
  exact_mod_cast (show (0 + 2 * run.batchCount) * (q + size) * (2 * most) ≤ _ by nlinarith [Nat.mul_le_mul_right ((q + size) * most) this])
theorem Salted.close {l : QueryLog} {s leak ε} {limits : Limits _} (sure : ∀ b, ∃ x, leak b = .pure x) (k : Given.Hidden l ((A.honest.linkingSimulator A.later (l.lookup ·)).within A.budget) s leak limits ε) :
    Given.Close l (A.program.simulatorFrom (l.lookup ·)) s leak limits (ε + (4 * most * limits.batches * (limits.queries + l.length) : ℕ) * (1 / 2 ^ 256)) := fun run => by
  choose told e using sure; obtain rfl : leak = _ := funext e
  let _ : Star.At.Given := ⟨l⟩
  refine (Extending.triangle _ _ _).trans (add_le_add (k run).1 (iSup_le fun E => (max_comm ..).trans_le ((le_iSup _ E).trans (Derived.distance_le fun E => good.near told run E))))
omit good
variable (A) (k : ℕ)
/-- Node.program, which opens the first slots alone. -/
def partSome (σ : A.program.State) (t : ℕ) (_ : Unit) (told : Option (List Report)) : ROA (Option A.face.Part × A.program.State) := (A.bitCheckSome k σ.2 t told).bind fun y => .done (y.1.1, programAll σ.1 y.2, y.1.2)
open OwnSlot in
def trimSome (small : ∀ m, (A.protocol m).slots ≤ most) : Trim A.program (A.partSome k) (firstSlots k) (Option.map (·.take k)) most where
  Ahead z σ τ := Agree z σ.1 τ.1 ∧ τ.2 = shorter k A σ.2
  shut σ := Node.shut σ.2
  more _ _ _ _ r := ⟨fun y n => r.1 y fun x m => n x (List.mem_append_left _ m), r.2⟩
  laid _ _ _ y r u := r.1 y u
  batch := by
    rintro z ⟨L, t, r, a⟩ ⟨L', _⟩ move l told T ⟨u, ⟨⟩⟩
    simp only [program, turn]; split; swap; · exact .pure ⟨rfl, rfl, rfl, ⟨u, rfl⟩, Nat.le_succ _⟩
    obtain _ | m := move <;> obtain _ | told := told <;> simp only [lazily, Ride.assoc, RandomizedOracleAlgorithm.bind] <;> refine .of ((Later.Over.refl _).map ?_) (answeredBy_map' ..) (answeredBy_map' ..) <;> rintro d _ rfl
    iterate 3 exact ⟨rfl, rfl, rfl, ⟨u, rfl⟩, Nat.le_succ _⟩
    exact ⟨rfl, rfl, rfl, ⟨u.both _, by simp⟩, by simp [Node.shut]⟩
  part := by
    rintro ⟨L', τ⟩ t _ b'
    refine ⟨b'.elim 0 fun _ => (batchAt τ.1 t).elim 0 fun i => τ.2.2[i]?.elim 0 fun d => if d.2.isNone then (A.protocol d.1.outcome.1).slots - min k (A.protocol d.1.outcome.1).slots else 0, ?_⟩
    rintro z ⟨L, σ⟩ b T rfl ⟨u, ⟨⟩⟩
    simp only [partSome, Node.program, lazily, answeredBy_map', PMF.map_comp]
    exact drawn_map (bitCheck_over k A small u σ t b T) fun x y w => ⟨w.1, w.2.1, ⟨w.2.2.2.1, w.2.2.1⟩, w.2.2.2.2⟩
/-- **The same, with links as steps of their own.** -/
def linkProgram : LinkProgram (proofsOnly A.T.Mode (List ProofFiles) Report) (List ProofFiles) (List Bool × List ℕ) (List Report) where
  State := Table × A.core.Kept × List (Draft (Σ m, (A.protocol m).Outcome) × Option (List Bytes))
  laid := (·.1)
  start := A.core.start.bind fun y => .done (y.1, y.2.1, fun _ => none, y.2.2, [])
  batch σ mode requests told := (A.core.draft σ.2.1 mode).bind fun draft => let fitted := A.fitted mode draft requests told
    .done ((draft.files, draft.root, fun slot => let leaf := draft.slot slot; (leaf.requestSeal, leaf.nameSeal, leaf.verdictSeal)), fun i => (fitted.getD i default).map id (·.map (·.1)),
      programAll σ.1 ((List.range (A.protocol mode).slots).flatMap fun slot => ((fitted.lookup slot).join.map (·.2)).getD []), σ.2.1, σ.2.2 ++ [(draft, none)])
  part σ i _ reports := match σ.2.2[i]? with
    | none => .done (none, σ)
    | some (draft, some files) => .done (some (draft.files, files, reports), σ)
    | some (draft, none) => (A.core.salts draft).bind fun z =>
      let opened := (List.range (min k (A.core.bitChecked draft.outcome))).map fun slot => A.core.open draft (z.1 slot) slot (reports[slot]?.bind A.honest.verdictOf)
      .done (some (draft.files, opened.map (·.1), reports), programAll σ.1 (opened.map (·.2) ++ z.2), σ.2.1, σ.2.2.set i (draft, some (opened.map (·.1))))
  link σ n := (A.core.link σ.2.1 n).bind fun made => .done (made.1, σ.1, made.2, σ.2.2)
theorem link_batch (t σ move l told) : ((A.linkProgram k).within A.budget).batch (t, σ) move l told = (A.program.batch (σ.1, t, σ.2) move l told).bind fun y => .done (y.1, y.2.1, y.2.2.2.1, y.2.2.1, y.2.2.2.2) := by
  simp only [LinkProgram.within, program, turn]; split; swap; · rfl
  cases move <;> cases told <;> simp only [linkProgram, Ride.assoc, RandomizedOracleAlgorithm.bind] <;> rfl
theorem link_part (t σ i told) : ((A.linkProgram k).within A.budget).part (t, σ) i () told = (A.partSome k (σ.1, t, σ.2) i () told).bind fun y => .done (y.1, y.2.2.1, y.2.1, y.2.2.2) := by
  simp only [LinkProgram.within, partSome, bitCheckSome, linkProgram]
  cases batchAt t i <;> cases told <;> try rfl
  dsimp only; rename_i j _; rcases σ.2.2[j]? with _ | ⟨_, _ | _⟩ <;> simp only [Ride.assoc, RandomizedOracleAlgorithm.bind] <;> rfl
end FlashProve.Compiler.Star.Node
namespace VerifiableInference.Given
open FlashProve FlashProve.Compiler Ride Sealed
open FlashProve.Compiler.Star (Program Node)
variable {X R : Type} {l : QueryLog} (first : RandomizedOracleAlgorithm X) {U : ServiceTypes} {G V Z : Type} {Tape : U.Mode → Type} {protocol : X → U.Mode → Protocol U.Weights G V} (honest : ∀ x, Honest (protocol x) Z Tape R) (later : ∀ x, LinkStrategies (protocol x) Z Tape)
abbrev nodeAt (budget : LinkBudget) (x : X) : Node R := ⟨U, G, V, Z, Tape, protocol x, honest x, later x, budget, fun _ _ => (([], []), []), fun _ _ => True⟩
/-- **The simulator as a program**: it runs the first step, and opens the first slot alone. -/
def slotProgram (budget : LinkBudget) : LinkProgram (proofsOnly U.Mode (List ProofFiles) R) (List ProofFiles) (List Bool × List ℕ) (List R) := .behind first fun x => (nodeAt honest later budget x).linkProgram 1
theorem slot_ideal (budget T leak limits) (run : Run _ limits) : run.ideal (((slotProgram first honest later budget).within budget).simulatorFrom T) leak =
    run.ideal ((Program.behind first fun x => let A := nodeAt honest later budget x; { A.program with part := A.partSome 1 }).simulatorFrom T) leak := by
  refine experiment_map (((Program.behind first fun x => let A := nodeAt honest later budget x; { A.program with part := A.partSome 1 }).simulatorFrom T).world leak _) ((((slotProgram first honest later budget).within budget).simulatorFrom T).world leak _)
    (fun σ => (((σ.1.1.2.2.1, ⟨σ.1.1.1, σ.1.1.2.1, σ.1.1.2.2.2⟩), σ.1.2), σ.2)) ?_ rfl (fun σ y => ?_) (fun ⟨⟨⟨x, L, t, σ⟩, T⟩, kept⟩ b => ?_) (fun ⟨⟨⟨x, L, t, σ⟩, T⟩, kept⟩ i _ => ?_) ..
  · simp only [ServiceSimulator.world, Program.simulatorFrom, slotProgram, LinkProgram.within, LinkProgram.behind, Program.behind, Node.linkProgram, Node.program, Ride.assoc, RandomizedOracleAlgorithm.bind, answeredBy_bind, RandomizedOracleAlgorithm.answeredBy, pure, PMF.map_bind, PMF.pure_map, PMF.map_comp]
  · simp only [ServiceSimulator.world, Program.simulatorFrom, Program.simulator, slotProgram, LinkProgram.within, LinkProgram.behind, Program.behind, Node.linkProgram, Node.program, PMF.map_comp]
    cases σ.1.1.2.1 y <;> simp only [Star.ask, Option.elim, RandomizedOracleAlgorithm.answeredBy, bind, pure, PMF.map_bind, PMF.pure_map, Function.comp_def]
  · have e told : ((slotProgram first honest later budget).within budget).batch (t, ⟨x, L, σ⟩) b.mode b.corrupted told = ((((nodeAt honest later budget x).linkProgram 1).within budget).batch (t, L, σ) b.mode b.corrupted told).bind fun y => .done (y.1, y.2.1, y.2.2.1, ⟨x, y.2.2.2⟩) := by
      simp only [slotProgram, LinkProgram.within, LinkProgram.behind, Program.behind]; split; swap; · rfl
      cases b.mode <;> cases told <;> simp only [Ride.assoc, RandomizedOracleAlgorithm.bind]
    simp only [ServiceSimulator.world, Program.simulatorFrom, Program.simulator, bind, pure, e, PMF.map_bind, PMF.pure_map, PMF.bind_map, Function.comp_def]
    refine congrArg _ (funext fun told => ?_)
    erw [Node.link_batch, answeredBy_map', answeredBy_map', answeredBy_map', answeredBy_map', answeredBy_map']; simp only [PMF.bind_map, Function.comp_def]
  · simp only [ServiceSimulator.world]; obtain _ | told := kept[i]?; · exact Eq.symm (PMF.pure_map ..)
    have e : ((slotProgram first honest later budget).within budget).part (t, ⟨x, L, σ⟩) i () told = ((((nodeAt honest later budget x).linkProgram 1).within budget).part (t, L, σ) i () told).bind fun y => .done (y.1, y.2.1, ⟨x, y.2.2⟩) := by
      simp only [slotProgram, LinkProgram.within, LinkProgram.behind, Program.behind]
      cases batchAt t i <;> cases told <;> simp only [Ride.assoc, RandomizedOracleAlgorithm.bind]
    simp only [Program.simulatorFrom, Program.simulator]
    erw [e, Node.link_part, answeredBy_map', answeredBy_map', answeredBy_map', answeredBy_map', answeredBy_map']; simp only [PMF.map_comp]; rfl
theorem Close.same {I A B} {T T' : ServiceSimulator I A B} {s leak limits ε} (e : ∀ run : Run I limits, run.ideal T leak = run.ideal T' leak) (k : Close l T' s leak limits ε) : Close l T s leak limits ε := fun run => e run ▸ k run
variable {first honest later} in
attribute [local irreducible] ZeroKnowledgeAtValuesBy Close in
theorem slotProgram_hides {budget most more n t s leak ε} {limits : Limits (Option U.Mode)} (few : first.QueryBound n) (salted : ∀ x, (nodeAt honest later budget x).Salted most) (mix : Mix.Real first t s) (le : l.length + n ≤ more) (sure : ∀ b, ∃ x, leak b = .pure x)
    (across : ∀ x, FromTables more (fun T => ((honest x).linkingSimulator (later x) T).within budget) (s x) leak limits ε) :
    Close l (((slotProgram first honest later budget).within budget).simulatorFrom (l.lookup ·)) ((t.underRule endRule).trimming (firstSlots 1)) (trimmedLeak (Option.map (·.take 1)) leak) limits
      (ε + (4 * most * limits.batches * (limits.queries + more) : ℕ) * (1 / 2 ^ 256) + stuckAt l + limits.queries * ((limits.batches * most : ℕ) * (1 / 256 ^ 32))) := by
  have one x (l' : QueryLog) (u : l'.length ≤ more) : Close l' ((nodeAt honest later budget x).program.simulatorFrom (l'.lookup ·)) (s x) leak limits (ε + (4 * most * limits.batches * (limits.queries + more) : ℕ) * (1 / 2 ^ 256) + 0 * stuckAt l') := by
    have h := (salted x).close (l := l') (limits := limits) sure (across x l' u)
    refine h.mono ?_; rw [zero_mul, add_zero]
    exact add_le_add le_rfl (mul_le_mul_left (Nat.cast_le.2 (Nat.mul_le_mul_left _ (Nat.add_le_add_left u _))) _)
  have k := Close.behind (I := Ride.Linked U.Mode R) (l := l) (S := fun x => (nodeAt honest later budget x).program.simulatorFrom) few mix (ideal_behind (I := Ride.Linked U.Mode R) fun x => (nodeAt honest later budget x).program) fun x l' u => one x l' (u.trans le)
  rw [zero_mul, add_zero] at k
  refine Close.same (slot_ideal first honest later budget _ _ _) ?_
  exact OwnSlot.trimClose (I := Ride.Linked U.Mode R) (P := fun x => (nodeAt honest later budget x).program) (fun x => (nodeAt honest later budget x).trimSome 1 (salted x).slots) (fun x => (OwnSlot.Ends.any _).bind fun _ _ => .done ⟨⟨fun _ _ => rfl, rfl⟩, rfl⟩) k.underRule
end VerifiableInference.Given
