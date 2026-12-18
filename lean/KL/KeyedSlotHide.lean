-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/KeyedSlotHide.lean: if bit checks open the first slots alone, the compiler's simulator with links needs no other report. -/
import KL.KeyedSlotGame
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.ambiguousOpen false
noncomputable section
open scoped ENNReal Classical
namespace FlashProve.Compiler.OwnSlot
open VerifiableInference Prob Later Star Function
local notation "RA" => RandomizedOracleAlgorithm
local notation "Table" => VerifiableInference.Table
variable {α β γ : Type}
theorem supported (a : PMF α) : Over a a fun x y => x = y ∧ x ∈ a.support := fun F G le => expect_mono_support _ fun x m => le x x ⟨rfl, m⟩
theorem unused {a : PMF α} {μ : PMF γ} {k : γ → PMF β} {R} (t : ∀ ω, Over a (k ω) R) : Over a (μ.bind k) R := (Over.both (k := fun _ => a) t).of (PMF.bind_const ..).symm rfl
/-- The later draws are made anew. -/
theorem anew (p : PMF α) {n m j : ℕ} (e : n = m + j) {f : List α → β} {g : List α → γ} {R} (t : ∀ c d z, c.length = m → z.length = j → R (f (c ++ z)) (g (c ++ d), z)) : let all := draws (List.replicate n p)
    Over (all.bind fun a => PMF.pure (f a)) (all.bind fun a => (draws (List.replicate j p)).map (g a, ·)) R := by
  simp only [e, List.replicate_add, draws_append, PMF.bind_bind, PMF.bind_map, comp_def]
  refine (supported _).bind ?_
  rintro c _ ⟨rfl, u⟩
  refine unused fun d => (supported _).map ?_
  rintro z _ ⟨rfl, v⟩
  exact t c d z (by simpa using draws_length u) (by simpa using draws_length v)
theorem drawList_law (n l : ℕ) : lawOf (drawList n l) = (draws (List.replicate n (lawOf (drawBytes l)))).map fun a i => a.getD i [] := by
  have k : ∀ x : List ℕ, lawOf (x.mapM fun _ => drawBytes l) = draws (List.replicate x.length (lawOf (drawBytes l))) := fun x => by
    induction x with
    | nil => rfl
    | cons a x ih => rw [HashCore.Hide.Twin2.mapM_cons_law, ih, List.length_cons, List.replicate_succ, draws]; exact (PMF.map_bind ..).trans (congrArg _ (funext fun _ => PMF.map_comp ..))
  have := k (List.range n); rw [List.length_range] at this
  exact (HashCore.Hide.Twin2.lawOf_then ..).trans (this ▸ rfl)
def Hit (y : BitString) : Set Bytes := {salt | HasUse [24] y ∧ Heads y salt}
theorem hit_rare (y) : eventProbability (lawOf (drawBytes 32)) (Hit y) ≤ 1 / 256 ^ 32 := Twin.drawBytes_le fun s a s' b u v => a.2.one b.2 (u.trans v.symm)
def Agree (z : List Bytes) (T T' : Table) : Prop := ∀ y, (∀ x ∈ z, x ∉ Hit y) → T y = T' y
namespace Agree
variable {z : List Bytes} {T T' : Table} (k : Agree z T T')
include k
theorem answer {y} (n : ∀ x ∈ z, x ∉ Hit y) : Over (T.answer y) (T'.answer y) fun a b => a.1 = b.1 ∧ Agree z a.2 b.2 := (Over.refl _).map fun d _ e =>
  e ▸ ⟨by rw [k y n], fun x u => congrArg (Option.or · _) (k x u)⟩
theorem blind {a : RA α} (u : a.AsksOnly (¬ HasUse [6, 23, 24, 26] ·)) : Over (a.answeredBy Table.answer T) (a.answeredBy Table.answer T') fun a b => a.1 = b.1 ∧ Agree z a.2 b.2 :=
  answered (fun _ _ y r n => r.answer fun _ _ ⟨⟨u, c, d⟩, _⟩ => n ⟨u, by simp_all, d⟩) a _ _ u k
theorem both (q) : Agree z (programAll T q) (programAll T' q) := fun y n => by rw [program_eq, program_eq T', onTop, onTop, k y n]
theorem left {z' q} (u : ∀ y ∈ ins q, ∃ x ∈ z', x ∈ Hit y) : Agree (z ++ z') (programAll T q) T' := fun y n => by
  rw [program_eq, onTop, program_none fun c => let ⟨x, a, b⟩ := u y c; n x (List.mem_append_right _ a) b, Option.or_none, k y fun x a => n x (List.mem_append_left _ a)]
end Agree
variable {T : ServiceTypes} {G V Secrets Report : Type} {Tape : T.Mode → Type} {protocol : T.Mode → Protocol T.Weights G V} (honest : Honest protocol Secrets Tape Report)
  (later : LinkStrategies protocol Secrets Tape) (table : Table) (budget : LinkBudget) (k : ℕ) {most : ℕ} (small : ∀ mode, (protocol mode).slots ≤ most)
theorem salts_law (d T) : (honest.drafter.salts d).answeredBy Table.answer T = let n := (protocol d.outcome.1).slots; (lawOf (drawList n 32)).bind fun b => (draws (List.replicate n (lawOf (drawBytes 32)))).map fun a =>
    ((fun i => a.getD i [], (List.range n).map fun slot => (tagged 26 (b slot ++ littleEndian 32 0), (d.slot slot).nameSeal)), T) := by
  simp only [Honest.drafter, bind, pure, answeredBy_bind, Twin2.answeredBy_quiet _ (fun _ _ => false) _ _ (Twin2.drawList_quiet ..), PMF.bind_map, comp_def]
  refine (PMF.bind_comm ..).trans (congrArg _ (funext fun b => ?_))
  exact (congrArg (PMF.bind · _) (drawList_law ..)).trans (PMF.bind_map ..)
include small in
theorem part_over {z L L' r a} (u : Agree z L L') (i reports) : let cut := Prod.map id (Option.map (List.take k)); let n (d : Draft (Σ mode, (protocol mode).Outcome)) := (protocol d.outcome.1).slots
    Over ((honest.linkingSimulator later table).part (L, r, a) i () reports) (((honest.firstSlotsSimulator later table k).part (L', r, a.map cut) i () (reports.take k)).bind fun b =>
      (draws (List.replicate ((a.map cut)[i]?.elim 0 fun d => if d.2.isNone then n d.1 - min k (n d.1) else 0) (lawOf (drawBytes 32)))).map (b, ·)) fun x y =>
      x.1.map (firstSlots k) = y.1.1 ∧ y.1.2.2 = (x.2.2.1, x.2.2.2.map cut) ∧ Agree (z ++ y.2) x.2.1 y.1.2.1 ∧ y.2.length + x.2.2.2.countP (·.2.isNone) * most ≤ a.countP (·.2.isNone) * most := by
  intro cut n
  simp only [Honest.firstSlotsSimulator, Honest.linkingSimulator, LinkingDrafter.simulator, Drafter.simulatorFrom, Drafter.simulator, List.getElem?_map]
  rcases e : a[i]? with _ | ⟨d, _ | files⟩
  on_goal 2 =>
    simp only [cut, Option.map, Prod.map, id, Option.elim, Option.isNone_none, if_true]
    erw [salts_law honest d L, salts_law honest d L']
    simp only [bind, pure, PMF.bind_bind, PMF.bind_map, comp_def, PMF.pure_bind]
    refine .both fun names => ?_
    obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le (min_le_right k (n d))
    rw [show n d - min k (n d) = j by omega]
    refine anew _ hj fun c c' z' lc lz => ?_
    let f (s : List Bytes) (told : List Report) slot := honest.drafter.open d (s.getD slot []) slot (told[slot]?.bind honest.verdictOf)
    have same : (List.range (min k (n d))).map (f (c ++ c') (reports.take k)) = (List.range (min k (n d))).map (f (c ++ z') reports) := List.map_congr_left fun slot m => by
      have := List.mem_range.1 m
      simp only [f, List.getD_eq_getElem?_getD, List.getElem?_append_left (lc ▸ this), List.getElem?_take_of_lt (this.trans_le (min_le_left ..))]
    have cuts : (((List.range (n d)).map (f (c ++ z') reports)).map (·.1)).take k = ((List.range (min k (n d))).map (f (c ++ c') (reports.take k))).map (·.1) := by
      rw [same, ← List.map_take, ← List.map_take, List.take_range]
    refine ⟨congrArg (fun x => some (d.files, x, reports.take k)) cuts, congrArg (r, ·) (.trans ?_ List.map_set.symm), ?_, ?_⟩
    · exact congrArg (fun x => List.set _ i (d, some x)) cuts.symm
    · have app T p q : programAll T (p ++ q) = programAll (programAll T p) q := List.foldl_append
      show Agree (z ++ z') (programAll L (((List.range (n d)).map (f (c ++ z') reports)).map (·.2) ++ _)) (programAll L' (((List.range (min k (n d))).map (f (c ++ c') (reports.take k))).map (·.2) ++ _))
      rw [same, app, app]
      conv => enter [2, 1, 2]; rw [hj, List.range_add, List.map_append, List.map_append]
      rw [app]
      refine ((u.both _).left ?_).both _
      simp only [ins, List.forall_mem_map, List.mem_range]
      refine fun slot lt => ⟨_, ?_, ⟨24, .head _, _, rfl⟩, 24, _, rfl⟩
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), List.getElem?_eq_getElem (by omega)]
      exact List.getElem_mem _
    · obtain ⟨lt, e⟩ := List.getElem?_eq_some_iff.1 e
      have pos : 0 < a.countP (·.2.isNone) := List.countP_pos_iff.2 ⟨_, List.getElem_mem lt, by rw [e]; rfl⟩
      have := small d.outcome.1
      obtain ⟨w, hw⟩ := Nat.exists_eq_add_one_of_ne_zero pos.ne'
      simp only [List.countP_set lt, e, hw, lz, Option.isNone_none, Option.isNone_some, if_true, Nat.add_sub_cancel, add_mul, n] at hj ⊢
      simp; omega
  all_goals exact .of (.pure (by exact ⟨rfl, rfl, by simpa using u, by simp⟩)) rfl ((PMF.pure_bind ..).trans (PMF.pure_map ..))
noncomputable def shut (leak count all) (room : count * most ≤ all) : Shut (cutWorld (I := (proofsOnly T.Mode (List ProofFiles) Report).withLinks _) (firstSlots k) (((honest.linkingSimulator later table).within budget).world leak count))
    (((honest.firstSlotsSimulator later table k).within budget).world (trimmedLeak (Option.map (·.take k)) leak) count) (lawOf (drawBytes 32)) Hit count all where
  Ahead n z σ τ := τ.1.1 = σ.1.1 ∧ τ.1.2.2 = (σ.1.2.2.1, σ.1.2.2.2.map (Prod.map id (Option.map (·.take k)))) ∧ τ.2 = σ.2.map (Option.map (·.take k)) ∧ Agree z σ.1.2.1 τ.1.2.1 ∧
    z.length + (σ.1.2.2.2.countP (·.2.isNone) + n) * most ≤ all
  few _ _ _ _ r := le_self_add.trans r.2.2.2.2
  start := .map (R := fun a b => a = b ∧ a.2.2.2.2.2 = []) (.map (R := fun a b => a = b ∧ a.2.2.2.2 = []) (.both fun _ => .pure ⟨rfl, rfl⟩) fun _ _ r => r.1 ▸ ⟨rfl, r.2⟩) <| by
    rintro ⟨_, _, _, _, _, _⟩ _ ⟨rfl, rfl⟩
    exact ⟨rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl, by simpa using room⟩
  draw := rfl
  query n z σ τ y r u := .of ((r.2.2.2.1.answer u).map fun _ _ e => by exact ⟨e.1, r.1, r.2.1, r.2.2.1, e.2, r.2.2.2.2⟩) ((PMF.map_comp ..).trans (PMF.map_comp ..)) ((PMF.map_comp ..).trans (PMF.map_comp ..))
  batch := by
    rintro ⟨⟨_, L', _, _⟩, _⟩ ⟨move, members⟩
    refine ⟨0, ?_⟩
    rintro n z ⟨⟨t, L, ⟨c, r⟩, a⟩, kept⟩ ⟨⟨⟩, ⟨⟩, ⟨⟩, u, v⟩
    refine undrawn ?_; simp only [List.append_nil]
    refine .of (.both fun ⟨now, told⟩ => Over.bind (R := fun x y => x.1 = y.1 ∧ x.2.1 = y.2.1 ∧ y.2.2.1 = x.2.2.1 ∧ y.2.2.2.2 = (x.2.2.2.2.1, x.2.2.2.2.2.map (Prod.map id (Option.map (·.take k)))) ∧
      Agree z x.2.2.2.1 y.2.2.2.1 ∧ x.2.2.2.2.2.countP (·.2.isNone) ≤ a.countP (·.2.isNone) + 1) ?_ ?_) rfl (PMF.bind_map ..)
    · simp only [LinkingSimulator.within, id]
      split; swap; · exact .pure ⟨rfl, rfl, rfl, rfl, u, Nat.le_succ _⟩
      split
      · refine .of ((u.blind (a := (honest.linkingDrafter later).draft (c, r) _) (by cases c <;> exact asks_unasked _)).bind ?_) (PMF.bind_bind ..) (PMF.bind_bind ..)
        rintro ⟨d, _⟩ ⟨_, _⟩ ⟨⟨⟩, w⟩
        exact .of (.pure (by exact ⟨rfl, rfl, rfl, by simp, w.both _, by simp⟩)) (PMF.pure_bind ..) (PMF.pure_bind ..)
      · refine .of ((u.blind (a := (honest.linkingDrafter later).link (c, r) _) (asks_map _ (asks_unasked _))).bind ?_) (PMF.bind_map ..) (PMF.bind_map ..)
        rintro ⟨d, _⟩ ⟨_, _⟩ ⟨⟨⟩, w⟩
        exact .pure ⟨rfl, rfl, rfl, rfl, w, Nat.le_succ _⟩
    · rintro ⟨_, _, _, _, _, _⟩ ⟨_, _, _, _, _, _⟩ ⟨⟨⟩, ⟨⟩, ⟨⟩, ⟨⟩, w, x⟩
      exact .pure ⟨rfl, rfl, rfl, by simp, w, le_trans (by dsimp only at x ⊢; gcongr _ + ?_ * _; omega) v⟩
  part := by
    rintro ⟨⟨t, L', r, b⟩, kept'⟩ i _
    refine ⟨(kept'[i]?).join.elim 0 fun _ => (batchAt t i).elim 0 fun i => b[i]?.elim 0 fun d => if d.2.isNone then (protocol d.1.outcome.1).slots - min k (protocol d.1.outcome.1).slots else 0, ?_⟩
    rintro n z ⟨⟨_, L, _, a⟩, kept⟩ ⟨⟨⟩, ⟨⟩, ⟨⟩, u, v⟩
    simp only [cutWorld, ServiceSimulator.world, LinkingSimulator.within, List.getElem?_map (l := kept)]
    rcases kept[i]? with _ | _ | told <;> rcases batchAt t i with _ | i
    on_goal 6 =>
      simp only [Option.map, Option.join, Option.bind, Option.elim, id, bind, pure, PMF.bind_map, PMF.map_comp, comp_def]
      refine .of ((part_over honest later table k small u i told).map (g := fun y => ((y.1.1, (t, y.1.2), kept.map (Option.map (·.take k))), y.2)) fun x y w => ?_) rfl (by simp only [PMF.map_bind, PMF.map_comp]; rfl)
      exact ⟨w.1, rfl, w.2.1, rfl, w.2.2.1, by have := w.2.2.2; simp only [List.length_append, add_mul] at v ⊢; omega⟩
    all_goals
      simp only [Option.map, Option.join, Option.bind, Option.elim, id, bind, pure, PMF.pure_map, PMF.pure_bind, List.replicate_zero, draws]
      exact .pure ⟨rfl, rfl, rfl, rfl, by simpa using u, by simpa using v⟩
end FlashProve.Compiler.OwnSlot
