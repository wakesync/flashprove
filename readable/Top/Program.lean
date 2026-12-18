-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- One program: its verifier, its index and its circuit. -/
import Top.Runs
import KL.TapeCheckOk
import KL.PathsFormed
noncomputable section
open scoped Classical Proofs
set_option backward.isDefEq.respectTransparency.types false
namespace Readable.Top
open Statements _root_.Check
open KL.Tape hiding Held
open Conform hiding Held
open HashCore.F128 (p128)

theorem address (a : ByteArray) (j) : number ((a.data.toList.drop (4 * j)).take 4) = KL.Sorting.nat a j := by
  rw [ReadingEq.number_take, KL.Sorting.nat, UInt64.toNat_toUInt32, Quick.Run.rd8_toNat, Nat.mod_mod_of_dvd _ (by norm_num)]; rfl
theorem solves {g : Grid} (ok : g.ok) {a x wire xs o f h w} (s : Circuit.Solves ⟨xs, o, f, g.k.top + 1, g.H, g.r16.top + 1, g.r2.top + 1, g.r1.top + 1, g.rx.top + 1, h, w⟩ a x wire) :
    (g.wires a).Solves wire := fun c => by
  obtain ⟨-, -, -, le, size, -⟩ := of_decide_eq_true ok
  unfold Grid.stop at le
  simp only [Circuit.Solves, address, ← size] at s
  have at' := (g.wires a).gates_at (c / g.H) (j := c % g.H) (Nat.mod_lt _ (by omega))
  rw [← Nat.div_add_mod c g.H]; erw [at']
  generalize c / g.H = k, c % g.H = j
  simp only [Grid.wires, Grid.start, Grid.G, Wires.gate, Wires.at']
  split_ifs <;> intro u; · cases u
  all_goals obtain ⟨b1, b2, b3, -⟩ := s k (by omega)
  · convert b1 j (by omega) using 6 <;> omega
  · convert b2 (j - (g.r16.top + 1)) (by omega) using 6 <;> omega
  · convert b3 (j - (g.r16.top + 1 + (g.r2.top + 1))) (by omega) using 6 <;> omega
theorem law_solvable {l : Side} {fixed c file L q} (h : lawFor l fixed c file L = some q) : c.Solvable file := fun x => by
  unfold lawFor at h; split at h; swap; · cases h
  obtain ⟨⟨g, out, i⟩, -, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨⟨any, sizes, -⟩, -⟩ := Option.ite_none_right_eq_some.1 h
  obtain ⟨t, found, e⟩ := (Option.any_eq_true ..).1 any
  obtain ⟨a, rfl, ok, -⟩ := Grid.found found
  obtain ⟨e, acyclic⟩ := Bool.and_eq_true_iff.1 e
  cases c; cases @of_decide_eq_true _ (ByteArray.decEq ..) e
  simp only [List.cons.injEq, and_true] at sizes
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, -⟩ := sizes
  obtain ⟨-, -, -, le, size, -⟩ := of_decide_eq_true ok
  unfold Grid.stop Grid.start at le
  simp only [KL.Tape.ranked, List.all_eq_true, List.forall_mem_map, Task.spawn, all_iff, List.mem_range, decide_eq_true_eq] at acyclic
  obtain ⟨w, s, base⟩ := (g.wires a).solution (r := ((ranks (g.wires a)).getD · 0))
    (fun c => if c % g.H < g.stop then x ((g.k.top + 1) * (c % g.H - g.start) + c / g.H) else 0) fun c f u => by
      have small : c < (g.wires a).size := by
        unfold Wires.gates at u; dsimp only at u; split at u; · cases u
        show c < g.size; rw [size, mul_comm, ← Nat.div_lt_iff_lt_mul (by omega)]; simp only [Grid.wires] at *; omega
      have := acyclic (c / ((g.wires a).size / 64 + 1)) (Nat.div_lt_of_lt_mul (by omega)) _ (Nat.mod_lt c (Nat.succ_pos _))
      rw [Nat.div_add_mod] at this; exact this f u
  have rest k j (lo : g.start ≤ j) (hi : j < g.H) :
      w (g.H * k + j) = if j < g.stop then x ((g.k.top + 1) * (j - g.start) + k) else 0 := by
    rw [base _ (by erw [(g.wires a).gates_at k hi, if_pos (.inr lo)]), (KL.Run.div_add hi).1, (KL.Run.div_add hi).2]
  refine ⟨w, fun k u => ?_, fun k _ r hi lo => (rest k r (le_of_add_le_left lo) hi).trans (if_neg (not_lt.2 lo))⟩
  simp only [address, ← size]
  refine ⟨fun r v => ?_, fun r v => ?_, fun r v => ?_, fun r v => ?_⟩
  iterate 3
    generalize e : _ + r = j; have hi : j < g.H := by omega
    have := s (g.H * k + j); erw [(g.wires a).gates_at k hi] at this
    simp only [Grid.wires, Grid.start, Grid.G, Wires.gate, Wires.at'] at this u ⊢
    split_ifs at this <;> first | omega | (convert this (by omega) using 6 <;> omega)
  refine (rest k (g.start + r) (by omega) (by unfold Grid.start; omega)).trans ?_
  rw [if_pos (by unfold Grid.stop; omega), Nat.add_sub_cancel_left]
theorem law_ok {l : Side} {fixed c file L q} (h : lawFor l fixed c file L = some q) {G : KL.Ground p128} {σ : Arrays Scalar}
    (law : L.needs.Holds G σ 0 0 → L.gives.Holds G σ 0 0) (listed : ∀ d s x, l.origin d = .listed s x → σ d = listedArray s x)
    {a b : Held} (same : ∀ i ∉ fixed ++ l.written, a.1 i = σ i) (facts : ∀ x ∈ q.2, x.check a.1 a.2) (equal : ∀ x ∈ q.1, a.1 x.1 = b.1 x.2)
    (wire) (s : c.Solves file (fun r => (c.inputs.map (b.1 · [r])).sum) wire) : ∀ k < c.cards, ∀ i < c.handed, wire (c.cells * k + i) = b.1 c.outputs [k, i] := by
  unfold lawFor at h; split at h; swap; · cases h
  rename_i src needs gives
  obtain ⟨⟨g, out, i⟩, aimed, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨⟨any, sizes, ⟨flat, digits, new⟩, ⟨ne, ne'⟩, clean⟩, ⟨⟩⟩ := Option.ite_none_right_eq_some.1 h
  obtain ⟨cells, rfl⟩ : needs.drop (needs.length - 4) = g.cells ∧ gives = [KL.equal (g.cell 0 i) [KL.one (KL.leaf out [g.k, i])]] := by
    unfold aim at aimed; split at aimed; swap; · cases aimed
    obtain ⟨k, ⟨⟩⟩ := Option.ite_none_right_eq_some.1 aimed; exact k
  obtain ⟨t, found, e⟩ := (Option.any_eq_true ..).1 any
  obtain ⟨_, rfl, ok, -⟩ := Grid.found found
  cases c; cases @of_decide_eq_true _ (ByteArray.decEq ..) (Bool.and_eq_true_iff.1 e).1
  simp only [List.cons.injEq, and_true] at sizes
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, len⟩ := sizes
  let τ : KL.Leaves (ZMod p128) := Function.update a.1 g.W (wire <| ·.headD 0)
  have off {j} (n : j ≠ g.W) : τ j = a.1 j := Function.update_of_ne n ..
  have data j (m : j ∈ src.map (·.1)) : τ j = σ j := by
    have : j ∉ g.W :: fixed ++ l.written := fun u => by simpa [m] using List.all_eq_true.1 new j u
    exact (off fun e => this (e ▸ .head _)).trans (same j fun u => this (.tail _ u))
  obtain ⟨now, late⟩ : ∃ now, ∀ k ∈ needs.flatMap (KL.names ·.terms), k.1 < now :=
    ⟨((needs.flatMap (KL.names ·.terms)).map (·.1)).sum + 1, fun k m => Nat.lt_succ_of_le (List.le_sum_of_mem (List.mem_map_of_mem m))⟩
  have met ρ : ∀ x ∈ g.cells, Met τ ρ x := (cells_iff found fun d m y u i hi v hv => by
      simp only [fileIn, Option.mem_def] at u; split at u; swap; · cases u
      obtain ⟨w, ⟨⟩⟩ := Option.ite_none_right_eq_some.1 u
      rw [data d (digits m), listed _ _ _ ‹_›]
      simp [listedArray, Statements.within, flatIndex, address, KL.Word.digitOf, show i ≤ _ from hi, Nat.le_of_lt_succ (hv.trans_eq w.symm)]; rfl).2
    ⟨by simp only [τ, Function.update_self]; exact solves ok s, fun k u j v => by
      have xs : ∀ x ∈ g.xs, x ≠ g.W := fun x m e => (of_decide_eq_true ok).2.2.2.2.2 (e ▸ List.mem_append_left _ m)
      refine .trans ((congrFun (Function.update_self ..) _).trans ((s k (Nat.lt_succ_of_le u)).2.2.2 j (Nat.lt_succ_of_le v))) (congrArg List.sum (List.ext_getElem ((List.length_map ..).trans (len.symm.trans (List.length_map ..).symm)) fun n x y => ?_))
      erw [List.length_map] at x y; erw [List.getElem_map, List.getElem_map]
      rw [off (xs _ (List.getElem_mem _)), equal (_, _) (.tail _ (List.mem_iff_getElem.2 ⟨n, by simpa using ⟨y, x⟩, List.getElem_zip ..⟩))]⟩
  have gives := (law ⟨nofun, nofun⟩).2 _ (.head _) τ a.2 now (fun x m => (List.map_inj_left.1 flat x m) ▸ data _ (List.mem_map_of_mem m)) nofun (fun x m => by
    rw [← List.take_append_drop (needs.length - 4) needs, List.mem_append, cells] at m
    refine m.elim (fun m => ?_) fun m e he ρ _ => met ρ x m e he
    refine (KL.Claim.check_iff (clean x m).1 fun k u => late k (List.mem_flatMap.2 ⟨x, List.mem_of_mem_take m, u⟩)).1 ?_
    exact (KL.Claim.check_congr fun j u => off fun e => (clean x m).2 (e ▸ u)).trans (facts x m)) _ (.head _)
  have := (two_vars ne' (P := fun k i => wire (g.H * k + i) = a.1 out [k, i])).1 fun e he => by
    have := (cell_val ..).symm.trans (met_equal.1 (fun e he => gives e he _ fun _ _ => rfl) e he)
    simp [τ, Function.update_of_ne ne.symm] at this; exact this
  exact fun k u j v => (this k (Nat.le_of_lt_succ u) j (Nat.le_of_lt_succ v)).trans (congrFun (equal _ (.head _)) _)

variable [mode : Circuits] {done : Job → Bool} (sound : ∀ J, done J → J.Done) {files} {l r : Side} {keyed fixed N e laws} {P : Program}
  (h : program done files l r keyed fixed N e laws P.circuit) (gen : ℕ → (ℕ → ℕ) → List ℕ → Scalar)
omit mode in
theorem given_ok {l r : Side} {e f} {σ τ σ₀ τ₀ : Arrays Scalar} (given : ∀ i j, l.origin i = r.origin j → σ₀ i = τ₀ j)
    (set : ∀ i, if i ∈ fixed then σ i = τ i else σ i = σ₀ i ∧ τ i = τ₀ i) (i j) (g : (job l r fixed true N e f).given i j) : σ i = τ j := by
  have x := set i; have y := set j
  simp only [job] at g; split at g
  · cases of_decide_eq_true g; rwa [if_pos (by tauto)] at x
  · rw [if_neg (by tauto)] at x y; rw [x.1, y.2]; exact given _ _ (of_decide_eq_true g).1
include sound h
omit sound in
theorem program_kinds (gen') : l.schedule gen = l.schedule gen' := by
  simp only [program, tell_eq, Bool.and_eq_true] at h
  have none := (of_decide_eq_true h.1.1).2.1.2.2
  rw [show (l.under keyed).tosses = l.tosses by cases keyed <;> rfl] at none; clear h
  refine congrArg (Schedule.mk · _ _) ?_
  generalize l.steps = steps, l.tosses = ts at none
  fun_induction stepsOf gen steps ts <;> simp only [stepsOf, List.cons.injEq, true_and] <;> rename_i ih
  case case3 =>
    refine ⟨congrArg _ (funext fun _ => if_ctx_congr .rfl (fun ⟨a, m, _, _, e⟩ => ?_) fun _ => rfl), ih fun t m => none t (.tail _ m)⟩
    simpa [e] using none _ (.head _) a m
  all_goals exact ih none
theorem program_index (yes : keyed) {σ τ : List Bytes → Arrays Scalar}
    (start : ∀ s i j, l.origin i = r.origin j → !(l.origin i matches .placed ..) → σ s i = τ s j) (label) :
    (r.schedule gen).publicIndex label τ = (l.schedule gen).publicIndex label σ := by
  simp only [program, tell_eq, yes, Option.any_eq_true, Bool.and_eq_true, Bool.not_true, Bool.false_or, decide_eq_true_eq] at h
  exact index_same h.2.1.1 (sound _ h.2.1.2) start label
variable (value : Origin → List ℕ → Scalar) (none : value .secret = value .zero) {σ τ : Arrays Scalar}
  (set : ∀ i, if i ∈ fixed then σ i = τ i else σ i = value (l.origin i) ∧ τ i = value (r.origin i)) (sample : Bytes)
include none set
theorem program_ok : Same (job l r fixed true [] e []).Ends (N ++ named keyed) (verifier (l.schedule gen) keyed σ sample) (verifier (r.schedule gen) keyed τ sample) ∧
    (l.brought.length = r.brought.length ∧ l.brought.Nodup ∧ r.brought.Nodup) ∧
    (mode.compared → keyed → ∀ G : KL.Ground p128, (∀ L ∈ laws, L.needs.Holds G (value <| l.origin ·) 0 0 → L.gives.Holds G (value <| l.origin ·) 0 0) →
      (∀ s x, value (.listed s x) = listedArray s x) → P.Computes files (r.schedule gen) (τ, 0) sample) := by
  simp only [program, tell_eq, Bool.and_eq_true] at h
  obtain ⟨⟨fits, a⟩, b⟩ := h
  have k := under_same (gen := gen) fits (sound _ a) (given_ok (fun _ _ => congrArg value) set) sample
  refine ⟨?_, by cases keyed <;> exact (of_decide_eq_true fits).2.2, ?_⟩
  · rw [verifier_only, verifier_only (R := r.schedule gen)]
    refine (k.only fun a b x => ?_).mono fun a b x => { x.1 with }
    have := Bool.eq_iff_iff.1 x.1.checks
    simp only [List.all_eq_true] at this
    simp only [Side.schedule, List.forall_mem_map]
    exact (forall₂_congr fun _ _ => solves_eq ..).trans (this.trans (forall₂_congr fun _ _ => (solves_eq ..).symm))
  rintro on rfl G laws listed
  simp only [on, Bool.not_true, Bool.false_or, Bool.and_eq_true, Option.any_eq_true, List.any_eq_true, decide_eq_true_eq] at b
  obtain ⟨-, c, is, L, m, q, law, new, fits', a'⟩ := b
  generalize veiled l fixed L = v at law new fits' a'
  refine ⟨c, is, law_solvable law, fun words held reached => ?_⟩
  let put (s : Option ℕ) (σ : Arrays Scalar) i := if s = some i then words else σ i
  let value' o := if o = Origin.secret then words else value o
  have same (s : Side) more x i : put x (value <| s.origin ·) i = value' ((s.veil more x).origin i) := by
    simp only [put, value', Side.veil]; split_ifs <;> simp_all
  obtain ⟨a, -, x, y⟩ := (under_same (gen := gen) fits' (sound _ a') (σ := put v.2 σ) (τ := put c.words τ)
    (given_ok (fun i j e => (same l v.1 _ i).trans ((congrArg value' e).trans (same r [] _ j).symm)) fun i => by
      have := set i; split <;> simp_all [put]) sample).reach (b := held) (by
    simp only [verifier, if_true, Side.veil, Side.schedule, bare, List.append_nil]; exact unread ▸ reached)
  refine law_ok law (laws L (List.mem_of_mem_filter m)) (fun d s x e => ?_) (fun i new => ?_) x.facts x.equal
  · have e : (l.veil v.1 v.2).origin d = _ := e
    simp only [Side.veil] at e; split_ifs at e; rw [e, listed]
  simp only [List.mem_append, not_or, Option.mem_toList] at new
  exact (y i new.2).trans ((if_neg new.1.1).trans ((if_neg new.1.2).mp (set i)).1)

omit sound h none set in
theorem described {A : KL.Ahead} {cfg ms z last dues} (h : A.Of cfg ms z last dues) (rules origin) :
    (Side.described A rules cfg.own origin).schedule gen = scheduleOf gen cfg.own ms (ScriptsEq.of z) rules := by
  have key (ms : List KL.Move) : ∀ z i, stepsOf gen (stepsIn (KL.opsOf cfg ms z) (rules.drop i)) (tossesIn (KL.opsOf cfg ms z) ((KL.tosses cfg ms z).map (·.1))) =
      Before.stepsOf cfg gen (fun i => leafRuleOf (rules.getD i 0)) ms z i := by
    induction ms with
    | nil => intro z i; rw [KL.opsOf]; split <;> rfl
    | cons m ms ih =>
      intro z i
      simp only [KL.opsOf, KL.tosses, Before.stepsOf]
      cases KL.step cfg z m with
      | none => rfl
      | some y =>
        cases m
        case define => simp only [KL.Move.ops, decide_eq_true_eq]; split <;> simp [stepsIn, tossesIn, stepsOf, ih]
        case ghost => simp only [KL.Move.ops]; cases KL.Fact.told _ _ <;> simp [stepsIn, tossesIn, stepsOf, ih]
        all_goals simp [KL.Move.ops, stepsIn, tossesIn, stepsOf, ih, Function.comp_def]
  rw [ReadingEq.schedule_eq h, Before.scheduleOf, h.run]
  simp only [Side.schedule, Side.described, h.ops, h.works, h.checks, h.final, if_true, ← key ms z 0]
  rfl
end Readable.Top
