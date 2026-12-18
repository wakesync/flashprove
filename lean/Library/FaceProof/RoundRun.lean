-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
FaceProof/RoundRun.lean: an accepted run of the rounds in a good log costs at most its errors, and ends in its claim if no moment is bad.
-/
import FaceProof.RoundStep

set_option autoImplicit false
noncomputable section
open scoped Classical ENNReal

namespace FlashProve.Compiler
open VerifiableInference HashCore HashCore.Game

variable {Name α : Type} [DecidableEq Name] (Z : Family Name) {h : Hash} {H : Log}

def oraclesAt (H : Log) (roots : List (Name × TreeShape × Bytes)) : List (Name × Oracle) :=
  roots.map fun e => (e.1, oracleAt H e.2.1 (Dig.ofBytes e.2.2))

theorem lookup_oraclesAt (n : Name) : ∀ roots : List (Name × TreeShape × Bytes),
    (oraclesAt H roots).lookup n = (roots.lookup n).map fun e => oracleAt H e.1 (Dig.ofBytes e.2)
  | [] => rfl
  | e :: roots => by
    have := lookup_oraclesAt n roots
    obtain ⟨a, b⟩ := e
    simp only [oraclesAt, List.map_cons, List.lookup_cons] at this ⊢
    cases n == a
    exacts [this, rfl]

theorem mem_of_lookup {β : Type} {n : Name} {b : β} : ∀ {l : List (Name × β)}, l.lookup n = some b → ∃ a, (a, b) ∈ l
  | (a, c) :: l, e => by
    rw [List.lookup_cons] at e
    split at e
    · cases e; exact ⟨a, List.mem_cons_self⟩
    · exact (mem_of_lookup e).imp fun _ => List.mem_cons_of_mem _

theorem flush_flat {t : Transcript} (flat : t.pending = []) : t.flush = pure t := if_pos flat

variable (h H) (claim : α → Prop)

/-- An accepted run of r from a state with its place gives what is owed. -/
def RunSound (r : Rounds Name α) : Prop := ∀ {t : Transcript} {roots : List (Name × TreeShape × Bytes)}
    {file rest : Bytes} {a : α} {qs : List Bytes} {e : List ℝ≥0∞} {s : Dig}, Reading.Does h (r.run t roots) file a rest qs →
    Logged h H qs → (∀ x ∈ roots, x.2.1.Regular) → Z.At (short (fn h)) H claim s t r (oraclesAt H roots) e →
    Z.Owed (short (fn h)) H claim s t r (oraclesAt H roots) e (qs.map (Family.weight (short (fn h)) Z H)).sum a

/-- The same of what follows a toss. -/
def RunKids : Rounds Name α → Prop
  | .coins _ k | .draw _ k => ∀ v, RunSound Z h H claim (k v)
  | _ => True

variable {h H claim Z}

/-- The toss behind a work. -/
theorem toss_sound (good : Good Z.X H) {r : Rounds Name α} (kids : RunKids Z h H claim r) (ts : r.Tosses) {roots file rest a qs e s b}
    (run : Reading.Does h (r.run { state := s.bytes } roots) file a rest qs) (lg : Logged h H qs) (sh : ∀ x ∈ roots, x.2.1.Regular)
    (here : Z.At (short (fn h)) H claim s { state := s.bytes } r (oraclesAt H roots) e) (c : Z.Clean (short (fn h)) H)
    (first : ¬ firstLost (short (fn h)) s claim (oraclesAt H roots) b r e)
    (rest' : ¬ lostAt (short (fn h)) s claim (oraclesAt H roots) (afterFirst (short (fn h)) s r e).1 (afterFirst (short (fn h)) s r e).2.1
      (afterFirst (short (fn h)) s r e).2.2)
    (x : r.Enforces claim (oraclesAt H roots) (e.modifyHead (2 ^ b * ·))) : claim a := by
  cases r with
  | coins n k =>
    simp only [Rounds.run, flush_flat (t := { state := s.bytes }) rfl, Reading.does_bind, does_mapM_lift, Reading.does_lift,
      Reading.does_liftM, evaluate_pure] at run
    obtain ⟨_, _, _, _, ⟨rfl, -, rfl⟩, ⟨_, _, _, q, ⟨rfl, -, rfl⟩, run, rfl⟩, rfl⟩ := run
    simp only [logged_append] at lg
    obtain ⟨st, r₀, o₀, e₀, pl, empty, -⟩ := here
    obtain ⟨⟨_, reg⟩, adv⟩ := empty rfl
    obtain ⟨c1, -⟩ := cells_spec (h := h) s (List.range n) fun i => Cell.coin (0 + i)
    rw [c1] at run
    have w := kids _ run lg.2.2 sh (s := s) (e := e.tail)
      ⟨st, r₀, o₀, e₀, pl, fun _ => ⟨⟨_, reg.2.2 _⟩, adv⟩, fun p => absurd rfl p⟩
    exact w.2 c (fun _ y => rest' (by simpa [afterFirst, tossed] using y)) (not_not.1 fun y => first ⟨x, y⟩)
  | draw cells k =>
    simp only [Rounds.run, flush_flat (t := { state := s.bytes }) rfl, Reading.does_bind, does_mapM_lift, Reading.does_lift,
      Reading.does_liftM, evaluate_pure] at run
    obtain ⟨_, _, _, _, ⟨rfl, -, rfl⟩, ⟨_, _, _, _, ⟨rfl, -, rfl⟩, ⟨_, _, _, q, ⟨rfl, -, rfl⟩, run, rfl⟩, rfl⟩, rfl⟩ := run
    simp only [logged_append] at lg
    obtain ⟨_, reg⟩ := (here.2.choose_spec.choose_spec.choose_spec.2.1 rfl).1
    obtain ⟨c1, -⟩ := cells_spec (h := h) s cells fun c => c
    rw [c1] at run
    obtain ⟨s'', next, step⟩ := absorb_spec good here rfl rfl lg.2.2.1 (reg.2.2 (drawn (short (fn h)) s cells))
      (o' := oraclesAt H roots) fun d L sf => rfl
    exact (step _ _ (kids _ run lg.2.2.2 sh next)).2 c (not_not.1 fun y => first ⟨x, y⟩)
  | _ => exact ts.elim

theorem spent_toss {g s o} {r : Rounds Name α} (ts : r.Tosses) (e) : spentAt g s o r e 0 =
    e.headD 0 + spentAt g s o (afterFirst g s r e).1 (afterFirst g s r e).2.1 (afterFirst g s r e).2.2 := by
  cases r with
  | coins n k => simp only [spentAt, afterFirst, Nat.zero_add]
  | draw => simp only [spentAt, afterFirst, add_zero]
  | _ => exact ts.elim

theorem run_kids (good : Good Z.X H) (r : Rounds Name α) : RunSound Z h H claim r ∧ RunKids Z h H claim r := by
  induction r with
  | accept b =>
    refine ⟨?_, trivial⟩
    intro t roots file rest a qs e s run lg sh here
    rw [Rounds.run, Reading.does_pure] at run
    obtain ⟨rfl, -, rfl⟩ := run
    exact ⟨by simp [spentAt], fun _ _ x => x⟩
  | reject =>
    refine ⟨?_, trivial⟩
    intro t roots file rest a qs e s run lg sh here
    rw [Rounds.run, Reading.does_failure] at run
    exact run.elim
  | message n k ih =>
    refine ⟨?_, trivial⟩
    replace ih : ∀ v, RunSound Z h H claim (k v) := fun v => (ih v).1
    unfold RunSound at ih
    intro t roots file rest a qs e s run lg sh here
    simp only [Rounds.run, Reading.does_bind, Reading.does_read] at run
    obtain ⟨m, mid, _, q, ⟨len, -, rfl⟩, run, eq⟩ := run
    obtain rfl : qs = q := eq
    obtain ⟨st, r₀, o₀, e₀, pl, empty, full⟩ := here
    by_cases z : n = 0
    · obtain rfl : m = [] := List.length_eq_zero_iff.1 (len.trans z)
      subst z
      rw [List.append_nil] at run
      have w := ih [] run lg sh (s := s) (e := e) ⟨st, r₀, o₀, e₀, pl, fun p => ⟨(empty p).1.imp fun _ x => x [], (empty p).2⟩,
        fun p => ⟨(full p).1 [], fun τ more x => (full p).2.1 τ more x, (full p).2.2⟩⟩
      exact ⟨w.1, fun c l x => w.2 c (fun p y => l p ⟨rfl, y⟩) (x [] rfl)⟩
    · have ne : t.pending ++ m ≠ [] := fun x => z (by rw [← len, (List.append_eq_nil_iff.1 x).2]; rfl)
      have fd : ∀ more, feed (.message n k) (m ++ more) = feed (k m) more := fun more => by
        rw [feed, List.take_left' len, List.drop_left' len]
      have w := ih m run lg sh (s := s) (e := e) ⟨st, r₀, o₀, e₀, pl, fun p => absurd p ne, fun _ => by
        by_cases p : t.pending = []
        · obtain ⟨⟨_, x⟩, y, aw⟩ := empty p
          refine ⟨by simpa [z] using x m, fun τ more u => ?_, by rw [aw, awaits, if_neg z]⟩
          rw [y, advance, if_neg z, u, p, List.nil_append, fd]
        · refine ⟨by simpa [z] using (full p).1 m, fun τ more u => ?_, (full p).2.2⟩
          rw [(full p).2.1 τ (m ++ more) (by rw [u, List.append_assoc]), fd]⟩
      refine ⟨?_, fun c l x => w.2 c (fun p => absurd p ne) (x m len)⟩
      have := w.1
      simpa [ne, spentAt, z] using this
  | oracle nm shape k ih =>
    refine ⟨?_, trivial⟩
    replace ih : RunSound Z h H claim k := ih.1
    unfold RunSound at ih
    intro t roots file rest a qs e s run lg sh here
    simp only [Rounds.run, Reading.does_bind, Reading.does_read, Reading.does_lift, Reading.does_liftM] at run
    obtain ⟨root, mid, _, _, ⟨len, -, rfl⟩, ⟨_, _, _, q, ⟨rfl, -, rfl⟩, run, rfl⟩, rfl⟩ := run
    rw [List.nil_append] at lg ⊢
    have lf : Logged h H (asks h t.flush) := by
      have := (logged_append.1 lg).1
      unfold Transcript.absorb at this
      rw [asks_bind] at this
      exact (logged_append.1 this).1
    obtain ⟨s', flat, here', back⟩ := flush_spec good here (fun _ => rfl) lf
    obtain ⟨e1, e2⟩ := asks_absorb t "root" root flat
    rw [e1] at lg ⊢
    rw [e2] at run
    simp only [logged_append] at lg
    obtain ⟨_, reg⟩ := (here'.2.choose_spec.choose_spec.choose_spec.2.1 flat).1
    obtain ⟨s'', next, step⟩ := absorb_spec good here' flat rfl lg.1.2 reg.2
      (o' := oraclesAt H ((nm, shape, root) :: roots)) fun d L sf => by
        obtain ⟨more, u⟩ := drop_chainIn s' "root" root
        have dg : digAt (chainIn s'.bytes "root" root) 40 = Dig.ofBytes root := by
          rw [digAt, show (chainIn s'.bytes "root" root).drop 40 = root ++ more from u, List.take_left' len]
        have sn : digAt (chainIn s'.bytes "root" root) 40 ∈ seen Z.X ((chainIn s'.bytes "root" root, d) :: L) :=
          seen_place (x := chainIn s'.bytes "root" root) (d := d) List.mem_cons_self (root_mem _)
        have st := oracleAt_stable (shape := shape) good sf sn reg.1
        rw [advance, show site ((chainIn s'.bytes "root" root, d) :: L) = chainIn s'.bytes "root" root from rfl, ← st, dg]
        rfl
    have w := step _ _ (ih run lg.2 (List.forall_mem_cons.2 ⟨reg.1, sh⟩) next)
    rw [List.map_append, List.map_append, List.sum_append, List.sum_append, add_assoc]
    exact back _ _ ⟨by simpa [spentAt] using w.1, fun c _ x => w.2 c (x _ (oracleAt_holds _ _ _))⟩
  | coins n k ih =>
    refine ⟨?_, fun v => (ih v).1⟩
    replace ih : ∀ v, RunSound Z h H claim (k v) := fun v => (ih v).1
    unfold RunSound at ih
    intro t roots file rest a qs e s run lg sh here
    simp only [Rounds.run, Reading.does_bind, does_mapM_lift, Reading.does_lift, Reading.does_liftM] at run
    obtain ⟨_, _, _, _, ⟨rfl, -, rfl⟩, ⟨_, _, _, q, ⟨rfl, -, rfl⟩, run, rfl⟩, rfl⟩ := run
    simp only [logged_append] at lg
    obtain ⟨s', flat, here', back⟩ := flush_spec good here (fun _ => rfl) lg.1
    rw [List.map_append, List.sum_append]
    refine back _ _ ?_
    generalize t.flush.evaluate h = u at *
    obtain ⟨st, r₀, o₀, e₀, pl, empty, -⟩ := here'
    obtain ⟨⟨_, reg⟩, adv⟩ := empty flat
    obtain ⟨c1, c2⟩ := cells_spec (h := h) s' (List.range n) fun i => Cell.coin (u.counter + i)
    rw [← st] at c1 c2
    rw [c1] at run
    have w := ih _ run lg.2.2 sh (s := s') (e := e.tail)
      ⟨st, r₀, o₀, e₀, pl, fun _ => ⟨⟨_, reg.2.2 _⟩, adv⟩, fun p => absurd flat p⟩
    rw [List.map_append, List.sum_append, Family.weight_silent _ _ _ c2, zero_add]
    refine ⟨?_, fun c l x => w.2 c (fun _ y => l flat (.inr y)) (not_not.1 fun y => l flat (.inl ⟨x, y⟩))⟩
    have := w.1
    rw [if_pos flat] at this ⊢
    rw [spentAt, add_comm (e.headD 0), ← add_assoc, ← head_tail_sum e]
    exact add_le_add this le_rfl
  | draw cells k ih =>
    refine ⟨?_, fun v => (ih v).1⟩
    replace ih : ∀ v, RunSound Z h H claim (k v) := fun v => (ih v).1
    unfold RunSound at ih
    intro t roots file rest a qs e s run lg sh here
    simp only [Rounds.run, Reading.does_bind, does_mapM_lift, Reading.does_lift, Reading.does_liftM] at run
    obtain ⟨_, _, _, _, ⟨rfl, -, rfl⟩, ⟨_, _, _, _, ⟨rfl, -, rfl⟩, ⟨_, _, _, q, ⟨rfl, -, rfl⟩, run, rfl⟩, rfl⟩, rfl⟩ := run
    simp only [logged_append] at lg
    obtain ⟨s', flat, here', back⟩ := flush_spec good here (fun _ => rfl) lg.1
    rw [List.map_append, List.sum_append]
    refine back _ _ ?_
    generalize t.flush.evaluate h = u at *
    obtain ⟨_, reg⟩ := (here'.2.choose_spec.choose_spec.choose_spec.2.1 flat).1
    obtain ⟨c1, c2⟩ := cells_spec (h := h) s' cells fun c => c
    rw [← here'.1] at c1 c2
    rw [c1] at run
    obtain ⟨s'', next, step⟩ := absorb_spec good here' flat rfl lg.2.2.1 (reg.2.2 (drawn (short (fn h)) s' cells))
      (o' := oraclesAt H roots) fun d L sf => rfl
    have w := step _ _ (ih _ run lg.2.2.2 sh next)
    rw [List.map_append, List.sum_append, Family.weight_silent _ _ _ c2, zero_add, List.map_append, List.sum_append]
    refine ⟨?_, fun c l x => w.2 c (not_not.1 fun y => l flat ⟨x, y⟩)⟩
    rw [if_pos flat, spentAt, ← head_tail_sum e]
    exact add_le_add w.1 le_rfl
  | query names places marked k ih =>
    refine ⟨?_, trivial⟩
    replace ih : ∀ v, RunSound Z h H claim (k v) := fun v => (ih v).1
    unfold RunSound at ih
    intro t roots file rest a qs e s run lg sh here
    have once : places.Nodup := by
      obtain ⟨-, _, _, _, -, empty, full⟩ := here
      by_cases p : t.pending = []
      exacts [(empty p).1.choose_spec.1, (full p).1.1]
    simp only [Rounds.run, Reading.does_bind, does_mapM_lift, Reading.does_lift, Reading.does_liftM] at run
    obtain ⟨found, _, q₀, _, opened, ⟨t', _, q₁, q, mid, run, rfl⟩, rfl⟩ := run
    simp only [logged_append] at lg
    obtain ⟨quiet, ans⟩ := mapM_spec (G := fun n => ((oraclesAt H roots).lookup n).bind fun oracle : Oracle =>
        places.mapM fun place => oracle[place]?) (fun n file a rest qs run lg => by
      rw [lookup_oraclesAt]
      cases q : roots.lookup n with
      | none => rw [q] at run; exact (Reading.does_failure.1 run).elim
      | some v =>
        rw [q] at run
        obtain ⟨_, m⟩ := mem_of_lookup q
        exact opening_oracle good (sh _ m) once run lg) _ _ _ _ _ opened lg.1
    replace ans : answers (oraclesAt H roots) names places = some found := ans
    rw [List.map_append, List.sum_append, Family.weight_silent _ _ _ quiet, zero_add, List.map_append, List.sum_append]
    cases marked with
    | false =>
      simp only [Bool.false_eq_true, if_false, Reading.does_liftM] at mid
      obtain ⟨rfl, -, rfl⟩ := mid
      obtain ⟨s', flat, here', back⟩ := flush_spec good here (fun _ => rfl) lg.2.1
      refine back _ _ ?_
      generalize t.flush.evaluate h = u at *
      obtain ⟨st, r₀, o₀, e₀, pl, empty, -⟩ := here'
      obtain ⟨⟨_, reg⟩, adv⟩ := empty flat
      have w := ih _ run lg.2.2 sh (s := s') (e := e)
        ⟨st, r₀, o₀, e₀, pl, fun _ => ⟨⟨_, reg.2 found⟩, fun τ => by rw [adv.1, advance, ans]; rfl, by rw [adv.2, awaits, ans]; rfl⟩, fun p => absurd flat p⟩
      refine ⟨?_, fun c l x => w.2 c (fun _ y => l flat ⟨rfl, found, ans, y⟩) (x found ans)⟩
      have := w.1
      rw [if_pos flat] at this ⊢
      rw [spentAt, ans]
      exact this
    | true =>
      simp only [if_true, Reading.does_liftM] at mid
      obtain ⟨rfl, -, rfl⟩ := mid
      have lf : Logged h H (asks h t.flush) := by
        have := lg.2.1
        unfold Transcript.absorb at this
        rw [asks_bind] at this
        exact (logged_append.1 this).1
      obtain ⟨s', flat, here', back⟩ := flush_spec good here (fun _ => rfl) lf
      obtain ⟨e1, e2⟩ := asks_absorb t "open" [] flat
      rw [e1] at lg ⊢
      rw [e2] at run
      simp only [logged_append] at lg
      obtain ⟨_, reg⟩ := (here'.2.choose_spec.choose_spec.choose_spec.2.1 flat).1
      obtain ⟨s'', next, step⟩ := absorb_spec good here' flat (by rw [awaits, ans]; rfl) lg.2.1.2 (reg.2 found) (o' := oraclesAt H roots) fun d L sf => by
        rw [advance, ans]; rfl
      have w := step _ _ (ih _ run lg.2.2 sh next)
      rw [List.map_append, List.sum_append, add_assoc]
      refine back _ _ ⟨?_, fun c _ x => w.2 c (x found ans)⟩
      rw [if_pos flat, spentAt, ans]
      simpa using w.1
  | work b k ih =>
    refine ⟨?_, trivial⟩
    intro t roots file rest a qs e s run lg sh here
    simp only [Rounds.run, Reading.does_bind, Reading.does_read, Reading.does_guard, Reading.does_lift, Reading.does_liftM] at run
    obtain ⟨_, _, _, _, ⟨rfl, -, rfl⟩, ⟨m, _, _, _, ⟨len, -, rfl⟩, ⟨_, _, _, _, ⟨rfl, -, rfl⟩,
      ⟨_, _, _, _, ⟨ps, -, rfl⟩, ⟨_, _, _, q, ⟨rfl, -, rfl⟩, run, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := run
    simp only [logged_append, List.nil_append] at lg ⊢
    obtain ⟨s', flat, here', back⟩ := flush_spec good here (fun _ => rfl) lg.1
    rw [List.map_append, List.sum_append]
    refine back _ _ ?_
    generalize t.flush.evaluate h = u at *
    have em : m = le 8 (ofLE m) := by rw [← len, le_ofLE_self]
    have hc : ofLE m < 2 ^ 64 := by have := ofLE_lt m; rw [len] at this; omega
    generalize ofLE m = v at em hc
    subst em
    have ey : tagged 44 (u.state ++ le 8 v) = workInput s' v := by rw [here'.1]; rfl
    have ex : u.absorb "c" (le 8 v) = chain s'.bytes "c" (le 8 v) := by
      unfold Transcript.absorb Transcript.flush
      rw [if_pos flat, ← here'.1]; rfl
    have ex' : chainIn s'.bytes "c" (le 8 v) = workAbsorb s' v := rfl
    rw [ex, evaluate_chain, ex'] at run
    rw [ey, ex, asks_hash, asks_chain, ex'] at lg ⊢
    replace ps := ps.2
    rw [ey, evaluate_hash', number_eq, Dig.bytes, le_ofLE (by simpa using (fn h (workInput s' v)).isLt)] at ps
    replace ps : passes b (fn h (workInput s' v)) = true := by unfold passes; rw [ps]; rfl
    obtain ⟨_, reg⟩ := (here'.2.choose_spec.choose_spec.choose_spec.2.1 flat).1
    obtain ⟨nx, wt, cl⟩ := work_spec (g := short (fn h)) (fun _ => short_eq) good here' flat hc (lg.2.2.1 _ List.mem_cons_self)
      (lg.2.1 _ List.mem_cons_self) ps
    have w := ih.1 run lg.2.2.2 sh nx
    refine ⟨?_, fun c _ x => toss_sound good ih.2 reg.2.1 run lg.2.2.2 sh nx c (cl c).1 (cl c).2 x⟩
    have := w.1
    rw [if_pos rfl, spent_toss reg.2.1] at this
    rw [if_pos flat]
    simp only [spentAt, List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, ← add_assoc]
    exact (add_le_add wt le_rfl).trans ((add_comm _ _).le.trans this)

theorem run_sound (good : Good Z.X H) (r : Rounds Name α) : ∀ {t : Transcript} {roots : List (Name × TreeShape × Bytes)}
    {file rest : Bytes} {a : α} {qs : List Bytes} {e : List ℝ≥0∞} {s : Dig}, Reading.Does h (r.run t roots) file a rest qs →
    Logged h H qs → (∀ x ∈ roots, x.2.1.Regular) → Z.At (short (fn h)) H claim s t r (oraclesAt H roots) e →
    Z.Owed (short (fn h)) H claim s t r (oraclesAt H roots) e (qs.map (Family.weight (short (fn h)) Z H)).sum a :=
  (run_kids good r).1

variable (Z)

theorem Family.start_sound (good : Good Z.X H) (of : Of (fn h) H) {rounds : Rounds Name α} {label : String}
    {statement file rest : Bytes} {roots : List (Name × TreeShape × Bytes)} {a : α} {qs : List Bytes} {claim : α → Prop}
    {errors : List ℝ≥0∞} (run : Reading.Does h (rounds.start label statement roots) file a rest qs) (logged : Logged h H qs)
    (shapes : ∀ e ∈ roots, e.2.1.Regular) (regular : rounds.Regular Z.bound errors 0 0)
    (start : ∀ d L, (firstInput label statement, d) :: L <:+ H →
      Z.start (short (fn h)) ((firstInput label statement, d) :: L) = ⟨α, claim, rounds, oraclesAt H roots, errors⟩) :
    (qs.map (Z.weight (short (fn h)) H)).sum ≤ errors.sum ∧
      ((∀ τ, τ <:+ H → ¬ Z.Bad (short (fn h)) τ) → rounds.Enforces claim (oraclesAt H roots) errors → claim a) := by
  have _ := of
  simp only [Rounds.start, Reading.does_bind, Reading.does_lift, Reading.does_liftM, evaluate_chain, asks_chain] at run
  obtain ⟨_, _, _, q, ⟨rfl, -, rfl⟩, run, rfl⟩ := run
  simp only [logged_append, logged_cons] at logged
  obtain ⟨here, step⟩ := born_spec (g := short (fn h)) (claim := claim) (o := oraclesAt H roots) good logged.1.1 (use_chainIn ..) regular
    fun L sf => by
      have n : name (chainIn (littleEndian 32 0) label statement) = 0 := by rw [zero_bytes]; exact name_chainIn ..
      refine ⟨?_, if_pos n⟩
      rw [Family.born, birth, if_pos (use_chainIn ..), if_pos n]
      exact congrArg some (start _ L sf)
  have w := step _ _ (run_sound good rounds run logged.2 shapes here)
  exact ⟨by simpa using w.1, w.2⟩

end FlashProve.Compiler
