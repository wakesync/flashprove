-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
FaceProof/FrontQ/CostRounds.lean: any run of the rounds, refused or accepted, costs at most their errors in a good log with a bad moment.
-/
import FaceProof.FrontQ.CostRun

set_option autoImplicit false
noncomputable section
open scoped Classical ENNReal

namespace FlashProve.Compiler
open VerifiableInference HashCore HashCore.Game

variable {α : Type} {h : Hash} {H : Log} {Name : Type} [DecidableEq Name] {Z : Family Name} {claim : α → Prop}

/-- What a query reads. -/
def openedAll (roots : List (Name × TreeShape × Bytes)) (places : List ℕ) (names : List Name) : _root_.FlashProve.Compiler.Reading (List (List Bytes)) :=
  names.mapM fun name =>
    match roots.lookup name with
    | some (shape, root) => shape.opening root places
    | none => failure

theorem run_query (names : List Name) (places : List ℕ) (marked : Bool) (k : List (List Bytes) → Rounds Name α) (t : Transcript)
    (roots : List (Name × TreeShape × Bytes)) : (Rounds.query names places marked k).run t roots =
      openedAll roots places names >>= fun answers => (do
        let t' ← (if marked then liftM (t.absorb "open" []) else liftM t.flush : _root_.FlashProve.Compiler.Reading Transcript)
        (k answers).run t' roots) := rfl

theorem opened_costs (good : Good Z.X H) {roots : List (Name × TreeShape × Bytes)} (sh : ∀ x ∈ roots, x.2.1.Regular) (places : List ℕ)
    (names : List Name) (file : Bytes) :
    Reading.Costs h H (Family.weight (short (fn h)) Z H) (openedAll roots places names) file 0 := by
  refine Reading.costs_mapM (fun name file => ?_) names file
  cases e : roots.lookup name with
  | none => exact Reading.costs_failure
  | some v =>
    obtain ⟨_, m⟩ := mem_of_lookup e
    exact opening_costs good (fun _ => Family.weight_silent _ Z H) (sh _ m) v.2 places file

/-- A test that was asked, whatever it shows and whether its step was asked or not. -/
theorem test_weight (good : Good Z.X H) {s : Dig} {t : Transcript} {b : ℕ} {k : Rounds Name α} {c : ℕ} {o : List (Name × Oracle)} {e : List ℝ≥0∞}
    (here : Z.At (short (fn h)) H claim s t (.work b k) o e) (flat : t.pending = []) (hc : c < 2 ^ 64)
    (my : (workInput s c, fn h (workInput s c)) ∈ H) : Family.weight (short (fn h)) Z H (workInput s c) ≤ e.headD 0 := by
  obtain ⟨-, r₀, o₀, e₀, pl, empty, -⟩ := here
  obtain ⟨⟨_, reg⟩, adv, aw⟩ := empty flat
  have rd : Spot.Ready ⟨α, claim, k, o, e⟩ Z.bound b := reg
  obtain ⟨Ly, sy⟩ := moment my
  obtain ⟨z, q⟩ := place_at good pl sy (name_work _ _)
  have due : Family.due (short (fn h)) Z Ly s = some b := by rw [Family.due, if_neg z, q]; exact aw
  have born : ∀ v, Family.born (short (fn h)) Z ((workAbsorb s c, v) :: Ly) = some ⟨α, claim, k, o, e⟩ := fun v => by
    rw [Family.born, birth, if_pos (use_workAbsorb _ _), name_workAbsorb, if_neg z, show trace _ _ _ s = _ from q]
    simp only [Option.map_some, Spot.next, site, List.headD_cons, name_workAbsorb, adv, advance]
  have jy : Family.job (short (fn h)) Z ((workInput s c, fn h (workInput s c)) :: Ly) =
      if Asked Ly (workAbsorb s c) then none else some ⟨⟨α, claim, k, o, e⟩, b, .test, e.headD 0⟩ := by
    simp only [Family.job, site, List.headD_cons, List.tail_cons, use_work, name_work, (good.mono sy).2.2, born, due, rd, if_true,
      Option.bind_some, absorbOf_test hc, and_true, ite_not]
  have wy := weight_eq (g := short (fn h)) good sy
  rw [Family.price, jy] at wy
  refine wy.trans ?_
  split
  · exact zero_le
  · simp only [Option.elim, SpotJob.tail, spentAt, add_zero]; exact le_rfl

/-- **The rounds' cost.** -/
theorem run_costs (good : Good Z.X H) (bad : ¬ Z.Clean (short (fn h)) H) (a₀ : α) (r : Rounds Name α) :
    ∀ {t : Transcript} {roots : List (Name × TreeShape × Bytes)} {file : Bytes} {e : List ℝ≥0∞} {s : Dig},
      Logged h H (Reading.asked h (r.run t roots) file) → (∀ x ∈ roots, x.2.1.Regular) →
      Z.At (short (fn h)) H claim s t r (oraclesAt H roots) e →
      Z.Owed (short (fn h)) H claim s t r (oraclesAt H roots) e ((Reading.asked h (r.run t roots) file).map (Family.weight (short (fn h)) Z H)).sum a₀ := by
  have stop : ∀ {r : Rounds Name α} {t : Transcript} {o : List (Name × Oracle)} {e : List ℝ≥0∞} {s : Dig},
      Z.Owed (short (fn h)) H claim s t r o e (([] : List Bytes).map (Family.weight (short (fn h)) Z H)).sum a₀ := fun {r t o e s} =>
    ⟨by
      rw [List.map_nil, List.sum_nil, zero_add]
      split
      exacts [spentAt_le_sum .., zero_le], fun c => absurd c bad⟩
  induction r with
  | accept b => intro t roots file e s _ _ _; exact stop
  | reject => intro t roots file e s _ _ _; exact stop
  | message n k ih =>
    intro t roots file e s lg sh here
    simp only [Rounds.run, Reading.asked_read] at lg ⊢
    split at lg
    swap
    · next no => rw [if_neg no]; exact stop
    next yes =>
    rw [if_pos yes]
    have len : (file.take n).length = n := by simp [yes]
    generalize file.take n = m at *
    obtain ⟨st, r₀, o₀, e₀, pl, empty, full⟩ := here
    by_cases z : n = 0
    · obtain rfl : m = [] := List.length_eq_zero_iff.1 (len.trans z)
      subst z
      rw [List.append_nil] at lg ⊢
      have w := ih [] lg sh (s := s) (e := e) ⟨st, r₀, o₀, e₀, pl, fun p => ⟨(empty p).1.imp fun _ x => x [], (empty p).2⟩,
        fun p => ⟨(full p).1 [], fun τ more x => (full p).2.1 τ more x, (full p).2.2⟩⟩
      exact ⟨w.1, fun c => absurd c bad⟩
    · have ne : t.pending ++ m ≠ [] := fun x => z (by rw [← len, (List.append_eq_nil_iff.1 x).2]; rfl)
      have fd : ∀ more, feed (.message n k) (m ++ more) = feed (k m) more := fun more => by
        rw [feed, List.take_left' len, List.drop_left' len]
      have w := ih m lg sh (s := s) (e := e) ⟨st, r₀, o₀, e₀, pl, fun p => absurd p ne, fun _ => by
        by_cases p : t.pending = []
        · obtain ⟨⟨_, x⟩, y, aw⟩ := empty p
          refine ⟨by simpa [z] using x m, fun τ more u => ?_, by rw [aw, awaits, if_neg z]⟩
          rw [y, advance, if_neg z, u, p, List.nil_append, fd]
        · refine ⟨by simpa [z] using (full p).1 m, fun τ more u => ?_, (full p).2.2⟩
          rw [(full p).2.1 τ (m ++ more) (by rw [u, List.append_assoc]), fd]⟩
      refine ⟨?_, fun c => absurd c bad⟩
      have := w.1
      simpa [ne, spentAt, z] using this
  | oracle nm shape k ih =>
    intro t roots file e s lg sh here
    simp only [Rounds.run, Reading.asked_read] at lg ⊢
    split at lg
    swap
    · next no => rw [if_neg no]; exact stop
    next yes =>
    rw [if_pos yes]
    have len : (file.take 32).length = 32 := by simp [yes]
    generalize file.take 32 = root at *
    rw [Reading.asked_lift] at lg ⊢
    have lf : Logged h H (asks h t.flush) := by
      have := (logged_append.1 lg).1
      unfold Transcript.absorb at this
      rw [asks_bind] at this
      exact (logged_append.1 this).1
    obtain ⟨s', flat, here', back⟩ := flush_spec good here (fun _ => rfl) lf
    obtain ⟨e1, e2⟩ := asks_absorb t "root" root flat
    rw [e1, e2] at lg ⊢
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
    have w := step _ _ (ih lg.2 (List.forall_mem_cons.2 ⟨reg.1, sh⟩) next)
    rw [List.map_append, List.map_append, List.sum_append, List.sum_append, add_assoc]
    exact back _ _ ⟨by simpa [spentAt] using w.1, fun c => absurd c bad⟩
  | coins n k ih =>
    intro t roots file e s lg sh here
    simp only [Rounds.run] at lg ⊢
    rw [Reading.asked_lift, Reading.asked_mapM_lift] at lg ⊢
    simp only [logged_append] at lg
    obtain ⟨s', flat, here', back⟩ := flush_spec good here (fun _ => rfl) lg.1
    rw [List.map_append, List.sum_append]
    refine back _ _ ?_
    generalize t.flush.evaluate h = u at *
    obtain ⟨st, r₀, o₀, e₀, pl, empty, -⟩ := here'
    obtain ⟨⟨_, reg⟩, adv⟩ := empty flat
    obtain ⟨c1, c2⟩ := cells_spec (h := h) s' (List.range n) fun i => Cell.coin (u.counter + i)
    rw [← st] at c1 c2
    rw [c1] at lg ⊢
    have w := ih _ lg.2.2 sh (s := s') (e := e.tail)
      ⟨st, r₀, o₀, e₀, pl, fun _ => ⟨⟨_, reg.2.2 _⟩, adv⟩, fun p => absurd flat p⟩
    rw [List.map_append, List.sum_append, Family.weight_silent _ _ _ c2, zero_add]
    refine ⟨?_, fun c => absurd c bad⟩
    have := w.1
    rw [if_pos flat] at this ⊢
    rw [spentAt, add_comm (e.headD 0), ← add_assoc, ← head_tail_sum e]
    exact add_le_add this le_rfl
  | draw cells k ih =>
    intro t roots file e s lg sh here
    simp only [Rounds.run] at lg ⊢
    rw [Reading.asked_lift, Reading.asked_mapM_lift, Reading.asked_lift] at lg ⊢
    simp only [logged_append] at lg
    obtain ⟨s', flat, here', back⟩ := flush_spec good here (fun _ => rfl) lg.1
    rw [List.map_append, List.sum_append]
    refine back _ _ ?_
    generalize t.flush.evaluate h = u at *
    obtain ⟨_, reg⟩ := (here'.2.choose_spec.choose_spec.choose_spec.2.1 flat).1
    obtain ⟨c1, c2⟩ := cells_spec (h := h) s' cells fun c => c
    rw [← here'.1] at c1 c2
    rw [c1] at lg ⊢
    obtain ⟨s'', next, step⟩ := absorb_spec good here' flat rfl lg.2.2.1 (reg.2.2 (drawn (short (fn h)) s' cells))
      (o' := oraclesAt H roots) fun d L sf => rfl
    have w := step _ _ (ih _ lg.2.2.2 sh next)
    rw [List.map_append, List.sum_append, Family.weight_silent _ _ _ c2, zero_add, List.map_append, List.sum_append]
    refine ⟨?_, fun c => absurd c bad⟩
    rw [if_pos flat, spentAt, ← head_tail_sum e]
    exact add_le_add w.1 le_rfl
  | query names places marked k ih =>
    intro t roots file e s lg sh here
    have once : places.Nodup := by
      obtain ⟨-, _, _, _, -, empty, full⟩ := here
      by_cases p : t.pending = []
      exacts [(empty p).1.choose_spec.1, (full p).1.1]
    rw [run_query, Reading.asked_bind] at lg ⊢
    rw [logged_append] at lg
    rw [List.map_append, List.sum_append, le_antisymm (opened_costs good sh places names file lg.1) bot_le, zero_add]
    cases at_ : Reading.at h (openedAll roots places names) file with
    | none => exact stop
    | some r1 =>
    obtain ⟨found, mid⟩ := r1
    rw [at_] at lg
    simp only [Option.elim_some] at lg ⊢
    have opened : Reading.Does h (openedAll roots places names) file found mid (Reading.asked h (openedAll roots places names) file) := ⟨at_, rfl⟩
    have l1 := lg.1
    unfold openedAll at opened l1
    obtain ⟨-, ans⟩ := mapM_spec (G := fun n => ((oraclesAt H roots).lookup n).bind fun oracle : Oracle =>
        places.mapM fun place => oracle[place]?) (fun n file a rest qs run lg => by
      rw [lookup_oraclesAt]
      cases q : roots.lookup n with
      | none => rw [q] at run; exact (Reading.does_failure.1 run).elim
      | some v =>
        rw [q] at run
        obtain ⟨_, m⟩ := mem_of_lookup q
        exact opening_oracle good (sh _ m) once run lg) _ _ _ _ _ opened l1
    replace ans : answers (oraclesAt H roots) names places = some found := ans
    cases marked with
    | false =>
      simp only [Bool.false_eq_true, if_false] at lg ⊢
      rw [Reading.asked_lift] at lg ⊢
      simp only [logged_append] at lg
      obtain ⟨s', flat, here', back⟩ := flush_spec good here (fun _ => rfl) lg.2.1
      rw [List.map_append, List.sum_append]
      refine back _ _ ?_
      generalize t.flush.evaluate h = u at *
      obtain ⟨st, r₀, o₀, e₀, pl, empty, -⟩ := here'
      obtain ⟨⟨_, reg⟩, adv⟩ := empty flat
      have w := ih _ lg.2.2 sh (s := s') (e := e)
        ⟨st, r₀, o₀, e₀, pl, fun _ => ⟨⟨_, reg.2 found⟩, fun τ => by rw [adv.1, advance, ans]; rfl, by rw [adv.2, awaits, ans]; rfl⟩, fun p => absurd flat p⟩
      refine ⟨?_, fun c => absurd c bad⟩
      have := w.1
      rw [if_pos flat] at this ⊢
      rw [spentAt, ans]
      exact this
    | true =>
      simp only [if_true] at lg ⊢
      rw [Reading.asked_lift] at lg ⊢
      have lf : Logged h H (asks h t.flush) := by
        have := (logged_append.1 lg.2).1
        unfold Transcript.absorb at this
        rw [asks_bind] at this
        exact (logged_append.1 this).1
      obtain ⟨s', flat, here', back⟩ := flush_spec good here (fun _ => rfl) lf
      obtain ⟨e1, e2⟩ := asks_absorb t "open" [] flat
      rw [e1, e2] at lg ⊢
      simp only [logged_append] at lg
      obtain ⟨_, reg⟩ := (here'.2.choose_spec.choose_spec.choose_spec.2.1 flat).1
      obtain ⟨s'', next, step⟩ := absorb_spec good here' flat (by rw [awaits, ans]; rfl) lg.2.1.2 (reg.2 found) (o' := oraclesAt H roots) fun d L sf => by
        rw [advance, ans]; rfl
      have w := step _ _ (ih _ lg.2.2 sh next)
      rw [List.map_append, List.map_append, List.sum_append, List.sum_append, add_assoc]
      exact back _ _ ⟨by rw [if_pos flat, spentAt, ans]; simpa using w.1, fun c => absurd c bad⟩
  | work b k ih =>
    intro t roots file e s lg sh here
    simp only [Rounds.run] at lg ⊢
    rw [Reading.asked_lift] at lg ⊢
    simp only [logged_append] at lg
    obtain ⟨s', flat, here', back⟩ := flush_spec good here (fun _ => rfl) lg.1
    rw [List.map_append, List.sum_append]
    refine back _ _ ?_
    generalize t.flush.evaluate h = u at *
    obtain ⟨-, lg⟩ := lg
    rw [Reading.asked_read] at lg ⊢
    split at lg
    swap
    · next no => rw [if_neg no]; exact stop
    next yes =>
    rw [if_pos yes]
    have len : (file.take 8).length = 8 := by simp [yes]
    generalize file.take 8 = m at *
    rw [Reading.asked_lift, Reading.asked_guard] at lg ⊢
    have em : m = le 8 (ofLE m) := by rw [← len, le_ofLE_self]
    have hc : ofLE m < 2 ^ 64 := by have := ofLE_lt m; rw [len] at this; omega
    generalize ofLE m = v at em hc
    subst em
    have ey : tagged 44 (u.state ++ le 8 v) = workInput s' v := by rw [here'.1]; rfl
    rw [ey, asks_hash, evaluate_hash'] at lg ⊢
    rw [logged_append] at lg
    have my := lg.1 _ List.mem_cons_self
    rw [List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    obtain ⟨_, reg⟩ := (here'.2.choose_spec.choose_spec.choose_spec.2.1 flat).1
    split at lg
    swap
    · next no =>
      rw [if_neg no, List.map_nil, List.sum_nil, add_zero]
      refine ⟨?_, fun c => absurd c bad⟩
      rw [if_pos flat]
      simp only [spentAt, add_zero]
      refine (test_weight good here' flat hc my).trans ?_
      rw [← head_tail_sum e]
      exact le_add_self
    next ps =>
    rw [if_pos ps]
    have ex : u.absorb "c" (le 8 v) = chain s'.bytes "c" (le 8 v) := by
      unfold Transcript.absorb Transcript.flush
      rw [if_pos flat, ← here'.1]; rfl
    have ex' : chainIn s'.bytes "c" (le 8 v) = workAbsorb s' v := rfl
    rw [Reading.asked_lift, ex, evaluate_chain, asks_chain, ex'] at lg ⊢
    rw [logged_append] at lg
    replace ps := ps.2
    rw [number_eq, Dig.bytes, le_ofLE (by simpa using (fn h (workInput s' v)).isLt)] at ps
    replace ps : passes b (fn h (workInput s' v)) = true := by unfold passes; rw [ps]; rfl
    obtain ⟨nx, wt, -⟩ := work_spec (g := short (fn h)) (fun _ => short_eq) good here' flat hc (lg.2.1 _ List.mem_cons_self) my ps
    have w := ih lg.2.2 sh nx
    refine ⟨?_, fun c => absurd c bad⟩
    have := w.1
    rw [if_pos rfl, spent_toss reg.2.1] at this
    rw [if_pos flat]
    simp only [spentAt, List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, ← add_assoc]
    exact (add_le_add wt le_rfl).trans ((add_comm _ _).le.trans this)

end FlashProve.Compiler
