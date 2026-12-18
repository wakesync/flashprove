-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/VisitWalk.lean: a chain of transcript steps costs a family at most the errors at its first step, whichever verifier walks it. After FaceProof/FrontQ/CostRounds of the library. -/
import KL.AnySide
import KL.StringFamily
noncomputable section
namespace KL.Visit
open FlashProve FlashProve.Compiler VerifiableInference HashCore HashCore.Game
open scoped Classical ENNReal
local notation "Bytes" => Compiler.Bytes
variable {N M α β : Type} [DecidableEq N] [DecidableEq M] {g : Game.Fn} {s d : Dig} {h : Hash} {H L : Game.Log} {Z : Family N} {x : Bytes}
theorem advance_errors (τ τ') {o} (r : Rounds N α) : ∀ e c, spentAt g s o r e c + (advance g s τ r o e c).2.2.sum ≤ e.sum ∧ (advance g s τ r o e c).2.2 = (advance g s τ' r o e c).2.2 ∧
    (awaits g s o r c ≠ none → advance g s τ r o e c = advance g s τ' r o e c) := by
  induction r with
  | message n k ih => intro e c; unfold spentAt advance awaits; split; exacts [ih .., ⟨(zero_add _).le, rfl, (absurd rfl ·)⟩]
  | coins n k ih => exact fun e c => ⟨by rw [spentAt, advance, add_assoc, ← head_tail_sum e, add_comm]; exact add_le_add (ih ..).1 le_rfl, (ih ..).2⟩
  | draw => exact fun e c => ⟨by rw [spentAt, advance, add_comm, head_tail_sum], rfl, fun _ => rfl⟩
  | query _ _ marked k ih =>
    intro e c; unfold spentAt advance awaits; split
    · cases marked; exacts [ih .., ⟨(zero_add _).le, rfl, fun _ => rfl⟩]
    · exact ⟨(zero_add _).le, rfl, fun _ => rfl⟩
  | oracle => exact fun e c => ⟨(zero_add _).le, rfl, (absurd rfl ·)⟩
  | _ => exact fun e c => ⟨(zero_add _).le, rfl, fun _ => rfl⟩
/-- The errors that are left behind the tosses from the state. -/
def left (Z : Family N) (g : Game.Fn) (H : Game.Log) (s : Dig) : ℝ≥0∞ := (Z.place g H s).elim 0 fun p => (advance g s [] p.rounds p.oracles p.errors 0).2.2.sum
variable (good : Game.Good Z.X H)
include good
theorem place_eq (sf : (x, d) :: L <:+ H) : Z.place g H d = Z.born g ((x, d) :: L) ∧ Z.place g L (name x) = Z.place g H (name x) ∧ d ≠ 0 := by
  refine ⟨Option.ext fun p => ⟨fun e => ?_, good.trace sf⟩, Option.ext fun p => ⟨(trace_mono · ((List.suffix_cons ..).trans sf)), fun e => (place_at good e sf rfl).2⟩,
    fun z => (good.mono sf).2.1 (Finset.mem_union_right _ (z ▸ zero_seen _))⟩
  obtain ⟨y, t, q, b⟩ := trace_some e
  obtain rfl := good.inj (q.subset List.mem_cons_self) (sf.subset List.mem_cons_self)
  exact moment_unique good q sf ▸ b
theorem born_left (sf : (x, d) :: L <:+ H) (u : use x = 2) {extra B} (k : ∀ p ∈ Z.born g ((x, d) :: L), p.errors.sum ≤ B ∧ (extra = 0 ∨
    extra ≤ p.errors.headD 0 ∧ Asked L (testOf x) ∧ ∃ b ∈ Z.due g L (name x), p.Ready Z.bound b)) (none : extra ≤ B) : extra + Z.weight g H x + left Z g H d ≤ B := by
  refine le_trans (add_le_add (add_le_add le_rfl (weight_eq good sf)) le_rfl) ?_
  rw [left, (place_eq good sf).1, Family.price]
  simp only [Family.job, site, List.headD_cons, List.tail_cons, u, good.mono sf, if_true, Nat.reduceEqDiff, if_false]
  revert k; cases Z.born g ((x, d) :: L) with
  | none => exact fun _ => by simpa using none
  | some p =>
    intro k; obtain ⟨le, k⟩ := k p rfl
    refine le_trans (add_le_add ?_ le_rfl) ((advance_errors [] [] p.rounds p.errors 0).1.trans le)
    obtain rfl | ⟨k, a, b, m, r⟩ := k
    · rw [zero_add, Option.bind_some]; split <;> split
      · exact (zero_add _).le
      · exact zero_le
      · rename_i r; rw [spent_toss r.2.1]; refine add_le_add ?_ le_rfl; dsimp only; split; exacts [zero_le, le_rfl]
      · exact zero_le
    · rw [show _ = some b from m]; simp only [Option.bind_some, r, a, if_true, Option.elim, zero_add]
      rw [spent_toss r.2.1]; exact add_le_add k le_rfl
theorem born_next {y v} (sf : (x, d) :: L <:+ H) (n : name x = s) (z : s ≠ 0) (u : use y = 2) (n' : name y = s) :
    Z.born g ((y, v) :: L) = (Z.place g H s).map (Spot.next g ((y, v) :: L)) ∧ ∀ p ∈ Z.born g ((y, v) :: L), p.errors.sum ≤ left Z g H s := by
  have e : Z.born g ((y, v) :: L) = (Z.place g H s).map (Spot.next g ((y, v) :: L)) := by
    rw [Family.born, birth, if_pos u, n', if_neg z, ← n, ← (place_eq good sf).2.1]; rfl
  refine ⟨e, fun p m => ?_⟩
  obtain ⟨q, a, rfl⟩ := Option.map_eq_some_iff.1 (e.symm.trans m)
  rw [left, a]; exact (congrArg List.sum (by simp only [Spot.next, site, List.headD_cons, n']; exact (advance_errors ..).2.1)).le
theorem step_left (m : (x, d) ∈ H) (u : use x = 2) (n : name x = s) (z : s ≠ 0) : Z.weight g H x + left Z g H d ≤ left Z g H s ∧ d ≠ 0 := by
  obtain ⟨L, sf⟩ := moment m
  exact ⟨by simpa using born_left good sf u (extra := 0) (fun p k => ⟨(born_next good sf n z u n).2 p k, .inl rfl⟩) zero_le, (place_eq (g := g) good sf).2.2⟩
theorem work_left {c v} (hc : c < 2 ^ 64) (my : (workInput s c, v) ∈ H) (z : s ≠ 0) : Z.weight g H (workInput s c) ≤ left Z g H s ∧
    ∀ d, (workAbsorb s c, d) ∈ H → Z.weight g H (workInput s c) + Z.weight g H (workAbsorb s c) + left Z g H d ≤ left Z g H s := by
  obtain ⟨Ly, sy⟩ := moment my
  have b := born_next (g := g) (v := 0) good sy (name_work ..) z (use_workAbsorb s c) (name_workAbsorb ..)
  have k : Z.weight g H (workInput s c) = 0 ∨ ¬ Asked Ly (workAbsorb s c) ∧ ∃ n ∈ Z.due g Ly s, ∃ p ∈ Z.born g ((workAbsorb s c, 0) :: Ly), p.Ready Z.bound n ∧ Z.weight g H (workInput s c) ≤ p.errors.headD 0 := by
    have wy := weight_eq (g := g) good sy
    rw [Family.price] at wy
    cases e : Z.job g ((workInput s c, v) :: Ly) with
    | none => rw [e] at wy; exact .inl (le_antisymm wy zero_le)
    | some j =>
      rw [e] at wy
      simp only [Family.job, site, List.headD_cons, List.tail_cons, use_work, name_work, if_true, absorbOf_test hc, Option.ite_none_right_eq_some, Option.bind_eq_some_iff, Option.some.injEq] at e
      obtain ⟨a, n, m, p, q, r, rfl⟩ := e
      exact .inr ⟨a.1, n, m, p, q, r, wy.trans (add_zero _).le⟩
  have one : Z.weight g H (workInput s c) ≤ left Z g H s := k.elim (·.le.trans zero_le) fun ⟨_, _, _, p, q, _, le⟩ => le.trans (le_add_self.trans ((head_tail_sum _).le.trans (b.2 p q)))
  refine ⟨one, fun d mx => ?_⟩
  obtain ⟨Lx, sx⟩ := moment mx
  have b' := born_next (g := g) (v := d) good sx (name_workAbsorb ..) z (use_workAbsorb s c) (name_workAbsorb ..)
  refine born_left good sx (use_workAbsorb ..) (fun p m => ⟨b'.2 p m, k.imp_right fun ⟨no, n, due, p', m', r, le⟩ => ?_⟩) one
  have e := (place_eq (g := g) good sy).2.1; have e' := (place_eq (g := g) good sx).2.1
  rw [name_work] at e; rw [name_workAbsorb] at e' ⊢
  rw [Family.due, if_neg z, e] at due; rw [Family.due, if_neg z, e', testOf_absorb hc]
  obtain ⟨q, a, w⟩ := Option.bind_eq_some_iff.1 due
  rw [b.1, a] at m'; rw [b'.1, a] at m
  obtain rfl : p' = p := by
    cases m; cases m'
    simp only [Spot.next, site, List.headD_cons, name_workAbsorb, (advance_errors ((workAbsorb s c, 0) :: Ly) ((workAbsorb s c, d) :: Lx) q.rounds q.errors 0).2.2 (w.trans_ne nofun)]
  refine ⟨le, ?_, n, due, r⟩
  obtain y | y := List.suffix_or_suffix_of_suffix sx sy <;> obtain y | y := List.suffix_cons_iff.1 y
  · have := congrArg use (Prod.mk.inj (List.cons.inj y).1).1; simp at this
  · exact (no ⟨_, y.subset List.mem_cons_self⟩).elim
  · have := congrArg use (Prod.mk.inj (List.cons.inj y).1).1; simp at this
  · exact ⟨_, y.subset List.mem_cons_self⟩
local notation "W" => Family.weight g Z H
theorem chain_left {label data file} {f : Transcript → Reading β} (z : s ≠ 0) (k : ∀ d : Dig, d ≠ 0 → Reading.Costs h H W (f { state := d.bytes }) file (left Z g H d)) :
    Reading.Costs h H W (liftM (chain s.bytes label data) >>= f) file (left Z g H s) := fun lg => by
  rw [Reading.asked_lift, evaluate_chain, asks_chain] at lg ⊢
  have a := step_left (g := g) good (lg _ List.mem_cons_self) (use_chainIn ..) (name_chainIn ..) z
  exact (add_le_add le_rfl (k _ a.2 (logged_append.1 lg).2)).trans a.1
theorem flush_left {t : Transcript} {file} {f : Transcript → Reading β} (e : t.state = s.bytes) (z : s ≠ 0)
    (k : ∀ (d : Dig) u, u.state = d.bytes → d ≠ 0 → u.pending = [] → Reading.Costs h H W (f u) file (left Z g H d)) : Reading.Costs h H W (liftM t.flush >>= f) file (left Z g H s) := by
  unfold Transcript.flush; split
  · exact k s t e z ‹_›
  · rw [e]; exact chain_left good z fun d n => k d _ rfl n rfl
theorem absorb_left {t : Transcript} {label data file} {f : Transcript → Reading β} (e : t.state = s.bytes) (z : s ≠ 0)
    (k : ∀ d : Dig, d ≠ 0 → Reading.Costs h H W (f { state := d.bytes }) file (left Z g H d)) : Reading.Costs h H W (liftM (t.absorb label data) >>= f) file (left Z g H s) := by
  have := flush_left (h := h) (file := file) (f := fun u => liftM (chain u.state label data) >>= f) good e z fun d u e n _ => e ▸ chain_left good n k
  unfold Reading.Costs at this ⊢
  rwa [Reading.asked_lift, Reading.asked_lift, ← List.append_assoc, ← asks_bind h t.flush fun u => chain u.state label data, ← evaluate_bind h t.flush fun u => chain u.state label data, ← Reading.asked_lift] at this
theorem run_left (r : Rounds M α) : ∀ {t : Transcript} {roots file s}, r.RegularTrees → (∀ x ∈ roots, x.2.1.Regular) → t.state = s.bytes → s ≠ 0 → Reading.Costs h H W (r.run t roots) file (left Z g H s) := by
  have quiet : ∀ qs, Silent qs → (qs.map W).sum = 0 := fun _ => Family.weight_silent _ _ H
  have cells {ι : Type} {l : List ι} {c : ι → Cell} {d : Dig} {f : List Bytes → Reading α} {file B} (k : ∀ v, Reading.Costs h H W (f v) file B) :
      Reading.Costs h H W ((l.mapM fun i => (liftM ((c i).value d.bytes) : Reading Bytes)) >>= f) file B := fun lg => by
    rw [Reading.asked_mapM_lift] at lg ⊢
    rw [List.map_append, List.sum_append, quiet _ (cells_spec d l c).2, zero_add]; exact k _ (logged_append.1 lg).2
  induction r with
  | accept => exact fun _ _ _ _ => Reading.costs_pure
  | reject => exact fun _ _ _ _ => Reading.costs_failure
  | message _ _ ih => exact fun r sh e z => Reading.costs_read fun m _ _ _ => ih m (r m) sh e z
  | oracle _ _ _ ih => exact fun r sh e z => Reading.costs_read fun m _ _ _ => absorb_left good e z fun d n => ih r.2 (List.forall_mem_cons.2 ⟨r.1, sh⟩) rfl n
  | coins _ _ ih => exact fun r sh e z => flush_left good e z fun d u e n _ => by rw [e]; exact cells fun v => ih v (r v) sh rfl n
  | draw _ _ ih => exact fun r sh e z => flush_left good e z fun d u e n _ => by rw [e]; exact cells (c := id) fun v => absorb_left good e n fun d n => ih v (r v) sh rfl n
  | query names places marked k ih =>
    intro t roots file s r sh e z
    rw [run_query, ← zero_add (left ..)]
    refine Reading.costs_bind (Reading.costs_mapM (fun name file => ?_) names file) fun v _ _ _ => ?_
    · cases e : roots.lookup name with
      | none => exact Reading.costs_failure
      | some v => exact let ⟨_, m⟩ := Compiler.mem_of_lookup e; opening_costs good quiet (sh _ m) v.2 places file
    · cases marked; exacts [flush_left good e z fun d u e n _ => ih v (r v) sh e n, absorb_left good e z fun d n => ih v (r v) sh rfl n]
  | work b k ih =>
    intro t roots file s r sh e z
    refine flush_left good e z fun d u e n flat => Reading.costs_read fun m _ len _ lg => ?_
    rw [Reading.asked_lift, Reading.asked_guard] at lg ⊢
    have em : m = le 8 (ofLE m) := by rw [← len, Compiler.le_ofLE_self]
    have hc : ofLE m < 2 ^ 64 := by have := Game.ofLE_lt m; rw [len] at this; omega
    generalize ofLE m = v at em hc
    subst em
    rw [show tagged 44 (u.state ++ le 8 v) = workInput d v by rw [e]; rfl, asks_hash] at lg ⊢
    have w := work_left (g := g) good hc (lg _ List.mem_cons_self) n
    split; swap; · simpa using w.1
    rw [if_pos ‹_›] at lg
    rw [Reading.asked_lift, show u.absorb "c" (le 8 v) = chain d.bytes "c" (le 8 v) by unfold Transcript.absorb Transcript.flush; rw [if_pos flat, ← e]; rfl, evaluate_chain, asks_chain] at lg ⊢
    have m := lg _ (List.mem_cons_of_mem _ List.mem_cons_self)
    have := ih r sh rfl (step_left (g := g) good m (use_chainIn ..) (name_chainIn ..) n).2 (logged_append.1 (logged_append.1 lg).2).2
    exact le_trans (add_assoc ..).ge ((add_le_add le_rfl this).trans (w.2 _ m))
omit good
/-- By its label, a first step starts at most these errors. -/
def Caps (Z : Family N) (g : Game.Fn) (T : String → ℝ≥0∞) : Prop := ∀ label statement d L, (Z.start g ((firstInput label statement, d) :: L)).errors.sum ≤ T label
structure Book where
  N : Type
  [names : DecidableEq N]
  Z : Family N
  T : String → ℝ≥0∞
  caps : ∀ g, Caps Z g T
attribute [instance] Book.names
def Walks (labels : List String) (c : Check α) : Prop := ∀ (b : Book) g h H, Game.Good b.Z.X H → Check.Costs h H (b.Z.weight g H) c (labels.map b.T).sum
variable {T : String → ℝ≥0∞} (caps : Caps Z g T)
include good caps
theorem start_left {r : Rounds M α} (trees : r.RegularTrees) {roots} (sh : ∀ x ∈ roots, x.2.1.Regular) (label statement file) : Reading.Costs h H W (r.start label statement roots) file (T label) := fun lg => by
  unfold Rounds.start at lg ⊢
  rw [Reading.asked_lift, evaluate_chain, asks_chain] at lg ⊢
  obtain ⟨L, sf⟩ := moment (lg _ List.mem_cons_self)
  refine (add_le_add (zero_add _).ge (run_left good r trees sh rfl (place_eq (g := g) good sf).2.2 (logged_append.1 lg).2)).trans (born_left good sf (use_chainIn ..) (fun p m => ⟨?_, .inl rfl⟩) zero_le)
  rw [Family.born, birth, if_pos (use_chainIn ..), if_pos (by rw [zero_bytes]; exact name_chainIn ..)] at m
  cases m; exact caps ..
variable {S : Type} {part : Committed M S}
theorem unseal_left (root file) : Reading.Costs h H W (part.unseal root) file (T part.sampleLabel) := by
  unfold Committed.unseal
  refine (Reading.costs_bind (B := 0) (fun _ => le_rfl) fun a mid _ d => ?_).mono (zero_add _).le
  refine (Reading.costs_bind (opening_costs good (fun _ => Family.weight_silent _ _ H) (seal_regular part) _ _ _) fun found _ _ d => ?_).mono (zero_add _).le
  refine (Reading.costs_lift (B' := 0) (fun lg => ?_) fun _ => ?_).mono (add_zero _).le
  swap; · exact Reading.costs_guard fun _ _ => show (([] : List Bytes).map _).sum ≤ 0 from le_rfl
  generalize List.take 32 _ = tree at lg ⊢
  have e : Reading.asked h ((sampling M).start part.sampleLabel (tree ++ part.sampleFrame) []) [] = Compiler.asks h (part.point tree) := (does_sampling (part := part) tree []).2
  rw [← e] at lg ⊢; exact start_left good caps (r := sampling M) (fun _ => trivial) (List.forall_mem_nil _) _ _ _ lg
variable (trees : part.RegularTrees)
include trees
theorem proof_left {s o statement root file} {f : Bytes → Reading β} (last : ∀ v file, Reading.Costs h H W (f v) file 0) : Reading.Costs h H W (part.unseal root >>= fun a =>
    (part.rounds s o).start part.label statement [(part.anchor.1, part.anchor.2, a), (part.sealName, part.sealShape, root)] >>= f) file (T part.sampleLabel + T part.label) :=
  Reading.costs_bind (unseal_left good caps _ _) fun _ _ _ _ => Reading.costs_last (start_left good caps (trees.2.2 ..) (by simpa [seal_regular] using trees.1) _ _ _) fun _ _ _ => last _ _
theorem first_left (s c file) : Check.Costs h H W (part.first s c file none) (T part.sampleLabel + T part.label) := by
  have quiet : ∀ qs, Silent qs → (qs.map W).sum = 0 := fun _ => Family.weight_silent _ _ H
  refine Check.costs_whole (Reading.costs_read fun _ _ _ _ => Reading.costs_read fun _ _ _ _ => Reading.costs_read fun _ _ _ _ => Reading.costs_read fun _ _ _ _ =>
    Reading.costs_silent quiet (silent_commitment _) fun _ => Reading.costs_guard fun _ => Reading.costs_silent quiet (silent_fileHashes part) fun _ => ?_)
  simp only [if_true]
  exact Reading.costs_last (proof_left good caps trees fun _ _ => Reading.costs_hush (HushR.guard' _) quiet) fun _ _ _ => Reading.costs_pure
theorem side_left {link : LinkProof M} (trees' : (part.via link).RegularTrees) (s c setup later names) : let A := T part.sampleLabel + T part.label
    Check.Costs h H W (part.resolve link s c setup none later none) (if later.isSome then A + (T part.sampleLabel + T link.label) else 0) ∧
    ∀ {f kept q} s', Check.Does h (part.resolve link s c setup none later none) (f, kept) q → Check.Costs h H W (part.check s' c f names kept) (if later.isSome then 0 else A) := by
  have quiet : ∀ qs, Silent qs → (qs.map W).sum = 0 := fun _ => Family.weight_silent _ _ H
  unfold Committed.resolve
  refine ⟨guard_costs ?_, fun {f kept q} s r => ?_⟩
  · cases later; · exact fun _ => le_rfl
    exact guard_costs (Check.costs_bind (first_left good caps trees _ _ _) fun _ _ _ => Check.costs_last (first_left good caps trees' _ _ _) fun _ _ => Check.costs_silent quiet (silent_keep _) fun _ => le_rfl)
  obtain ⟨_, _, _, -, r, -⟩ := Check.does_bind.1 r
  cases later
  · obtain ⟨-, rfl⟩ := Prod.mk.inj (Check.does_pure.1 r).1
    exact Check.costs_last (first_left good caps trees s c f) fun r _ => second_costs quiet c names r
  · simp only [Check.does_bind, Check.does_pure, Prod.mk.injEq] at r
    obtain ⟨_, _, _, -, ⟨_, _, _, -, ⟨_, _, _, -, ⟨_, _, _, -, ⟨⟨-, rfl⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := r
    exact kept_costs quiet s c f names _
omit good caps trees
theorem walks_first (trees : part.RegularTrees) (s c file) : Walks [part.sampleLabel, part.label] (part.first s c file none) := fun b _ _ _ good => by simpa using first_left good (b.caps _) trees s c file
end KL.Visit
