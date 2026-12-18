-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/JointShow.lean: copies on common masters that are opened to a program which makes more files. After KL/StarShow. -/
import KL.JointWide
import KL.JointAhead
import KL.JointTame
set_option autoImplicit false
set_option linter.ambiguousOpen false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
noncomputable section
open scoped ENNReal Classical
namespace FlashProve.Compiler
open VerifiableInference Ride Counted Star Kits Joint Function
open RandomizedOracleAlgorithm (each)
attribute [-simp] evaluate_hash
local notation "DA" => DeterministicOracleAlgorithm
local notation "RA" => RandomizedOracleAlgorithm
variable {Report Tail X : Type} {h : Hash}
namespace Kits.Life
variable (A : Life Report Tail) (lists : Bool → List (List ℕ)) (all : ℕ → Bool → List (List ℕ)) (extra j k : ℕ)
def opened (f : ProofFiles) (c : Bool) (l : List ℕ) : Bytes := (((Node.asked lists).zip ((decode (α := (Bytes × Bytes) × Bytes × Bytes) (f.batch.drop 66)).getD ((default, default), [])).2).lookup (c, l)).elim [] Step.bytes
/-- Reads the file of a further mode. -/
def read (c : Commitment) (f : ProofFiles) : DA Seen := do
  let a ← statementOf A.lengths.1 c f.weights f.names
  let b ← statementOf A.lengths.2 f.safeguardCommitment f.safeguardWeights f.safeguardNames
  let r := (decode (f.batch.drop 66)).getD ((default, default), [])
  pure (← drawString A.pieces, fun c => ⟨bif c then b else a, bif c then r.1.2 else r.1.1, [], opened lists f c⟩)
/-- The places in runs of this length. -/
def runs (opens j : ℕ) (c : Bool) : List (List ℕ) := (((lists c).flatten.dedup.drop (j * opens)).take opens).map ([·])
/-- Reads all files. -/
def gather (c : Commitment) (f : ℕ → ProofFiles) : DA Seen := do
  let s ← A.read (all 0) c (f 0)
  let one g p := let j := Classical.epsilon fun j => j < extra ∧ [p] ∈ all j g; opened (all j) (f j) g [p]
  pure (if extra = 0 then default else (s.1, fun g => { s.2 g with tree := ⟨[], fun l => if l ∈ lists g then gathered (A.part g).copy.2 (one g) l else []⟩ }))
theorem runs_facts (opens c) : (∀ j, (runs lists opens j c).flatten ⊆ (lists c).flatten ∧ (runs lists opens j c).length ≤ opens ∧ (runs lists opens j c).flatten.toFinset.card ≤ opens) ∧
    ((lists c).flatten.toFinset.card ≤ extra * opens → ∀ p ∈ (lists c).flatten, ∃ j < extra, [p] ∈ runs lists opens j c) := by
  have flat (l : List ℕ) : (l.map ([·])).flatten = l := by induction l <;> simp [*]
  simp only [runs, flat, List.length_map]
  refine ⟨fun j => ⟨fun _ m => List.mem_dedup.1 (List.mem_of_mem_drop (List.mem_of_mem_take m)), List.length_take_le .., (List.toFinset_card_le _).trans (List.length_take_le ..)⟩, fun few p m => ?_⟩
  obtain ⟨i, lt, rfl⟩ := List.getElem_of_mem (List.mem_dedup.2 m)
  rw [List.card_toFinset] at few
  have pos : 0 < opens := Nat.pos_of_ne_zero (by rintro rfl; omega)
  refine ⟨i / opens, (Nat.div_lt_iff_lt_mul pos).2 (lt.trans_le few), List.mem_map_of_mem (List.mem_of_getElem? (i := i % opens) ?_)⟩
  rw [List.getElem?_take_of_lt (Nat.mod_lt _ pos), List.getElem?_drop, Nat.div_add_mod', List.getElem?_eq_getElem lt]
def display (kept : Kept) (x r t y retry) := writeOn ((A.wide all extra).protocol (.inr j)) A.lengths kept.2 kept.1 ((A.wide all extra).honest.strategy (.inr j) x r t []) [y] retry
/-- The file shows the copies. -/
def Shows (h : Hash) (kept : Kept) (f : (Ride.Linked Unit Unit).BatchFile) : Prop := ∃ x r t y retry client, fileIn f = { ((A.display all extra j kept x r t y retry).evaluate h).1 with client }
def wider (d : Draft (Σ m, (A.Q m).Outcome)) : Draft (Σ m, (A.batchOf m).Outcome) := { d with outcome := ⟨.inl d.outcome.1, d.outcome.2⟩ }
variable {A lists all extra j k}
theorem allows {α β : Type} {b t} {m : α} {m' : β} (no : Served.link ∉ t) : LinkBudget.Allows ⟨0, b + k⟩ (.replicate k .batch ++ t) (some m') ↔ LinkBudget.Allows ⟨0, b⟩ t (some m) := by
  have u {l : List Served} (no : Served.link ∉ l) : l.reverse.takeWhile (· ≠ .link) = l.reverse := List.takeWhile_eq_self_iff.2 fun a u => decide_eq_true fun e => no (e ▸ List.mem_reverse.1 u)
  simp only [LinkBudget.Allows, u no, u (l := .replicate k .batch ++ t) (by simpa using no)]; simp
theorem at_succ (t j) : batchAt (.batch :: t) (j + 1) = (batchAt t j).map (· + 1) := by simp only [batchAt, List.getElem?_cons_succ]; split <;> simp
theorem at_more (t j) : ∀ k, batchAt (.replicate k .batch ++ t) (j + k) = (batchAt t j).map (· + k)
  | 0 => by simp
  | k + 1 => (at_succ ..).trans ((congrArg _ (at_more t j k)).trans (Option.map_map ..))
theorem behind {α : Type} {e a : List α} (long : e.length = k) (i) : (e ++ a)[i + k]? = a[i]? ∧ ∀ x, (e ++ a).set (i + k) x = e ++ a.set i x := by
  subst long; exact ⟨by simp [List.getElem?_append_right], fun _ => by simp [List.set_append_right]⟩
variable (k) {x y y'}
def Serves (σ : (A.service x y).State) (σ' : ((A.wide all extra).service x y').State) : Prop := .link ∉ σ.2.1 ∧ ∃ e : List _, e.length = k ∧ σ' = (σ.1, .replicate k .batch ++ σ.2.1, σ.2.2.1, σ.2.2.2.1, e ++ σ.2.2.2.2)
def Drafts (σ' : ((A.wide all extra).program y').State) (σ : (A.program y).State) : Prop := .link ∉ σ.2.2.1 ∧ ∃ e : List _, e.length = k ∧ σ' = (σ.1, σ.2.1, .replicate k .batch ++ σ.2.2.1, σ.2.2.2.1, e ++ σ.2.2.2.2.map (Prod.map A.wider id))
variable {k}
theorem serves_batch (full : extra = k) (σ σ' m r) (u : Serves k σ σ') : Lift (((A.service x y).batch σ m r).run h) ((((A.wide all extra).service x y').batch σ' (m.map .inl) r).run h) (fun c y y' => y.1 = y'.1 ∧ y.2.1 = y'.2.1 ∧ Serves k y.2.2 y'.2.2 ∧ c = 0) 0 := by
  obtain ⟨_, t, _, _, _⟩ := σ; obtain ⟨no, e, long, rfl⟩ := u
  subst full
  have more {s} (u : s ≠ .link) : Served.link ∉ t ++ [s] := by simpa [u.symm] using no
  obtain _ | m := m; · exact .pure ⟨rfl, rfl, ⟨more nofun, e, long, by simp only [List.append_assoc]; rfl⟩, rfl⟩
  simp only [service, Option.map]
  by_cases yes : A.node.budget.Allows t (some m); swap
  · rw [if_neg yes, if_neg (mt (allows no).1 yes)]; exact .pure ⟨rfl, rfl, ⟨more nofun, e, long, by simp only [List.append_assoc]; rfl⟩, rfl⟩
  rw [if_pos yes, if_pos ((allows no).2 yes)]
  exact .of (Ride.run_bind ..) (Ride.run_bind ..) (.both fun _ _ => .of (step_map ..) (step_map ..) (.pure ⟨rfl, rfl, ⟨more nofun, e, long, by simp only [List.append_assoc]; rfl⟩, rfl⟩))
theorem serves_part (σ σ' t a) (u : Serves k σ σ') : Lift (((A.service x y).part σ t a).run h) ((((A.wide all extra).service x y').part σ' (t + k) a).run h) (fun c y y' => y.1 = y'.1 ∧ Serves k y.2 y'.2 ∧ c = 0) 0 := by
  obtain ⟨no, e, long, rfl⟩ := u
  simp only [service, Node.part_eq]
  refine .pure ⟨?_, ⟨no, e, long, rfl⟩, rfl⟩
  simp only [Ride.look, at_more]; cases batchAt σ.2.1 t; exacts [rfl, (behind long _).1.symm]
theorem drafts_batch (full : extra = k) (σ' σ m r a) (u : Drafts k σ' σ) : Lift ((((A.wide all extra).program y').batch σ' (m.map .inl) r a).run h) (((A.program y).batch σ m r a).run h) (fun c y y' => y.1 = y'.1 ∧ y.2.1 = y'.2.1 ∧ Drafts k y.2.2 y'.2.2 ∧ c = 0) 0 := by
  obtain ⟨kept, _, t, ρ, _⟩ := σ; obtain ⟨no, e, long, rfl⟩ := u
  subst full
  have more {s} (u : s ≠ .link) : Served.link ∉ t ++ [s] := by simpa [u.symm] using no
  obtain _ | m := m; · exact .pure ⟨rfl, rfl, ⟨more nofun, e, long, by simp only [List.append_assoc]; rfl⟩, rfl⟩
  obtain _ | a := a; · exact .pure ⟨rfl, rfl, ⟨more nofun, e, long, by simp only [List.append_assoc]; rfl⟩, rfl⟩
  simp only [program, Option.map]
  by_cases yes : A.node.budget.Allows t (some m); swap
  · rw [if_neg yes, if_neg (mt (allows no).1 yes)]; exact .pure ⟨rfl, rfl, ⟨more nofun, e, long, by simp only [List.append_assoc]; rfl⟩, rfl⟩
  have draft : ((A.wide all extra).draft kept ρ.2 (.inl m)).run h = ((A.draft kept ρ.2 m).run h).map A.wider := by
    rw [← Ride.run_map]; simp only [Life.draft, Ride.assoc]; rfl
  rw [if_pos yes, if_pos ((allows no).2 yes)]
  exact .of ((Ride.run_map ..).trans ((congrArg _ draft).trans (PMF.map_comp ..))) (Ride.run_map ..) (.maps fun _ _ => ⟨rfl, rfl, ⟨more nofun, e, long, by simp only [List.map_append, List.append_assoc]; rfl⟩, rfl⟩)
theorem drafts_part (σ' σ t a b) (u : Drafts k σ' σ) : Lift ((((A.wide all extra).program y').part σ' (t + k) a b).run h) (((A.program y).part σ t a b).run h) (fun c y y' => y.1 = y'.1 ∧ Drafts k y.2 y'.2 ∧ c = 0) 0 := by
  obtain ⟨_, _, l, _, d⟩ := σ; obtain ⟨no, e, long, rfl⟩ := u
  simp only [program, Node.program, Node.bitCheck, at_more]
  obtain _ | j := batchAt l t; · exact .pure ⟨rfl, ⟨no, e, long, rfl⟩, rfl⟩
  obtain _ | b := b; · exact .pure ⟨rfl, ⟨no, e, long, rfl⟩, rfl⟩
  simp only [Option.map_some, behind long, List.getElem?_map]
  generalize d[(_ : ℕ)]? = o
  obtain _ | ⟨d, _ | files⟩ := o
  · exact .pure ⟨rfl, ⟨no, e, long, rfl⟩, rfl⟩
  swap; · exact .pure ⟨rfl, ⟨no, e, long, rfl⟩, rfl⟩
  simp only [Option.map, Prod.map, id, Ride.run_bind, RandomizedOracleAlgorithm.run, PMF.bind_bind, PMF.pure_bind]
  exact .both fun f _ => .pure ⟨rfl, ⟨no, e, long, by simp only [List.map_set]; rfl⟩, rfl⟩
theorem opening {α : Type} {b} {m : α} (lt : k < extra) : LinkBudget.Allows ⟨0, b + extra⟩ (.replicate k .batch ++ []) (some m) :=
  (List.count_le_length.trans ((List.takeWhile_sublist _).length_le.trans_eq (by simp))).trans_lt (lt.trans_le (Nat.le_add_left ..))
attribute [local irreducible] DeterministicOracleAlgorithm.evaluate in
theorem served {kept r z} {σ : ((A.wide all extra).service x y').State} (lt : k < extra) (new : Serves (A := A) (x := x) (y := y) (y' := y') k (kept, [], none, r, []) σ) (v : z ∈ ((((A.wide all extra).service x y').batch σ (some (.inr j)) []).run h).support) : A.Shows all extra j h kept z.1 ∧ Serves (A := A) (x := x) (y := y) (y' := y') (k + 1) (kept, [], none, r, []) z.2.2 := by
  have one {τ : Type} {tape : RA τ} {prove a b c} {d : _ → List Report} {e z} (m : z ∈ ((serve tape prove a b c d e).run h).support) : ∃ t, z.1.1 = { ((prove t).evaluate h 0).1 with client := [] } := by
    obtain ⟨t, -, u⟩ := mem_bind m; obtain ⟨y, w, rfl⟩ := mem_map_run u; rw [run_step, PMF.mem_support_pure_iff] at w; exact ⟨t, congrArg (fun y : ℕ → ProofFiles × Bytes => { (y 0).1 with client := [] }) w⟩
  obtain ⟨-, a, long, rfl⟩ := new
  rw [Life.turn_eq _ _ _ _ _ _ (by exact opening lt)] at v
  obtain ⟨z, v₁, rfl⟩ := mem_map_run v; obtain ⟨t, w⟩ := one v₁
  have two {p : Protocol A.T.Weights A.Safeguard A.Verdict} (e : p.slots = 1) l both s q : ∃ u client, ((proveOn p l both s q).evaluate h 0).1 = { ((writeOn p l both s q [u] true).evaluate h).1 with client } := by
    simp only [proveOn, e, List.range_one, List.mapM_cons, List.mapM_nil, List.map_cons, List.map_nil, evaluate_bind, evaluate_pure]
    exact ⟨_, _, rfl⟩
  obtain ⟨u, client, e⟩ := two (p := (A.wide all extra).protocol (.inr j)) rfl A.lengths kept.2 kept.1 ((A.wide all extra).honest.strategy (.inr j) x r t [])
  exact ⟨⟨x, r, t, u, true, [], w.trans (congrArg (fun f : ProofFiles => { f with client := [] }) e)⟩, nofun, a ++ [z.2.2], by simp [long], by simp only [List.append_nil, List.replicate_succ']; rfl⟩
theorem drafted {kept r z σ} (lt : k < extra) (new : Drafts (y := y) k σ (kept, fun _ => none, [], (none, r), [])) (v : z ∈ ((((A.wide all extra).program y').batch σ (some (.inr j)) [] (some ([], []))).run h).support) :
    A.Shows all extra j h kept z.1 ∧ Drafts (y := y) (k + 1) z.2.2 (kept, fun _ => none, [], (none, r), []) := by
  obtain ⟨-, a, long, rfl⟩ := new; simp only [program] at v
  rw [if_pos (opening lt)] at v
  obtain ⟨d, v₁, rfl⟩ := mem_map_run v; obtain ⟨t, -, v₂⟩ := mem_bind v₁; obtain ⟨_, -, v₃⟩ := mem_bind v₂
  rw [step_map, PMF.mem_support_pure_iff] at v₃; subst v₃
  exact ⟨⟨_, r, t, _, false, _, rfl⟩, nofun, a ++ [_], List.length_append.trans (congrArg (· + 1) long), by simp only [List.map_nil, List.append_nil, List.replicate_succ']; rfl⟩
variable [Fintype Tail] [Nonempty Tail] {bounds sizes moves once asks} (good : A.Good bounds sizes moves once asks) (inner : ∀ c, ∀ place ∈ (lists c).flatten, place < (A.part c).copy.2.leaves)
include good inner
theorem read_opens (are : all j = lists) {μ r kept file} (drawn : r ∈ (A.honest.sample.run h).support) (made : kept = (A.made x μ r).evaluate h) (shows : A.Shows all extra j h kept file) :
    let s := (sides A.lengths kept).evaluate h; (A.read lists kept.2.1.commitment (fileIn file)).evaluate h = (s.1, fun c => (s.2 c).cut (lists c)) ∧ ∀ c l, (∀ p ∈ l, p < (A.part c).copy.2.leaves) → Fitted (A.part c).copy.2 l (s.2 c).tree := by
  obtain ⟨x', r', t, y, retry, client, e⟩ := shows
  let s := (drawString A.pieces).evaluate h; let q c := (A.prover c x (μ c).1 r.1 s).salted ((μ c).onto (half c r.2)); let a c := ((filled (A.part c)).salted.release s (q c)).evaluate h
  obtain rfl : kept = (s, a false, a true) := by simp only [made, Life.made, evaluate_bind, evaluate_pure]; rfl
  let tree c := ((A.part c).copy.2.build ((q c).copy s 1)).evaluate h
  have trees c : (a c).trees 1 = [((A.part c).copy.1, tree c)] := release_tree h (filled (A.part c)).salted (good.plain.2.2.2 c).1.2.2.2 s (q c)
  let f (z : Bool × List ℕ) := (bif z.1 then tree true else tree false).opening z.2
  have runs σ t : (((A.shows lists ((a false).data 1) ((a true).data 1)).salted σ).run t ((a false).trees 1 ++ (a true).trees 1) []).evaluate h = (code (((a false).data 1, (a true).data 1), (Node.asked lists).map fun z => .root (f z)), (), true) := by
    rw [code_shown _ _ _ (fun z => ((A.part z.1).copy.2, z.2)) fun z m => ?_]
    · simp only [Life.shows, telling, Strategy.salted, showing_salted, Strategy.run, evaluate_bind, showing_run, List.flatMap_map, trees, List.singleton_append, look_two (a := fun c => (A.part c).copy.1) good.plain.1, Option.elim]
      simp [head, f]
    obtain ⟨k, l⟩ := z
    have fit p (w : p ∈ l) := (good.long k x (μ k).1 r.1 s ⟨default, default, default⟩).2.2.2.2.2.2.2 p (inner k p (List.mem_flatten.2 ⟨l, (Node.mem_asked _).1 m, w⟩))
    cases k <;> exact opening_length h _ _ _ fun p w => ⟨Fixed.long good drawn _, fit p w⟩
  have file : ∃ top, List.length top = 66 ∧ ((A.display all extra j (s, a false, a true) x' r' t y retry).evaluate h).1 =
      ⟨(a false).weightsFile, (a false).namesFile 1, top ++ code (((a false).data 1, (a true).data 1), (Node.asked lists).map fun z => .root (f z)), [], (a true).commitment, (a true).weightsFile, (a true).namesFile 1⟩ := by
    simp only [display, writeOn, Honest.ofUnsalted, wideBare, Protocol.Prover.salted, Attempts.salted, List.mapM_cons, List.mapM_nil, evaluate_bind, evaluate_pure, levels_one, Attempts.write, are, runs, not_true, and_false, if_false]
    exact ⟨_, by simp [top, length_zeros], rfl⟩
  obtain ⟨top, long, file⟩ := file
  rw [e, file]
  unfold read opened
  simp only [sides, sideOf, evaluate_bind, evaluate_pure, List.drop_left' long, decode_code, Option.getD_some, lookup_zip, Node.mem_asked, trees]
  refine ⟨Prod.ext rfl (funext fun k => ?_), fun c l u => ⟨h, (q c).copy s 1, fun p w => ?_, by cases c <;> rfl⟩⟩
  · cases k <;> simp only [cond, Side.cut] <;> congr 2 <;> funext l <;> split_ifs <;> rfl
  have fit := (good.long c x (μ c).1 r.1 s ⟨default, default, default⟩).2.2.2.2.2.2.2 p (u p w)
  cases c <;> exact ⟨Fixed.long good drawn _, fit⟩
theorem gather_opens {μ r kept} {file : ℕ → _} (drawn : r ∈ (A.honest.sample.run h).support) (made : kept = (A.made x μ r).evaluate h) (few : ∀ c, (lists c).flatten.toFinset.card ≤ extra * bounds.opens)
    (shows : ∀ j < extra, A.Shows (runs lists bounds.opens) extra j h kept (file j)) : let s := (sides A.lengths kept).evaluate h
    (A.gather lists (runs lists bounds.opens) extra kept.2.1.commitment fun j => fileIn (file j)).evaluate h = if extra = 0 then default else (s.1, fun c => (s.2 c).cut (lists c)) := by
  have one j lt := read_opens good (fun c p m => inner c p (((runs_facts lists 0 _ c).1 j).1 m)) rfl drawn made (shows j lt)
  simp only [gather, evaluate_bind, evaluate_pure]
  refine ite_congr rfl (fun _ => rfl) fun some => ?_
  have first := one 0 (Nat.pos_of_ne_zero some)
  rw [first.1]
  refine Prod.ext rfl (funext fun c => congrArg (fun f => Side.mk _ _ ⟨[], f⟩) (funext fun l => ite_congr rfl (fun m => ?_) fun _ => rfl))
  have mem p w : p ∈ (lists c).flatten := List.mem_flatten.2 ⟨l, m, w⟩
  refine gathered_eq ((good.plain.2.2.2 c).2.2.2 _ (.tail _ (.head _))).2.1 (first.2 c l fun p w => inner c p (mem p w)) fun p w => ?_
  obtain ⟨lt, u⟩ := Classical.epsilon_spec ((runs_facts lists extra _ c).2 (few c) p (mem p w))
  have := congrArg (fun s : Seen => (s.2 c).tree.opening [p]) (one _ lt).1
  simp only [read, evaluate_bind, evaluate_pure] at this
  exact (this.trans (if_pos u)).symm
end Kits.Life
namespace Joint
variable [Fintype Tail] [Nonempty Tail] (K : Kits Report Tail) (shows : Fin K.n → ℕ)
abbrev wide (all : Fin K.n → ℕ → Bool → List (List ℕ)) : Kits Report Tail := { K with life e := (K.life e).wide (all e) (shows e) }
/-- Kits.error with more batches. -/
def aboveError (bounds : Fin K.n → HidingBounds) (sizes : ProverSizes) (moves once asks b q : ℕ) : ℝ≥0∞ := Kits.error (wide K shows fun _ _ _ => []) bounds (Node.more sizes 0) moves once asks (b + ∑ e, shows e) (q + K.n * (once + 4))
variable {K shows} {lists : Fin K.n → Bool → List (List ℕ)} {bounds sizes moves once asks} (good : K.Good bounds sizes moves once asks) {x : K.Secrets} (valid : ∀ e, (K.life e).bare.Valid (x e)) (tied : K.Tied x) (matched : K.Matched x)
  (room : ∀ e, (K.life e).batches + shows e ≤ (bounds e).serves) (inner : ∀ e g, ∀ place ∈ (lists e g).flatten, place < ((K.life e).part g).copy.2.leaves) (few : ∀ e g, (lists e g).flatten.toFinset.card ≤ shows e * (bounds e).opens)
  {more : (Fin K.n → Seen) → RA (X × Entries)} {cost} (cheap : ∀ s, (more s).QueryBound cost)
include good valid tied matched room inner few cheap
attribute [local irreducible] DeterministicOracleAlgorithm.evaluate Life.gather sides in
/-- **Under the program, the copies are near their simulators.** -/
theorem above_below (asked : 1 ≤ asks) {b} (most : ∀ e, (K.life e).batches ≤ b) (q p) :
    Below (above (real x) x shows lists more) (above (feigned x) K.blank shows lists more) (Limits.all (fun e => (K.life e).node.takes) b q p) (aboveError K shows bounds sizes moves once asks b (q + cost)) := by
  let all e := Life.runs (lists e) (bounds e).opens; have facts e j g := (Life.runs_facts (lists e) 0 (bounds e).opens g).1 j
  let W := wide K shows all; let f (u : Fin K.n × ℕ) : W.face.Mode := ⟨u.1, some (.inr u.2)⟩
  obtain ⟨l, long, count, has⟩ : ∃ l : List (Fin K.n × ℕ), l.length = ∑ e, shows e ∧ (∀ e, shows e = (l.map (·.1)).count e) ∧ ∀ e, ∀ j < shows e, (e, j) ∈ l := by
    refine ⟨(List.ofFn fun e => (List.range (shows e)).map (e, ·)).flatten, by simp [List.sum_ofFn, comp_def], fun e => ?_, fun e j lt => List.mem_flatten.2 ⟨_, List.mem_ofFn.2 ⟨e, rfl⟩, List.mem_map_of_mem (List.mem_range.2 lt)⟩⟩
    simp [List.count_flatten, List.sum_ofFn, comp_def, List.count_replicate]
  let fine : W.Good bounds (Node.more sizes (Finset.univ.sup fun e => (bounds e).opens + (bounds e).opens)) moves once asks := ⟨fun e => Life.wideGood (good.life e) (fun j g p m => inner e g p ((facts e j g).1 m)) (fun j g => (facts e j g).2.2)
      (fun j => le_trans (by simpa [Node.asked] using add_le_add (facts e j false).2.1 (facts e j true).2.1) (Finset.le_sup (f := fun e => (bounds e).opens + (bounds e).opens) (Finset.mem_univ e))) (room e) asked,
    good.makes, good.two, good.same, fun | e, c, e', c', .inl m => good.labels e c e' c' m | e, c, e', c', .inr _ => good.labels e c e' c' _, good.tied⟩
  let w := passing (I := Ride.Linked Unit Report) (M' := fun e => Option (W.life e).T.Mode) (fun e (m : Option (K.life e).T.Mode) => m.map .inl) (lawOf (more default)).support_nonempty.some.1 (l.map (·.1))
  let start (y : W.face.Published) (v : Fin K.n × ℕ → W.face.BatchFile) : RA (_ × w.State) := (each fun e => ((K.life e).gather (lists e) (all e) (shows e) (y e).1 fun j => fileIn (v (e, j))).asExperimentStep).bind fun s => (more s).bind fun z => .done ((y, z.1), z.2)
  have mid := behind_near (f := f) (w := w) (l := l) (v := fun _ => none) (start := start) (c := plainly (W.service x)) (seen := fun _ s => s + (l.map (·.1)).length) (admits' := fun m => (K.life m.1).node.takes m.2) (fun _ _ _ => Nat.add_right_comm ..)
    (fun _ _ _ lt _ e => Option.some.inj e ▸ Nat.add_lt_add_right lt _) (Kits.below fine valid tied matched (b := b + l.length) (fun e => add_le_add (most e) ((count e).trans_le (List.count_le_length.trans_eq (List.length_map _)))) (q + (K.n * (once + 4) + cost)) p).near
    (fun _ _ => ManyProofsKit.qb_bind (qb_each fun e => FewAlg.queryBound (Q := Any) (by
      have := (good.life e).plain.2.1; unfold Life.gather
      exact step (m := DA) (a := once + 4) (P := Any) (step (few_statement ..) (fun _ _ => step (few_statement ..) (fun _ _ => step (few_strings _) (fun _ _ => done trivial) (by omega)) (by omega)) (by omega)) (fun _ _ => done trivial) le_rfl)) fun _ => qb_done (cheap _) _)
    (fun _ => congrArg _ (List.length_map _)) ⟨fun _ => rfl, by rintro _ ⟨e, _ | m⟩ _ _ ⟨⟩ k <;> exact k⟩
  have first {σ : Type} {S : Fin K.n → Type} h y (g : ∀ e, _ → S e) (k : _ → σ) : (K.masters.bind fun μ => (each fun e => ((K.life e).begin (y e) (μ ∘ K.of e)).bind fun a => .done (g e a)).bind fun a => .done (k a)).run h = ((begun y).run h).map fun u => k fun e => g e (u.2 e) := by
    simp only [begun, Ride.run_bind h _ K.masters, PMF.map_bind, Ride.run_map, PMF.map_comp, each_map (h := h) g fun _ => Ride.run_map ..]; rfl
  let Shown h (u : Begun K) (l : List (Fin K.n × ℕ)) (v : _ → W.face.BatchFile) := ∀ a ∈ l, (K.life a.1).Shows (all a.1) (shows a.1) a.2 h (u.2 a.1).2 (v a)
  have read {β : Type} {h y u v T} (m : u ∈ ((begun y).run h).support) (k : Shown h u l v) (none : T = fun _ => none) (g : _ → β) : (((start (shown u) v).withValues T).bind fun z => .done (g z)).run h =
      ((more fun e => let s := (sides (K.life e).lengths (u.2 e).2).evaluate h; if shows e = 0 then default else (s.1, fun c => (s.2 c).cut (lists e c))).run h).map fun z => g ((shown u, z.1), z.2) := by
    rw [none, values_none, Ride.run_map, Ride.run_bind, each_sure, PMF.pure_bind, Ride.run_map, PMF.map_comp]
    exact congrArg (fun s => ((more s).run h).map _) (funext fun e => Life.gather_opens (good.life e) (inner e) ((mem_begun m).2 e).1 ((mem_begun m).2 e).2 (few e) fun j lt => k _ (has e j lt))
  let Q (l : List (Fin K.n × ℕ)) := ∀ e, (l.map (·.1)).count e ≤ shows e
  have up a b (k : Q (a ++ b)) : Q a := fun e => le_trans (by simp) (k e)
  have less {l : List (Fin K.n × ℕ)} {a : Fin K.n × ℕ} (k : Q (l ++ [a])) : (l.map (·.1)).count a.1 < shows a.1 := by simpa using k a.1
  have both {S : Fin K.n → Type} {R : ∀ e, ℕ → S e → Prop} {σ : ∀ e, S e} {h u v l} {a : Fin K.n × ℕ} {z y} (old : Shown h u l v ∧ ∀ e, R e ((l.map (·.1)).count e) (σ e))
      (new : (K.life a.1).Shows (all a.1) (shows a.1) a.2 h (u.2 a.1).2 y ∧ R a.1 ((l.map (·.1)).count a.1 + 1) z) : Shown h u (l ++ [a]) (update v a y) ∧ ∀ e, R e (((l ++ [a]).map (·.1)).count e) (update σ a.1 z e) := by
    refine ⟨fun c m => ?_, fun e => ?_⟩
    · by_cases k : c = a; exacts [by subst k; rw [update_self]; exact new.1, by rw [update_of_ne k]; exact old.1 c (by simpa [k] using m)]
    by_cases k : e = a.1; exacts [by subst k; simpa using new.2, by simpa [k, Ne.symm k] using old.2 e]
  rw [show Kits.error W .. = aboveError K shows bounds sizes moves once asks b (q + cost) by rw [long, add_comm _ cost, ← add_assoc]; rfl] at mid
  suffices k : ∀ limits, Below (above (real x) x shows lists more) (behind f (plainly (W.service x)) w l (fun _ => none) start (W.service x).start) limits 0 ∧
      Below (behind f (feigning (K := W) x) w l (fun _ => none) start (W.program.begin _)) (above (feigned x) K.blank shows lists more) limits 0 from
    Eq.mp (congrArg _ ((zero_add _).trans (add_zero _))) (((k _).1.trans mid).trans (k _).2)
  refine fun _ => ⟨.of_along fun h => ⟨_, shifted (I := Ride.Linked Unit Report) (s := fun e => (K.life e).service (x e) _) (s' := fun e => (W.life e).service (x e) _) _ _ _ (fun e => Life.serves_batch (count e)) fun _ => Life.serves_part, fun _ _ => ?_⟩,
    .of_along fun h => ⟨_, shifted' (I := Ride.Linked Unit Report) (s := fun e => (K.life e).program _) (s' := fun e => (W.life e).program _) _ _ _ (by rintro _ (_ | _) _ <;> rfl) (by rintro _ _ _ ⟨-, _, -, rfl⟩; rfl) (fun e => Life.drafts_batch (count e)) fun _ => Life.drafts_part, fun _ _ => ?_⟩⟩
  · refine .of (Ride.run_bind ..) ((Ride.run_bind ..).trans ((congrArg (PMF.bind · _) (first h x _ _)).trans (PMF.bind_map ..))) (.both fun u m => .of
      ((Ride.run_bind ..).trans ((congrArg (PMF.bind · _) (each_sure ..)).trans ((PMF.pure_bind ..).trans (Ride.run_map ..)))) (Ride.run_bind ..) (.skip fun z v => ?_))
    obtain ⟨who, k⟩ := ahead_keeps (c := plainly (W.service x)) (R := fun l v σ => σ.2 = l.map (·.1) ∧ Shown h u l v ∧ ∀ e, Life.Serves ((l.map (·.1)).count e) ((real x u.2).1 e) (σ.1 e)) up (by
      rintro _ v σ e new ⟨who, k⟩ y a
      obtain ⟨_, a', rfl⟩ := mem_map_run a; obtain ⟨y, a₀, rfl⟩ := mem_map_run a'
      exact ⟨(congrArg (· ++ _) who).trans (List.map_append (l₂ := [e])).symm, both (R := fun e k s => Life.Serves k ((real x u.2).1 e) s) k (Life.served (less new) (k.2 _) a₀)⟩) l [] _ _ (fun e => (count e).ge) ⟨rfl, nofun, fun _ => ⟨nofun, [], rfl, rfl⟩⟩ z v
    exact .of rfl (read m k.1 rfl _) (.maps fun _ _ => ⟨rfl, rfl, _, _, z.2.1, _, rfl, Prod.ext rfl (Prod.ext rfl (who.trans (List.append_nil _).symm)), k.2, rfl⟩)
  refine .of ((Ride.run_bind ..).trans ((congrArg (PMF.bind · _) ((Ride.run_map ..).trans ((congrArg _ (first h K.blank _ _)).trans (PMF.map_comp ..)))).trans (PMF.bind_map ..))) (Ride.run_bind ..) (.both fun u m => .of (Ride.run_bind ..)
    ((Ride.run_bind ..).trans ((congrArg (PMF.bind · _) (each_sure ..)).trans ((PMF.pure_bind ..).trans (Ride.run_map ..)))) (.drop fun z v => ?_))
  obtain ⟨⟨who, many⟩, k⟩ := ahead_keeps (c := feigning (K := W) x) (R := fun l v σ => (σ.1.2 = l.map (·.1) ∧ σ.2.length = l.length) ∧ Shown h u l v ∧ ∀ e, Life.Drafts ((l.map (·.1)).count e) (σ.1.1 e) ((feigned x u.2).1.1 e)) up (by
    rintro _ v σ e new ⟨⟨who, many⟩, k⟩ y a
    obtain ⟨_, a', rfl⟩ := mem_map_run a; obtain ⟨y, a₀, rfl⟩ := mem_map_run a'
    exact ⟨⟨(congrArg (· ++ _) who).trans (List.map_append (l₂ := [e])).symm, by simp [many]⟩, both (R := fun e k s => Life.Drafts k s ((feigned x u.2).1.1 e)) k (Life.drafted (less new) (k.2 _) a₀)⟩) l [] _ _ (fun e => (count e).ge) ⟨⟨rfl, rfl⟩, nofun, fun _ => ⟨nofun, [], rfl, rfl⟩⟩ z v
  exact .of (read m k.1 (funext fun y => List.findSome?_eq_none_iff.2 fun e _ => let ⟨_, _, a⟩ := (k.2 e).2; congrArg (·.2.1 y) a) _) rfl
    (.maps fun _ _ => ⟨rfl, rfl, _, _, z.2.1.1, _, z.2.2, _, rfl, Prod.ext rfl (Prod.ext (Prod.ext rfl (who.trans (List.append_nil _).symm)) (List.append_nil _).symm), many.trans (List.length_map _).symm, k.2, rfl⟩)
end Joint
end FlashProve.Compiler
