-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/ZkFormKit.lean: a prover that follows a schedule is regular, small and cheap once it is laid out. -/
import KL.ProverWords
import KL.CompileKit
import KL.Steps
set_option linter.unusedSectionVars false
namespace KL
open Function FlashProve FlashProve.Compiler Counted VerifiableInference
variable {α : Type} (cfg : Config)

def Move.silent : Move → Bool | .draw .. | .send .. | .commit .. | .query .. => false | _ => true
/-- The prover's moves are those of the schedule, up to where it ends. -/
inductive Follows : State → List Move → Iop.Prover ℕ α → Prop
  | done {z ms r k} : Follows z ms (.done r k)
  | skip {z z' m ms P} (h : step cfg z m = some z') (quiet : m.silent) (next : Follows z' ms P) : Follows z (m :: ms) P
  | toss {z z' work counts made watch ms P} (h : step cfg z (.draw work counts made watch) = some z') (next : ∀ c, Follows z' ms (P c)) :
      Follows z (.draw work counts made watch :: ms) (.toss counts.sum P)
  | message {z z' id shape ms bytes P} (h : step cfg z (.send id shape) = some z') (next : Follows z' ms P) : Follows z (.send id shape :: ms) (.message bytes P)
  | oracle {z z' id n rows ms symbols P} (h : step cfg z (.commit id n rows) = some z') (long : ∀ i, (symbols i).length = width id * rows) (next : Follows z' ms P) :
      Follows z (.commit id n rows :: ms) (.oracle id ⟨n, width id * rows⟩ symbols P)
  | answer {z z' id f M s i r ms places P} (h : step cfg z (.query id f M s i r) = some z') (low : ∀ x ∈ places, x < i.top + 1) (next : Follows z' ms P) :
      Follows z (.query id f M s i r :: ms) (.answer [f] places P)

theorem prover_follows {p : ℕ} [Big p] (G : Ground p) (ω rand) (result : Leaves (ZMod p) → Coins (ZMod p) → α) (keeps) :
    ∀ as ms z σ ρ, (run cfg ms z).isSome → Follows cfg z ms (prover cfg G ω rand result keeps as ms z σ ρ)
  | [], _, _, _, _, _ => by unfold prover; exact .done
  | a :: as, ms, z, σ, ρ, h => by
    have ih := prover_follows G ω rand result keeps as
    cases a with
    | next src vs =>
      cases ms with
      | nil => unfold prover; exact ih _ _ _ _ h
      | cons m ms =>
        obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 h
        obtain ⟨z', e, hy⟩ := Option.bind_eq_some_iff.1 ((List.foldlM_cons ..).symm.trans hy)
        have ih σ ρ := ih ms z' σ ρ (Option.isSome_iff_exists.2 ⟨y, hy⟩)
        unfold prover
        rw [e, Option.getD_some]
        cases m with
        | draw => exact .toss e fun _ => ih _ _
        | send => exact .message e (ih _ _)
        | commit id n rows => exact .oracle e (columnAt_length (by cases step_cases e; assumption) _) (ih _ _)
        | query => exact .answer e (placesOf_lt (Nat.succ_pos _)) (ih _ _)
        | _ => exact .skip e rfl (ih _ _)
    | _ => unfold prover; exact ih _ _ _ _ h

variable {cfg} {z z' : State} {m : Move} {ms : List Move} {P : Iop.Prover ℕ α} {cards work : ℕ → ℕ}

theorem Follows.avoids (h : Follows cfg z ms P) (a : Apart z) : P.Avoids dom := by
  induction h with
  | done => trivial
  | skip h _ _ ih | message h _ ih => exact ih (step_apart cfg h a)
  | toss h _ ih => exact fun c => ih c (step_apart cfg h a)
  | oracle h _ _ ih => exact ⟨by cases step_cases h; exact fun e => ‹¬ _› (e ▸ a.1), ih (step_apart cfg h a)⟩
  | answer h _ _ ih => exact ⟨by cases step_cases h; exact fun m => a.2 (List.mem_singleton.1 m ▸ ‹_›), ih (step_apart cfg h a)⟩

/-! ## Regular -/

theorem Steps.lookup (h : Steps cfg z m z') {f : ℕ} (old : f ∈ z.ids) : z'.fixed.lookup f = z.fixed.lookup f := by
  have one {id : ℕ} {s : List ℕ} (new : id ∉ z.ids) : ((id, s) :: z.fixed).lookup f = z.fixed.lookup f := by
    rw [List.lookup_cons, show (f == id) = false by simpa using fun e : f = id => new (e ▸ old)]
  cases h <;> try first | rfl | exact one ‹_›
  case draw new _ _ =>
    rw [List.lookup_append, List.lookup_eq_none_iff.2, Option.none_or]
    refine List.forall_mem_map.2 fun q hq => ?_
    simpa using fun e : f = q.1 => (new q hq).1 (e ▸ old)

structure Trees (z : State) (trees : List (ℕ × TreeShape)) : Prop where
  names : ∀ id, id ∉ z.ids → trees.lookup id = none
  old : z.oracles ⊆ z.ids
  wide : ∀ f ∈ z.oracles, ∀ a b, z.fixed.lookup f = some [a, b] → ∃ shape ∈ trees.lookup f, a < shape.leaves

theorem Trees.keep {trees} (t : Trees z trees) (h : Steps cfg z m z') (same : z'.oracles = z.oracles) : Trees z' trees :=
  ⟨fun id new => t.names id fun old => new (h.ids old), same ▸ fun _ a => h.ids (t.old a), same ▸ fun f a x y e => t.wide f a x y (h.lookup (t.old a) ▸ e)⟩

theorem Follows.regular' (h : Follows cfg z ms P) (low : ∀ j, work j ≤ 55) :
    ∀ {trees i j k found taken}, Trees z trees → (P.dress (treed cards work) i j k found).Regular trees taken := by
  induction h with
  | done => exact fun _ => trivial
  | skip h quiet _ ih => exact fun t => ih (t.keep (step_cases h) (by cases step_cases h <;> first | rfl | cases quiet))
  | message h _ ih => exact fun t => ih (t.keep (step_cases h) (by cases step_cases h; rfl))
  | answer h small _ ih =>
    refine fun t => ⟨List.forall_mem_singleton.2 ?_, ih (t.keep (step_cases h) (by cases step_cases h; rfl))⟩
    cases step_cases h
    obtain ⟨shape, m, lt⟩ := t.wide _ ‹_› _ _ ‹_›
    exact ⟨shape, m, fun x hx => by have := small x hx; omega⟩
  | oracle h long _ ih =>
    intro trees i j k found taken t
    have s := step_cases h
    cases step_cases h with | commit new hn hn' hr => ?_
    refine ⟨t.names _ new, ⟨ruleOf_regular _ _ (by unfold width; split <;> omega), hn'.trans (by norm_num), fun _ e => (ruleOf_parts e).1, fun _ _ => long _⟩, ih ⟨fun id' new' => ?_, ?_, ?_⟩⟩
    · rw [List.lookup_cons, show (id' == _) = false from beq_false_of_ne fun e => new' (e ▸ List.mem_cons_self)]
      exact t.names _ fun old => new' (s.ids old)
    · exact List.cons_subset.2 ⟨List.mem_cons_self, fun _ a => s.ids (t.old a)⟩
    · refine List.forall_mem_cons.2 ⟨fun a b e => ⟨_, List.lookup_cons_self, ?_⟩, fun f a x y e => ?_⟩
      · simp only [List.lookup_cons_self, Option.some.injEq, List.cons.injEq] at e
        show a < _
        simp only [Iop.Size.tree]; omega
      · rw [List.lookup_cons, show (f == _) = false from beq_false_of_ne fun e => new (by subst e; exact t.old a)]
        exact t.wide f a x y (s.lookup (t.old a) ▸ e)
  | @toss _ _ _ counts _ _ _ P h _ ih =>
    intro trees i j k found taken t
    have toss (now taken) : (Strategy.draw ((List.range counts.sum).map .place) fun coins => (P coins).dress (treed cards work) i (j + 1) k (found && now)).Regular trees taken := by
      refine ⟨List.nodup_range.map fun _ _ => Cell.place.inj, List.forall_mem_map.2 fun a m => ?_, fun c _ => ih c (t.keep (step_cases h) (by cases step_cases h; rfl))⟩
      exact (List.mem_range.1 m).trans_le ((step_draw cfg h).2.trans (by norm_num))
    unfold Iop.Prover.dress
    dsimp only
    split
    exacts [toss _ _, ⟨low j, toss _ _⟩]
theorem Follows.regular (h : Follows cfg z ms P) (low : ∀ j, work j ≤ 55) :
    ∀ {trees i j k found taken}, Trees z trees → (P.dress (plain work) i j k found).Regular trees taken := h.regular' (cards := fun _ => 0) low

/-! ## Small -/

theorem Follows.play' (h : Follows cfg z ms P) (tosses given) : ∀ i j k found moves sent,
    ((P.dress (treed cards work) i j k found).play tosses given moves sent).moves.length ≤ moves.length + 2 * spokenIn ms ∧
    ((P.dress (treed cards work) i j k found).play tosses given moves sent).sent.length ≤ sent.length + spokenIn ms := by
  induction h with
  | done => exact fun _ _ _ _ _ _ => ⟨Nat.le_add_right _ _, Nat.le_add_right _ _⟩
  | skip _ _ _ ih | message _ _ ih | oracle _ _ _ ih | answer _ _ _ ih =>
    refine fun _ _ _ _ _ _ => ⟨(ih ..).1.trans ?_, (ih ..).2.trans ?_⟩ <;> simp only [List.length_cons, List.length_append, List.length_nil, spokenIn_cons] <;> (try simp only [Move.speaks]) <;> omega
  | toss _ _ ih =>
    intro i j k found moves sent
    unfold Iop.Prover.dress
    dsimp only
    split <;> refine ⟨(ih ..).1.trans ?_, (ih ..).2.trans ?_⟩ <;> simp only [List.length_cons, List.length_append, List.length_nil, spokenIn_cons] <;> (try simp only [Move.speaks]) <;> omega
theorem Follows.play (h : Follows cfg z ms P) (tosses given) : ∀ i j k found moves sent,
    ((P.dress (plain work) i j k found).play tosses given moves sent).moves.length ≤ moves.length + 2 * spokenIn ms ∧
    ((P.dress (plain work) i j k found).play tosses given moves sent).sent.length ≤ sent.length + spokenIn ms := h.play' (cards := fun _ => 0) tosses given

theorem states_le {Name : Type} : ∀ (moves : List (Compiler.Move Name)) (pending : Bool), states moves pending ≤ 2 * moves.length
  | [], _ => le_rfl
  | move :: rest, pending => by
    have := pending.toNat_le
    have := states_le rest false
    rw [List.length_cons]
    match move with
    | .message _ => exact (states_le rest _).trans (by omega)
    | .coins _ | .answer _ _ false _ | .answer _ _ true _ | .oracle _ _ | .draw _ | .work _ => simp only [states]; omega

def shapesOf (ms : List Move) : List TreeShape := ms.filterMap fun | .commit id n rows => some (Iop.Size.tree ⟨n, width id * rows⟩ (.salted 3 false, false)) | _ => none
def shapesAt (cards : ℕ → ℕ) : ℕ → List TreeShape → List TreeShape
  | _, [] => []
  | i, shape :: rest => { shape with rule := ruleOf (cards i), fours := cards i == 16 } :: shapesAt cards (i + 1) rest

theorem Follows.sends' (h : Follows cfg z ms P) : ∀ {i j k found}, (P.dress (treed cards work) i j k found).Sends (shapesAt cards i (shapesOf ms)) := by
  induction h with
  | done => exact trivial
  | @skip _ _ m _ _ _ quiet _ ih => cases m <;> first | exact ih | cases quiet
  | message _ _ ih | answer _ _ _ ih => exact ih
  | oracle _ _ _ ih => exact ⟨rfl, ih⟩
  | toss _ _ ih =>
    intro i j k found
    unfold Iop.Prover.dress
    dsimp only
    split
    exacts [fun _ => ih _, fun _ _ => ih _]
theorem shapesAt_zero : ∀ i ms, shapesAt (fun _ => 0) i (shapesOf ms) = shapesOf ms
  | _, [] => rfl
  | i, m :: ms => by cases m <;> first | exact shapesAt_zero i ms | exact congrArg (_ :: ·) (shapesAt_zero _ ms)
theorem Follows.sends (h : Follows cfg z ms P) : ∀ {i j k found}, (P.dress (plain work) i j k found).Sends (shapesOf ms) := fun {i} =>
  shapesAt_zero i ms ▸ h.sends' (cards := fun _ => 0)

theorem shapes_fit {trees} (le : spokenIn ms ≤ trees) (h : (run cfg ms z).isSome) : FitTable (shapesOf ms) trees (2 ^ 35) := by
  refine ⟨le_trans (by clear le h; induction ms with | nil => rfl | cons m ms ih => rw [spokenIn_cons]; cases m <;> first | exact Nat.succ_le_succ ih | exact ih.trans (Nat.le_add_right ..)) le, fun shape mem _ => ?_⟩
  clear le
  induction ms generalizing z with
  | nil => cases mem
  | cons m ms ih =>
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 h
    obtain ⟨z', e, hy⟩ := Option.bind_eq_some_iff.1 ((List.foldlM_cons ..).symm.trans hy)
    have ih := ih (Option.isSome_iff_exists.2 ⟨y, hy⟩)
    cases m with
    | commit => rcases List.mem_cons.1 mem with rfl | mem; exacts [by cases step_cases e; assumption, ih mem]
    | _ => exact ih mem
theorem shapesAt_leaves : ∀ i l, (shapesAt cards i l).map (·.leaves) = l.map (·.leaves)
  | _, [] => rfl
  | _, _ :: l => congrArg (_ :: ·) (shapesAt_leaves _ l)
theorem shapes_fit' {trees i} (le : spokenIn ms ≤ trees) (h : (run cfg ms z).isSome) : FitTable (shapesAt cards i (shapesOf ms)) trees (2 ^ 35) := by
  have e := shapesAt_leaves (cards := cards) i (shapesOf ms)
  refine ⟨le_of_eq_of_le (by simpa using congrArg List.length e) (shapes_fit le h).1, fun shape mem _ => ?_⟩
  obtain ⟨s, hs, e'⟩ := List.mem_map.1 (e ▸ List.mem_map_of_mem (f := TreeShape.leaves) mem)
  refine e' ▸ (shapes_fit le h).2 s hs ?_
  obtain ⟨m, -, g⟩ := List.mem_filterMap.1 hs
  split at g <;> cases g
  nofun

/-! ## Cheap -/

theorem few_search (bits : ℕ) (state : Bytes) : ∀ tries first, Few (search bits state tries first) tries Any
  | 0, _ => done trivial
  | tries + 1, first => Counted.step (few_hash _) (fun _ _ => by split; exacts [done trivial, few_search bits state tries _]) (by omega)

theorem few_fours : ∀ level : List Bytes, Few (levelOfFours level) (level.length / 4) fun r => r.length = level.length / 4
  | [] | [_] | [_, _] | [_, _, _] => done (by simp)
  | _ :: _ :: _ :: _ :: rest => by
    rw [levelOfFours]
    exact Counted.step (few_hash _) (fun _ _ => Counted.step (few_fours rest) (fun _ e => done (by simp [e]; omega)) (by simp; omega)) (by simp; omega)
theorem few_build {one : TreeShape} (small : Small 35 one) (leaf) : Few (one.build leaf) (one.leaves * 41) Any := by
  unfold TreeShape.build
  refine Counted.step (digests_few one small leaf) (fun digests long => ?_) (by omega)
  dsimp only
  split
  · exact Counted.step (few_fours _) (fun up e => Counted.step (levels_few _ _).1 (fun _ _ => done trivial) (by omega)) (by omega)
  · exact Counted.step (levels_few _ _).1 (fun _ _ => done trivial) (by omega)
def Runs (strategy : Strategy ℕ α) (n : ℕ) : Prop := ∀ t trees file, Few (strategy.run t trees file) n Any
theorem Runs.answer {s : Strategy ℕ α} {n names places} (h : Runs s n) : Runs (.answer names places false s) (1 + n) := fun t _ _ =>
  Counted.step (few_flush t) (fun _ _ => few_le (h _ _ _) (by omega)) (by omega)

theorem Follows.runs' (h : Follows cfg z ms P) : ∀ {i j k found}, (∀ x, work (j + x) = ((tosses cfg ms z).map (·.1)).getD x 0) →
    Runs (P.dress (treed cards work) i j k found) (effort ms) := by
  induction h with
  | done => exact fun _ _ _ _ => Counted.done trivial
  | @skip _ _ m _ _ h quiet _ ih =>
    refine fun w _ _ _ => few_le (ih (fun x => (w x).trans ?_) _ _ _) (Nat.le_add_left _ _)
    conv_lhs => unfold tosses
    rw [h]
    cases m <;> first | rfl | cases quiet
  | message h _ ih => exact fun w _ _ _ => few_le (ih (fun x => (w x).trans (by (conv_lhs => unfold tosses); rw [h]; rfl)) _ _ _) (Nat.le_add_left _ _)
  | answer h _ _ ih => exact fun w => (ih fun x => (w x).trans (by (conv_lhs => unfold tosses); rw [h]; rfl)).answer
  | @oracle _ _ id n rows ms _ _ h _ _ ih =>
    intro i j k found w t trees file
    have e : effort (.commit id n rows :: ms) = 41 * n + 2 + effort ms := rfl
    exact Counted.step (few_build (small_rule (by cases step_cases h; assumption)) _) (fun _ _ => Counted.step (few_absorb t _ _) (fun _ _ =>
      few_le (ih (fun x => (w x).trans (by (conv_lhs => unfold tosses); rw [h]; rfl)) _ _ _) (by show _ ≤ _ - n * 41 - 2; omega)) (by show _ ≤ _ - n * 41; omega)) (by show n * 41 ≤ _; omega)
  | @toss _ _ bits counts made watch ms P h _ ih =>
    intro i j k found w
    unfold tosses at w
    rw [h] at w
    have e : effort (.draw bits counts made watch :: ms) = 2 ^ (bits + 9) + counts.sum + 4 + effort ms := rfl
    generalize hb : 2 ^ (bits + 9) = B at e
    have toss (now) : Runs (Strategy.draw ((List.range counts.sum).map .place) fun coins => (P coins).dress (treed cards work) i (j + 1) k (found && now)) (counts.sum + 2 + effort ms) := fun t _ _ => by
      refine Counted.step (few_flush t) (fun t e => Counted.step (few_mapM (c := 1) fun _ _ => few_cell _ _) (fun c _ => Counted.step (few_absorb_flushed t e _ _) (fun _ _ =>
        few_le (ih c (fun x => (congrArg work (by omega)).trans (w (x + 1))) _ _ _) ?_) ?_) ?_) ?_ <;> (try simp only [List.length_map, List.length_range]) <;> omega
    unfold Iop.Prover.dress
    dsimp only
    split
    · exact fun _ _ _ => few_le (toss _ _ _ _) (by omega)
    · have : (treed cards work).work j = bits := w 0
      rw [this]
      exact fun t _ _ => Counted.step (few_flush t) (fun t e => Counted.step (hb ▸ few_search _ _ _ _ : Few _ B Any) (fun _ _ => Counted.step (few_absorb_flushed t e _ _) (fun _ _ =>
        few_le (toss _ _ _ _) (by omega)) (by omega)) (by omega)) (by omega)
theorem Follows.runs (h : Follows cfg z ms P) : ∀ {i j k found}, (∀ x, work (j + x) = ((tosses cfg ms z).map (·.1)).getD x 0) →
    Runs (P.dress (plain work) i j k found) (effort ms) := h.runs' (cards := fun _ => 0)

theorem few_attempt {attempts : Attempts ℕ α} {n} (second : Bool) (h : Runs (attempts second).2 n) (label) (statement : Bytes → Bytes) (trees) : Few (do
      pure ((attempts second).1, ← (attempts second).2.run (← chain (littleEndian 32 0) label (statement (attempts second).1)) trees [])) (1 + n) Any :=
  Counted.step (few_chain _ _ _) (fun _ _ => Counted.step (h _ _ _) (fun _ _ => done trivial) (by omega)) (by omega)
theorem few_write {attempts : Attempts ℕ α} {a b} (h : Runs (attempts false).2 a) (h' : Runs (attempts true).2 b) (retry label statement trees) :
    Few (attempts.write retry label statement trees) (2 + a + b) Any := by
  refine Counted.step (few_attempt false h _ _ _) (fun _ _ => ?_) (by omega)
  split
  exacts [few_le (few_attempt true h' _ _ _) (by omega), done trivial]
theorem few_first {attempts : Attempts ℕ α} {a} (h : Runs (attempts false).2 a) (label statement trees) :
    Few (attempts.write false label statement trees) (a + 1) Any := by
  refine Counted.step (few_attempt false h _ _ _) (fun _ _ => ?_) (by omega)
  rw [if_neg fun c => Bool.false_ne_true c.1]
  exact done trivial
end KL
