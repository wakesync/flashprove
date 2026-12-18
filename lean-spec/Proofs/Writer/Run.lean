-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Compiler.Rounds
import Proofs.Writer.Defs

/-! The page's `Verifier.write` gives the bytes of the implementation's `Strategy.run`. -/

noncomputable section
namespace Proofs.Writer
open Statements Proofs.Prover Proofs.Compiler
open FlashProve.Compiler (Coins SearchesFind)
open DeterministicAlgorithm (evaluate_bind evaluate_pure)
variable {α β γ : Type} {h : Hash}

/-- The same root, and the same openings at places below `n`. -/
def SameTree (n : ℕ) (tree : Statements.Tree) (tree' : FlashProve.Compiler.Tree) : Prop :=
  tree'.root = tree.root ∧ ∀ places : List ℕ, (∀ p ∈ places, p < n) → tree'.opening places = tree.opening places

theorem neighbours_eq : ∀ levels places, neighbours levels places = FlashProve.Compiler.neighbours levels places
  | [], _ | [_], _ => by simp [neighbours, FlashProve.Compiler.neighbours]
  | a :: b :: rest, places => by simp only [neighbours, FlashProve.Compiler.neighbours, neighbours_eq (b :: rest)]

theorem over_eq (digests : List Bytes) : (Statements.Tree.over digests).evaluate h =
    ⟨FlashProve.Compiler.top ((FlashProve.Compiler.levels digests).evaluate h),
      FlashProve.Compiler.neighbours ((FlashProve.Compiler.levels digests).evaluate h)⟩ := by
  have (l : List ℕ) (below : List (List Bytes)) (level : List Bytes) :
      (l.foldlM (fun below _ => do pure (below ++ [← levelAbove (below.getLastD [])])) (below ++ [level]) :
        DeterministicAlgorithm _).evaluate h = below ++ (FlashProve.Compiler.levelsAbove l.length level).evaluate h := by
    induction l generalizing below level with
    | nil => rfl
    | cons a l ih =>
      simp only [List.foldlM_cons, evaluate_bind, evaluate_pure, List.getLastD_concat]
      rw [ih]
      simp [FlashProve.Compiler.levelsAbove, levelAbove_eq]
  have := this (List.range (Nat.clog 2 digests.length)) [] digests
  simp only [List.nil_append, List.length_range] at this
  simp only [Statements.Tree.over, evaluate_bind, evaluate_pure, this, Statements.Tree.mk.injEq]
  exact ⟨rfl, funext (neighbours_eq _)⟩

theorem build_same (format : OracleFormat) (salt symbol : ℕ → Bytes) (leaf : ℕ → Bytes × Bytes)
    (same : ∀ place < format.symbols, leaf place = (salt place, symbol place)) :
    SameTree format.symbols ((format.build salt symbol).evaluate h) ((format.toShape.build leaf).evaluate h) := by
  have e : (List.range format.toShape.leaves).map (fun place => (format.toShape.rule.hash place (leaf place).1 (leaf place).2).evaluate h) =
      (List.range format.symbols).map fun place => (format.rule.hash place (salt place) (symbol place)).evaluate h :=
    List.map_congr_left fun place m => by rw [same place (List.mem_range.1 m), leafHash_eq]; rfl
  have contents (places : List ℕ) (lt : ∀ p ∈ places, p < format.symbols) :
      (places.flatMap fun place => (leaf place).1.take format.toShape.rule.saltLength ++ (leaf place).2) =
      places.flatMap fun place => (salt place).take (match format.rule with | .salted _ => 32 | _ => 0) ++ symbol place :=
    List.flatMap_congr fun p m => by rw [same p (lt p m)]; obtain ⟨_, _, _ | _ | _⟩ := format <;> rfl
  unfold OracleFormat.build FlashProve.Compiler.TreeShape.build
  by_cases c : format.InFours
  · simp only [if_pos c, if_pos ((inFours_iff _).1 c), evaluate_bind, Src.evaluate_bind, DeterministicAlgorithm.evaluate_mapM,
      FlashProve.Compiler.evaluate_mapM, e, evaluate_pure, Src.evaluate_pure, over_eq, levelOfFours_eq]
    refine ⟨rfl, fun places lt => ?_⟩
    simp only [contents places lt, List.append_assoc]; rfl
  · simp only [if_neg c, if_neg (mt (inFours_iff _).2 c), evaluate_bind, Src.evaluate_bind, DeterministicAlgorithm.evaluate_mapM,
      FlashProve.Compiler.evaluate_mapM, e, evaluate_pure, Src.evaluate_pure, over_eq]
    refine ⟨rfl, fun places lt => ?_⟩
    simp only [contents places lt]; rfl

/-- Each of the implementation's words has been sent by both writers, under the same tree. -/
def Holds (words : FlashProve.Iop.Words ℕ) (sent : List SentOracle) (trees : List (ℕ × FlashProve.Compiler.Tree)) : Prop :=
  ∀ name w, words.lookup name = some w → ∃ x tree, sent.lookup name = some x ∧ trees.lookup name = some tree ∧
    (∀ p < w.1.symbols, x.1 p = w.2 p) ∧ SameTree w.1.symbols x.2 tree

theorem Holds.nil {sent trees} : Holds [] sent trees := fun _ _ e => by cases e

theorem Holds.cons {words sent trees} (k : Holds words sent trees) (name) {size : FlashProve.Iop.Size} {own symbols tree tree'}
    (same : ∀ p < size.symbols, own p = symbols p) (t : SameTree size.symbols tree tree') :
    Holds ((name, size, symbols) :: words) ((name, own, tree) :: sent) ((name, tree') :: trees) := fun n w e => by
  simp only [List.lookup_cons] at e ⊢
  cases c : n == name <;> simp only [c] at e ⊢
  · exact k n w e
  · cases e; exact ⟨_, _, rfl, rfl, same, t⟩

/-- Both writers drop the attempt, or both end with the same file. -/
def Ends (mayDrop : Prop) (agree : β → α → Prop) (o : Option (Bytes × α × Bool)) (o' : Bytes × β × Bool) : Prop :=
  (mayDrop ∧ o'.2.2 = false ∧ ∀ y, o = some y → y.2.2 = false) ∨ ∃ a, o = some (o'.1, a, o'.2.2) ∧ agree o'.2.1 a

theorem length_hash (x) : ((Statements.hash x).evaluate h).length = 32 := by
  simp [Statements.hash, digestBytes, littleEndian]

theorem length_cell (state) (c : FlashProve.Compiler.Cell) : ((c.value state).evaluate h).length = 32 := by
  cases c <;> exact length_hash (h := h) _

theorem coins_coinsFrom (state count) : Coins count ((coinsFrom state count).evaluate h) := by
  simp only [coinsFrom, DeterministicAlgorithm.evaluate_mapM]
  exact ⟨by simp, fun c m => by obtain ⟨_, _, rfl⟩ := List.mem_map.1 m; exact length_hash _⟩

theorem src_drops (L : FlashProve.Iop.Layout) (src : FlashProve.Iop.Prover ℕ β) : src.Drops → ∀ i j k found salts t trees file,
    ((((src.dress L i j k found).salted salts).run t trees file).evaluate h).2.2 = false := by
  induction src with
  | done b kept =>
    intro d _ _ _ found _ _ _ _
    show (kept && found) = false
    simp only [FlashProve.Iop.Prover.Drops] at d; simp [d]
  | message _ _ ih => intro d; intros; exact ih d ..
  | oracle _ _ _ _ ih | answer _ _ _ ih =>
    intro d; intros
    simp only [FlashProve.Iop.Prover.dress, FlashProve.Compiler.Strategy.salted, FlashProve.Compiler.Strategy.run, Src.evaluate_bind]
    exact ih d ..
  | toss count next ih =>
    intro d i j; intros
    simp only [FlashProve.Iop.Prover.dress]
    split <;> cases L.cells j <;>
      simp only [Option.elim, FlashProve.Compiler.Strategy.salted, FlashProve.Compiler.Strategy.run, Src.evaluate_bind,
        FlashProve.Compiler.evaluate_mapM] <;>
      exact ih _ (d _ ⟨by simp, fun c m => by obtain ⟨_, _, rfl⟩ := List.mem_map.1 m; exact length_cell ..⟩) ..

def Drops : Strategy → Prop
  | .done kept => kept = false
  | .message _ next | .oracle _ next => Drops next
  | .toss next => ∀ n coins, Coins n coins → Drops (next coins)

theorem drops_of (src : FlashProve.Iop.Prover ℕ β) : src.Drops → Robust src → Drops (Check.strategyOf src) := by
  induction src with
  | done b kept => intro d _; simpa [FlashProve.Iop.Prover.Drops, Check.strategyOf, Drops] using d
  | message _ _ ih | oracle _ _ _ _ ih | answer _ _ _ ih => exact ih
  | toss count next ih =>
    intro d r n coins c
    obtain ⟨coins', c', e⟩ := r.1 n coins c
    exact ih coins (e ▸ d _ c') (r.2 _)

theorem write_drops (salts) (v : Verifier α) : ∀ s, Drops s → ∀ i t sent file y,
    (v.write salts s i t sent file).evaluate h = some y → y.2.2 = false := by
  induction v with
  | accept a =>
    intro s d i t sent file y e
    cases s <;> simp only [Verifier.write, evaluate_pure, reduceCtorEq] at e
    cases e; exact d
  | reject => intro s d i t sent file y e; simp [Verifier.write] at e
  | message n next ih =>
    intro s d i t sent file y e
    cases s <;> simp only [Verifier.write, evaluate_pure, reduceCtorEq] at e
    exact ih _ _ (by exact d) _ _ _ _ _ e
  | oracle _ _ next ih =>
    intro s d i t sent file y e
    cases s <;> simp only [Verifier.write, evaluate_pure, evaluate_bind, reduceCtorEq] at e
    exact ih _ (by exact d) _ _ _ _ _ e
  | toss _ _ next ih =>
    intro s d i t sent file y e
    cases s <;> simp only [Verifier.write, evaluate_pure, evaluate_bind, reduceCtorEq] at e
    exact ih _ _ (by exact d _ _ (coins_coinsFrom ..)) _ _ _ _ _ e
  | query name _ next ih =>
    intro s d i t sent file y e
    simp only [Verifier.write] at e
    split at e <;> simp only [evaluate_pure, evaluate_bind, reduceCtorEq] at e
    exact ih _ _ d _ _ _ _ _ e

theorem search_eq (bits state tries first) :
    (FlashProve.Compiler.search bits state tries first).evaluate h = (searchFrom bits state tries first).evaluate h := by
  induction tries generalizing first with
  | zero => rfl
  | succ n ih =>
    simp only [search_succ, show number = FlashProve.Compiler.number from number_eq_old, FlashProve.Compiler.search, evaluate_bind, Src.evaluate_bind]
    split
    · next c => erw [if_pos c]; rfl
    · next c => erw [if_neg c]; exact ih _

theorem length_chain (state label data) : ((chain state label data).evaluate h).state.length = 32 := by
  simp only [chain, evaluate_bind, evaluate_pure, length_hash]

theorem length_flush {t : Transcript} (len : t.state.length = 32) : (t.flush.evaluate h).state.length = 32 := by
  unfold Transcript.flush; split; exacts [len, length_chain ..]

theorem length_absorb (t : Transcript) (label data) : ((t.absorb label data).evaluate h).state.length = 32 := by
  simp only [Transcript.absorb, evaluate_bind, length_chain]

theorem flush_absorb (t : Transcript) (label data) :
    ((t.absorb label data).evaluate h).flush.evaluate h = (t.absorb label data).evaluate h := by
  rw [Transcript.flush, if_pos]; rfl
  simp only [Transcript.absorb, chain, evaluate_bind, evaluate_pure]

theorem toss_inv {v : Verifier α} {out : α → γ} {L : FlashProve.Iop.Layout} {count rest i j k}
    (e : v.toRounds out = (FlashProve.Iop.Verifier.toss count rest).dress L i j k) :
    ∃ next cell, v = .toss (L.work j) count next ∧ L.cells j = some cell ∧
      (List.range count).map cell = (List.range count).map .place ∧
      ∀ coins, (next coins).toRounds out = (rest coins).dress L i (j + 1) k := by
  simp only [FlashProve.Iop.Verifier.dress] at e
  cases v <;> simp only [Verifier.toRounds] at e <;> cases c : L.cells j <;> simp only [c, Option.elim] at e <;>
    split_ifs at e <;> simp only [reduceCtorEq, FlashProve.Compiler.Rounds.work.injEq, FlashProve.Compiler.Rounds.draw.injEq, and_false] at e
  · obtain rfl : _ = count := by simpa using congrArg List.length e.1
    exact ⟨_, _, by simp only [*], rfl, e.1.symm, congrFun e.2⟩
  · obtain rfl : _ = count := by simpa using congrArg List.length e.2.1
    exact ⟨_, _, by rw [e.1], rfl, e.2.1.symm, congrFun e.2.2⟩

/-- One attempt: the page's writer against the implementation's, where the implementation's verifier accepts its prover. -/
theorem write_ends (finds : SearchesFind h) {L : FlashProve.Iop.Layout} (light : ∀ j, L.work j ≤ 32) {ok : ℕ → Prop}
    {mayDrop : Prop} {agree : β → γ → Prop} {out : α → γ} (salts : ℕ × ℕ → Bytes) (src : FlashProve.Iop.Prover ℕ β) :
    ∀ (v : Verifier α) (w : FlashProve.Iop.Verifier ℕ γ) (i j k) (salts' : ℕ × ℕ → Bytes) (t : Transcript) (words sent trees file),
      v.toRounds out = w.dress L i j k → w.Accepts mayDrop agree src words → Robust src → Sends ok src i →
      (∀ n place, ok (n + i) → salts' (n, place) = salts (n + i, place)) → t.state.length = 32 → Holds words sent trees →
      Ends mayDrop (fun b a => agree b (out a)) ((v.write salts (Check.strategyOf src) i t sent file).evaluate h)
        ((((src.dress L i j k true).salted salts').run t.toSrc trees file).evaluate h) := by
  induction src <;> intro v w i j k salts' t words sent trees file e accepts robust sends near len holds <;>
    unfold FlashProve.Iop.Verifier.Accepts at accepts <;>
    refine accepts.elim (fun d => .inl ⟨d.1, src_drops L _ d.2 .., write_drops _ _ _ (drops_of _ d.2 robust) _ _ _ _⟩) ?_
  case done b kept =>
    rintro ⟨o, rfl, a⟩
    cases v <;> simp only [Verifier.toRounds, FlashProve.Iop.Verifier.dress, reduceCtorEq] at e
    · cases e
      exact .inr ⟨_, by cases kept <;> rfl, a⟩
    · split at e <;> cases e
  case message bytes next ih =>
    rintro ⟨rest, rfl, a⟩
    cases v <;> simp only [Verifier.toRounds, FlashProve.Iop.Verifier.dress, reduceCtorEq] at e
    · injection e with _ e
      exact ih _ _ i j k salts' { t with pending := t.pending ++ bytes } _ _ _ _ (congrFun e bytes) a robust sends near len holds
    · split at e <;> cases e
  case oracle name size symbols next ih =>
    rintro ⟨rest, rfl, a⟩
    cases v <;> simp only [Verifier.toRounds, FlashProve.Iop.Verifier.dress, reduceCtorEq] at e
    case toss => split at e <;> cases e
    next own format v =>
    injection e with en shape e
    subst en
    have tree := build_same (h := h) format (fun place => salts (i, place)) symbols
      (format.toShape.salted (fun place => ([], symbols place)) (salts' ⟨0, ·⟩)) fun place _ => by
        simpa [FlashProve.Compiler.TreeShape.salted] using near 0 place (by simpa using sends.1)
    simp only [FlashProve.Iop.Prover.dress, FlashProve.Compiler.Strategy.salted, FlashProve.Compiler.Strategy.run, Src.evaluate_bind,
      Check.strategyOf, Verifier.write, evaluate_bind, ← shape, tree.1, absorb_eq]
    refine ih _ _ _ _ _ _ _ _ _ _ _ e a robust sends.2 (fun n place o => ?_) (length_absorb ..) (holds.cons _ (fun _ _ => rfl) ?_)
    · rw [show n + (i + 1) = n + 1 + i by omega] at o ⊢; exact near _ _ o
    · rwa [← show format.symbols = size.symbols from congrArg (·.leaves) shape]
  case toss count next ih =>
    rintro ⟨rest, rfl, a⟩
    obtain ⟨v, cell, rfl, c, cells, e⟩ := toss_inv e
    have drawn (state) : (((List.range count).map FlashProve.Compiler.Cell.place).mapM fun cell => FlashProve.Compiler.Cell.value state cell).evaluate h =
        (coinsFrom state count).evaluate h := by
      simp only [coinsFrom, DeterministicAlgorithm.evaluate_mapM, FlashProve.Compiler.evaluate_mapM, List.map_map]; rfl
    have state (t : Transcript) : t.toSrc.state = t.state := rfl
    by_cases z : L.work j = 0
    · simp only [FlashProve.Iop.Prover.dress, if_pos z, c, Option.elim, cells, FlashProve.Compiler.Strategy.salted,
        FlashProve.Compiler.Strategy.run, Src.evaluate_bind, Check.strategyOf, Verifier.write, evaluate_bind, evaluate_pure,
        flush_eq, absorb_eq, drawn, state]
      exact ih _ _ _ _ _ _ _ _ _ _ _ _ (e _) (a _ (coins_coinsFrom ..)) (robust.2 _) (sends _) near (length_absorb ..) holds
    · have found := finds _ (light j) _ (length_flush (h := h) len)
      obtain ⟨n, found⟩ := Option.isSome_iff_exists.1 found
      have found' := (search_eq ..).symm.trans found
      rw [← search_from] at found'
      simp only [FlashProve.Iop.Prover.dress, if_neg z, c, Option.elim, cells, FlashProve.Compiler.Strategy.salted,
        FlashProve.Compiler.Strategy.run, Src.evaluate_bind, Check.strategyOf, Verifier.write, evaluate_bind, evaluate_pure,
        flush_eq, absorb_eq, drawn, state, found, found', flush_absorb, reduceCtorEq, false_and, if_false, List.append_nil,
        Option.isSome_some, Bool.and_self]
      exact ih _ _ _ _ _ _ _ _ _ _ _ _ (e _) (a _ (coins_coinsFrom ..)) (robust.2 _) (sends _) near (length_absorb ..) holds
  case answer names places next ih =>
    rintro ⟨rest, opened, rfl, found, ranged, a⟩
    cases v <;> simp only [Verifier.toRounds, FlashProve.Iop.Verifier.dress, reduceCtorEq] at e
    case toss => split at e <;> cases e
    next name _ v =>
    injection e with en ep marked e
    subst en ep
    obtain ⟨word, rfl, looked⟩ := List.map_eq_singleton_iff.1 found.symm
    obtain ⟨⟨own, tree⟩, tree', l, l', same, t'⟩ := holds name word looked.symm
    have lt p m := (ranged word (List.mem_singleton_self _) p m).1
    simp only [FlashProve.Iop.Prover.dress, FlashProve.Compiler.Strategy.salted, FlashProve.Compiler.Strategy.run, Src.evaluate_bind,
      Check.strategyOf, Verifier.write, evaluate_bind, ← marked, l, l', List.filterMap_cons, List.filterMap_nil, List.flatMap_cons,
      List.flatMap_nil, List.append_nil, t'.2 _ lt, Bool.false_eq_true, if_false, flush_eq]
    rw [List.map_congr_left fun p m => same p (lt p m)]
    exact ih _ _ _ _ _ _ _ _ _ _ _ (congrFun e [List.map word.2 _]) a robust sends near (length_flush len) holds

theorem opened_build (format : OracleFormat) {salt : ℕ → Bytes} (full : format.rule.toSrc.saltLength = 0 ∨ ∀ i, (salt i).length = 32) (symbol) :
    Opened h format (symbol, (format.build salt symbol).evaluate h) := fun places ok rest => by
  have t := build_same (h := h) format salt symbol (fun i => (salt i, symbol i)) fun _ _ => rfl
  rw [opening_same, ← t.1, ← t.2 _ fun i m => (ok i m).1]
  exact format.toShape.opening_build h _ places (fun i m => ⟨(ok i m).1, (ok i m).2, full.imp_right (· i)⟩) rest

/-- Each of the implementation's words has been sent, and opens under its root. -/
def Reads (h : Hash) (words : FlashProve.Iop.Words ℕ) (sent : List SentOracle) (roots : List (ℕ × OracleFormat × Bytes)) : Prop :=
  ∀ name w, words.lookup name = some w → ∃ x ∈ sent.lookup name, ∃ format, roots.lookup name = some (format, x.2.root) ∧
    w.1.symbols = format.symbols ∧ w.1.symbolLength = format.symbolLength ∧ (∀ p < format.symbols, x.1 p = w.2 p) ∧ Opened h format x

theorem Reads.nil {sent roots} : Reads h [] sent roots := nofun

theorem Reads.cons {words sent roots} (k : Reads h words sent roots) (name) {size : FlashProve.Iop.Size} {format : OracleFormat} {x symbols}
    (a : size.symbols = format.symbols) (b : size.symbolLength = format.symbolLength) (same : ∀ p < format.symbols, x.1 p = symbols p) (o : Opened h format x) :
    Reads h ((name, size, symbols) :: words) ((name, x) :: sent) ((name, format, x.2.root) :: roots) := by
  intro other w e
  simp only [List.lookup_cons] at e ⊢
  split at e
  · cases e; exact ⟨x, rfl, format, rfl, a, b, same, o⟩
  · exact k other w e

/-- An attempt that the implementation's verifier accepts is dropped, or read as it was written. -/
theorem write_steady (finds : SearchesFind h) {L : FlashProve.Iop.Layout} (light : ∀ j, L.work j ≤ 32)
    {mayDrop : Prop} {agree : β → γ → Prop} {out : α → γ} {salts : ℕ × ℕ → Bytes} (full : ∀ x, (salts x).length = 32) (src : FlashProve.Iop.Prover ℕ β) :
    ∀ (v : Verifier α) (w : FlashProve.Iop.Verifier ℕ γ) (i j k) (t : Transcript) (words sent roots),
      v.toRounds out = w.dress L i j k → w.Accepts mayDrop agree src words → Robust src → t.state.length = 32 → Reads h words sent roots →
      (mayDrop ∧ ∀ file y, (v.write salts (Check.strategyOf src) i t sent file).evaluate h = some y → y.2.2 = false) ∨
        InStep h salts v (Check.strategyOf src) i t sent roots := by
  induction src <;> intro v w i j k t words sent roots e accepts robust len reads <;>
    unfold FlashProve.Iop.Verifier.Accepts at accepts <;>
    refine accepts.elim (fun d => .inl ⟨d.1, fun _ => write_drops _ _ _ (drops_of _ d.2 robust) _ _ _ _⟩) ?_
  case done b kept =>
    rintro ⟨o, rfl, a⟩
    cases v <;> simp only [Verifier.toRounds, FlashProve.Iop.Verifier.dress, reduceCtorEq] at e
    · exact .inr trivial
    · split at e <;> cases e
  case message bytes next ih =>
    rintro ⟨rest, rfl, a⟩
    cases v <;> simp only [Verifier.toRounds, FlashProve.Iop.Verifier.dress, reduceCtorEq] at e
    · injection e with l e
      exact (ih _ _ i j k { t with pending := t.pending ++ bytes } _ _ _ (congrFun e bytes) a robust len reads).imp
        (And.imp_right fun d _ => d _) (⟨l.symm, ·⟩)
    · split at e <;> cases e
  case oracle name size symbols next ih =>
    rintro ⟨rest, rfl, a⟩
    cases v <;> simp only [Verifier.toRounds, FlashProve.Iop.Verifier.dress, reduceCtorEq] at e
    case toss => split at e <;> cases e
    next own format v =>
    injection e with en shape e
    subst en
    simp only [Check.strategyOf, Verifier.write, evaluate_bind, InStep]
    exact (ih _ _ _ _ _ _ _ _ _ e a robust (length_absorb ..) (reads.cons _ (congrArg (·.leaves) shape).symm (congrArg (·.leafLength) shape).symm
      (fun _ _ => rfl) (opened_build format (.inr fun _ => full _) _))).imp_left (And.imp_right fun d _ => d _)
  case toss count next ih =>
    rintro ⟨rest, rfl, a⟩
    obtain ⟨v, cell, rfl, c, cells, e⟩ := toss_inv e
    by_cases z : L.work j = 0
    · simp only [Check.strategyOf, Verifier.write, evaluate_bind, evaluate_pure, InStep, if_pos z]
      exact (ih _ _ _ _ _ _ _ _ _ _ (e _) (a _ (coins_coinsFrom ..)) (robust.2 _) (length_absorb ..) reads).imp
        (And.imp_right fun d _ => d _) (⟨fun n => (n z).elim, ·⟩)
    · have found := finds _ (light j) _ (length_flush (h := h) len)
      rw [search_eq, ← search_from] at found
      simp only [Check.strategyOf, Verifier.write, evaluate_bind, evaluate_pure, InStep, if_neg z]
      exact (ih _ _ _ _ _ _ _ _ _ _ (e _) (a _ (coins_coinsFrom ..)) (robust.2 _) (length_absorb ..) reads).imp
        (And.imp_right fun d _ => d _) (⟨fun _ => ⟨light j, found⟩, ·⟩)
  case answer names places next ih =>
    rintro ⟨rest, opened, rfl, found, ranged, a⟩
    cases v <;> simp only [Verifier.toRounds, FlashProve.Iop.Verifier.dress, reduceCtorEq] at e
    case toss => split at e <;> cases e
    next name _ v =>
    injection e with en ep marked e
    subst en ep
    obtain ⟨word, rfl, looked⟩ := List.map_eq_singleton_iff.1 found.symm
    obtain ⟨⟨own, tree⟩, l, format, l', n, n', same, o⟩ := reads name word looked.symm
    have lt p m := ranged word (List.mem_singleton_self _) p m
    have alike := List.map_congr_left fun p m => same p (n ▸ (lt p m).1)
    have := ih _ _ _ _ _ _ _ _ _ (congrFun e [List.map word.2 _]) a robust (length_flush (h := h) len) reads
    rw [← alike] at this
    refine this.imp (And.imp_right fun d file y => ?_) fun k => ?_
    · simp only [Check.strategyOf, Verifier.write, show sent.lookup name = _ from l, evaluate_bind]; exact d _ y
    · rw [InStep]; exact ⟨_, l, _, l', o _ fun p m => ⟨n ▸ (lt p m).1, by rw [same p (n ▸ (lt p m).1), (lt p m).2, n']⟩, k⟩

/-- Both attempts: the page's choice between them is the implementation's. -/
theorem twoAttempts_eq {agree : β → α → Prop} {attempt : Bool → DeterministicAlgorithm (Option (Bytes × α × Bool))}
    {attempts : FlashProve.Compiler.Attempts ℕ β} {label statement trees}
    (ends : ∀ second : Bool, Ends (¬second) agree ((attempt second).evaluate h) (((attempts second).2.run
      ((FlashProve.Compiler.chain (FlashProve.Compiler.littleEndian 32 0) label (statement (attempts second).1)).evaluate h)
        trees []).evaluate h)) :
    ∃ second file a b kept, (twoAttempts attempt).evaluate h = (second, file, some a) ∧
      (attempts.write true label statement trees).evaluate h = ((attempts second).1, file, b, kept) ∧ agree b a := by
  obtain ⟨d, -⟩ | ⟨a, last, agrees⟩ := ends true
  · exact (d rfl).elim
  simp only [twoAttempts, FlashProve.Compiler.Attempts.write, evaluate_bind, Src.evaluate_bind, Src.evaluate_pure]
  have first := ends false
  generalize (attempt false).evaluate h = o at first
  generalize VerifiableInference.DeterministicOracleAlgorithm.evaluate h (FlashProve.Compiler.Strategy.run (attempts false).2 _ _ _) = o' at first
  obtain ⟨file, b, _ | _⟩ := o'
  · have : ∀ y, o = some y → y.2.2 = false := first.elim (·.2.2) (by rintro ⟨_, rfl, _⟩ _ ⟨⟩; rfl)
    generalize hz : VerifiableInference.DeterministicOracleAlgorithm.evaluate h (FlashProve.Compiler.Strategy.run (attempts true).2 _ _ _) = z at last agrees
    refine ⟨true, z.1, a, z.2.1, z.2.2, ?_, by simp [hz], agrees⟩
    obtain _ | ⟨_, _, _ | _⟩ := o
    · simp [last]
    · simp [last]
    · cases this _ rfl
  · obtain ⟨-, ⟨⟩, -⟩ | ⟨a, rfl, agrees⟩ := first
    exact ⟨false, file, a, b, true, rfl, by simp, agrees⟩

end Proofs.Writer
