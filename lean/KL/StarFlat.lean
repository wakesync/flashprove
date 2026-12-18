-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/StarFlat.lean: lengths of openings, files that tell their own form, and a prover along fixed coins. -/
import KL.Star
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
noncomputable section
open scoped ENNReal Classical
namespace FlashProve.Compiler.Star
open VerifiableInference Ride Counted
open RandomizedOracleAlgorithm (each)
attribute [-simp] evaluate_hash
local notation "DA" => DeterministicOracleAlgorithm
section
def openingLength (shape : TreeShape) (places : List ℕ) : ℕ := (((shape.build fun _ => (List.replicate 32 0, List.replicate shape.leafLength 0)).evaluate fun _ => default).opening places).length
def All32 (l : List Bytes) : Prop := ∀ d ∈ l, d.length = 32
def Level (a b : List (List Bytes)) : Prop := List.Forall₂ (fun x y => All32 x ∧ All32 y ∧ x.length = y.length) a b
theorem levelsAbove_alike (h h' : Hash) : ∀ (k : ℕ) (l l' : List Bytes), All32 l → All32 l' → l.length = l'.length → Level ((levelsAbove k l).evaluate h) ((levelsAbove k l').evaluate h')
  | 0, _, _, a, a', e => .cons ⟨a, a', e⟩ .nil
  | k + 1, l, l', a, a', e => by
    simp only [levelsAbove, evaluate_bind, evaluate_pure]
    exact .cons ⟨a, a', e⟩ (levelsAbove_alike h h' k _ _ ((levelAbove_facts h l).2.1 a) ((levelAbove_facts h' l').2.1 a') (by rw [(levelAbove_facts h l).1, (levelAbove_facts h' l').1, e]))
theorem length_flatMap_const {α : Type} (f : α → Bytes) (k : ℕ) : ∀ l : List α, (∀ a ∈ l, (f a).length = k) → (l.flatMap f).length = k * l.length
  | [], _ => rfl
  | a :: l, e => by
    rw [List.flatMap_cons, List.length_append, e a List.mem_cons_self, length_flatMap_const f k l fun b m => e b (List.mem_cons_of_mem _ m), List.length_cons]; ring
theorem neighbours_alike {a b : List (List Bytes)} (alike : Level a b) : ∀ places, (neighbours a places).length = (neighbours b places).length := by
  induction alike with
  | nil => exact fun _ => rfl
  | @cons x y a b e rest ih =>
    intro places
    cases rest with
    | nil => rfl
    | cons e' rest' =>
      have one : ∀ z : List Bytes, All32 z → (((places.map (· ^^^ 1)).filter fun place => place < z.length ∧ place ∉ places).flatMap (z.getD · [])).length =
          32 * ((places.map (· ^^^ 1)).filter fun place => place < z.length ∧ place ∉ places).length := fun z all =>
        length_flatMap_const _ _ _ fun p m => by
          have lt : p < z.length := by simpa using (of_decide_eq_true (List.mem_filter.1 m).2).1
          rw [List.getD_eq_getElem _ _ lt]; exact all _ (List.getElem_mem lt)
      simp only [neighbours, List.length_append, one x e.1, one y e.2.1, ih]
      rw [e.2.2]
theorem opening_length (h : Hash) (shape : TreeShape) (leaves : Leaves) (places : List ℕ) (fits : ∀ place ∈ places, (leaves place).1.length = 32 ∧ (leaves place).2.length = shape.leafLength) :
    (((shape.build leaves).evaluate h).opening places).length = openingLength shape places := by
  have form (h : Hash) (leaves : Leaves) : let d := ((List.range shape.leaves).mapM fun place => shape.rule.hash place (leaves place).1 (leaves place).2).evaluate h
      All32 d ∧ d.length = shape.leaves := by simp [All32, length_leafHash]
  have alike (h h' : Hash) {l l' : List Bytes} (a : All32 l) (a' : All32 l') (e : l.length = l'.length) : Level ((levels l).evaluate h) ((levels l').evaluate h') := by
    unfold levels; rw [e]; exact levelsAbove_alike h h' _ _ _ a a' e
  unfold openingLength
  generalize e₀ : (fun _ : ℕ => ((List.replicate 32 0, List.replicate shape.leafLength 0) : Bytes × Bytes)) = leaves'
  generalize (fun _ => default : Hash) = h'
  obtain ⟨a, e⟩ := form h leaves
  obtain ⟨a', e'⟩ := form h' leaves'
  have contents : (places.flatMap fun place => (leaves place).1.take shape.rule.saltLength ++ (leaves place).2).length =
      (places.flatMap fun place => (leaves' place).1.take shape.rule.saltLength ++ (leaves' place).2).length := by
    simp only [List.length_flatMap]
    exact congrArg List.sum (List.map_congr_left fun p m => by simp only [← e₀, List.length_append, List.length_take, List.length_replicate, fits p m])
  have beside : ∀ z : List Bytes, All32 z → ((besideInFours places).flatMap (z.getD · (littleEndian 32 0))).length = 32 * (besideInFours places).length := fun z all =>
    length_flatMap_const _ _ _ fun p _ => by
      by_cases lt : p < z.length
      · rw [List.getD_eq_getElem _ _ lt]; exact all _ (List.getElem_mem lt)
      · rw [List.getD_eq_default _ _ (by omega)]; exact length_zeros
  simp only [TreeShape.build, evaluate_bind]
  generalize DeterministicOracleAlgorithm.evaluate h (List.mapM _ (List.range shape.leaves)) = d at a e
  generalize DeterministicOracleAlgorithm.evaluate h' (List.mapM _ (List.range shape.leaves)) = d' at a' e'
  split <;> simp only [evaluate_bind, evaluate_pure, List.length_append, contents]
  · rw [beside _ a, beside _ a', neighbours_alike (alike h h' (levelOfFours_facts h d).2.1 (levelOfFours_facts h' d').2.1 (by rw [(levelOfFours_facts h d).1, (levelOfFours_facts h' d').1, e, e']))]
  · rw [neighbours_alike (alike h h' a a' (e.trans e'.symm))]
end

/-! ## Files that tell their form -/
instance : Countable UInt8 := Function.Injective.countable (f := UInt8.toNat) fun _ _ => UInt8.toNat_inj.1
deriving instance Countable for Cell
deriving instance Countable for Step
section
variable {α : Type} [Countable α]
def spelt (a : α) : Bytes := List.replicate ((exists_injective_nat α).choose a) 1 ++ [0]
theorem spelt_inj {a b : α} {u v} (e : spelt a ++ u = spelt b ++ v) : a = b ∧ u = v := by
  have := congrArg (fun l => (l.takeWhile (· = 1)).length) e
  simp [spelt, List.takeWhile_append, List.takeWhile_replicate] at this
  obtain rfl := (exists_injective_nat α).choose_spec this
  exact ⟨rfl, List.append_cancel_left e⟩
def hollow (b : Bytes) : Bytes := List.replicate b.length 0
def Step.blank : Step → Step | .root b => .root (hollow b) | .answer parts marked => .answer (parts.map (Sum.map hollow id)) marked | s => s
def Step.bytes : Step → Bytes | .root b => b | .answer parts _ => parts.flatMap (Sum.elim id fun _ => []) | _ => []
theorem lists_inj {A B : Type} {f : A → B} {g : A → Bytes} (one : ∀ x y u v, f x = f y → g x ++ u = g y ++ v → x = y ∧ u = v) : ∀ (l l' : List A) u v, l.map f = l'.map f → l.flatMap g ++ u = l'.flatMap g ++ v → l = l' ∧ u = v
  | [], [], _, _, _, e => ⟨rfl, e⟩
  | x :: l, y :: l', u, v, a, e => by
    simp only [List.map_cons, List.cons.injEq, List.flatMap_cons, List.append_assoc] at a e
    obtain ⟨rfl, e'⟩ := one _ _ _ _ a.1 e
    exact (lists_inj one l l' u v a.2 e').imp_left (congrArg _)
def code (x : α × List Step) : Bytes := spelt (x.1, x.2.map Step.blank) ++ x.2.flatMap Step.bytes
theorem code_inj : Function.Injective (code (α := α)) := fun x y e => by
  obtain ⟨a, b⟩ := spelt_inj e
  have one (x y u v) (a : hollow x = hollow y) (e : x ++ u = y ++ v) : x = y ∧ u = v := List.append_inj e (by simpa [hollow] using congrArg List.length a)
  refine Prod.ext (Prod.mk.inj a).1 (lists_inj (fun x y u v a e => ?_) _ _ [] [] (Prod.mk.inj a).2 (congrArg (· ++ []) b)).1
  cases x <;> cases y <;> simp only [Step.blank, Step.bytes, reduceCtorEq, List.nil_append, Step.root.injEq, Step.answer.injEq] at a e ⊢
  case root.root => exact one _ _ _ _ a e
  case answer.answer =>
    refine (lists_inj (fun x y u v a e => ?_) _ _ _ _ a.1 e).imp_left (⟨·, a.2⟩)
    cases x <;> cases y <;> simp only [Sum.map, Sum.elim_inl, Sum.elim_inr, Function.comp, reduceCtorEq, Sum.inl.injEq, id] at a e ⊢
    exacts [one _ _ _ _ a e, ⟨a, e⟩]
  all_goals exact ⟨a, e⟩
def decode (file : Bytes) : Option (α × List Step) := Function.partialInv code file
theorem decode_code (x : α × List Step) : decode (code x) = some x := Function.partialInv_left code_inj x
theorem decode_nil : decode (α := α) [] = none := dif_neg fun ⟨_, e⟩ => by simp [code, spelt] at e
end

/-! ## Provers without tosses -/
section
variable {N α β : Type} [DecidableEq N]
/-- A message, in a state of its own. -/
def telling (m : Bytes) (next : Strategy N α) : Strategy N α := .message m (.answer [] [] false next)
/-- Openings of given trees. -/
def showing : List (N × List ℕ) → Strategy N (Unit × Bool)
  | [] => .done ((), true)
  | x :: l => .answer [x.1] x.2 false (showing l)
theorem showing_salted (σ) : ∀ l : List (N × List ℕ), (showing l).salted σ = showing l
  | [] => rfl
  | _ :: l => congrArg _ (showing_salted σ l)
theorem showing_withSalt (a b c) : ∀ l : List (N × List ℕ), (showing l).withSalt a b c = showing l
  | [] => rfl
  | _ :: l => congrArg _ (showing_withSalt a b c l)
theorem showing_facts (trees : List (N × TreeShape)) : ∀ l : List (N × List ℕ), (showing l).EvenLeaves ∧ (showing l).Sends [] ∧ (showing l).dropped = 0 ∧
    ((∀ x ∈ l, ∃ shape ∈ trees.lookup x.1, ∀ place ∈ x.2, place < shape.leaves) → (showing l).Regular trees 0) ∧ ∀ t trees file, t.pending = [] → Few ((showing l).run t trees file) 0 fun y => y.2.2 = true
  | [] => ⟨trivial, trivial, if_pos rfl, fun _ => trivial, fun _ _ _ _ => done rfl⟩
  | x :: l => have ⟨a, b, c, d, e⟩ := showing_facts trees l
    ⟨a, b, c, fun k => ⟨List.forall_mem_singleton.2 (k x (.head _)), d fun y m => k y (.tail _ m)⟩, fun t _ _ p => by simpa only [showing, Strategy.run, Transcript.flush, p, if_true, Bool.false_eq_true, if_false, pure_bind] using e t _ _ p⟩
theorem showing_play (τ given) : ∀ (l : List (N × List ℕ)) moves, (showing l).play τ given moves [] =
    ⟨moves ++ l.map fun x => .answer [x.1] x.2 false ((given.lookup x.1).toList.map fun o => x.2.map fun p => (o.2 p).2), ((), true), []⟩
  | [], _ => by simp [showing, Strategy.play]
  | x :: l, _ => by
    simp only [showing, Strategy.play, showing_play τ given l, List.reverse_nil, List.nil_append, List.append_assoc, List.map_cons, List.singleton_append, List.filterMap_cons, List.filterMap_nil]
    cases given.lookup x.1 <;> rfl
theorem showing_run (h trees) : ∀ (l : List (N × List ℕ)) t file, ((showing l).run t trees file).evaluate h = (file ++ l.flatMap fun x => (trees.lookup x.1).elim [] (·.opening x.2), (), true)
  | [], _, _ => by simp [showing, Strategy.run]
  | x :: l, _, _ => by
    simp only [showing, Strategy.run, evaluate_bind, showing_run h trees l, List.flatMap_cons, List.append_assoc, List.filterMap_cons, List.filterMap_nil]
    cases trees.lookup x.1 <;> simp
theorem states_answers {A : Type} (f : A → List N × List ℕ × List (List Bytes)) : ∀ l : List A, states (l.map fun x => Move.answer (f x).1 (f x).2.1 false (f x).2.2) false = 0
  | [] => rfl
  | _ :: l => by simp [states, states_answers f l]
theorem few_telling {m} {s : Strategy N α} {q Q} (k : ∀ t trees file, t.pending = [] → Few (s.run t trees file) q Q) (t trees file) : Few ((telling m s).run t trees file) (q + 1) Q := by
  simp only [telling, Strategy.run, Bool.false_eq_true, if_false, Transcript.flush]
  split
  · next e => exact few_le' (k _ _ _ e)
  · exact ⟨Nat.succ_pos _, fun _ => k _ _ _ rfl⟩
where few_le' {x : DA (Bytes × α)} {q Q} (k : Few x q Q) : Few x (q + 1) Q := Counted.mono k (fun _ => id) (Nat.le_succ _)
variable (τ : Tosses) (a b : N)
/-- The oracles along given coins, and the answers on them. -/
def along : Strategy N α → ℕ → Strategy N (Unit × Bool)
  | .done _, _ => .done ((), true)
  | .message _ next, k => along next k
  | .oracle name shape leaves next, k => .oracle name shape leaves (along next k)
  | .coins count next, k => along (next (values τ k count)) (k + 1)
  | .draw cells next, k => along (next (values τ k cells.length)) (k + 1)
  | .answer names places _ next, k => .answer (names.filter fun n => n ≠ a ∧ n ≠ b) places false (along next k)
  | .work _ next, k => along (next true) k
def ownMove : Move N → List (Move N)
  | .oracle name shape => [.oracle name shape]
  | .answer names places _ found => [.answer (names.filter fun n => n ≠ a ∧ n ≠ b) places false (((names.zip found).filter fun z => z.1 ≠ a ∧ z.1 ≠ b).map (·.2))]
  | _ => []
def skeleton : List (Move N) → List (N × TreeShape) → List Step
  | [], _ => []
  | .message m :: l, own => .message m :: skeleton l own
  | .oracle name shape :: l, own => .root (List.replicate 32 0) :: skeleton l ((name, shape) :: own)
  | .coins c :: l, own => .coins c :: skeleton l own
  | .draw c :: l, own => .draw c :: skeleton l own
  | .work c :: l, own => .work c :: skeleton l own
  | .answer names places marked _ :: l, own => .answer (names.filterMap fun name => (own.lookup name).elim (if name = a then some (.inr (false, places)) else if name = b then some (.inr (true, places)) else none)
      fun shape => some (.inl (List.replicate (openingLength shape places) 0))) marked :: skeleton l own
theorem along_form (s : Strategy N α) : ∀ k shapes, (along τ a b s k).dropped = 0 ∧ (s.Sends shapes → (along τ a b s k).Sends shapes) := by
  induction s with
  | done => exact fun _ _ => ⟨if_pos rfl, id⟩
  | message _ _ ih | answer _ _ _ _ ih => exact ih
  | oracle _ _ _ _ ih => exact fun k l => ⟨(ih k l).1, .imp_right (ih k _).2⟩
  | coins _ _ ih | draw _ _ ih | work _ _ ih => exact fun _ l => ⟨(ih _ _ l).1, fun x => (ih _ _ l).2 (x _)⟩
/-- Some answers lead to the result. -/
inductive Reach : DA α → α → Prop
  | done (y : α) : Reach (.done y) y
  | query {x k y} (d : Digest) : Reach (k d) y → Reach (.query x k) y
theorem Reach.few {x : DA α} {y} (r : Reach x y) {f : α → DA β} : ∀ {q}, Few (x >>= f) q Any → Few (f y) q Any := by
  induction r with
  | done => exact id
  | query d _ ih => exact fun k => few_le (ih (k.2 d)) (Nat.sub_le ..)
theorem Reach.bind {x : DA α} {y} (r : Reach x y) {f : α → DA β} {z} (k : Reach (f y) z) : Reach (x >>= f) z := by
  induction r with
  | done => exact k
  | query d _ ih => exact .query d (ih k)
theorem reach_some : ∀ x : DA α, ∃ y, Reach x y
  | .done a => ⟨a, .done a⟩
  | .query _ k => (reach_some (k default)).imp fun _ => .query default
theorem reach_cells {A : Type} {f : A → DA Bytes} (one : ∀ x d, Reach (f x) (digestBytes d)) : ∀ (l : List A) (g : ℕ → Digest), Reach (l.mapM f) ((List.range l.length).map fun i => digestBytes (g i))
  | [], _ => .done _
  | x :: l, g => by
    rw [List.mapM_cons, List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map]
    exact (one x _).bind ((reach_cells one l (g ·.succ)).bind (.done _))
theorem few_other {γ : Type} {f : α → DA β} {g : α → DA γ} (k : ∀ y q, Few (f y) q Any → Few (g y) q Any) : ∀ (x : DA α) q, Few (x >>= f) q Any → Few (x >>= g) q Any
  | .done y, q, u => k y q u
  | .query _ n, _, u => ⟨u.1, fun d => few_other k (n d) _ (u.2 d)⟩
theorem few_along (s : Strategy N α) : ∀ k q t trees file, Few (s.run t trees file) q Any → (∀ trees, Few (steps τ a b s k trees) q Any) ∧ ∀ t trees file, t.pending = [] → Few ((along τ a b s k).run t trees file) q Any := by
  have more {x : DA (List Step)} {q} {y : Step} (u : Few x q Any) : Few (do pure (y :: (← x))) q Any := step u (fun _ _ => done trivial) le_rfl
  have skip {A : Type} {x : DA A} {f : A → DA (Bytes × α)} {q} (u : Few (x >>= f) q Any) : ∃ y, Few (f y) q Any := (reach_some x).imp fun _ r => r.few u
  have cell (state) (c : Cell) (d) : Reach (c.value state) (digestBytes d) := by cases c <;> exact .query d (.done _)
  induction s with
  | done => exact fun _ _ _ _ _ _ => ⟨fun _ => done trivial, fun _ _ _ _ => done trivial⟩
  | message _ _ ih => exact fun k q _ _ _ u => (ih k q _ _ _ u).imp_left fun v _ => more (v _)
  | oracle _ _ _ _ ih =>
    refine fun k q t _ _ u => ⟨fun _ => few_other (fun _ q u => ?_) _ _ u, fun t' _ _ e => few_other (fun _ q u => ?_) _ _ u⟩
    · obtain ⟨_, u⟩ := skip u; exact more ((ih _ _ _ _ _ u).1 _)
    · simp only [Transcript.absorb, bind_assoc] at u ⊢
      obtain ⟨_, u⟩ := skip u
      simp only [Transcript.flush, e, if_true, pure_bind]
      exact ⟨u.1, fun d => (ih _ _ _ _ _ (u.2 d)).2 _ _ _ rfl⟩
  | coins c _ ih =>
    intro k q _ _ _ u
    obtain ⟨t, u⟩ := skip u
    have := (reach_cells (fun i => cell t.state (.coin (t.counter + i))) (List.range c) (τ k)).few u
    rw [List.length_range] at this
    exact (ih _ _ q _ _ _ this).imp_left fun v _ => more (v _)
  | draw c _ ih =>
    intro k q _ _ _ u
    obtain ⟨t, u⟩ := skip u
    obtain ⟨_, u⟩ := skip ((reach_cells (cell t.state) c (τ k)).few u)
    exact (ih _ _ q _ _ _ u).imp_left fun v _ => more (v _)
  | answer _ _ _ _ ih =>
    intro k q _ _ _ u
    obtain ⟨t, u⟩ := skip u
    refine (ih k q _ _ _ u).imp (fun v _ => more (v _)) fun v t _ _ e => ?_
    simpa only [along, Strategy.run, Transcript.flush, e, if_true, Bool.false_eq_true, if_false, pure_bind] using v t _ _ e
  | work bits _ ih =>
    intro k q _ _ _ u
    obtain ⟨t, u⟩ := skip u
    have : Reach (search bits t.state (2 ^ (bits + 9)) 0) (some 0) := by
      obtain ⟨n, e⟩ : ∃ n, 2 ^ (bits + 9) = n + 1 := ⟨_, (Nat.succ_pred_eq_of_pos (Nat.two_pow_pos _)).symm⟩
      rw [e, search]
      refine Reach.bind (.query (fun _ => false) (.done _)) ?_
      dsimp only; rw [if_pos (by rw [show number (digestBytes fun _ => false) = 0 by decide +kernel, Nat.zero_mod])]; exact .done _
    obtain ⟨_, u⟩ := skip (this.few u)
    exact (ih _ _ q _ _ _ u).imp_left fun v _ => more (v _)
def Matches (trees : List (N × Tree)) (own : List (N × TreeShape)) : Prop :=
  List.Forall₂ (fun t o => t.1 = o.1 ∧ ∀ places : List ℕ, (∀ p ∈ places, p < o.2.leaves) → (t.2.opening places).length = openingLength o.2 places) trees own
theorem Matches.lookup {trees own} (m : Matches (N := N) trees own) (n) : trees.lookup n = none ∧ own.lookup n = none ∨ ∃ t o, trees.lookup n = some t ∧ own.lookup n = some o ∧
    ∀ places : List ℕ, (∀ p ∈ places, p < o.leaves) → (t.opening places).length = openingLength o places := by
  induction m with
  | nil => exact .inl ⟨rfl, rfl⟩
  | @cons t o _ _ e _ ih =>
    obtain ⟨x, t⟩ := t; obtain ⟨_, o⟩ := o; obtain ⟨rfl, e⟩ := e
    simp only [List.lookup_cons]
    cases n == x; exacts [ih, .inr ⟨t, o, rfl, rfl, e⟩]
theorem lookup_shape (n : N) : ∀ l : Oracles N, (l.map fun o => (o.1, o.2.1)).lookup n = (l.lookup n).map (·.1)
  | [] => rfl
  | (x, o) :: l => by simp only [List.map_cons, List.lookup_cons, lookup_shape n l]; cases n == x <;> rfl
variable {τ a b} (A B : TreeShape × Leaves)
theorem along_facts (s : Strategy N α) : ∀ moves sent taken, let own := sent.reverse.map fun o => (o.1, o.2.1); let k := Twin.tossesIn moves; let play := s.play τ [(a, A), (b, B)] moves sent
    s.Regular (own ++ [(a, A.1), (b, B.1)]) taken → (∀ o ∈ sent, o.1 ≠ a ∧ o.1 ≠ b) → ∃ rest, play.moves = moves ++ rest ∧ (∀ o ∈ play.sent, o.1 ≠ a ∧ o.1 ≠ b) ∧
    (∀ τ' moves' C, (along τ a b s k).play τ' [(a, C)] moves' sent = ⟨moves' ++ rest.flatMap (ownMove a b), ((), true), play.sent⟩) ∧ (∀ C, (along τ a b s k).Regular (own ++ [(a, C)]) 0) ∧
    ∀ h (σ : ℕ × ℕ → Bytes) trees, (∀ i, (σ i).length = 32) → Matches trees own → let l := (steps τ a b (s.salted σ) k trees).evaluate h
      l.map Step.blank = skeleton a b rest own ∧ ∀ t T file, (((along τ a b s k).salted σ).run t (trees ++ [(a, T)]) file).evaluate h = (file ++ l.flatMap Step.bytes, (), true) := by
  have coins (k c) : Coins c (values τ k c) := ⟨by simp [values], List.forall_mem_map.2 fun _ _ => length_digestBytes _⟩
  induction s with
  | done => exact fun _ _ _ _ o => ⟨[], (List.append_nil _).symm, o, fun _ _ _ => by simp [along, Strategy.play], fun _ => trivial, fun _ _ _ _ _ => ⟨rfl, fun _ _ _ => by simp [along, steps, Strategy.salted, Strategy.run]⟩⟩
  | message m _ ih =>
    intro moves sent _ _ _ _ r o
    obtain ⟨rest, u, v, w, x, y⟩ := ih (moves ++ [.message m]) sent _ r o
    rw [show Twin.tossesIn (moves ++ [.message m]) = Twin.tossesIn moves by simp [Twin.tossesIn]] at w x y
    refine ⟨.message m :: rest, u.trans (List.append_assoc ..), v, w, x, fun h σ trees l c => ?_⟩
    simp only [Strategy.salted, steps, evaluate_bind, evaluate_pure]
    exact (y h σ trees l c).imp_left (congrArg (_ :: ·))
  | work m _ ih =>
    intro moves sent _ _ _ _ r o
    obtain ⟨rest, u, v, w, x, y⟩ := ih true (moves ++ [.work m]) sent _ r.2 o
    rw [show Twin.tossesIn (moves ++ [.work m]) = Twin.tossesIn moves by simp [Twin.tossesIn]] at w x y
    refine ⟨.work m :: rest, u.trans (List.append_assoc ..), v, w, x, fun h σ trees l c => ?_⟩
    simp only [Strategy.salted, steps, evaluate_bind, evaluate_pure]
    exact (y h σ trees l c).imp_left (congrArg (_ :: ·))
  | coins m _ ih =>
    intro moves sent _ _ k _ r o
    obtain ⟨rest, u, v, w, x, y⟩ := ih (values τ k m) (moves ++ [.coins m]) sent _ (r.2 _ (coins ..)) o
    rw [show Twin.tossesIn (moves ++ [.coins m]) = k + 1 by simp [k, Twin.tossesIn]] at w x y
    refine ⟨.coins m :: rest, u.trans (List.append_assoc ..), v, w, x, fun h σ trees l c => ?_⟩
    simp only [Strategy.salted, steps, evaluate_bind, evaluate_pure]
    exact (y h σ trees l c).imp_left (congrArg (_ :: ·))
  | draw m _ ih =>
    intro moves sent _ _ k _ r o
    obtain ⟨rest, u, v, w, x, y⟩ := ih (values τ k m.length) (moves ++ [.draw m]) sent _ (r.2.2 _ (coins ..)) o
    rw [show Twin.tossesIn (moves ++ [.draw m]) = k + 1 by simp [k, Twin.tossesIn]] at w x y
    refine ⟨.draw m :: rest, u.trans (List.append_assoc ..), v, w, x, fun h σ trees l c => ?_⟩
    simp only [Strategy.salted, steps, evaluate_bind, evaluate_pure]
    exact (y h σ trees l c).imp_left (congrArg (_ :: ·))
  | oracle n shape leaves _ ih =>
    intro moves sent _ own _ _ r o
    have new : own.lookup n = none ∧ n ≠ a ∧ n ≠ b := by simpa [List.lookup_append, List.lookup_eq_none_iff] using r.1
    have := ih (moves ++ [.oracle n shape]) (sent ++ [(n, shape, leaves)]) 0
    simp only [List.reverse_append, List.reverse_singleton, List.singleton_append, List.map_cons] at this
    obtain ⟨rest, u, v, w, x, y⟩ := this r.2.2 (List.forall_mem_append.2 ⟨o, List.forall_mem_singleton.2 new.2⟩)
    rw [show Twin.tossesIn (moves ++ [.oracle n shape]) = Twin.tossesIn moves by simp [Twin.tossesIn]] at w x y
    refine ⟨.oracle n shape :: rest, u.trans (List.append_assoc ..), v, fun _ _ _ => (w ..).trans (by simp [ownMove]; rfl), fun C => ⟨by simp [List.lookup_append, new], r.2.1, x C⟩, fun h σ trees l c => ?_⟩
    simp only [Strategy.salted, steps, along, Strategy.run, evaluate_bind, evaluate_pure]
    refine (y h _ (_ :: trees) (fun _ => l _) (.cons ⟨rfl, fun places i => opening_length h shape (shape.salted leaves (σ ⟨0, ·⟩)) _ fun p m => ⟨l _, r.2.1.2.2.2 p (i p m)⟩⟩ c)).imp (congrArg₂ (· :: ·) ?_) fun z _ _ _ => (z ..).trans (by simp [Step.bytes]; rfl)
    simp only [Step.blank, hollow, TreeShape.length_root]
  | answer names places marked _ ih =>
    intro moves sent _ own k _ r o
    obtain ⟨rest, u, v, w, x, y⟩ := ih (moves ++ [.answer names places marked ((names.filterMap ((sent.reverse ++ [(a, A), (b, B)]).lookup ·)).map fun oracle => places.map fun place => (oracle.2 place).2)]) sent _ r.2 o
    rw [show Twin.tossesIn (moves ++ [.answer ..]) = Twin.tossesIn moves by simp [Twin.tossesIn]] at w x y
    have cases n (m : n ∈ names) : (n ≠ a ∧ n ≠ b) ∧ (∃ z ∈ sent.reverse.lookup n, ∀ p ∈ places, p < z.1.leaves) ∨ (n = a ∨ n = b) ∧ sent.reverse.lookup n = none := by
      by_cases c : n = a ∨ n = b
      · exact .inr ⟨c, List.lookup_eq_none_iff.2 fun z m => bne_iff_ne.2 fun e => by have := o z (List.mem_reverse.1 m); rw [← e] at this; tauto⟩
      obtain ⟨z, e, i⟩ := r.1 n m; rw [not_or] at c
      simp only [own, List.lookup_append, lookup_shape, List.lookup_cons, beq_false_of_ne c.1, beq_false_of_ne c.2, List.lookup_nil, Option.or_none, Option.mem_def, Option.map_eq_some_iff] at e
      obtain ⟨z, e, rfl⟩ := e
      exact .inl ⟨c, z, e, i⟩
    refine ⟨_ :: rest, u.trans (List.append_assoc ..), v, fun _ _ C => (w ..).trans ?_, fun C => ⟨fun n m => ?_, x C⟩, fun h σ trees l c => ?_⟩
    · simp only [List.flatMap_cons, ownMove, List.append_assoc]
      refine congrArg (fun f => Play.mk (_ ++ ([Move.answer _ places false f] ++ _)) _ _) ?_
      clear_value own k; clear * - cases
      induction names with
      | nil => rfl
      | cons n names ih =>
        replace ih := ih fun n m => cases n (.tail _ m)
        simp only [List.lookup_append] at ih ⊢
        obtain ⟨c, z, e, -⟩ | ⟨c, e⟩ := cases n (.head _)
        · simpa [c, Option.mem_def.1 e] using ih
        · by_cases d : n = a
          · subst d; simpa [e] using ih
          · obtain rfl := c.resolve_left d; simpa [e, List.lookup_cons, beq_false_of_ne d] using ih
    · obtain ⟨m, c⟩ := List.mem_filter.1 m
      obtain ⟨-, z, e, i⟩ | ⟨c', -⟩ := cases n m
      · exact ⟨z.1, by simp only [own, List.lookup_append, lookup_shape, Option.mem_def.1 e]; rfl, i⟩
      · have := of_decide_eq_true c; tauto
    simp only [Strategy.salted, steps, along, Strategy.run, evaluate_bind, evaluate_pure]
    refine (y h σ trees l c).imp (congrArg₂ (· :: ·) (congrArg (Step.answer · marked) ?_)) fun z _ T _ => (z ..).trans ?_
    · rw [List.map_filterMap]
      refine List.filterMap_congr fun n m => ?_
      obtain ⟨e, e'⟩ | ⟨t, z, e, e', i⟩ := c.lookup n <;> rw [e, e']
      · simp only [Option.elim]; split_ifs <;> rfl
      obtain ⟨z', q, j⟩ := r.1 n m
      rw [List.lookup_append, e'] at q; cases q
      simp only [Option.elim, Option.map, Sum.map_inl, hollow, i _ j]
    simp only [List.flatMap_cons, Step.bytes, List.append_assoc]
    congr 3
    have cases' n (m : n ∈ names) : (n ≠ a ∧ n ≠ b) ∧ (∃ z, trees.lookup n = some z) ∨ (n = a ∨ n = b) ∧ trees.lookup n = none := by
      have := c.lookup n; simp only [own, lookup_shape] at this
      obtain ⟨c, z, e, -⟩ | ⟨c, e⟩ := cases n m <;> rw [e] at this <;> obtain ⟨q, q'⟩ | ⟨t, _, q, q', -⟩ := this <;> first | exact .inl ⟨c, _, q⟩ | exact .inr ⟨c, q⟩ | cases q'
    clear_value own k; clear * - cases'
    induction names with
    | nil => rfl
    | cons n names ih =>
      replace ih := ih fun n m => cases' n (.tail _ m)
      simp only [List.lookup_append] at ih ⊢
      obtain ⟨c, z, e⟩ | ⟨c, e⟩ := cases' n (.head _)
      · simpa [c, e] using ih
      · by_cases d : n = a
        · subst d; simpa [e] using ih
        · obtain rfl := c.resolve_left d; simpa [e, d] using ih
end
end FlashProve.Compiler.Star
