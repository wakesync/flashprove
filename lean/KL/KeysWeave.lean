-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/KeysWeave.lean: the openings of a public tree are woven back into a file that lacks them. -/
import KL.KeysErase
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.ambiguousOpen false
noncomputable section
open scoped ENNReal Classical
namespace FlashProve.Compiler.Keys
open VerifiableInference Ride Counted Star Kits
local notation "DA" => DeterministicOracleAlgorithm
attribute [-simp] evaluate_hash
variable {α : Type} (g : ℕ) (T : Tree) (word : ℕ → Bytes)
/-- The contents of so many leaves at the front of an opening. -/
def contents (shape : TreeShape) : ℕ → Bytes → List Bytes
  | 0, _ => []
  | n + 1, bytes => (bytes.drop shape.rule.saltLength).take shape.leafLength :: contents shape n (bytes.drop (shape.rule.saltLength + shape.leafLength))
/-- The answers, the whole openings, and the number of bytes that were read. -/
def gather (shapes : List (ℕ × TreeShape)) (places : List ℕ) : List ℕ → Bytes → List (List Bytes) × Bytes × ℕ
  | [], _ => ([], [], 0)
  | n :: names, rest => if n = g then let r := gather shapes places names rest; (places.map word :: r.1, T.opening places ++ r.2.1, r.2.2) else
    let shape := (shapes.lookup n).getD hollowShape; let k := openingLength shape places; let r := gather shapes places names (rest.drop k)
    (contents shape places.length rest :: r.1, rest.take k ++ r.2.1, k + r.2.2)
/-- It reads the rest of the file along the rounds; "taken" bytes were read, and "out" is written. -/
def weave : Rounds ℕ α → Transcript → List (ℕ × TreeShape) → Bytes → ℕ → Bytes → DA (Bytes × Option α)
  | .accept r, _, _, _, _, out => pure (out, some r)
  | .reject, _, _, _, _, out => pure (out, none)
  | .message n next, t, shapes, rest, taken, out => weave (next (rest.take n)) { t with pending := t.pending ++ rest.take n } shapes (rest.drop n) (taken + n) (out ++ rest.take n)
  | .oracle name shape next, t, shapes, rest, taken, out => do weave next (← t.absorb "root" (rest.take 32)) ((name, shape) :: shapes) (rest.drop 32) (taken + 32) (out ++ rest.take 32)
  | .coins count next, t, shapes, rest, taken, out => do
    let t ← t.flush
    let coins ← (List.range count).mapM fun i => (Cell.coin (t.counter + i)).value t.state
    weave (next coins) { t with counter := t.counter + count } shapes rest taken out
  | .draw cells next, t, shapes, rest, taken, out => do
    let t ← t.flush
    let values ← cells.mapM fun cell => cell.value t.state
    weave (next values) (← t.absorb "drawn" []) shapes rest taken out
  | .query names places marked next, t, shapes, rest, taken, out => let r := gather g T word shapes places names rest; do
    weave (next r.1) (← (if marked then t.absorb "open" [] else t.flush)) shapes (rest.drop r.2.2) (taken + r.2.2) (out ++ r.2.1)
  | .work bits next, t, shapes, rest, taken, out => do
    let t ← t.flush
    let nonce := rest.take 8
    let test ← hash (tagged 44 (t.state ++ nonce))
    let mark (length : ℕ) : Bytes := if ¬number test % 2 ^ bits = 0 ∧ length % 2 = 0 then [0] else []
    weave next (← t.absorb "c" nonce) shapes (rest.drop (8 + (mark taken).length)) (taken + (8 + (mark taken).length)) (out ++ nonce ++ mark out.length)
variable {g T word}
theorem few_weave (U : Rounds ℕ α) : ∀ q t shapes rest taken out, Costs U q → Few (weave g T word U t shapes rest taken out) q Any := by
  induction U with
  | accept | reject => exact fun _ _ _ _ _ _ _ => done trivial
  | message _ _ ih => exact fun _ _ _ _ _ _ c => ih _ _ _ _ _ _ _ (c _)
  | oracle _ _ _ ih => exact fun _ _ _ _ _ _ c => step (few_absorb ..) (fun _ _ => ih _ _ _ _ _ _ c.2) c.1
  | coins n _ ih =>
    exact fun _ _ _ _ _ _ c => step (few_flush _) (fun _ _ => step (few_mapM (c := 1) fun _ _ => few_cell ..) (fun v _ => few_le (ih v _ _ _ _ _ _ (c.2 v)) (by simp; omega)) (by have := c.1; simp; omega)) (by have := c.1; omega)
  | draw n _ ih =>
    exact fun _ _ _ _ _ _ c => have := c.1; step (few_flush _) (fun _ _ => step (few_mapM (c := 1) fun _ _ => few_cell ..)
      (fun v _ => step (few_absorb ..) (fun _ _ => few_le (ih v _ _ _ _ _ _ (c.2 v)) (by omega)) (by omega)) (by omega)) (by omega)
  | query _ _ marked _ ih =>
    refine fun _ _ _ _ _ _ c => step (a := 2) (P := Any) ?_ (fun _ _ => ih _ _ _ _ _ _ _ (c.2 _)) c.1
    split; exacts [mono (few_absorb ..) (fun _ _ => trivial) le_rfl, mono (few_flush ..) (fun _ _ => trivial) one_le_two]
  | work _ _ ih =>
    exact fun _ _ _ _ _ _ c => have := c.1; step (few_flush _) (fun _ _ => step (few_hash _) (fun v _ => step (few_absorb ..) (fun _ _ => few_le (ih _ _ _ _ _ _ c.2) (by omega)) (by omega)) (by omega)) (by omega)
theorem only_weave {h ok} (lets : Lets' h ok) (U : Rounds ℕ α) : ∀ (t : Transcript) shapes rest taken out, Answer h t.state → Only h ok (weave g T word U t shapes rest taken out) := by
  induction U with
  | accept | reject => exact fun _ _ _ _ _ _ => only_pure _
  | message _ _ ih => exact fun _ _ _ _ _ l => ih _ _ _ _ _ _ l
  | oracle _ _ _ ih => exact fun _ _ _ _ _ l => (lets.absorb l _ _).1.bind (ih _ _ _ _ _ (lets.absorb l _ _).2)
  | coins _ _ ih => exact fun _ _ _ _ _ l => have f := lets.flush l; f.1.bind ((only_mapM fun _ _ => lets.value f.2 _).bind (ih _ _ _ _ _ _ f.2))
  | draw _ _ ih => exact fun _ _ _ _ _ l => have f := lets.flush l; f.1.bind ((only_mapM fun _ _ => lets.value f.2 _).bind ((lets.absorb f.2 _ _).1.bind (ih _ _ _ _ _ _ (lets.absorb f.2 _ _).2)))
  | query _ _ marked _ ih =>
    intro _ _ _ _ _ l
    cases marked
    exacts [(lets.flush l).1.bind (ih _ _ _ _ _ _ (lets.flush l).2), (lets.absorb l _ _).1.bind (ih _ _ _ _ _ _ (lets.absorb l _ _).2)]
  | work _ _ ih => exact fun _ _ _ _ _ l => have f := lets.flush l; f.1.bind ((lets.tagged 44 _).bind ((lets.absorb f.2 _ _).1.bind (ih _ _ _ _ _ (lets.absorb f.2 _ _).2)))

/-- The trees are those of the given oracles under salts of 32 bytes. -/
def Stand (g : ℕ) (h : Hash) (given : Oracles ℕ) (trees : List (ℕ × Tree)) (shapes : List (ℕ × TreeShape)) : Prop :=
  ∀ n, ∀ o ∈ given.lookup n, ∃ salts : ℕ → Bytes, (∀ p, (salts p).length = 32) ∧ trees.lookup n = some ((o.1.build (o.1.salted o.2 salts)).evaluate h) ∧ (n ≠ g → shapes.lookup n = some o.1)
theorem contents_opening (h : Hash) (shape : TreeShape) (leaves : Leaves) (places : List ℕ) (fits : ∀ place ∈ places, (leaves place).1.length = 32 ∧ (leaves place).2.length = shape.leafLength) (more) :
    contents shape places.length (((shape.build leaves).evaluate h).opening places ++ more) = places.map fun p => (leaves p).2 := by
  have short : shape.rule.saltLength ≤ 32 := by unfold LeafRule.saltLength; split <;> omega
  have key more : contents shape places.length ((places.flatMap fun p => (leaves p).1.take shape.rule.saltLength ++ (leaves p).2) ++ more) = places.map fun p => (leaves p).2 := by
    induction places with
    | nil => rfl
    | cons p l ih =>
      obtain ⟨a, b⟩ := fits p (.head _)
      have c : ((leaves p).1.take shape.rule.saltLength).length = shape.rule.saltLength := by rw [List.length_take]; omega
      rw [List.length_cons, contents, List.flatMap_cons, List.map_cons, List.append_assoc, List.drop_left' (i := shape.rule.saltLength + shape.leafLength) (by rw [List.length_append, b, c]), ih fun q m => fits q (.tail _ m), List.append_assoc, List.drop_left' c, List.take_left' b]
  simp only [TreeShape.build, evaluate_bind]
  split <;> simp only [evaluate_bind, evaluate_pure, List.append_assoc] <;> simpa only [List.append_assoc] using key _
theorem gather_eq {h given places shapes} {trees trees' : List (ℕ × Tree)} (stand : Stand g h given trees shapes) (own : trees.lookup g = some T) (words : ∀ o ∈ given.lookup g, ∀ p, (o.2 p).2 = word p) (others : ∀ n ≠ g, trees'.lookup n = trees.lookup n) (more) :
    ∀ (names : List ℕ) (opened : List (TreeShape × Leaves)), names.map (given.lookup ·) = opened.map some → (∀ o ∈ opened, ∀ place ∈ places, place < o.1.leaves ∧ (o.2 place).2.length = o.1.leafLength) →
    let short := ((names.filter (· ≠ g)).filterMap (trees'.lookup ·)).flatMap (·.opening places)
    gather g T word shapes places names (short ++ more) = (opened.map fun o => places.map fun place => (o.2 place).2, (names.filterMap (trees.lookup ·)).flatMap (·.opening places), short.length)
  | [], [], _, _ => rfl
  | n :: names, o :: opened, all, fit => by
    obtain ⟨x, y⟩ := List.cons.inj all
    have ih := gather_eq stand own words others more names opened y fun o m => fit o (.tail _ m)
    by_cases c : n = g
    · subst c; dsimp only at ih ⊢
      rw [gather, if_pos rfl, List.filter_cons_of_neg (by simp), ih]; simp [own, words o x]
    obtain ⟨salts, l, e, e'⟩ := stand n o x
    have fits : ∀ place ∈ places, (o.1.salted o.2 salts place).1.length = 32 ∧ (o.1.salted o.2 salts place).2.length = o.1.leafLength := fun p m => ⟨l p, (fit o (.head _) p m).2⟩
    have len := opening_length h o.1 _ places fits
    dsimp only at ih ⊢
    rw [gather, if_neg c, List.filter_cons_of_pos (by simpa using c), List.filterMap_cons_some (f := (trees'.lookup ·)) ((others n c).trans e), List.filterMap_cons_some (f := (trees.lookup ·)) e, e' c]
    simp only [Option.getD_some, List.flatMap_cons, List.append_assoc, List.drop_left' len, List.take_left' len, ih, contents_opening h _ _ _ fits, List.length_append, len, List.map_cons]; rfl
theorem search_test (h : Hash) (bits : ℕ) (state : Bytes) : let found := (search bits state (2 ^ (bits + 9)) 0).evaluate h
    found = none ↔ ¬number ((hash (tagged 44 (state ++ littleEndian 8 (found.getD 0)))).evaluate h) % 2 ^ bits = 0 := by
  intro found
  cases e : found with
  | some v => exact iff_of_false nofun (not_not.2 (search_some h _ e).2)
  | none =>
    refine iff_of_true rfl fun pass => ?_
    obtain ⟨n, k⟩ : ∃ n, 2 ^ (bits + 9) = n + 1 := ⟨_, (Nat.succ_pred_eq_of_pos (Nat.two_pow_pos _)).symm⟩
    simp only [found, k, search, evaluate_bind] at e
    erw [if_pos pass] at e; cases e
theorem weave_from (h : Hash) (s : Strategy ℕ (α × Bool)) : ∀ U (given : Oracles ℕ) (σ : ℕ × ℕ → Bytes) t (trees trees' : List (ℕ × Tree)) shapes file out, Tracks s U given → (∀ i, (σ i).length = 32) → Stand g h given trees shapes → (given.lookup g).isSome → trees.lookup g = some T →
    (∀ o ∈ given.lookup g, ∀ p, (o.2 p).2 = word p) → (∀ n ≠ g, trees'.lookup n = trees.lookup n) →
    let whole := ((s.salted σ).run t trees out).evaluate h; let short := (((erase g s).salted σ).run t trees' file).evaluate h
    short.2 = whole.2 ∧ ∃ tail, short.1 = file ++ tail ∧ (weave g T word U t shapes tail file.length out).evaluate h = (whole.1, some whole.2.1) := by
  induction s with
  | done => rintro _ _ _ _ _ _ _ _ _ ⟨⟩ - - - - - -; exact ⟨rfl, [], (List.append_nil _).symm, rfl⟩
  | message m _ ih =>
    rintro _ given σ t trees trees' shapes file out ⟨_, rfl, r⟩ a b c d e f
    obtain ⟨x, tail, y, z⟩ := ih _ given σ { t with pending := t.pending ++ m } trees trees' shapes (file ++ m) (out ++ m) r a b c d e f
    exact ⟨x, m ++ tail, y.trans (List.append_assoc ..), by rw [weave, List.take_left' rfl, List.drop_left' rfl, ← List.length_append]; exact z⟩
  | oracle n shape leaves _ ih =>
    rintro _ given σ t trees trees' shapes file out ⟨_, rfl, new, r⟩ a b c d e f
    have ne : g ≠ n := fun k => by rw [k, new] at c; cases c
    let tree := (shape.build (shape.salted leaves (σ ⟨0, ·⟩))).evaluate h
    obtain ⟨x, tail, y, z⟩ := ih _ ((n, shape, leaves) :: given) (fun i => σ (i.1 + 1, i.2)) ((t.absorb "root" tree.root).evaluate h) ((n, tree) :: trees) ((n, tree) :: trees') ((n, shape) :: shapes) (file ++ tree.root) (out ++ tree.root) r (fun _ => a _)
      (fun k o m => by
        simp only [List.lookup_cons] at m ⊢; revert m; cases k == n
        exacts [b k o, by rintro ⟨⟩; exact ⟨_, fun _ => a _, rfl, fun _ => rfl⟩])
      (by rwa [List.lookup_cons, beq_false_of_ne ne]) (by rwa [List.lookup_cons, beq_false_of_ne ne]) (by rwa [List.lookup_cons, beq_false_of_ne ne]) fun k u => by simp only [List.lookup_cons, f k u]
    have l : tree.root.length = 32 := TreeShape.length_root ..
    simp only [erase, Strategy.salted, Strategy.run, weave, evaluate_bind]
    exact ⟨x, tree.root ++ tail, y.trans (List.append_assoc ..), by rw [List.take_left' l, List.drop_left' l, ← l, ← List.length_append]; exact z⟩
  | coins n _ ih =>
    rintro _ given σ t trees trees' shapes file out ⟨_, rfl, r⟩ a b c d e f
    simp only [erase, Strategy.salted, Strategy.run, weave, evaluate_bind, evaluate_mapM]
    exact ih _ _ given σ _ trees trees' shapes file out (r _ ⟨by simp, List.forall_mem_map.2 fun _ _ => length_hash ..⟩) a b c d e f
  | draw n _ ih =>
    rintro _ given σ t trees trees' shapes file out ⟨_, rfl, r⟩ a b c d e f
    simp only [erase, Strategy.salted, Strategy.run, weave, evaluate_bind, evaluate_mapM]
    exact ih _ _ given σ _ trees trees' shapes file out (r _ ⟨by simp, List.forall_mem_map.2 fun c _ => by cases c <;> exact length_hash ..⟩) a b c d e f
  | answer names places marked _ ih =>
    rintro _ given σ t trees trees' shapes file out ⟨_, opened, rfl, k, fit, r⟩ a b c d e f
    simp only [erase, Strategy.salted, Strategy.run, weave, evaluate_bind]
    obtain ⟨x, tail, y, z⟩ := ih _ given σ _ trees trees' shapes _ _ r a b c d e f
    exact ⟨x, _ ++ tail, y.trans (List.append_assoc ..), by rw [gather_eq b d e f tail names opened k fit, List.drop_left' rfl, ← List.length_append]; exact z⟩
  | work bits _ ih =>
    rintro _ given σ t trees trees' shapes file out ⟨_, rfl, -, r⟩ a b c d e f
    simp only [erase, Strategy.salted, Strategy.run, weave, evaluate_bind]
    have l n : (littleEndian 8 n).length = 8 := by simp [littleEndian]
    have test := search_test h bits (t.flush.evaluate h).state
    generalize (search bits _ _ 0).evaluate h = found at test ⊢
    obtain ⟨x, tail, y, z⟩ := ih found.isSome _ given σ (((t.flush.evaluate h).absorb "c" (littleEndian 8 (found.getD 0))).evaluate h) trees trees' shapes (file ++ littleEndian 8 (found.getD 0) ++ if found = none ∧ file.length % 2 = 0 then [0] else [])
      (out ++ littleEndian 8 (found.getD 0) ++ if found = none ∧ out.length % 2 = 0 then [0] else []) (r _) a b c d e f
    refine ⟨x, littleEndian 8 (found.getD 0) ++ ((if found = none ∧ file.length % 2 = 0 then [0] else []) ++ tail), y.trans (by rw [List.append_assoc, List.append_assoc]), ?_⟩
    simp only [List.take_left' (l _), ← show found = none ↔ _ from test]
    rw [← List.append_assoc, List.drop_left' (by rw [List.length_append, l])]
    simpa only [List.length_append, l, Nat.add_assoc] using z
/-- **Weaving is exact.** The run without g's openings ends as the whole run, and weaving its file gives the whole file and the result. -/
theorem weave_run {h : Hash} {s : Strategy ℕ (α × Bool)} {U given} (tr : Tracks s U given) (σ : ℕ × ℕ → Bytes) (long : ∀ i, (σ i).length = 32) {trees trees' : List (ℕ × Tree)} {shapes : List (ℕ × TreeShape)}
    (built : ∀ name shape leaves, given.lookup name = some (shape, leaves) → ∃ τ : ℕ → Bytes, (∀ i, (τ i).length = 32) ∧ trees.lookup name = some ((shape.build (shape.salted leaves τ)).evaluate h) ∧ (name ≠ g → shapes.lookup name = some shape))
    (same : ∀ name ≠ g, trees'.lookup name = trees.lookup name) {shape leaves} (has : given.lookup g = some (shape, leaves) ∧ trees.lookup g = some T) (t) :
    let whole := ((s.salted σ).run t trees []).evaluate h; let cut := (((erase g s).salted σ).run t trees' []).evaluate h
    cut.2 = whole.2 ∧ (weave g T (fun p => (leaves p).2) U t shapes cut.1 0 []).evaluate h = (whole.1, some whole.2.1) :=
  let ⟨a, _, b, c⟩ := weave_from (word := fun p => (leaves p).2) h s U given σ t trees trees' shapes [] [] tr long (fun n o => built n o.1 o.2) (congrArg Option.isSome has.1) has.2 (fun _ m _ => by cases has.1.symm.trans m; rfl) same
  ⟨a, b ▸ c⟩
end FlashProve.Compiler.Keys
