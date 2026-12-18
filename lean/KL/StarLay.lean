-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/StarLay.lean: a first attempt at states and coins that are drawn ahead is the compiler's, with these answers laid over the hash function. -/
import KL.StarKeyed
import KL.StarOnly
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
noncomputable section
open scoped ENNReal Classical
namespace FlashProve.Compiler.Star
open VerifiableInference Ride Counted Prob HashCore HashCore.ZK
open RandomizedOracleAlgorithm (each)
open HashCore.Hide.Twin2.Addr (labLaw)
attribute [-simp] evaluate_hash
local notation "DA" => DeterministicOracleAlgorithm
variable {K N α β γ : Type} [DecidableEq N]
def cellInput (state : Compiler.Bytes) : Cell → BitString
  | .coin i => hashInput 3 (state ++ littleEndian 8 i)
  | .place i => hashInput 8 (state ++ littleEndian 8 i)
  | .bits s i => hashInput 12 (state ++ (littleEndian 4 s ++ littleEndian 8 i))
/-- The number of the state, coins taken, pending bytes, and the answers so far. -/
structure Spot where
  (j c : ℕ)
  pending : Compiler.Bytes
  new : Entries
section
variable (σ : ℕ → Digest) (τ : Tosses)
def Spot.chain (p : Spot) (label : String) (data : Compiler.Bytes) : Spot := ⟨p.j + 1, 0, [], (chainInput (digestBytes (σ p.j)) label data, σ (p.j + 1)) :: p.new⟩
def Spot.flush (p : Spot) : Spot := if p.pending = [] then p else p.chain σ "m" p.pending
def Spot.cells (k : ℕ) : List Cell → ℕ → Spot → Spot
  | [], _, p => p
  | cell :: rest, i, p => cells k rest (i + 1) { p with new := (cellInput (digestBytes (σ p.j)) cell, τ k i) :: p.new }
def coinsFrom (c count : ℕ) : List Cell := (List.range count).map fun i => .coin (c + i)
/-- **The file and the answers to lay.** Only searches ask the hash function. -/
def lay (opening : Bool → List ℕ → Compiler.Bytes) : List Step → Spot → ℕ → Compiler.Bytes → DA (Option (Compiler.Bytes × Entries))
  | [], p, _, file => pure (some (file, p.new))
  | .message bytes :: rest, p, k, file => lay opening rest { p with pending := p.pending ++ bytes } k (file ++ bytes)
  | .root bytes :: rest, p, k, file => lay opening rest ((p.flush σ).chain σ "root" bytes) k (file ++ bytes)
  | .coins count :: rest, p, k, file => let p := p.flush σ; lay opening rest { p.cells σ τ k (coinsFrom p.c count) 0 with c := p.c + count } (k + 1) file
  | .draw cells :: rest, p, k, file => lay opening rest (((p.flush σ).cells σ τ k cells 0).chain σ "drawn" []) (k + 1) file
  | .answer parts marked :: rest, p, k, file => lay opening rest (if marked then (p.flush σ).chain σ "open" [] else p.flush σ) k (file ++ parts.flatMap (Sum.elim id fun z => opening z.1 z.2))
  | .work bits :: rest, p, k, file => if 32 < bits then pure none else do
    let found ← search bits (digestBytes (σ (p.flush σ).j)) (2 ^ (bits + 9)) 0
    found.elim (pure none) fun n => lay opening rest ((p.flush σ).chain σ "c" (littleEndian 8 n)) k (file ++ littleEndian 8 n)
def Bond.laid (B : Bond) (most : ℕ) (side : Bool → Side) (a : Inner) : DA (Option (List Compiler.Bytes × Entries)) := if most < a.2.2.length then pure none else do
  let (slot, client, report) ← sealing B.head B.text a.2.1
  pure ((← lay σ τ (fun c => (side c).tree.opening) a.2.2 ⟨0, 0, [], [(chainInput zeros B.label (B.stated side slot a.1), σ 0)]⟩ 0 []).map fun y => ([a.1 ++ slot ++ zeros ++ y.1, client, report], y.2))
end

/-! ## The compiler's run, with keys -/
section
variable (key : ℕ ⊕ ℕ × ℕ → K)
def kchain (state : Compiler.Bytes) (j : ℕ) (label : String) (data : Compiler.Bytes) (κ : Transcript → ℕ → Keyed K γ) : Keyed K γ := .mark (key (.inl j)) (chainInput state label data) fun d => κ { state := digestBytes d } j
def kflush (t : Transcript) (j : ℕ) (κ : Transcript → ℕ → Keyed K γ) : Keyed K γ := if t.pending = [] then κ t j else kchain key t.state (j + 1) "m" t.pending κ
def kcells (state : Compiler.Bytes) (k : ℕ) : List Cell → ℕ → (List Compiler.Bytes → Keyed K γ) → Keyed K γ
  | [], _, κ => κ []
  | cell :: rest, i, κ => .mark (key (.inr (k, i))) (cellInput state cell) fun d => kcells state k rest (i + 1) fun v => κ (digestBytes d :: v)
def krun (κ : Compiler.Bytes × α → Keyed K γ) : Strategy N α → ℕ → List (N × Tree) → Compiler.Bytes → Transcript → ℕ → Keyed K γ
  | .done a, _, _, file, _, _ => κ (file, a)
  | .message bytes next, k, trees, file, t, j => krun κ next k trees (file ++ bytes) { t with pending := t.pending ++ bytes } j
  | .oracle name shape leaves next, k, trees, file, t, j => .lift (shape.build leaves).asExperimentStep fun tree => kflush key t j fun t j =>
    kchain key t.state (j + 1) "root" tree.root (krun κ next k ((name, tree) :: trees) (file ++ tree.root))
  | .coins count next, k, trees, file, t, j => kflush key t j fun t j => kcells key t.state k (coinsFrom t.counter count) 0 fun v => krun κ (next v) (k + 1) trees file { t with counter := t.counter + count } j
  | .draw cells next, k, trees, file, t, j => kflush key t j fun t j => kcells key t.state k cells 0 fun v => kchain key t.state (j + 1) "drawn" [] (krun κ (next v) (k + 1) trees file)
  | .answer names places marked next, k, trees, file, t, j => kflush key t j fun t j => let rest := krun κ next k trees (file ++ (names.filterMap (trees.lookup ·)).flatMap (·.opening places))
    if marked then kchain key t.state (j + 1) "open" [] rest else rest t j
  | .work bits next, k, trees, file, t, j => kflush key t j fun t j => .lift (search bits t.state (2 ^ (bits + 9)) 0).asExperimentStep fun found => let nonce := littleEndian 8 (found.getD 0)
    kchain key t.state (j + 1) "c" nonce (krun κ (next found.isSome) k trees (file ++ nonce ++ if found = none ∧ file.length % 2 = 0 then [0] else []))
variable {key}
theorem plain_chain {state j label data} {κ : Transcript → ℕ → Keyed K γ} {f} (e : ∀ t j, (κ t j).plain = f t) : (kchain key state j label data κ).plain = (chain state label data).asExperimentStep.bind f :=
  congrArg (RandomizedOracleAlgorithm.query _) (funext fun _ => e ..)
theorem plain_flush {t j} {κ : Transcript → ℕ → Keyed K γ} {f} (e : ∀ t j, t.pending = [] → (κ t j).plain = f t) : (kflush key t j κ).plain = t.flush.asExperimentStep.bind f := by
  unfold kflush Transcript.flush; split
  exacts [e _ _ ‹_›, congrArg (RandomizedOracleAlgorithm.query _) (funext fun _ => e _ _ rfl)]
theorem plain_cells (state k) : ∀ (cells : List Cell) i (κ : _ → Keyed K γ), (kcells key state k cells i κ).plain = (cells.mapM (Cell.value state)).asExperimentStep.bind fun v => (κ v).plain
  | [], _, _ => rfl
  | cell :: rest, i, κ => by
    simp only [kcells, Keyed.plain, plain_cells state k rest, List.mapM_cons, bind, step_bind, Ride.assoc]
    cases cell <;> simp only [cellInput, Cell.value, ← List.append_assoc] <;> rfl
theorem plain_run (κ : Compiler.Bytes × α → Keyed K γ) (s : Strategy N α) : ∀ k trees file t j, (krun key κ s k trees file t j).plain = (s.run t trees file).asExperimentStep.bind fun a => (κ a).plain := by
  have idle {t : Transcript} (e : t.pending = []) : t.flush = .done t := if_pos e
  induction s with
  | done => exact fun _ _ _ _ _ => rfl
  | message _ _ ih => exact fun _ _ _ _ _ => ih ..
  | answer _ _ marked _ ih =>
    intros; cases marked <;> simp only [krun, Strategy.run, Transcript.absorb, bind, step_bind, Ride.assoc, if_true, if_false, Bool.false_eq_true]
    exacts [plain_flush fun _ _ _ => ih .., plain_flush fun _ _ _ => plain_chain fun _ _ => ih ..]
  | _ =>
    rename_i ih
    intros; simp only [krun, Strategy.run, Transcript.absorb, bind, step_bind, Ride.assoc, Keyed.plain_lift]
    first
    | exact congrArg _ (funext fun _ => plain_flush fun _ _ _ => plain_chain fun _ _ => ih ..)
    | refine plain_flush fun t _ e => ?_
      simp only [plain_cells, Keyed.plain_lift, idle e, coinsFrom, List.mapM_map, Function.comp_def]
      exact congrArg _ (funext fun _ => by first | exact ih .. | exact plain_chain fun _ _ => ih ..)
end

/-! ## At one hash function -/
variable (B : Finset K) (L : K → Digest) (h : Hash) (ok : BitString → Prop) (f : γ → ℝ≥0∞)
/-- The least value, whichever of these keys were used and whichever other inputs were asked. -/
def low (p : Keyed K γ) (es : Entries) (U : K → Prop) : ℝ≥0∞ := ⨅ (used) (_ : ∀ k ∈ used, U k) (asked) (_ : ∀ y ∈ asked, ok y), expect ((p.run B L es used asked).run h) (·.elim 0 f)
variable {B L h ok f} {es : Entries} {U U' : K → Prop}
theorem low_le (p : Keyed K γ) {used asked} (u : ∀ k ∈ used, U k) (a : ∀ y ∈ asked, ok y) : low B L h ok f p es U ≤ expect ((p.run B L es used asked).run h) (·.elim 0 f) :=
  iInf₂_le_of_le used u (iInf₂_le asked a)
theorem low_mono {p : Keyed K γ} (le : ∀ k, U k → U' k) : low B L h ok f p es U' ≤ low B L h ok f p es U := le_iInf₂ fun _ u => le_iInf₂ fun _ a => low_le p (fun k m => le k (u k m)) a
theorem lookup_none {x} (no : ∀ z ∈ es, z.1 ≠ x) : es.lookup x = none := Option.eq_none_iff_forall_ne_some.2 fun d e => no _ (Twin2.mem_of_lookup _ _ _ e) rfl
theorem low_lift (off : ∀ z ∈ es, ¬ ok z.1) (κ : β → Keyed K γ) : ∀ {a : ROA β}, Avoids h ok a → expect (a.run h) (fun x => low B L h ok f (κ x) es U) ≤ low B L h ok f (.lift a κ) es U
  | .done _, _ => (expect_pure ..).le
  | .query x _, v => le_iInf₂ fun _ u => le_iInf₂ fun _ a => by
    simp only [Keyed.lift, Keyed.run, lookup_none fun z m e => off z m (e ▸ v.1)]
    exact (low_lift off κ v.2).trans (low_le _ u (List.forall_mem_cons.2 ⟨v.1, a⟩))
  | .sample _ _, v => le_iInf₂ fun _ u => le_iInf₂ fun _ a => by
    simp only [Keyed.lift, Keyed.run, RandomizedOracleAlgorithm.run, expect_bind]
    exact expect_mono _ fun i => (low_lift off κ (v i)).trans (low_le _ u a)
theorem low_step (off : ∀ z ∈ es, ¬ ok z.1) (κ : β → Keyed K γ) {a : DA β} (v : Only h ok a) : low B L h ok f (κ (a.evaluate h)) es U ≤ low B L h ok f (.lift a.asExperimentStep κ) es U := by
  have := low_lift (B := B) (L := L) (f := f) (U := U) off κ (Avoids.step v); rwa [Ride.run_step, expect_pure] at this
theorem low_mark {k x} {next : Digest → Keyed K γ} (m : k ∈ B) (new : ¬ U k) (off : ¬ ok x) (no : ∀ z ∈ es, z.1 ≠ x) (le : ∀ a, U a ∨ a = k → U' a) :
    low B L h ok f (next (L k)) ((x, L k) :: es) U' ≤ low B L h ok f (.mark k x next) es U := le_iInf₂ fun _ u => le_iInf₂ fun _ a => by
  rw [Keyed.run, if_pos ⟨m, fun c => new (u _ c), fun c => off (a _ c), lookup_none no⟩]
  exact low_le _ (List.forall_mem_cons.2 ⟨le _ (.inr rfl), fun b c => le _ (.inl (u b c))⟩) a
/-- An input within a transcript at this state. -/
def At (d : Digest) (y : BitString) : Prop := ∃ u ∈ [2, 3, 8, 12], ∃ rest, y = hashInput u (digestBytes d ++ rest)
theorem hashInput_inj {u v a b} (x : u < 128) (y : v < 128) (e : hashInput u a = hashInput v b) : u = v ∧ a = b := HashCore.Hide.Twin2.tagged_use x y (bitsOfBytes_injective e)
theorem At.eq {d d' y} (a : At d y) (b : At d' y) : d = d' := by
  obtain ⟨u, m, _, rfl⟩ := a; obtain ⟨v, m', _, e⟩ := b
  exact CodeToy.digestBytes_injective (List.append_inj (hashInput_inj (by simp at m; omega) (by simp at m'; omega) e).2 (by simp [length_digestBytes])).1
theorem at_chain (d label data) : At d (chainInput (digestBytes d) label data) := ⟨2, by simp, _, by simp only [chainInput, List.append_assoc]; rfl⟩
theorem at_cell (d cell) : At d (cellInput (digestBytes d) cell) := by cases cell <;> exact ⟨_, by simp, _, rfl⟩
theorem cell_inj {s} {a b : Cell} (x : a.Fresh 0) (y : b.Fresh 0) (e : cellInput s a = cellInput s b) : a = b := by
  cases a <;> cases b <;> obtain ⟨u, v⟩ := hashInput_inj (by norm_num) (by norm_num) e <;> (try omega) <;> replace v := List.append_cancel_left v
  · exact congrArg _ (HashCore.le_inj (k := 8) (by simpa using x.2) (by simpa using y.2) v)
  · exact congrArg _ (HashCore.le_inj (k := 8) (by simpa [Cell.Fresh] using x) (by simpa [Cell.Fresh] using y) v)
  · obtain ⟨c, d⟩ := List.append_inj v (by simp [littleEndian])
    exact congrArg₂ _ (HashCore.le_inj (k := 4) (by simpa using x.1) (by simpa using y.1) c) (HashCore.le_inj (k := 8) (by simpa using x.2) (by simpa using y.2) d)
theorem chain_cell {s s' label data} (a : Cell) : chainInput s label data ≠ cellInput s' a := fun e => by
  cases a <;> simp only [chainInput, cellInput] at e <;> exact absurd (hashInput_inj (by norm_num) (by norm_num) e).1 (by norm_num)
theorem kept_moves (t : Tosses) (given : Oracles N) (s : Strategy N α) : ∀ moves sent m, m ∈ moves → m ∈ (s.play t given moves sent).moves := by
  induction s with
  | done => exact fun _ _ _ => id
  | message _ _ ih | oracle _ _ _ _ ih | answer _ _ _ _ ih => exact fun _ _ _ m => ih _ _ _ (List.mem_append_left _ m)
  | work _ _ ih | coins _ _ ih | draw _ _ ih => exact fun _ _ _ m => ih _ _ _ _ (List.mem_append_left _ m)
variable (B L h ok) in
/-- The keys of one bond are in the box and new, and its states are apart. -/
structure Ahead (key : ℕ ⊕ ℕ × ℕ → K) (M : ℕ) (Old : K → Prop) (Q : BitString → Prop) : Prop where
  lets : Lets' h ok
  keys : key.Injective ∧ (∀ z, ¬ Old (key z)) ∧ (∀ j ≤ 2 * M, key (.inl j) ∈ B) ∧ ∀ k < M, ∀ i < 2 ^ 97, key (.inr (k, i)) ∈ B
  apart : ∀ j ≤ 2 * M, ∀ j' ≤ 2 * M, L (key (.inl j)) = L (key (.inl j')) → j = j'
  owns : (∀ y, Q y → ¬ ok y) ∧ ∀ j ≤ 2 * M, ∀ y, At (L (key (.inl j))) y → Q y
variable {key : ℕ ⊕ ℕ × ℕ → K} {M Old Q} (g : Ahead B L h ok key M Old Q) {old : Entries}
local notation "σ" => fun j => L (key (Sum.inl j))
local notation "τ" => fun k i => L (key (Sum.inr (k, i)))
variable (key Old) in
def Used (j k i : ℕ) (a : K) : Prop := Old a ∨ (∃ j' ≤ j, a = key (.inl j')) ∨ ∃ k' i', (k' < k ∨ k' = k ∧ i' < i) ∧ a = key (.inr (k', i'))
variable (L key M Q old) in
def Clear (p : Spot) (C : Cell → Prop) : Prop := ∀ z ∈ p.new ++ old, Q z.1 ∧ ∀ j ≤ 2 * M, p.j ≤ j → At (L (key (.inl j))) z.1 → j = p.j ∧ ∃ cell, C cell ∧ cell.Fresh 0 ∧ z.1 = cellInput (digestBytes (L (key (.inl j)))) cell
attribute [local irreducible] chainInput cellInput digestBytes low At
include g
theorem low_chain {p : Spot} {C k} (clear : Clear L key M Q old p C) (room : p.j < 2 * M) (label data) (κ : Transcript → ℕ → Keyed K γ) : let p' := p.chain σ label data
    Clear L key M Q old p' (fun _ => False) ∧ low B L h ok f (κ { state := digestBytes (L (key (.inl p'.j))) } p'.j) (p'.new ++ old) (Used key Old p'.j k 0) ≤
      low B L h ok f (kchain key (digestBytes (L (key (.inl p.j)))) (p.j + 1) label data κ) (p.new ++ old) (Used key Old p.j k 0) := by
  have a := at_chain (L (key (.inl p.j))) label data; have q := g.owns.2 _ room.le _ a
  refine ⟨List.forall_mem_cons.2 ⟨⟨q, fun j u v w => ?_⟩, fun z m => ⟨(clear z m).1, fun j u v w => ?_⟩⟩, low_mark (g.keys.2.2.1 _ room) ?_ (g.owns.1 _ q) (fun z m e => ?_) ?_⟩
  · exact absurd (g.apart _ u _ room.le (w.eq a)) (Nat.ne_of_gt v)
  · exact absurd ((clear z m).2 j u (Nat.le_of_succ_le v) w).1 (Nat.ne_of_gt v)
  · simp [Used, g.keys.1.eq_iff, g.keys.2.1]
  · obtain ⟨-, cell, -, -, e'⟩ := (clear z m).2 _ room.le le_rfl (by rwa [e])
    exact chain_cell cell (e.symm.trans e')
  · rintro a ((o | ⟨j, le, rfl⟩ | o) | rfl)
    exacts [.inl o, .inr (.inl ⟨j, le.trans (Nat.le_succ _), rfl⟩), .inr (.inr o), .inr (.inl ⟨_, le_rfl, rfl⟩)]
def Taken (c : ℕ) (cell : Cell) : Prop := ∃ i < c, cell = .coin i
theorem low_flush {p : Spot} {k} (clear : Clear L key M Q old p (Taken p.c)) (room : p.j < 2 * M) (κ : Transcript → ℕ → Keyed K γ) : let p' := p.flush σ
    (Clear L key M Q old p' (Taken p'.c) ∧ p'.j ≤ p.j + 1 ∧ p'.pending = [] ∧ p'.c = if p.pending = [] then p.c else 0) ∧ low B L h ok f (κ ⟨digestBytes (L (key (.inl p'.j))), p'.c, []⟩ p'.j) (p'.new ++ old) (Used key Old p'.j k 0) ≤
      low B L h ok f (kflush key ⟨digestBytes (L (key (.inl p.j))), p.c, p.pending⟩ p.j κ) (p.new ++ old) (Used key Old p.j k 0) := by
  unfold Spot.flush kflush; dsimp only; split <;> rename_i e
  · rw [e]; exact ⟨⟨clear, Nat.le_succ _, rfl, rfl⟩, le_rfl⟩
  · exact (low_chain g clear room _ _ κ).imp_left fun c => ⟨fun z m => (c z m).imp_right fun a j u v w => (a j u v w).imp_right nofun, le_rfl, rfl, rfl⟩
theorem low_cells {k} (few : k < M) : ∀ (cells : List Cell) i (p : Spot) C (κ : _ → Keyed K γ), Clear L key M Q old p C → p.j ≤ 2 * M → i + cells.length ≤ 2 ^ 97 → cells.Nodup → (∀ a ∈ cells, a.Fresh 0 ∧ ¬ C a) →
    let p' := p.cells σ τ k cells i; (Clear L key M Q old p' (fun a => C a ∨ a ∈ cells) ∧ p'.j = p.j ∧ p'.pending = p.pending) ∧
    low B L h ok f (κ ((List.range' i cells.length).map fun i => digestBytes (L (key (.inr (k, i)))))) (p'.new ++ old) (Used key Old p.j (k + 1) 0) ≤ low B L h ok f (kcells key (digestBytes (L (key (.inl p.j)))) k cells i κ) (p.new ++ old) (Used key Old p.j k i)
  | [], i, p, C, κ, clear, _, _, _, _ => ⟨⟨by simpa [Spot.cells] using clear, rfl, rfl⟩, low_mono fun a => Or.imp_right (Or.imp_right fun ⟨k', i', c, e⟩ => ⟨k', i', by omega, e⟩)⟩
  | cell :: rest, i, p, C, κ, clear, room, short, nd, new => by
    have a := at_cell (L (key (.inl p.j))) cell; have q := g.owns.2 _ room _ a; obtain ⟨fresh, more⟩ := List.forall_mem_cons.1 new
    obtain ⟨u, v⟩ := low_cells few rest (i + 1) { p with new := (_, L (key (.inr (k, i)))) :: p.new } (fun a => C a ∨ a = cell) (fun v => κ (digestBytes (L (key (.inr (k, i)))) :: v))
      (List.forall_mem_cons.2 ⟨⟨q, fun j u _ w => by obtain rfl := g.apart _ u _ room (w.eq a); exact ⟨rfl, cell, .inr rfl, fresh.1, rfl⟩⟩, fun z m => (clear z m).imp_right fun b j u v w => (b j u v w).imp_right fun ⟨c, x, y⟩ => ⟨c, .inl x, y⟩⟩)
      room (by simp at short; omega) nd.of_cons fun b m => ⟨(more b m).1, fun c => c.elim (more b m).2 fun e => (List.nodup_cons.1 nd).1 (e ▸ m)⟩
    refine ⟨by simpa only [List.mem_cons, or_assoc, Spot.cells] using u, v.trans (low_mark (g.keys.2.2.2 _ few _ (by simp at short; omega)) ?_ (g.owns.1 _ q) (fun z m e => ?_) ?_)⟩
    · simp [Used, g.keys.1.eq_iff, g.keys.2.1]
    · obtain ⟨-, c, x, y, e'⟩ := (clear z m).2 _ room le_rfl (by rwa [e])
      exact fresh.2 (cell_inj y fresh.1 (e'.symm.trans e) ▸ x)
    · rintro a ((o | o | ⟨k', i', c, e⟩) | rfl)
      exacts [.inl o, .inr (.inl o), .inr (.inr ⟨k', i', by omega, e⟩), .inr (.inr ⟨k, i, by omega, rfl⟩)]
theorem low_run {a b : N} {A A' : Tree} {opening given} (κ : Compiler.Bytes × α → Keyed K γ) (s : Strategy N α) : ∀ moves sent own (p : Spot) file shapes taken y k, let play := s.play τ given moves sent
    Twin.tossesIn moves = k → s.EvenLeaves → s.Regular shapes taken → (if p.pending = [] then p.c else 0) ≤ taken → play.moves.length ≤ M → p.j ≤ 2 * moves.length → Clear L key M Q old p (Taken p.c) →
    (∀ names places marked found, .answer names places marked found ∈ play.moves → (a ∈ names → opening false places = A.opening places) ∧ (b ∈ names → opening true places = A'.opening places)) →
    (lay σ τ opening ((steps τ a b s k own).evaluate h) p k file).evaluate h = some y → (∀ z ∈ y.2 ++ old, Q z.1) ∧
    low B L h ok f (κ (y.1, play.result)) (y.2 ++ old) (fun c => Old c ∨ ∃ z, c = key z) ≤ low B L h ok f (krun key κ s k (own ++ [(a, A), (b, A')]) file ⟨digestBytes (L (key (.inl p.j))), p.c, p.pending⟩ p.j) (p.new ++ old) (Used key Old p.j k 0) := by
  have more {s : Strategy N α} {moves : List (Move N)} {m sent} (le : (s.play τ given (moves ++ [m]) sent).moves.length ≤ M) : moves.length < M := by
    have := (Twin.length_le_play _ _ _ _ _).trans le; simpa using this
  have off {p C} (c : Clear L key M Q old p C) : ∀ z ∈ p.new ++ old, ¬ ok z.1 := fun z m => g.owns.1 _ (c z m).1
  have none {p C} (c : Clear L key M Q old p fun _ => False) : Clear L key M Q old p C := fun z m => (c z m).imp_right fun a j u v w => (a j u v w).imp_right nofun
  have toss (moves : List (Move N)) n : Coins n (values τ (Twin.tossesIn moves) n) ∧ Twin.tossesIn moves ≤ moves.length := ⟨⟨by simp [values], by simp [values, length_digestBytes]⟩, List.countP_le_length⟩
  have count (moves : List (Move N)) m : Twin.tossesIn (moves ++ [m]) = Twin.tossesIn moves + Twin.tossesIn [m] := List.countP_append
  induction s with
  | done =>
    rintro moves sent own p file shapes taken y k - - - - - - - clear - ⟨⟩
    exact ⟨fun z m => (clear z m).1, low_mono fun c => Or.imp_right fun u => u.elim (fun ⟨_, _, e⟩ => ⟨_, e⟩) fun ⟨_, _, _, e⟩ => ⟨_, e⟩⟩
  | message bytes next ih =>
    intro moves sent own p file shapes taken y k _ is even regular low short room clear opens e
    have := ih (moves ++ [Move.message bytes]) sent own { p with pending := p.pending ++ bytes } (file ++ bytes) shapes _ y k (by exact (count ..).trans is) even regular (by by_cases c : bytes = [] <;> simp [c, low]) short (by simp; omega) clear opens
    exact this (by subst is; simpa only [steps, evaluate_bind, evaluate_pure, lay] using e)
  | oracle name shape leaves next ih =>
    intro moves sent own p file shapes taken y k _ is even regular low short room clear opens e
    have lt := more short; let tree := (shape.build leaves).evaluate h
    have u κ := low_flush (f := f) (k := k) g clear (by omega) κ; obtain ⟨c, le, -⟩ := (u fun _ _ => .done .none).1
    have v κ := low_chain (f := f) (k := k) g c (by omega) "root" tree.root κ
    have := ih (moves ++ [Move.oracle name shape]) _ ((name, tree) :: own) _ (file ++ tree.root) _ _ y k (by exact (count ..).trans is) even.2 regular.2.2 le_rfl short (by simp [Spot.chain]; omega) (none (v fun _ _ => .done .none).1) opens
    refine (this (by subst is; simpa only [steps, evaluate_bind, evaluate_pure, lay] using e)).imp_right fun w => le_trans ?_ (low_step (off clear) _ (g.lets.build even.1))
    exact w.trans ((v _).2.trans (u _).2)
  | coins n next ih =>
    intro moves sent own p file shapes taken y k _ is even regular low short room clear opens e
    have lt := more short; have t := toss moves n; have r := regular.1
    have u κ := low_flush (f := f) (k := k) g clear (by omega) κ; obtain ⟨c, le, idle, was⟩ := (u fun _ _ => .done .none).1
    have v κ := low_cells (f := f) g (k := k) (is ▸ t.2.trans_lt lt) (coinsFrom (p.flush σ).c n) 0 _ _ κ c (by omega) (by simp [coinsFrom]; omega) (List.nodup_range.map fun _ _ e => by simpa using e) (by
      simp only [coinsFrom, List.forall_mem_map, List.mem_range, Cell.Fresh, Taken, Cell.coin.injEq]; exact fun i lt => ⟨by omega, fun ⟨_, _, _⟩ => by omega⟩)
    obtain ⟨c', same, idle'⟩ := (v fun _ => .done .none).1
    have := ih _ (moves ++ [Move.coins n]) sent own { (p.flush σ).cells σ τ k (coinsFrom (p.flush σ).c n) 0 with c := (p.flush σ).c + n } file shapes _ y (k + 1) ((count ..).trans (congrArg (· + 1) is)) (even _) (regular.2 _ t.1) (by dsimp only; split <;> omega) short (by simp [same]; omega)
      (fun z m => (c' z m).imp_right fun x j a b d => (x j a b d).imp_right fun ⟨cell, w, o⟩ => ⟨cell, w.elim (fun ⟨i, l, e⟩ => ⟨i, l.trans_le (Nat.le_add_right ..), e⟩) fun w => by
        obtain ⟨i, l, rfl⟩ := List.mem_map.1 w; exact ⟨_, Nat.add_lt_add_left (List.mem_range.1 l) _, rfl⟩, o⟩) opens
    refine (this (by subst is; simpa only [steps, evaluate_bind, evaluate_pure, lay] using e)).imp_right fun w => w.trans (le_trans (le_of_eq ?_) ((v _).2.trans (u _).2))
    simp only [same, idle', idle]; simp only [coinsFrom, List.length_map, List.length_range, ← List.range_eq_range', is]; rfl
  | draw cells next ih =>
    intro moves sent own p file shapes taken y k _ is even regular low short room clear opens e
    have lt := more short; have t := toss moves cells.length
    have u κ := low_flush (f := f) (k := k) g clear (by omega) κ; obtain ⟨c, le, idle, was⟩ := (u fun _ _ => .done .none).1
    have v κ := low_cells (f := f) g (k := k) (is ▸ t.2.trans_lt lt) cells 0 _ _ κ c (by omega) (by simpa using Twin.cells_few regular.1 regular.2.1) regular.1 fun x m => by
      have := regular.2.1 x m
      cases x <;> simp only [Cell.Fresh, Taken, Cell.coin.injEq, reduceCtorEq] at this ⊢
      exacts [⟨by omega, fun ⟨_, _, _⟩ => by omega⟩, ⟨this, nofun⟩, ⟨this, nofun⟩]
    obtain ⟨c', same, -⟩ := (v fun _ => .done .none).1
    have w κ := low_chain (f := f) (k := k + 1) g c' (by omega) "drawn" [] κ
    have := ih _ (moves ++ [Move.draw cells]) sent own _ file shapes _ y (k + 1) ((count ..).trans (congrArg (· + 1) is)) (even _) (regular.2.2 _ t.1) le_rfl short (by simp [Spot.chain, same]; omega) (none (w fun _ _ => .done .none).1) opens
    refine (this (by subst is; simpa only [steps, evaluate_bind, evaluate_pure, lay] using e)).imp_right fun x => x.trans ((w _).2.trans (le_trans (le_of_eq ?_) ((v _).2.trans (u _).2)))
    simp only [same, ← List.range_eq_range', is]; rfl
  | answer names places marked next ih =>
    intro moves sent own p file shapes taken y k _ is even regular low short room clear opens e
    have lt := more short
    have u κ := low_flush (f := f) (k := k) g clear (by omega) κ; obtain ⟨c, le, idle, was⟩ := (u fun _ _ => .done .none).1
    have v κ := low_chain (f := f) (k := k) g c (by omega) "open" [] κ
    have here := opens names places marked _ (kept_moves _ _ next _ _ _ (List.mem_append_right _ (.head _)))
    simp only [steps, evaluate_bind, evaluate_pure, lay] at e
    rw [show List.flatMap _ (names.filterMap _) = (names.filterMap ((own ++ [(a, A), (b, A')]).lookup ·)).flatMap (·.opening places) by
      simp only [List.flatMap_def, List.map_filterMap]
      refine congrArg _ (List.filterMap_congr fun n m => ?_)
      rw [List.lookup_append]; cases own.lookup n; swap; · rfl
      by_cases x : n = a; · subst x; simp [here.1 m]
      by_cases y : n = b; · subst y; simp [x, here.2 m, List.lookup_cons, beq_eq_false_iff_ne.2 x]
      simp [x, y]] at e
    cases marked
    · have := ih _ sent own _ _ shapes _ y k (by exact (count ..).trans is) even regular.2 (by rw [if_pos idle, was]; exact low) short (by simp; omega) c opens e
      rw [idle] at this
      exact this.imp_right (·.trans (u _).2)
    have := ih _ sent own _ _ shapes _ y k (by exact (count ..).trans is) even regular.2 le_rfl short (by simp [Spot.chain]; omega) (none (v fun _ _ => .done .none).1) opens e
    exact this.imp_right (·.trans ((v _).2.trans (u _).2))
  | work bits next ih =>
    intro moves sent own p file shapes taken y k _ is even regular low short room clear opens e
    have lt := more short
    have u κ := low_flush (f := f) (k := k) g clear (by omega) κ; obtain ⟨c, le, -⟩ := (u fun _ _ => .done .none).1
    simp only [steps, evaluate_bind, evaluate_pure, lay] at e
    split at e; · cases e
    rw [evaluate_bind] at e
    cases found : (search bits (digestBytes (L (key (.inl (p.flush σ).j)))) (2 ^ (bits + 9)) 0).evaluate h <;> rw [found] at e; · cases e
    rename_i n
    have v κ := low_chain (f := f) (k := k) g c (by omega) "c" (littleEndian 8 n) κ
    have := ih true (moves ++ [Move.work bits]) sent own _ _ shapes _ y k (by exact (count ..).trans is) (even _) regular.2 le_rfl short (by simp [Spot.chain]; omega) (none (v fun _ _ => .done .none).1) opens e
    refine this.imp_right (·.trans ((v _).2.trans (le_trans (le_of_eq ?_) ((low_step (off c) _ (g.lets.search _ _ _ _)).trans (u _).2))))
    simp only [found, reduceCtorEq, false_and, if_false, List.append_nil]; rfl
omit g
theorem steps_facts {a b : N} {t given} (s : Strategy N α) : ∀ moves sent own k, Twin.tossesIn moves = k → let l := (steps t a b s k own).evaluate h; let all := (s.play t given moves sent).moves
    l.length + moves.length = all.length ∧ ∀ bits, .work bits ∈ l → .work bits ∈ all := by
  have count (moves : List (Move N)) m : Twin.tossesIn (moves ++ [m]) = Twin.tossesIn moves + Twin.tossesIn [m] := List.countP_append
  have add {l : List Step} {moves all : List (Move N)} {m x} (e : l.length + (moves ++ [m]).length = all.length ∧ ∀ bits, .work bits ∈ l → .work bits ∈ all) (u : ∀ bits, .work bits = x → .work bits ∈ all) :
    (x :: l).length + moves.length = all.length ∧ ∀ bits, .work bits ∈ x :: l → .work bits ∈ all := ⟨by have := e.1; simp at this ⊢; omega, fun bits m => (List.mem_cons.1 m).elim (u _) (e.2 _)⟩
  induction s with
  | done => exact fun _ _ _ _ _ => ⟨Nat.zero_add _, nofun⟩
  | message _ _ ih | oracle _ _ _ _ ih | answer _ _ _ _ ih =>
    rintro moves sent own _ rfl; simp only [steps, evaluate_bind, evaluate_pure, Strategy.play]
    exact add (ih _ _ _ _ (by exact count ..)) nofun
  | coins _ _ ih | draw _ _ ih =>
    rintro moves sent own _ rfl; simp only [steps, evaluate_bind, evaluate_pure, Strategy.play]
    exact add (ih _ _ _ _ _ (by exact count ..)) nofun
  | work _ next ih =>
    rintro moves sent own _ rfl; simp only [steps, evaluate_bind, evaluate_pure, Strategy.play]
    exact add (ih _ _ _ _ _ (by exact count ..)) (by rintro _ ⟨⟩; exact kept_moves _ _ _ _ _ _ (by simp))
theorem lay_some (finds : SearchesFind h) {x t opening} : ∀ (l : List Step) p k file, (∀ bits, .work bits ∈ l → bits ≤ 32) → ((lay x t opening l p k file).evaluate h).isSome
  | [], _, _, _, _ => rfl
  | .message _ :: l, _, _, _, u | .root _ :: l, _, _, _, u | .coins _ :: l, _, _, _, u | .draw _ :: l, _, _, _, u | .answer .. :: l, _, _, _, u => lay_some finds l _ _ _ fun b m => u b (.tail _ m)
  | .work bits :: l, p, _, _, u => by
    obtain ⟨n, e⟩ := Option.isSome_iff_exists.1 (finds bits (u _ (.head _)) (digestBytes (x (p.flush x).j)) (length_digestBytes _))
    rw [lay, if_neg (u _ (.head _)).not_gt, evaluate_bind, e]
    exact lay_some finds l _ _ _ fun b m => u b (.tail _ m)
/-- An input of a later step. -/
def Later (y : BitString) : Prop := ∃ d, (∃ label ∈ innerLabels, ∃ data, y = chainInput (digestBytes d) label data) ∨ ∃ cell, y = cellInput (digestBytes d) cell
theorem lay_later {x t opening base y} : let Over (l : Entries) := ∃ more, l = more ++ base ∧ ∀ z ∈ more, Later z.1
    ∀ (l : List Step) p k file, Over p.new → (lay x t opening l p k file).evaluate h = some y → Over y.2 := by
  intro Over
  have add {l z} (o : Over l) (a : Later z.1) : Over (z :: l) := let ⟨more, e, k⟩ := o; ⟨z :: more, congrArg _ e, List.forall_mem_cons.2 ⟨a, k⟩⟩
  have chain {p : Spot} (o : Over p.new) (label data) (m : label ∈ innerLabels := by decide) : Over (p.chain x label data).new := add o ⟨_, .inl ⟨_, m, _, rfl⟩⟩
  have flush {p : Spot} (o : Over p.new) : Over (p.flush x).new := by unfold Spot.flush; split; exacts [o, chain o ..]
  have cells k (c : List Cell) : ∀ i (p : Spot), Over p.new → Over (p.cells x t k c i).new := by
    induction c with
    | nil => exact fun _ _ => id
    | cons _ _ ih => exact fun _ _ o => ih _ _ (add o ⟨_, .inr ⟨_, rfl⟩⟩)
  intro l
  induction l with
  | nil => rintro _ _ _ o ⟨⟩; exact o
  | cons a l ih =>
    intro p k file o e
    cases a
    case work =>
      rw [lay] at e; split at e; · cases e
      rw [evaluate_bind] at e
      generalize DeterministicOracleAlgorithm.evaluate h (search ..) = found at e
      cases found; exacts [(nomatch e), ih _ _ _ (chain (flush o) _ _) e]
    all_goals refine ih _ _ _ ?_ e
    exacts [o, chain (flush o) _ _, cells _ _ _ _ (flush o), chain (cells _ _ _ _ (flush o)) _ _, by split; exacts [chain (flush o) _ _, flush o]]
theorem few_search (bits state) : ∀ tries first, Few (search bits state tries first) tries Any
  | 0, _ => done trivial
  | tries + 1, _ => step (few_hash _) (fun _ _ => by split; exacts [done trivial, few_search bits state tries _]) (by omega)
theorem few_lay {x t opening} : ∀ (l : List Step) p k file, Few (lay x t opening l p k file) (l.length * 2 ^ 41) Any
  | [], _, _, _ => done trivial
  | .message _ :: l, _, _, _ | .root _ :: l, _, _, _ | .coins _ :: l, _, _, _ | .draw _ :: l, _, _, _ | .answer .. :: l, _, _, _ => Counted.mono (few_lay l ..) (fun _ _ => trivial) (Nat.mul_le_mul_right _ (Nat.le_succ _))
  | .work bits :: l, p, _, _ => by
    rw [lay]; split; · exact done trivial
    have : 2 ^ (bits + 9) ≤ 2 ^ 41 := Nat.pow_le_pow_right two_pos (by omega)
    refine step (few_search ..) (fun o _ => ?_) (by simp only [List.length_cons]; omega)
    cases o; exacts [done trivial, Counted.mono (few_lay l ..) (fun _ _ => trivial) (by simp only [List.length_cons]; omega)]
theorem few_sealing (a b s) : Few (sealing a b s) 5 Any := ⟨by omega, fun _ => ⟨by omega, fun _ => ⟨by omega, fun _ => ⟨by omega, fun _ => ⟨by omega, fun _ => trivial⟩⟩⟩⟩⟩
namespace Bond
variable {X : Bond} {guess asks} (good : X.Good guess M asks) (D : X.Data) (o : X.Tape × Salts) (s : List Compiler.Bytes) (side : Bool → Side) (κ : List Compiler.Bytes → Keyed K γ)
theorem few_laid (x t a) : Few (X.laid x t M side a) (M * 2 ^ 41 + 5) Any := by
  rw [laid]; split; · exact done trivial
  have := Nat.mul_le_mul_right (2 ^ 41) (not_lt.1 ‹_›)
  exact step (few_sealing ..) (fun _ _ => step (few_lay ..) (fun _ _ => done trivial) (by omega)) (by omega)
theorem laid_later {x t a y} (e : (X.laid x t M side a).evaluate h = some y) : ∃ more, y.2 = more ++ [(chainInput zeros X.label (X.stated side ((sealing X.head X.text a.2.1).evaluate h).1 a.1), x 0)] ∧ ∀ z ∈ more, Later z.1 := by
  rw [laid] at e; split at e; · cases e
  simp only [evaluate_bind, evaluate_pure, Option.map_eq_some_iff] at e
  obtain ⟨y, e, rfl⟩ := e
  exact lay_later _ _ _ _ ⟨[], rfl, nofun⟩ e
variable (key) in
/-- The first attempt with keys; the run ends if it is dropped. -/
def keyed : Keyed K γ := let a := X.tries D o s side false
  .lift (sealing X.head X.text (X.seat D o)).asExperimentStep fun y => kchain key zeros 0 X.label (X.stated side y.1 a.1) <|
    krun key (fun z => if z.2.2 then κ [a.1 ++ y.1 ++ zeros ++ z.1, y.2.1, y.2.2] else .done none) a.2 0 [((X.copy false).1, (side false).tree), ((X.copy true).1, (side true).tree)] []
theorem plain_keyed : expect ((keyed key D o s side κ).plain.run h) (·.elim 0 f) ≤ expect ((κ ((X.make D o s side).evaluate h)).plain.run h) (·.elim 0 f) := by
  simp only [keyed, Keyed.plain_lift, Ride.run_bind, Ride.run_step, PMF.pure_bind]
  rw [plain_chain fun _ _ => plain_run ..]
  simp only [make, Attempts.write, Ride.run_bind, Ride.run_step, PMF.pure_bind, evaluate_bind, evaluate_pure]
  split <;> rename_i k
  · rw [if_neg fun c => c.2 k]; rfl
  · simp [Keyed.plain, RandomizedOracleAlgorithm.run, expect_pure]
include good
theorem keyed_bound {p} (u : ∀ a, (κ a).plain.QueryBound p) : (keyed key D o s side κ).plain.QueryBound (5 + (1 + (asks + p))) := by
  rw [keyed, Keyed.plain_lift]
  refine ManyProofsKit.qb_bind (FewAlg.queryBound (few_sealing ..)) fun _ => ?_
  rw [plain_chain fun _ _ => plain_run ..]
  refine ManyProofsKit.qb_bind (FewAlg.queryBound (few_chain ..)) fun _ => ManyProofsKit.qb_bind ((SameQueries.run _ _ _ _ [] _ []).bound (FewAlg.queryBound ((good.neat.choose_spec.2 ..).asks ..))) fun _ => ?_
  split; exacts [u _, trivial]
theorem played (t) (kept : X.Kept t s side D o.1) : ∃ given, let play := (X.tries D o s side false).2.play t given [] []
    play.result.2 ∧ play.moves.length ≤ M ∧ (∀ names places marked found, .answer names places marked found ∈ play.moves → ∀ c, (X.copy c).1 ∈ names → places ∈ X.asked t c) ∧ ∀ bits, .work bits ∈ play.moves → bits ≤ 32 := by
  obtain ⟨a, b, -⟩ : ((X.tries D o s side false).2.play t _ [] []).Alike (X.play t s side D o.1) := play_salted t rfl _ _ _ rfl
  exact ⟨_, (congrArg Prod.snd b).trans kept, a ▸ ((good.neat.choose_spec.2 ..).short ..).1, fun _ _ _ _ m => good.opened t s side D _ kept _ (a ▸ m), fun _ m => good.opened t s side D _ kept _ (a ▸ m)⟩
theorem laid_some (finds : SearchesFind h) (x t) (kept : X.Kept t s side D o.1) : ((X.laid x t M side ((X.inner t s side D o).evaluate h)).evaluate h).isSome := by
  obtain ⟨given, -, a, -, b⟩ := played good D o s side t kept
  obtain ⟨u, v⟩ := steps_facts (h := h) (a := (X.copy false).1) (b := (X.copy true).1) (t := t) (given := given) (X.tries D o s side false).2 [] [] [] 0 rfl
  simp only [laid, inner, evaluate_bind, evaluate_pure, if_neg (u.trans_le a).not_gt]
  erw [if_neg (u.trans_le a).not_gt]
  simp only [evaluate_bind, evaluate_pure, Option.isSome_map]
  exact lay_some finds _ _ _ _ fun bits m => b bits (v bits m)
include g
theorem low_keyed (seals : Seals ok) (first : ∀ y, X.Begins y → Q y ∧ ∀ j ≤ 2 * M, ¬ At (L (key (.inl j))) y) (before : ∀ z ∈ old, Q z.1 ∧ ∀ j ≤ 2 * M, ¬ At (L (key (.inl j))) z.1)
    {lists : Bool → List (List ℕ)} (wide : ∀ c, X.asked τ c ⊆ lists c) {y : List Compiler.Bytes × Entries} (new : ∀ a ∈ y.2, X.Begins a.1 → ∀ z ∈ old, a.1 ≠ z.1) : let cut c := (side c).cut (lists c); X.Kept τ s cut D o.1 → (X.laid σ τ M cut ((X.inner τ s cut D o).evaluate h)).evaluate h = some y →
    (∀ z ∈ y.2 ++ old, Q z.1) ∧ low B L h ok f (κ y.1) (y.2 ++ old) (fun c => Old c ∨ ∃ z, c = key z) ≤ low B L h ok f (keyed key D o s side κ) old Old := by
  intro cut kept e
  obtain ⟨_, last, -⟩ := laid_later _ e
  replace new := new _ (last ▸ List.mem_append_right _ (.head _)) ⟨_, rfl⟩
  clear last
  obtain ⟨given, k, a, b, -⟩ := played good D o s side _ kept
  rw [laid] at e; split at e; · cases e
  simp only [inner, evaluate_bind, evaluate_pure, Option.map_eq_some_iff] at e new
  obtain ⟨y, e, rfl⟩ := e
  have neat := good.neat.choose_spec.2 D o.1 s (side false).data (side true).data
  have begins d : X.Begins (chainInput zeros X.label (X.configuration ++ d)) := ⟨d, rfl⟩
  have u κ := low_run (f := f) (old := old) (A := (side false).tree) (A' := (side true).tree) g κ _ [] [] [] ⟨0, 0, [], [_]⟩ [] _ 0 y 0 rfl (neat.even.salted _) (Strategy.regular_salted _ _ _ _ neat.regular) le_rfl a le_rfl
    (List.forall_mem_cons.2 ⟨⟨(first _ (begins _)).1, fun j u _ w => absurd w ((first _ (begins _)).2 j u)⟩, fun z m => ⟨(before z m).1, fun j u _ w => absurd w ((before z m).2 j u)⟩⟩)
    (fun _ _ _ _ m => ⟨fun n => if_pos (wide _ (b _ _ _ _ m false n)), fun n => if_pos (wide _ (b _ _ _ _ m true n))⟩) e
  refine ⟨(u fun _ => .done none).1, le_trans ?_ (low_step (fun z m => g.owns.1 _ (before z m).1) _ (g.lets.sealing seals _ _ _))⟩
  refine le_trans (le_trans (le_of_eq ?_) (u _).2) (low_mark (g.keys.2.2.1 0 (Nat.zero_le _)) (g.keys.2.1 _) (g.owns.1 _ (first _ (begins _)).1) (fun z m e => new z m e.symm) fun a => Or.imp_right fun e => .inl ⟨0, le_rfl, e⟩)
  erw [if_pos k]; rfl
end Bond
end FlashProve.Compiler.Star
