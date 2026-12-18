-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/PathsFormed.lean: the form of a batch with an index, and what the rounds under a seal do at this form. -/
import KL.PathsSystem
import KL.PathsTest
import KL.SealMath
set_option linter.unusedSectionVars false
namespace KL
open Function FlashProve FlashProve.Compiler VerifiableInference Paths Act
open scoped ENNReal NNRat
variable {p : ℕ} [Big p] {G : Ground p} {α : Type} {out out' : Leaves (ZMod p) → Coins (ZMod p) → α} {n rows : ℕ} {σ σ' : Leaves (ZMod p)} {ρ : Coins (ZMod p)}
theorem Claim.check_congr {c : Claim} (h : ∀ i ∈ ids c.terms, σ i = σ' i) : c.check σ ρ = c.check σ' ρ := by
  simp only [Claim.check, sumT_congr (σ := σ) (σ' := σ') (ρ := ρ) (ρ' := ρ) c.terms h (fun _ _ => rfl) fun _ _ _ _ => rfl]
theorem all_ids {keep : Need} {i} : ∀ {cs}, i ∈ (keep.all (bodies cs)).ids ↔ (∃ c ∈ cs, i ∈ ids c.terms) ∨ i ∈ keep.ids
  | [] => by simp [Need.all, bodies]
  | c :: cs => (add_ids ..).trans (by rw [show List.foldr _ keep (List.map _ cs) = keep.all (bodies cs) from rfl, all_ids]; simp [body, or_assoc])
/-- **The verifier reads what is needed.** -/
theorem Ops.verifier_congr {keep : Need} (ho : ∀ τ τ' ρ, (∀ i ∈ keep.ids, τ i = τ' i) → out τ ρ = out' τ' ρ) : ∀ {o : Ops} {σ σ' ρ}, (∀ i ∈ (trim keep o).2.ids, σ i = σ' i) → o.verifier G out σ ρ = o.verifier G out' σ' ρ := by
  have set {N : Need} {id} {σ σ' : Leaves (ZMod p)} {x y} (e : id ∈ N.ids → x = y) (a : ∀ i ∈ N.ids, i ≠ id → σ i = σ' i) : ∀ i ∈ N.ids, update σ id x i = update σ' id y i := fun i m => by
    by_cases u : i = id
    · subst u; rw [update_self, update_self, e m]
    · rw [update_of_ne u, update_of_ne u, a i m u]
  have made {N : Need} {id is ks} {σ σ' : Leaves (ZMod p)} {x y} {a b : Acts} (e : (∀ i ∈ is, σ i = σ' i) → x = y)
      (a : ∀ i ∈ (if N.ids.contains id then (a, Need.add ⟨N.ids.erase id, N.labels⟩ is ks) else (b, N)).2.ids, σ i = σ' i) : ∀ i ∈ N.ids, update σ id x i = update σ' id y i := by
    split at a <;> rename_i c
    · exact set (fun _ => e fun i m => a i ((add_ids ..).2 (.inl m))) fun i m u => a i ((add_ids ..).2 (.inr (by simp [m, Ne.symm u])))
    · exact set (fun m => absurd m (by simpa using c)) fun i m _ => a i m
  intro o; induction o <;> intro σ σ' ρ a <;> simp only [Ops.verifier, trim] at a ⊢
  case check cs =>
    rw [ho σ σ' ρ fun i m => a i (all_ids.2 (.inr m)), show cs.all (·.check σ ρ) = cs.all (·.check σ' ρ) from Bool.eq_iff_iff.2 (List.all_eq_true.trans (.trans (forall₂_congr fun c m =>
      iff_of_eq (congrArg (· = true) (Claim.check_congr fun i n => a i (all_ids.2 (.inl ⟨c, m, n⟩))))) List.all_eq_true.symm))]
  case draw now counts ms o ih =>
    refine congrArg _ (funext fun coins => ih fun i m => ?_)
    unfold make; cases e : ms.lookup i; swap; · rfl
    refine a i ?_
    have (l : List (ℕ × ℕ × Made)) (k : ∀ q ∈ l, q.1 ≠ i) : i ∈ l.foldr (fun q s => s.erase q.1) (trim keep o).2.ids := by
      induction l with
      | nil => exact m
      | cons q l ih => rw [List.forall_mem_cons] at k; simp [ih k.2, k.1]
    exact this _ fun q u z => by simpa [z] using List.lookup_eq_none_iff.1 e q (List.mem_of_mem_filter u)
  case send id shape o ih => exact congrArg _ (funext fun _ => ih (set (fun _ => rfl) fun i m u => a i (by simp [m, Ne.symm u])))
  case commit ih => exact congrArg _ (ih a)
  case query id f M s i r o ih =>
    rw [a M (by simp)]; exact congrArg _ (funext fun _ => ih (set (fun _ => rfl) fun i m u => a i (by simp [m, Ne.symm u])))
  case define id ps ts o ih => exact ih (made (fun k => congrArg _ (funext fun _ => sumT_congr _ (fun i m => k i (by simpa [body] using m)) (fun _ _ => rfl) fun _ _ _ _ => rfl)) a)
  case ghost id g o ih => exact ih (made (fun k => g.congr fun i m => k i (by simpa using m)) a)
  case routine id R o ih => exact ih (made R.congr a)
theorem Ops.enforces_out {β : Type} (f : α → β) {P : β → Prop} : ∀ {o : Ops} {σ ρ os es}, (o.verifier G out σ ρ).Enforces (P <| f ·) os es ↔ (o.verifier G (fun σ ρ => f (out σ ρ)) σ ρ).Enforces P os es := by
  intro o; induction o <;> intro σ ρ os es <;> simp only [Ops.verifier, Iop.Verifier.Enforces, *]
  split <;> rfl
theorem Ops.costs : ∀ {o : Ops} {σ ρ}, o.narrow → o.asks ≤ 2 ^ 64 → Costs (o.verifier G out σ ρ) o.asks ∧ Wide (o.verifier G out σ ρ) := by
  intro o; induction o <;> intro σ ρ a b <;> simp only [Ops.verifier, Ops.asks, Ops.narrow, Bool.and_eq_true, decide_eq_true_eq] at a b ⊢
  case reject => exact ⟨trivial, trivial⟩
  case check => split <;> exact ⟨trivial, trivial⟩
  case draw ih => exact ⟨⟨by omega, by omega, fun _ => (ih a (by omega)).1.mono (by omega)⟩, fun _ => (ih a (by omega)).2⟩
  case send ih => exact ⟨fun _ => (ih a b).1, fun _ => (ih a b).2⟩
  case commit ih => exact ⟨⟨a.1, by omega, (ih a.2 (by omega)).1.mono (by omega)⟩, fun _ => ruleOf_regular _ _ (by unfold width; split <;> omega), (ih a.2 (by omega)).2⟩
  case query id f M s i r o ih =>
    have : (placesOf (σ M) (s + 1) (i + 1)).length ≤ s + 1 := (List.dedup_sublist _).length_le.trans (by simp)
    refine ⟨⟨List.nodup_dedup _, ?_, fun _ => (ih a (by omega)).1.mono ?_⟩, fun _ => (ih a (by omega)).2⟩ <;> simp only [List.length_singleton] <;> omega
  all_goals rename_i ih; exact ih a b
namespace Public
theorem keyed_alike {ans ans' keep} : ∀ {o a b : Ops}, keyed n rows ans o = some a → keyed n rows ans' o = some b → a.narrow = b.narrow ∧ a.asks = b.asks ∧ (trim keep a).2 = (trim keep b).2 := by
  intro o; induction o <;> intro a b x y <;> simp only [keyed, reduceCtorEq] at x y
  rename_i id ps ts o ih
  split at x <;> rename_i c
  · rw [if_pos c] at y
    split at x <;> simp only [Option.ite_none_right_eq_some, Option.map_eq_some_iff, reduceCtorEq] at x y
    obtain ⟨-, u, x, rfl⟩ := x; obtain ⟨-, _, y, rfl⟩ := y; obtain rfl := Option.some.inj (x.symm.trans y)
    have (f : ℕ → ℕ → ℤ) (a s : Var) : ids (spelled f a s) = [] ∧ names (spelled f a s) = [] := by
      simp only [ids, names, spelled, List.flatMap_eq_nil_iff, List.forall_mem_flatMap, List.forall_mem_map, List.forall_mem_cons]; simp [Head.ids, Head.names]
    refine ⟨rfl, rfl, ?_⟩
    simp only [trim, body, this, apply_ite Prod.snd]
  · rw [if_neg c] at y
    obtain ⟨u, x', rfl⟩ := Option.map_eq_some_iff.1 x; obtain ⟨v, y', rfl⟩ := Option.map_eq_some_iff.1 y
    obtain ⟨e, f, g⟩ := ih x' y'
    refine ⟨e, f, ?_⟩
    simp only [trim, g, apply_ite Prod.snd]
variable {layout : Iop.Layout} (plain : ∀ k, layout.marked k = false) (pos : 0 < n)
include plain pos in
theorem later_calm : ∀ {o hot clear o' σ ρ i j k} {c : Bool}, later n rows o hot clear = some o' → (clear → c) → Calm indexWord n ((o'.verifier G out σ ρ).dress layout i j k) c := by
  intro o; induction o <;> intro hot clear o' σ ρ i j k c e w <;> simp only [later, Option.ite_none_left_eq_some, Option.map_eq_some_iff, Option.some.injEq] at e
  case reject => subst e; trivial
  case check => subst e; simp only [Ops.verifier]; split <;> trivial
  all_goals rename_i ih
  case draw =>
    obtain ⟨a, _, e, rfl⟩ := e
    simp only [Ops.verifier, Iop.Verifier.dress]
    cases layout.cells j <;> split <;> exact fun _ => ih e id
  case send => obtain ⟨a, _, e, rfl⟩ := e; exact fun _ => ih e id
  case commit => obtain ⟨a, _, e, rfl⟩ := e; exact ⟨a, ih e id⟩
  case query =>
    obtain ⟨a, _, e, rfl⟩ := e; rw [not_or] at a
    exact ⟨by rw [if_neg (by simpa using a.2)]; simpa using Ne.symm a.2, fun _ => ih e id⟩
  case ghost => obtain ⟨a, _, e, rfl⟩ := e; rw [Ops.verifier]; exact ih e w
  case routine => obtain ⟨a, _, e, rfl⟩ := e; rw [Ops.verifier]; exact ih e w
  obtain ⟨a, e⟩ := e
  split at e; swap
  · replace e := Option.map_eq_some_iff.1 e; obtain ⟨_, e, rfl⟩ := e; rw [Ops.verifier]; exact ih e w
  split at e <;> simp only [Option.ite_none_right_eq_some, Option.map_eq_some_iff, reduceCtorEq, List.cons.injEq, and_true] at e
  obtain ⟨⟨u, t, m, ⟨rfl, rfl⟩, apart⟩, _, e, rfl⟩ := e
  refine ⟨(if_pos rfl).mpr ⟨plain _, w u, List.nodup_dedup _, fun q m => ?_⟩, fun _ => ih e id⟩
  obtain ⟨_, -, rfl⟩ := List.mem_map.1 (List.mem_dedup.1 m); exact placeOf_lt pos _
include plain pos in
theorem keyed_calm {ans} : ∀ {o o' σ}, keyed n rows ans o = some o' → Calm indexWord n ((o'.verifier G out σ ρ).dress layout 0 0 0) true := by
  intro o; induction o <;> intro o' σ e <;> simp only [keyed, reduceCtorEq] at e
  rename_i ih
  split at e
  · split at e <;> simp only [Option.ite_none_right_eq_some, Option.map_eq_some_iff, reduceCtorEq] at e
    obtain ⟨-, _, e, rfl⟩ := e; rw [Ops.verifier]; exact later_calm plain pos e id
  · replace e := Option.map_eq_some_iff.1 e; obtain ⟨_, e, rfl⟩ := e; rw [Ops.verifier]; exact ih e
/-- These bytes spell the word's columns. -/
def Spells (n rows : ℕ) (g : ℕ → Bytes) (word : List ℕ → ZMod p) : Prop := ∀ i < n, ∀ j < rows, readLeaf [rows - 1] (g i) [j] = word [i, j]
include pos in
theorem later_spelt {word : List ℕ → ZMod p} {g} (spelt : Spells n rows g word) : ∀ {o hot clear o' σ ρ}, later n rows o hot clear = some o' → σ indexWord = word → Hot n hot σ →
    inlineIop indexWord g (o'.verifier G out σ ρ) = o.verifier G out σ ρ := by
  intro o; induction o <;> intro hot clear o' σ ρ e w h <;> simp only [later, Option.ite_none_left_eq_some, Option.map_eq_some_iff, Option.some.injEq] at e
  case reject => subst e; rfl
  case check => subst e; simp only [Ops.verifier]; split <;> rfl
  all_goals rename_i ih
  case draw => obtain ⟨a, _, e, rfl⟩ := e; exact congrArg _ (funext fun _ => ih e ((make_old a).trans w) (h.draw pos _ _))
  case send => obtain ⟨a, _, e, rfl⟩ := e; exact congrArg _ (funext fun _ => ih e ((update_of_ne (Ne.symm a) ..).trans w) (h.set _ _))
  case commit => obtain ⟨a, _, e, rfl⟩ := e; exact congrArg _ (ih e w h)
  case query =>
    obtain ⟨a, _, e, rfl⟩ := e; rw [not_or] at a
    simp only [Ops.verifier, inlineIop, List.cons.injEq, and_true, if_neg a.2]
    exact congrArg _ (funext fun _ => ih e ((update_of_ne (Ne.symm a.1) ..).trans w) (h.set _ _))
  case ghost => obtain ⟨a, _, e, rfl⟩ := e; exact ih e ((update_of_ne (Ne.symm a) ..).trans w) (h.set _ _)
  case routine => obtain ⟨a, _, e, rfl⟩ := e; exact ih e ((update_of_ne (Ne.symm a) ..).trans w) (h.set _ _)
  obtain ⟨a, e⟩ := e
  split at e; swap
  · replace e := Option.map_eq_some_iff.1 e; obtain ⟨_, e, rfl⟩ := e; exact ih e ((update_of_ne (Ne.symm a) ..).trans w) (h.set _ _)
  split at e <;> simp only [Option.ite_none_right_eq_some, Option.map_eq_some_iff, reduceCtorEq, List.cons.injEq, and_true] at e
  obtain ⟨⟨-, t, m, ⟨rfl, rfl⟩, apart⟩, _, e, rfl⟩ := e
  simp only [Ops.verifier, inlineIop, if_true, List.headD_cons, t]
  rw [show width indexWord = 16 from rfl, columnsLeaf_map, picked_val apart (h _ m), w, clip_congr (y := fun l => word (placeOf _ _ (l.headD 0) :: l.tail)) fun l m => by
    obtain ⟨x, hx, y, hy, rfl⟩ := In.two m; exact spelt _ (placeOf_lt pos _) y (Nat.lt_succ_of_le hy)]
  exact ih e ((update_of_ne (Ne.symm a) ..).trans w) (h.set _ _)
include pos in
theorem keyed_spelt {ans g} : ∀ {o o' σ}, keyed n rows ans o = some o' → (∀ x y, In [x, y] (((front o).getLast?.map (tops ·.2.1)).getD []) → (ans x y : ZMod p) = lay ρ (front o) σ indexAns [x, y]) →
    Spells n rows g (lay ρ (front o) σ indexWord) → inlineIop indexWord g (o'.verifier G out σ ρ) = o.verifier G out σ ρ := by
  intro o; induction o <;> intro o' σ e k s <;> simp only [keyed, reduceCtorEq] at e
  rename_i id ps ts o ih
  split at e <;> rename_i c
  · split at e <;> simp only [Option.ite_none_right_eq_some, Option.map_eq_some_iff, reduceCtorEq] at e
    obtain ⟨a, _, e, rfl⟩ := e; subst c
    simp only [front, if_true, lay, update_self, Ops.verifier] at k s ⊢
    rw [spelled_val a, clip_congr (y := bodyVal σ ρ _ [] ts) fun l m => by obtain ⟨x, hx, y, hy, rfl⟩ := In.two m; exact k x y m]
    erw [clip_clip]
    exact later_spelt pos s e rfl nofun
  · replace e := Option.map_eq_some_iff.1 e; obtain ⟨_, e, rfl⟩ := e
    simp only [front, if_neg c, lay, Ops.verifier] at k s ⊢
    refine ih e (fun x y m => k x y ?_) s
    cases o <;> first | exact m | cases e
theorem sizes_rows {D q} (h : sizes D = some q) : (D.map (·.1)).Nodup ∧ indexRows ∈ D.map (·.1) := by
  unfold sizes at h; split at h <;> simp only [Option.ite_none_right_eq_some, reduceCtorEq, List.cons.injEq, and_true] at h
  rename_i e
  obtain ⟨⟨⟨-, rfl⟩, -, -, -, -, -, apart, -⟩, -⟩ := h
  exact ⟨(List.nodup_append.1 apart).1, by rw [List.reverse_eq_iff.1 e]; simp⟩
end Public
namespace Guarded
variable (S : Guarded p)
/-- **The form that a seal asks.** Both attempts define one index, which reads no head, point or error, and is the same in all modes. The granted facts speak of one code, whose sample errs by 2^-140 at most. -/
structure Formed : Prop where
  sized : (Public.sizes S.defined).isSome
  front : Public.front (S.steps true) = S.defined
  reads : ∀ i ∈ Public.reads S.defined, i ∉ [givenAns, givenZ, guardAns, guardZ, indexZ, indexErrors] ∧ ∀ m m', S.batchData m i = S.batchData m' i
  based : indexZ ∈ S.batch.book.base ∧ indexErrors ∈ S.batch.book.base
  free : S.toPair.unkeyed
  none : S.Unfilled
  words : ∀ x ∈ S.index.words, (∀ q ∈ S.index.words, q = x) ∧ 0 < x.1 ∧ x.2.johnson ∧ x.2.skip = 0 ∧ errSample (2 * x.1) x.2 ≤ 1 / 2 ^ 140
  deaf : ∀ b, ∃ checks, (S.final b).checks.filter (!·.shared S.config) ⊆ checks ∧ Public.deaf S.indexSizes.1 S.indexSizes.2.2 checks (S.steps b)
/-- The true rows, their code word, and their answers at points. -/
def trueRows (mode : S.Mode) : List ℕ → ZMod p := Public.rowsOf S.defined (S.seen true (S.batchData mode) 0 0)
def trueWord (mode : S.Mode) : List ℕ → ZMod p := encoded S.indexSizes.1 S.indexSizes.2.1 S.indexSizes.2.2 (domLeaf S.toGround) (S.trueRows mode)
def trueAnswers (mode : S.Mode) (points : List ℕ → ZMod p) : List ℕ → ZMod p := encoded 2 S.indexSizes.2.1 S.indexSizes.2.2 points (S.trueRows mode)
variable {S} (F : S.Formed) {K : Type} {describe : S.Mode × K → Bytes} {points errors : K → List ℕ → ZMod p} (string : List Bytes)
theorem formed_of_fit {checks : Bool → List Claim} {lists} (fit : Public.fit (S.steps false) (S.steps true) (checks false) (checks true) S.batch.book.base lists)
    (own : ∀ b, (S.final b).checks.filter (!·.shared S.config) ⊆ checks b) (alike : ∀ i ∉ lists, ∀ m m', S.batchData m i = S.batchData m' i) (free : S.toPair.unkeyed) (none : S.Unfilled)
    (words : ∀ x ∈ S.index.words, (∀ q ∈ S.index.words, q = x) ∧ 0 < x.1 ∧ x.2.johnson ∧ x.2.skip = 0 ∧ errSample (2 * x.1) x.2 ≤ 1 / 2 ^ 140) : S.Formed := by
  obtain ⟨q, e, k⟩ := (Option.any_eq_true _ _).1 fit; obtain ⟨a, b, c, d, f⟩ := of_decide_eq_true k
  obtain rfl : S.indexSizes = q := congrArg (·.getD (0, 0, 0)) e
  refine ⟨Option.isSome_iff_exists.2 ⟨_, e⟩, a, fun i m => ⟨fun z => b i m (List.mem_append_left _ z), alike i fun z => b i m (List.mem_append_right _ z)⟩, c, free, none, words, fun x => ⟨_, own x, ?_⟩⟩
  cases x; exacts [d, f.elim (fun z => by rw [(Prod.mk.inj z).1, (Prod.mk.inj z).2]; exact d) id]
namespace Formed
include F
theorem sizes : Public.sizes S.defined = some (S.indexSizes.1, S.indexSizes.2.1, S.indexSizes.2.2) := by
  obtain ⟨_, e⟩ := Option.isSome_iff_exists.1 F.sized; simp only [Pair.indexSizes, e, Option.getD_some]
theorem fronts (b) : Public.front (S.steps b) = S.defined := by cases b; exacts [rfl, F.front]
theorem feed_update {i} (m : i ∈ keyLeaves) (data x) : S.feed string (update data i x) = update (S.feed string data) i x := funext fun j => by
  by_cases e : j = i
  · subst e; rw [update_self]
    exact (make_old fun k => (of_decide_eq_true F.free).1 j (List.mem_append_left _ (List.mem_append_left _ k)) (.tail _ m)).trans (update_self ..)
  · rw [update_of_ne e]; unfold feed make; rw [update_of_ne e]
theorem laid (m) {σ} (same : ∀ i ∉ [givenAns, givenZ, guardAns, guardZ, indexZ, indexErrors], σ i = S.seen true (S.feed string (S.batchData m)) 0 0 i) :
    Public.lay 0 S.defined σ indexWord = clip [S.indexSizes.1 - 1, S.indexSizes.2.2 - 1] ((S.at string).trueWord m + σ indexErrors) ∧ Public.lay 0 S.defined σ indexAns = (S.at string).trueAnswers m (σ indexZ) := by
  have k := Public.sizes_ok (σ := σ) (ρ := 0) F.sizes
  have r : Public.rowsOf S.defined σ = (S.at string).trueRows m := Public.rows_congr (Public.sizes_rows F.sizes).1 (Public.sizes_rows F.sizes).2 fun i a => same i (F.reads i a).1
  rw [r, same dom (by decide)] at k; exact k.2.2.2.2
theorem rows_alike (m m') : (S.at string).trueRows m = (S.at string).trueRows m' :=
  Public.rows_congr (Public.sizes_rows F.sizes).1 (Public.sizes_rows F.sizes).2 fun i a => by
    show S.seen true (S.feed string _) 0 0 i = S.seen true (S.feed string _) 0 0 i
    simp only [System.seen, System.beyond_batch, feed, make, (F.reads i a).2 m m']
theorem indexAt (m sample) : S.indexAt string m sample indexWord = (S.at string).trueWord m ∧ S.indexAt string m sample indexAns = (S.at string).trueAnswers m (readLeaf [1] sample) := by
  have k := F.laid string m (σ := S.seen true (S.feed string (update (S.batchData m) indexZ (readLeaf [1] sample))) 0 0) fun i a => by
    rw [F.feed_update string (.head _)]; unfold System.seen; rw [update_of_ne fun e => a (by simp [e])]
  have z : S.feed string (S.batchData m) indexErrors = 0 := (make_old fun k => (of_decide_eq_true F.free).1 _ (List.mem_append_left _ (List.mem_append_left _ k)) (by decide)).trans (F.none m).1
  rw [F.feed_update string (.head _)] at k
  simp (disch := decide) only [System.seen, System.beyond_batch, if_neg, Programs.part, if_true, F.based, update_self, update_of_ne, z, add_zero] at k
  rw [Guarded.indexAt, F.feed_update string (.head _)]
  exact ⟨k.1.trans (clip_clip _ _), k.2⟩
theorem start (m x y) : let σ := ((S.keyedBy K describe points errors).at string).seenBoth m x y
    σ = update (((S.pointed K describe points).at string).seenBoth m x y) indexErrors (errors m.2) ∧ σ indexZ = points m.2 ∧
    ∀ i ∉ [givenAns, givenZ, guardAns, guardZ, indexZ, indexErrors], σ i = S.seen true (S.feed string (S.batchData m.1)) 0 0 i := by
  have e : ((S.keyedBy K describe points errors).at string).batchData m = update (update (S.feed string (S.batchData m.1)) indexZ (points m.2)) indexErrors (errors m.2) :=
    (F.feed_update string (by decide) ..).trans (by rw [F.feed_update string (.head _)])
  have e' : ((S.pointed K describe points).at string).batchData m = update (S.feed string (S.batchData m.1)) indexZ (points m.2) := F.feed_update string (.head _) ..
  intro σ
  refine ⟨funext fun i => ?_, ?_, fun i a => ?_⟩
  · by_cases u : i = indexErrors
    · subst u; rw [update_self]; simp (disch := decide) only [σ, seenBoth, System.seenBatch, System.seen, System.beyond_batch, e, if_neg, update_self]; exact if_pos F.based.2
    · rw [update_of_ne u]; simp only [σ, seenBoth, System.seenBatch, System.seen, System.beyond_batch, e, e', update_of_ne u]; rfl
  · simp (disch := decide) only [σ, seenBoth, System.seenBatch, System.seen, System.beyond_batch, e, if_neg, update_self, update_of_ne]; exact if_pos F.based.1
  · simp only [List.mem_cons, not_or] at a
    simp only [σ, seenBoth, System.seenBatch, System.seen, System.beyond_batch, e, if_neg, update_of_ne, a, not_false_eq_true, ne_eq]; rfl
theorem steps (ans b) : ∃ o ∈ Public.keyed S.indexSizes.1 S.indexSizes.2.2 ans (S.steps b), o.narrow ∧ o.asks ≤ 2 ^ 47 ∧
    ∀ σ x, o.verifier S.toGround (fun τ ρ => S.ownPass (b, τ, ρ)) (update σ indexErrors x) 0 = o.verifier S.toGround (fun τ ρ => S.ownPass (b, τ, ρ)) σ 0 := by
  obtain ⟨checks, sub, k⟩ := F.deaf b
  obtain ⟨o', e', k⟩ := (Option.any_eq_true _ _).1 k; replace k := of_decide_eq_true k
  obtain ⟨o, e⟩ := Option.isSome_iff_exists.1 ((Public.keyed_some (ans := ans)).trans (Option.isSome_iff_exists.2 ⟨_, e'⟩))
  obtain ⟨u, v, w⟩ := Public.keyed_alike (keep := Need.all {} (bodies checks)) e e'
  refine ⟨o, e, u ▸ k.1, v ▸ k.2.1, fun σ x => Ops.verifier_congr (keep := Need.all {} (bodies checks)) (fun τ τ' ρ a => funext₂ fun mine masks => ?_) fun i a => update_of_ne (fun z => k.2.2 (by rw [← w, ← z]; exact a)) ..⟩
  refine Bool.eq_iff_iff.2 (List.all_eq_true.trans (.trans (forall₂_congr fun c m => iff_of_eq (congrArg (· = true) (Claim.check_congr fun i n => ?_))) List.all_eq_true.symm))
  unfold withOwn; dsimp only; rw [a i (all_ids.2 (.inl ⟨c, sub m, n⟩))]
/-- The rounds under any seal are calm and cheap. -/
theorem calm (sealed b σ) : Calm indexWord S.indexSizes.1 (S.roundsFrom sealed b σ) true ∧ ∃ v, S.roundsFrom sealed b σ = v.dress (S.batchLayout b) 0 0 0 ∧ Costs v (2 ^ 47) ∧ Wide v := by
  obtain ⟨o, e, a, c, -⟩ := F.steps (answersIn S.indexSizes.2.2 sealed) b
  rw [roundsFrom, show _ = some o from e]
  exact ⟨Public.keyed_calm (fun _ => rfl) (Public.sizes_ok (σ := σ) (ρ := 0) F.sizes).1.1 e, _, rfl, (Ops.costs a (c.trans (by norm_num))).imp_left (·.mono c)⟩
/-- **With the word read in the place of its opening, the rounds under a seal with the true answers are the batch's.** -/
theorem inlined {sealed g} (m) (true' : readLeaf [1, S.indexSizes.2.2 - 1] (sealed.drop 64) = (S.at string).trueAnswers m.1 (points m.2))
    (spelt : Public.Spells S.indexSizes.1 S.indexSizes.2.2 g ((S.at string).trueWord m.1 + errors m.2)) (b x y) : let A := (S.keyedBy K describe points errors).at string
    inline indexWord g (S.roundsFrom sealed b (A.seenBoth m x y)) = (A.proofBatch m b x y).dress (S.batchLayout b) 0 0 0 := by
  intro A
  obtain ⟨o, e, -⟩ := F.steps (answersIn S.indexSizes.2.2 sealed) b
  obtain ⟨s, z, same⟩ := F.start (describe := describe) (points := points) (errors := errors) string m x y
  have l := F.laid string m.1 same; have k := Public.sizes_ok (σ := A.seenBoth m x y) (ρ := 0) F.sizes
  rw [roundsFrom, show _ = some o from e, Option.elim_some, inline_dress indexWord g (fun _ => rfl) _ 0 0 0 0, Public.keyed_spelt k.1.1 e, proofBatch, verifier_ops]
  · exact congrArg (fun z => ((opsOf _ _ z).verifier _ _ _ _).dress _ 0 0 0) (Pair.strict_begin _).symm
  · rw [F.fronts, k.2.2.2.1, l.2, z, ← true']
    intro u v a
    have := k.1.2.2.2
    rw [readLeaf, clip_in _ a, answersIn, Int.cast_natCast, List.drop_drop, show flat [1, S.indexSizes.2.2 - 1] [u, v] = u * S.indexSizes.2.2 + v by simp [flat, volume, Nat.sub_add_cancel this]]
  · rw [F.fronts, l.1, congrFun s indexErrors, update_self]
    exact fun i a j c => (spelt i a j c).trans (clip_in _ (In.pair (by omega) (by omega))).symm
/-- The same for the honest word. -/
theorem inlined_plain {sealed} (m) (true' : readLeaf [1, S.indexSizes.2.2 - 1] (sealed.drop 64) = (S.at string).trueAnswers m.1 (points m.2)) (b x y) : let A := (S.pointed K describe points).at string
    inline indexWord (column S.indexSizes.2.2 ((S.at string).trueWord m.1)) (S.roundsFrom sealed b (A.seenBoth m x y)) = (A.proofBatch m b x y).dress (S.batchLayout b) 0 0 0 := by
  have k := F.inlined (describe := describe) (errors := 0) (g := column S.indexSizes.2.2 ((S.at string).trueWord m.1)) string m true' (fun i _ j c => by
    rw [column, readLeaf_writeLeaf, clip_in _ (In.single (by omega))]; exact (add_zero _).symm) b x y
  have : update (update (S.batchData m.1) indexZ (points m.2)) indexErrors 0 = update (S.batchData m.1) indexZ (points m.2) := update_eq_self_iff.2 ((update_of_ne (by decide) ..).trans (F.none m.1).1).symm
  have z : ((S.keyedBy K describe points 0).at string).seenBoth m x y = ((S.pointed K describe points).at string).seenBoth m x y := by
    funext i; simp only [seenBoth, System.seenBatch, System.seen, System.beyond_batch, «at», Pi.zero_apply, this]; rfl
  dsimp only at k ⊢; rwa [keyedBy_zero F.none, z] at k
/-- **The rounds under such a seal enforce, at any word under its root, what the batch enforces at this word's errors.** -/
theorem enforces {sealed z} (m) (true' : readLeaf [1, S.indexSizes.2.2 - 1] (sealed.drop 64) = (S.at string).trueAnswers m.1 (points m.2)) (holds : z.length = S.indexSizes.1)
    (off : errors m.2 = oracleLeaf S.indexSizes.1 S.indexSizes.2.2 z - (S.at string).trueWord m.1) (b x y) {P : (Leaves (ZMod p) → Bytes → Bool) → Prop} {os es} (others : ∀ q ∈ os, q.1 ≠ indexWord)
    (k : (((S.keyedBy K describe points errors).at string).proofBatch m b x y).Enforces (P <| S.ownPass ·) os es) :
    (S.roundsFrom sealed b (((S.pointed K describe points).at string).seenBoth m x y)).Enforces (P <| S.ownPass ·) (os ++ [(indexWord, z)]) ((S.batchLayout b).credit es) := by
  have apart : (S.batchLayout b).Distinct := fun _ _ m => by cases m; exact fun _ _ => Cell.place.inj
  have one := enforces_inline (word := (z.getD · [])) (z := z) (fun q a => by simp [holds, a]) _ (F.calm sealed b _).1 others ((F.inlined (g := (z.getD · [])) string m true' (fun i a j c => by
    rw [off, add_sub_cancel, oracleLeaf, clip_in _ (In.pair (by omega) (by omega))]; rfl) b x y).symm ▸ (Iop.Proof.enforcesDressed apart).2 k)
  obtain ⟨o, e, -, -, deaf⟩ := F.steps (answersIn S.indexSizes.2.2 sealed) b
  rw [roundsFrom, show _ = some o from e, Option.elim_some, Iop.Proof.enforcesDressed apart, Ops.enforces_out] at one ⊢
  rwa [(F.start string m x y).1, deaf] at one
/-- **The sample makes any word near, but for 2^-140.** -/
theorem near (E : List ℕ → ZMod p) : chance (List.range 1) (fun point => ¬ ∀ q ∈ S.index.words, Public.Near S.pt E (readLeaf [1] point.flatten) q.1 q.2) ≤ up (1 / 2 ^ 140) := by
  by_cases some : ∃ x, x ∈ S.index.words; swap; · exact (Iop.Proof.chance_never (fun _ q m => absurd ⟨q, m⟩ some) _).trans zero_le
  obtain ⟨x, m⟩ := some; obtain ⟨one, pos, j, skip, le⟩ := F.words x m
  refine (Iop.Proof.chance_mono fun point n y => n fun q m => ?_).trans ((sample_both S.distinct j 0 E x.1).trans (up_mono le))
  rw [one q m, show readLeaf [1] point.flatten = samplePoints p point.flatten from clip_congr fun l a => by rcases a with _ | ⟨_, _ | _⟩; simp [flat, volume]]
  exact Public.near_of_pinned (of_decide_eq_true j).1 skip pos y.1 y.2
end Formed
end Guarded
end KL
