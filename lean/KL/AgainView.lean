-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/AgainView.lean: several one-time proofs on one master and one copy show what a simulator does. After LinkGiven and KitsOnce. -/
import KL.AgainSeeds
import KL.Again
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace KL
open Finset Function FlashProve FlashProve.Compiler FlashProve.Compiler.Ride VerifiableInference Counted
open RandomizedOracleAlgorithm (each)
open scoped ENNReal NNRat Classical
section
variable {A B : Type} [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]
theorem uniform_equiv (e : A ≃ B) : (PMF.uniformOfFintype A).map e = PMF.uniformOfFintype B := uniform_fst (e.trans ⟨fun b => (b, ()), Prod.fst, fun _ => rfl, fun _ => rfl⟩)
theorem each_uniform : ∀ {n} (a : Fin n → RandomizedOracleAlgorithm A), (∀ i, lawOf (a i) = PMF.uniformOfFintype A) → lawOf (each a) = PMF.uniformOfFintype (Fin n → A)
  | 0, _, _ => PMF.ext fun x => by rw [Subsingleton.elim x (fun i => i.elim0)]; simp [lawOf, each, RandomizedOracleAlgorithm.run, Subsingleton.elim _ (fun i : Fin 0 => (i.elim0 : A))]
  | n + 1, a, e => by
    have k := each_uniform (fun i => a i.succ) fun i => e _
    have u : (PMF.uniformOfFintype (A × (Fin n → A))).map (fun x => Fin.cons x.1 x.2) = PMF.uniformOfFintype (Fin (n + 1) → A) := uniform_equiv (Fin.consEquiv fun _ => A)
    unfold lawOf at *
    rw [← u, uniform_pair]; simp only [each, Ride.run_bind, e 0, k, RandomizedOracleAlgorithm.run, PMF.map_bind, PMF.map_comp]; rfl
theorem pi_uniform : ∀ {n} (f : Fin n → A → B), (∀ i, (PMF.uniformOfFintype A).map (f i) = PMF.uniformOfFintype B) → (PMF.uniformOfFintype (Fin n → A)).map (fun o i => f i (o i)) = PMF.uniformOfFintype (Fin n → B)
  | 0, _, _ => (congrArg (PMF.map · _) (funext fun _ => Subsingleton.elim _ (fun i => i.elim0))).trans ((PMF.map_const ..).trans (PMF.ext fun x => by rw [PMF.pure_apply, if_pos (Subsingleton.elim ..)]; simp))
  | n + 1, f, e => by
    have u (X : Type) [Fintype X] [Nonempty X] : PMF.uniformOfFintype (Fin (n + 1) → X) = (PMF.uniformOfFintype X).bind fun a => (PMF.uniformOfFintype (Fin n → X)).map (Fin.cons a) := by
      rw [← uniform_equiv (Fin.consEquiv fun _ => X), uniform_pair, PMF.map_bind]; simp only [PMF.map_comp]; rfl
    rw [u A, u B, ← e 0, ← pi_uniform (fun i => f i.succ) fun i => e _, PMF.bind_map, PMF.map_bind]; simp only [PMF.map_comp]
    exact congrArg _ (funext fun _ => congrArg (PMF.map · _) (funext fun _ => funext (Fin.cases rfl fun _ => rfl)))
/-- A part may be drawn anew. -/
theorem redrawn (f : A × B → A × B) (back : Involutive f) : PMF.uniformOfFintype A = (PMF.uniformOfFintype B).bind fun b => (PMF.uniformOfFintype A).map fun a => (f (a, b)).1 := by
  refine (uniform_fst back.toPerm).symm.trans ?_
  rw [uniform_pair, PMF.map_bind]; simp only [PMF.map_comp]; exact PMF.bind_comm ..
end
variable {p : ℕ} [Big p]
namespace System
variable (S : System p) (H : Plans) (W : Witness S)
abbrev shownOnce (view : View) (coins : Iop.SetupCoins) := showings S.toGround (S.pub false coins.2 (S.seenOnce (digestBytes coins.1))) view (S.firstMoves false) S.code.skip
/-- As Beside, with the values that the copy shows under the tail κ and rows of 0. -/
def BesideBoth (view : View) {size : ℕ} (coins : Iop.SetupCoins) (answer : Bytes) (table : ℕ → Bytes) (κ : List ℕ → ZMod p) (seeds : Tape p view.items.length size) (σ : Leaves (ZMod p)) : Prop :=
  (σ givenAns = readLeaf [1, S.rows - 1] answer ∧ S.Columns false coins.2 table σ) ∧ (∀ u ∈ S.shownOnce view coins, u.f = copy → σ u.id = encoded u.count S.code.len S.rows u.x (KL.beyond u.skip (S.rowsOf κ 0))) ∧
  ∃ own : Tape p view.items.length size, (∀ j, view.items[j] ≠ .rows given 0 S.rows S.tail → view.items[j] ≠ .rows copy 0 S.rows S.tail → own j = seeds j) ∧ S.Consistent false view coins.2 (S.seenOnce (digestBytes coins.1)) (fun _ => []) own σ
def tried (view : View) {size : ℕ} (coins : Iop.SetupCoins) (answer : Bytes) (table : ℕ → Bytes) (κ : List ℕ → ZMod p) (seeds : Tape p view.items.length size) : Iop.Offline ℕ :=
  let σ := visible (S.lastState false) (Classical.epsilon (S.BesideBoth view coins answer table κ seeds))
  ⟨answer, movesOf σ (S.firstMoves false), S.index (S.offline false) σ, [[]], fun number place => if number ≤ 1 ∧ place < (S.codeAt true).n then column S.rows (S.wordOf κ 0) place else []⟩
theorem tried_congr {view : View} {size coins answer table κ} {a b : Tape p view.items.length size} (h : ∀ j, view.items[j] ≠ .rows copy 0 S.rows S.tail → a j = b j) : S.tried view coins answer table κ a = S.tried view coins answer table κ b := by
  have : S.BesideBoth view coins answer table κ a = S.BesideBoth view coins answer table κ b := funext fun σ => propext (and_congr_right' (and_congr_right' (exists_congr fun own => and_congr_left' (forall₃_congr fun j _ x => by rw [h j x]))))
  simp only [tried, this]
theorem BesideBoth.unique {S : System p} {H : Plans} (fixed : H.determined S.toPrograms false) (only : ∀ q ∈ H.viewOnce.answers, q.2.1 = given → q.1 = givenAns)
    {coins answer table κ} {seeds : Tape p H.viewOnce.items.length H.size} {σ σ'} (a : S.BesideBoth H.viewOnce coins answer table κ seeds σ) (b : S.BesideBoth H.viewOnce coins answer table κ seeds σ') :
    visible (S.lastState false) σ = visible (S.lastState false) σ' := by
  obtain ⟨⟨a1, a2⟩, a5, own, a3, a4⟩ := a
  obtain ⟨⟨b1, b2⟩, b5, own', b3, b4⟩ := b
  refine funext fun i => ite_congr rfl (Consistent.unique (batch := false) fixed a4 { b4 with items := fun j item e => ?_ } i) fun _ => rfl
  by_cases y : item = .rows copy 0 S.rows S.tail
  · subst y; exact fun q hq hf => ((a5 q hq hf).trans (b5 q hq hf).symm) ▸ a4.items j _ e q hq hf
  by_cases x : item = .rows given 0 S.rows S.tail
  · subst x
    intro q hq hf
    refine (show σ q.id = σ' q.id from ?_) ▸ a4.items j _ e q hq hf
    rcases List.mem_append.1 hq with hq | hq
    · obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hq
      exact only u hu hf ▸ a1.trans b1.symm
    · obtain ⟨m, hm, g⟩ := List.mem_filterMap.1 hq
      cases m <;> cases g
      obtain rfl : _ = given := hf
      exact (a2 _ _ _ _ _ hm).trans (b2 _ _ _ _ _ hm).symm
  · obtain ⟨lt, rfl⟩ := List.getElem?_eq_some_iff.1 e
    exact (congrArg (Item.Fits _ _ _ · _) (tapeLeaf_congr (a := own) (b := own') fun _ => (a3 _ x y).trans (b3 _ x y).symm)).mpr (b4.items j _ e)
theorem unasked : ∀ {ms : List Move} {f}, asked ms f = 0 → ∀ id M s i r, .query id f M s i r ∉ ms := fun {ms f} h id M s i r m => by
  have := List.sum_eq_zero_iff.1 h (s.top + 1) (List.mem_map.2 ⟨(id, f, s.top + 1), List.mem_filter.2 ⟨List.mem_filterMap.2 ⟨_, m, rfl⟩, decide_eq_true rfl⟩, rfl⟩); omega
/-- **The law of all tries**: one tail for the copy, and seeds for each try. -/
def lawAgain (k : UInt8) {n} (z : Fin n → SetupCoins) (seen : Fin n → ℕ → Bytes) (answer : Fin n → Bytes) : PMF (Fin n → Offline ℕ) := (PMF.uniformOfFintype (Slot p H.size)).bind fun κ =>
  (PMF.uniformOfFintype (Fin n → Tape p H.viewOnce.items.length H.size)).map fun seeds i =>
    { Iop.Proof.dressOffline S.schemeLayout (z i) (S.tried H.viewOnce ((z i).point, (z i).tosses) (answer i) (seen i) (κ.leaf S.tail S.rows) (seeds i)) with options := [k, 0] }
variable {S H} (yes : S.accepts) (plans : H.accepts S.toPrograms) (name a b c) (k : UInt8) (w : S.Weights) (d : S.Drawn H) (s : List Bytes)
include yes plans
theorem besideAgain {m} (room : S.toPrograms.Tries H.viewOnce m) (branch : W.branch w < S.batch.rules.length) (only : ∀ q ∈ H.viewOnce.answers, q.2.1 = given → q.1 = givenAns) (z : Fin (m + 1) → SetupCoins)
    {places : Finset ℕ} (few : #places ≤ H.opens * H.serves) :
    ∃ sim : (Fin (m + 1) → S.Drawn H) → Fin (m + 1) → Offline ℕ, S.lawAgain H k z (fun i place => if place ∈ (S.askedOnce (z i).tosses).flatten then column S.rows (S.wordOf (S.tailOf H d 0) w.1 false) place else [])
      (fun i => S.scheme.answer s w (S.tailOf H d 0) (digestBytes (z i).point)) = (PMF.uniformOfFintype _).map sim ∧
      ∀ o i, let y := marked k ((S.holder H W name a b c w (renew d (graft (o 0) (o i)))).held s (z i)); (y.play (z i).tosses).result.2 → (sim o i).at (Rider.only places) = (y.offline (z i).tosses).at (Rider.only places) := by
  choose seeds slot apart core using fun i => S.once_both H W yes plans w branch (z i).tosses (digestBytes (z i).point)
  have fixed : H.determined S.toPrograms false := by obtain ⟨-, -, -, -, -, -, -, -, -, h⟩ := of_decide_eq_true plans; exact (h false).1
  obtain ⟨-, none, skip, pad⟩ := room
  obtain ⟨-, short, rows, -⟩ := of_decide_eq_true yes
  obtain ⟨tail, two, fit, -, -, items, -⟩ := of_decide_eq_true plans
  obtain ⟨j₀, l₀, h₀⟩ := List.getElem_of_mem (items (.head _)); obtain ⟨j₁, l₁, h₁⟩ := List.getElem_of_mem (items (.tail _ (.head _)))
  let s₀ : Fin H.slots := ⟨0, by omega⟩; let s₁ : Fin H.slots := ⟨1, two⟩
  have e₀ i : slot i ⟨j₀, l₀⟩ = s₀ := Fin.ext ((apart i).2 _ _ (.head _) h₀); have e₁ i : slot i ⟨j₁, l₁⟩ = s₁ := Fin.ext ((apart i).2 _ _ (.tail _ (.head _)) h₁)
  have ne : (⟨j₀, l₀⟩ : Fin _) ≠ ⟨j₁, l₁⟩ := fun x => by cases x; rw [h₀] at h₁; cases h₁
  let X := places.image (domLeaf S.toGround [·]); let Z := Finset.univ.biUnion fun i => (pointsOf (S.shownOnce H.viewOnce ((z i).point, (z i).tosses)) copy).toFinset
  have small : #X ≤ S.code.skip ∧ #Z + S.code.skip ≤ S.tail := by
    have := ((H.pad plans (items (.tail _ (.head _))) (.tail _ (.head _))).resolve_left skip.ne').2; rw [if_neg (by decide)] at this
    refine ⟨card_image_le.trans (by omega), le_trans (Nat.add_le_add_right (card_biUnion_le.trans ((sum_le_card_nsmul _ _ _ fun i _ => (List.toFinset_card_le _).trans_eq ((points_length ..).trans (congrArg (_ + ·) none))).trans_eq (by simp))) _) pad⟩
  let move := Slot.shift (N := H.size) S.tail S.code.skip S.code.len S.rows X Z w.1 0
  let put (x : Slot p H.size) (t : S.Drawn H) := update (update t s₀ (d s₀)) s₁ x
  let Φ i (x : Slot p H.size) (t : S.Drawn H) := update (update (seeds i (put x t)) ⟨j₀, l₀⟩ (t s₀)) ⟨j₁, l₁⟩ (t s₁)
  have even i x : (PMF.uniformOfFintype _).map (Φ i x) = PMF.uniformOfFintype _ := by have := (apart i).1 ⟨j₀, l₀⟩ ⟨j₁, l₁⟩ h₀ h₁ (d s₀) x; rwa [e₀, e₁] at this
  let one i (κ : Slot p H.size) (y : Tape p H.viewOnce.items.length H.size) : Offline ℕ := { Iop.Proof.dressOffline S.schemeLayout (z i) (S.tried H.viewOnce ((z i).point, (z i).tosses) (S.scheme.answer s w (S.tailOf H d 0) (digestBytes (z i).point))
    (fun place => if place ∈ (S.askedOnce (z i).tosses).flatten then column S.rows (S.wordOf (S.tailOf H d 0) w.1 false) place else []) (κ.leaf S.tail S.rows) y) with options := [k, 0] }
  refine ⟨fun o i => one i (move (o 0 s₁)) (Φ i (o 0 s₁) (o i)), ?_, fun o i => ?_⟩
  · rw [redrawn (A := Fin (m + 1) → S.Drawn H) (B := Slot p H.size) (fun x => (update x.1 0 (update (x.1 0) s₁ x.2), x.1 0 s₁)) (fun x => by simp), PMF.map_bind, lawAgain]
    conv_lhs => rw [← uniform_equiv move, PMF.bind_map]
    refine congrArg _ (funext fun x => ?_)
    rw [comp_apply, ← pi_uniform (Φ · x) (even · x), PMF.map_comp, PMF.map_comp]
    refine congrArg (PMF.map · _) (funext fun o => funext fun i => ?_)
    simp only [comp_apply, update_self]
    refine congrArg (fun u => ({ Iop.Proof.dressOffline S.schemeLayout (z i) u with options := [k, 0] } : Offline ℕ)) (S.tried_congr fun j x => ?_)
    have : j ≠ ⟨j₁, l₁⟩ := fun e => x (by subst e; exact h₁)
    by_cases u : i = 0; swap; · rw [update_of_ne u]
    subst u; simp only [Φ, put, update_self, update_of_ne this, update_of_ne (show s₀ ≠ s₁ from fun x => nomatch Fin.ext_iff.1 x), update_comm (show s₁ ≠ s₀ from fun x => nomatch Fin.ext_iff.1 x), update_idem]
  intro y kept
  have tape : renew d (graft (o 0) (o i)) = put (o 0 s₁) (o i) := funext fun ⟨u, lt⟩ => by rcases u with _ | _ | u <;> simp [renew, graft, put, s₀, s₁, Fin.ext_iff]
  have dressed := dressedOnce W yes name a b c w (renew d (graft (o 0) (o i))) s (z i)
  replace kept := (congrArg (·.2) (dressed.play _).2.1).symm.trans kept
  suffices same : (S.tried H.viewOnce ((z i).point, (z i).tosses) (S.scheme.answer s w (S.tailOf H d 0) (digestBytes (z i).point)) (fun place => if place ∈ (S.askedOnce (z i).tosses).flatten then column S.rows (S.wordOf (S.tailOf H d 0) w.1 false) place else [])
      ((move (o 0 s₁)).leaf S.tail S.rows) (Φ i (o 0 s₁) (o i))).at (Rider.only places) = ((Iop.Scheme.Prover.held (scheme := S.renamed name) ⟨w, S.tailOf H (renew d (graft (o 0) (o i))) 0, fun _ _ => column S.rows (S.wordOf (S.tailOf H (renew d (graft (o 0) (o i))) 1) w.1),
        fun _ => S.attemptOnce H W false w (renew d (graft (o 0) (o i)))⟩ s (z i).point).offline (z i).tosses).at (Rider.only places) from
    (congrArg (fun u => { Iop.Proof.dressOffline S.schemeLayout (z i) u with options := [k, 0] }) same).trans (congrArg (fun u : Offline ℕ => Offline.at { u with options := [k, 0] } (Rider.only places)) (dressed.offline _).symm)
  rw [tape] at kept ⊢
  obtain ⟨σ, ⟨columns, seen⟩, fits, moves, result, answer, values⟩ := core i _ kept
  have t₀ : S.tailOf H (put (o 0 s₁) (o i)) 0 = S.tailOf H d 0 := congrFun (tapeLeaf_congr fun _ => by simp [put, s₀, s₁]) _
  have t₁ : S.tailOf H (put (o 0 s₁) (o i)) 1 = Slot.leaf (o 0 s₁) S.tail S.rows := clip_congr fun l m => by
    have lt := (flat_lt m).trans_le (show _ ≤ H.size by simpa [volume, Nat.sub_add_cancel tail, Nat.sub_add_cancel rows] using fit)
    rw [dif_pos ⟨two, lt⟩, dif_pos lt]; simp [put, s₁]
  have kept' {r j x} (hr : r < S.rows) := Slot.kept (w := w.1) (v := 0) (j := j) (x := x) (o 0 s₁) (.inr small) short fit hr
  have both : S.BesideBoth H.viewOnce ((z i).point, (z i).tosses) (S.scheme.answer s w (S.tailOf H d 0) (digestBytes (z i).point)) (fun place => if place ∈ (S.askedOnce (z i).tosses).flatten then column S.rows (S.wordOf (S.tailOf H d 0) w.1 false) place else [])
      ((move (o 0 s₁)).leaf S.tail S.rows) (Φ i (o 0 s₁) (o i)) σ := by
    refine ⟨⟨((if_pos seen).symm.trans answer).trans (t₀ ▸ ((readLeaf_writeLeaf _ _).trans (clip_clip _ _)).symm), columns.congr fun place m => t₀ ▸ if_congr (S.mem_askedOnce.trans (and_iff_right m)) rfl rfl⟩, fun u hu f => (values u hu f).trans ?_, _,
      fun j x y => ((update_of_ne (fun e => y (by subst e; exact h₁)) _ _).trans (update_of_ne (fun e => x (by subst e; exact h₀)) _ _)).symm, fits⟩
    have sk : u.skip = S.code.skip := by
      rcases List.mem_append.1 hu with hu | hu
      · obtain ⟨q, -, rfl⟩ := List.mem_map.1 hu; exact if_pos (f ▸ .tail _ (.head _))
      · obtain ⟨mv, hm, g⟩ := List.mem_filterMap.1 hu; cases mv <;> cases g; obtain rfl : _ = copy := f; exact absurd hm (unasked none _ _ _ _ _)
    rw [t₁, sk]; refine clip_congr fun l hl => ?_
    obtain ⟨x, hx, r, hr, rfl⟩ := hl.two
    exact (CodesKit.pastF_cut ..).symm.trans ((kept' (by omega) (.inr ⟨rfl, mem_biUnion.2 ⟨i, mem_univ _, List.mem_toFinset.2 (List.mem_flatMap.2 ⟨u, hu, by rw [if_pos f]; exact List.mem_map.2 ⟨x, List.mem_range.2 (by omega), rfl⟩⟩)⟩⟩)).trans (CodesKit.pastF_cut ..))
  simp only [tried, (Classical.epsilon_spec ⟨σ, both⟩).unique fixed only both]
  refine Iop.Offline.mk.injEq .. ▸ ⟨t₀ ▸ rfl, moves.symm, (congrArg Prod.fst result).symm, (congrArg (fun r => [r.2 1]) result).symm, ?_⟩
  funext number place
  dsimp only
  split
  swap; · rfl
  rename_i mem
  rcases number with _ | _ | number
  · exact absurd mem (notMem_empty _)
  · refine ite_congr rfl (fun g => ?_) fun _ => rfl
    change _ = column S.rows (S.wordOf (S.tailOf H (put (o 0 s₁) (o i)) 1) w.1) place
    rw [t₁]; refine writeLeaf_congr fun l _ => ite_congr rfl (fun within => ?_) fun _ => rfl
    obtain ⟨_, -, r, hr, ⟨⟩⟩ := In.two within
    exact (CodesKit.pastF_zero ..).symm.trans ((kept' (by omega) (.inl ⟨rfl, mem_image_of_mem _ mem⟩)).symm.trans (CodesKit.pastF_zero ..))
  · rfl
omit plans in
theorem firstAgain (plans : H.accepts S.toPrograms) {m} (room : S.toPrograms.Tries H.viewOnce m) (branch : W.branch w < S.batch.rules.length) (z) : let play := ((S.holder H W name a b c w d).held s z).play z.tosses
    play.result.2 → ∃ names places found name shape rest, play.moves = .answer names places false found :: .oracle name shape :: rest ∧ (shape.rule.saltLength ≠ 0 ∧ 0 < shape.leaves) ∧ ¬shape.InFours := fun kept => by
  have alike := (dressedOnce W yes name a b c w d s z).play z.tosses
  obtain ⟨_, _, -, core⟩ := S.once_both H W yes plans w branch z.tosses (digestBytes z.point)
  obtain ⟨σ, -, -, moves, -⟩ := core d ((congrArg (·.2) alike.2.1).symm.trans kept)
  obtain ⟨⟨id, n, rows, e, pos⟩, -⟩ := room
  obtain ⟨-, l, r, split, quiet⟩ := List.find?_eq_some_iff_append.1 e
  have : movesOf (visible (S.lastState false) σ) (S.firstMoves false) = .oracle id ⟨n, width id * rows⟩ :: movesOf (visible (S.lastState false) σ) r := by
    rw [show S.firstMoves false = _ from split, movesOf, List.flatMap_append, List.flatMap_eq_nil_iff.2 fun x hx => by have := quiet x hx; cases x <;> first | rfl | cases this]; rfl
  rw [alike.1]; erw [moves, this]
  exact ⟨_, _, _, _, _, _, rfl, ⟨nofun, pos⟩, (nomatch ·.1)⟩
end System
end KL
