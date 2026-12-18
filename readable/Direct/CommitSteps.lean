-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The steps of a commit proof behind the tie, for soundness and completeness alike. -/
import Prover.CommitProof
import Direct.Sets
import Direct.Descent
import Direct.Twins.Delegation
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical
namespace Readable.Direct
open KL Finset Products Once Model
attribute [local irreducible] prime
variable [Setting] [M : Outline] {x : Format.V} {given : Atom.V → Prop} {points : List SetPoints.V} {tops : List Products.V}
local notation "c" => cardCount
abbrev TreesV := List (ℕ × List (Products.V × (Products.V → FV Unit)))
variable (x points tops) in
def treesOf : TreesV := ((Format.byOracle.V x).zip tops).map fun q => (q.1.1.reads.head!,
  (Products.apart.V q.2).map (·, Atom.claimLeaves.V q.1.1 points[(Format.sets.V x).idxOf q.1.2]!))
variable (x) in
def membersOf : List Member := (Format.byOracle.V x).map fun q => ⟨(Atom.rowsOnCard.V q.1).1, (Atom.rowsOnCard.V q.1).2⟩
variable (x) in
def entriesOf (θ : Tabs F) : Entries := fun m card row i => let q := (Format.byOracle.V x)[m]!
  ((Format.sets.V x).idxOf q.2, q.1.limbsInRow q.2 θ card row i)
theorem mem_bagOf {members : List Member} {entry card y} : y ∈ bagOf members entry card ↔
    (∃ m < members.length, ∃ row < members[m]!.rows, ∃ i < members[m]!.columns, entry m card row i = y) ∧ y.2 ≠ [] := by simp [bagOf]
section
variable (fine : x.Fine given)
include fine
theorem weight_of {q} (m : q ∈ x.members) : ∃ o, q.1.Weight o := (fine.members q m).elim (fun g => (fine.apart _ g).imp fun _ => And.right) (⟨_, ·⟩)
theorem mem_counted {q} : q ∈ Format.byOracle.V x ↔ q ∈ x.members := by
  simp only [Format.byOracle.V, Format.oracles.V, Format.reading.V, List.mem_flatMap, List.mem_eraseDups, List.mem_filter, Array.mem_toList_iff]
  exact ⟨fun ⟨_, _, m, _⟩ => m, fun m => let ⟨o, w⟩ := weight_of fine m; ⟨o, ⟨q, m, by simp [w.reads]⟩, m, by simp [w.reads]⟩⟩
theorem set_of {q} (m : q ∈ Format.byOracle.V x) : let n := (Format.sets.V x).idxOf q.2
    n < (Format.sets.V x).length ∧ (Format.sets.V x)[n]! = q.2 := by
  have m := (mem_counted fine).1 m
  have : (Format.sets.V x).idxOf q.2 < (Format.sets.V x).length :=
    List.idxOf_lt_length_iff.2 (List.mem_eraseDups.2 (List.mem_map_of_mem (Array.mem_toList_iff.2 m)))
  exact ⟨this, by rw [getElem!_pos (Format.sets.V x) _ this, List.getElem_idxOf]⟩
theorem entries_fit (θ card) : (bagOf (membersOf x) (entriesOf x θ) card).Fits (Format.sets.V x) := fun _ m => by
  obtain ⟨n, h, _, -, _, -, rfl⟩ := (mem_bagOf.1 m).1
  have := set_of fine (q := (Format.byOracle.V x)[n]!) (by simp [show n < (Format.byOracle.V x).length by simpa [membersOf] using h])
  exact ⟨this.1, by rw [entriesOf, this.2, Atom.V.limbsInRow, Values.width]; cases Values.unit _ <;> rfl⟩
/-- All entries are listed just if the members are in their ranges. -/
theorem entries_listed (θ) : (∀ card < M.cards, bagOf (membersOf x) (entriesOf x θ) card ⊆ allListed (Format.sets.V x)) ↔
    ∀ q ∈ x.members, ∀ n < volume q.1.axes, q.1.Among q.2 θ n := by
  have one {q} (m : q ∈ Format.byOracle.V x) (y) : ((Format.sets.V x).idxOf q.2, q.2.unit.elim [q.1.entry θ y] fun _ => (List.range 4).map (q.1.limb θ y)) ∈
      allListed (Format.sets.V x) ↔ q.1.Among q.2 θ y := by
    rw [mem_allListed, (set_of fine m).2, and_iff_right (set_of fine m).1]
    obtain ⟨_, _, _, _ | _⟩ := q; swap; · rfl
    refine ⟨fun ⟨r, a, e⟩ => ?_, fun ⟨n, a, b, e⟩ => ⟨[n], Values.mem_listed.2 ⟨a, b⟩, by simp [e]⟩⟩
    obtain ⟨n, rfl, k⟩ := List.map_eq_singleton_iff.1 e.symm
    exact ⟨n, (Values.mem_listed.1 a).1, (Values.mem_listed.1 a).2, k.symm⟩
  have size {q} (m : q ∈ x.members) : volume q.1.axes = M.cards * (Atom.rowsOnCard.V q.1).1 * (Atom.rowsOnCard.V q.1).2 := by
    obtain ⟨o, w⟩ := weight_of fine m; obtain ⟨rows, _, k, d⟩ := w.kind
    simp only [Atom.rowsOnCard.V]; rw [k]; dsimp only
    rw [Nat.mul_div_cancel' d, volume, volume, volume, ← List.prod_append, ← List.map_append, List.take_append_drop]
  refine ⟨fun h q m n lt => ?_, fun h card hc _ m => ?_⟩
  · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem ((mem_counted fine).2 m)
    rw [size m] at lt
    have a := Nat.div_lt_of_lt_mul (Nat.mul_comm _ _ ▸ lt); have b := Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt a)
    refine (one (List.getElem_mem hk) _).1 (h _ (Nat.div_lt_of_lt_mul (Nat.mul_comm _ _ ▸ a)) (mem_bagOf.2 ⟨⟨k, by simpa [membersOf], _,
      by simpa [membersOf, hk] using Nat.mod_lt (n / (Atom.rowsOnCard.V (Format.byOracle.V x)[k].1).2) b, _,
      by simpa [membersOf, hk] using Nat.mod_lt n (Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt lt)), ?_⟩, by cases Values.unit _ <;> nofun⟩))
    simp [entriesOf, hk, Atom.V.limbsInRow, Atom.V.inRow, Nat.div_add_mod]
  · obtain ⟨k, hk, row, a, i, b, rfl⟩ := (mem_bagOf.1 m).1
    have hk : k < (Format.byOracle.V x).length := by simpa [membersOf] using hk
    have m := List.getElem_mem hk
    simp only [membersOf, entriesOf, hk, List.length_map, getElem!_pos, List.getElem_map] at a b ⊢
    exact (one m _).2 (h _ ((mem_counted fine).1 m) _ (size ((mem_counted fine).1 m) ▸ below (below hc a) b))
end

variable [Walk] {I I' : Order} {leaves : Tabs F → ℕ → Leafage} {trees : TreesV} {d d₀ : Descent.V} {w : W} {r : Rider}
theorem adds_claimLeaves {lucky} (Φ : Floor I lucky) {a : Atom.V} {o rows line} (k : a.kind = .weight o a.part rows line) (h : a.reads = [o]) {z : SetPoints.V} {t : Products.V}
    (ended : t.Ended) (all : t.counts = 1) (parted : t.Parted) : Adds I (Atom.claimLeaves.V a z t) fun θ =>
      t.worth c fun card j row i => let n := t.leaves * (t.rows * card + row) + i
        z.x (t.first + j) - z.onLimb.elim (a.entry θ n) fun w => ∑ l ∈ range 4, w (t.first + j) l * a.limb θ n l := by
  generalize hX : (fun θ : Tabs F => _) = X; intro d w r s
  obtain ⟨known, y, e, shape, worth⟩ := onEntries_is (t := t) fun j _ => z.x (t.first + j)
  replace worth := worth ended (by simp [all])
  unfold Atom.claimLeaves.V; rw [k]; dsimp only; rw [e]
  refine .bind (Goes.then (m := StateT.lift (fromP (V.addKnown known))) (Adds.lift (I := I) (x := fun _ => known) (fun _ _ _ => Φ.known) d w _
    (s.congr fun θ => (sub_add_cancel _ known).symm)) fun _ d' w' ⟨l, s⟩ => .pure ?_)
  have last {y : ArrV} {b v} (shape : y.shape = [c, t.rows]) (e : ∀ θ, r θ + X θ - known = r θ + ∑ card ∈ range c,
      ∑ i ∈ range t.rows, ∑ j ∈ range t.leaves, y [card, i] * b [j] * limbed v (θ o) a.part (t.leaves * (t.rows * card + i) + j)) : Goes (claimRows.V o a.part y ⟨[t.leaves], b⟩ v) d' w' fun _ d' w' => d.Like d' ∧ StandsOn I d' w' r := by
    unfold claimRows.V; goes
    cases u : d'.commitments[o]?; · exact .fail
    exact (Adds.lift (I := I) (fun _ _ _ => s.2.1.rows o _ u _ _ _ _ _ _ _ shape rfl) _ _ r (s.congr fun θ => by exact e θ)).mono fun _ _ _ q => ⟨l.trans q.1, q.2⟩
  subst hX; obtain ⟨_, _ | v⟩ := z <;> refine last shape fun θ => ?_
  · simp only [Option.elim]; rw [worth]; simp [Atom.V.entry, h, onFirst, onNone]; ring
  have := worth 0
  simp only [ended.worth, all, parted ended.1.2, Pi.one_apply, Pi.zero_apply, one_mul, mul_sub, mul_zero, sum_const_zero, add_zero, sub_zero, sum_sub_distrib,
    Option.elim, limbed, Atom.V.limb, h, onFirst, onNone, List.headD, List.getElem!_cons_zero, List.getElem!_cons_succ] at this ⊢
  rw [this, add_sub_assoc, sub_sub_cancel_left]
  simp only [← sum_neg_distrib, sum_comm (s := range t.points), sum_mul, mul_sum]
  refine congrArg _ ?_; iterate 5 refine sum_congr rfl fun _ _ => ?_
  ring
variable (I leaves trees) in
/-- What the steps need of an invariant. -/
structure Bears (idle : OV Unit → Prop) : Prop where
  down : ∀ ts w (r : Rider) {K}, (∀ t ∈ ts, t.Fine ∧ 2 ≤ t.name) → I K w (fun θ => r θ + allWorth c ts (leaves θ)) → go (fromO (descendTrees.V ts)) w fun ts' w' =>
    (List.Forall₂ V.Like ts ts' ∧ ∀ t ∈ ts', t.Ended) ∧ I K w' fun θ => r θ + allWorth c ts' (leaves θ)
  claims : ∀ q ∈ trees, ∀ p ∈ q.2, (p.1.Fine ∧ 2 ≤ p.1.name) ∧ ∀ t, p.1.Like t → t.Ended → Adds I (p.2 t) fun θ => t.worth c (t.own (leaves θ))
  idle : ∀ m, idle m → ∀ w r {K}, I K w r → go (fromO m) w fun _ w' => I K w' r
  flush : ∀ w r {K}, I K w r → go (fromO (flush.V true 0 false)) w fun _ w' => I K w' r
theorem claims_treesOf {lucky} (Φ : Floor I lucky) (fine : x.Fine given) (p : Pointed (Format.sets.V x) points) (h : OnTops (membersOf x) tops) :
    let leaves θ := gapLeaves points (entriesOf x θ)
    (∀ q ∈ treesOf x points tops, ∀ p ∈ q.2, (p.1.Fine ∧ 2 ≤ p.1.name) ∧ ∀ t, p.1.Like t → t.Ended → Adds I (p.2 t) fun θ => t.worth c (t.own (leaves θ))) ∧
    ∀ θ, ((treesOf x points tops).map fun q => allWorth c (q.2.map (·.1)) (leaves θ)).sum = allWorth c tops (leaves θ) := by
  intro leaves
  have n : (Format.byOracle.V x).length = tops.length := by simpa [membersOf] using h.length_eq
  have each k (hk : k < tops.length) := (List.forall₂_iff_get.1 h).2 k (h.length_eq ▸ hk) hk
  simp only [List.get_eq_getElem, List.getElem_zipIdx, membersOf, List.getElem_map] at each
  refine ⟨List.forall_mem_map.2 fun q m => List.forall_mem_map.2 fun u hu => ?_, fun θ => congrArg List.sum (List.ext_getElem (by simp [treesOf, n]) fun k _ hk => ?_)⟩
  · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem m
    have hk : k < tops.length := by simpa [n] using hk
    obtain ⟨_, _, e⟩ := each k hk
    simp only [List.getElem_zip] at hu ⊢
    obtain ⟨f, rows, columns, all, name, parted⟩ := (worth_apart c 0 ..).2 u (e ▸ hu)
    have m := List.getElem_mem (n ▸ hk); obtain ⟨o, g⟩ := weight_of fine ((mem_counted fine).1 m)
    have s := set_of fine m
    have plain := (List.forall₂_iff_get.1 p).2 _ s.1 (p.length_eq ▸ s.1)
    rw [List.get_eq_getElem, List.get_eq_getElem, ← getElem!_pos points, (getElem!_pos (Format.sets.V x) _ s.1).symm.trans s.2] at plain
    refine ⟨⟨f, name ▸ Nat.le_add_right ..⟩, fun t l ended => (adds_claimLeaves Φ g.kind.choose_spec.choose_spec.1 g.reads ended (l.2.2.2.1.trans all) (l.2.2.2.2.2.2 parted)).congr fun θ => congrArg _ ?_⟩
    funext card j row i
    simp [V.own, leaves, gapLeaves, gapAt, entriesOf, SetPoints.V.gap, Atom.V.limbsInRow, Atom.V.inRow, l.2.1, l.2.2.1, l.2.2.2.2.1, rows, columns, name, n, hk, -List.getElem!_eq_getElem?_getD]
    revert plain; cases SetPoints.V.onLimb _ <;> cases Values.unit _ <;> simp [sum_range_succ]
  · obtain ⟨_, _, e⟩ := each k (by simpa using hk)
    simp only [treesOf, List.getElem_map, List.getElem_zip, List.map_map, Function.comp_def, List.map_id', e]
    exact (worth_apart ..).1
variable (leaves trees) in
def treesOn (oracle : ℕ) : Rider := fun θ => ((trees.filter (·.1 = oracle)).map fun q => allWorth c (q.2.map (·.1)) (leaves θ)).sum
/-- The constraints lead from I to I'. -/
def Lowers (d₀ : Descent.V) (I I' : Order) (due : List Tensor.V) : Prop := ∀ d w r, d₀.Near d → StandsOn I d w r →
  Goes (descend.V due [] #[] pure) d w fun _ d' w' => d.Near d' ∧ StandsOn I' d' w' r
variable {idle : OV Unit → Prop}
theorem goes_bringToRows {oracle due} (B : Bears I' leaves trees idle) (down : Lowers d₀ I I' due) (near : d₀.Near d)
    (s : StandsOn I d w fun θ => r θ + treesOn leaves trees oracle θ) :
    Goes (bringToRows.V trees (fun _ => pure ()) oracle due) d w fun _ d' w' => d₀.Near d' ∧ StandsOn I' d' w' r := by
  unfold bringToRows.V
  refine (down _ _ _ near s).then fun _ d w ⟨n, s⟩ => .bind (.pure ?_)
  generalize e : (trees.filter (·.1 = oracle)).flatMap (·.2) = own
  have claims p (m : p ∈ own) := let ⟨q, a, b⟩ := List.mem_flatMap.1 (e ▸ m); B.claims q (List.mem_of_mem_filter a) p b
  refine .bind (.lift (Walk.mono (B.down _ _ (fun θ => r θ + d.owed θ) (List.forall_mem_map.2 fun p m => (claims p m).1)
    (same_rider s.2.2 fun θ => ?_)) fun ts w ⟨⟨like, ended⟩, i⟩ => ?_))
  · rw [add_right_comm]; simp [← e, treesOn, allWorth, List.flatMap_def, List.sum_flatten, Function.comp_def]
  rw [List.forall₂_map_left_iff] at like
  refine (Adds.forM (fun q θ => q.1.worth c (q.1.own (leaves θ))) (fun q m => (claims _ (List.of_mem_zip m).2).2 _ (List.forall₂_zip like.flip m)
    (ended _ (List.of_mem_zip m).1)) d w r ⟨s.1, s.2.1, same_rider i fun θ => ?_⟩).mono fun _ _ _ q => ⟨(near.trans n).like q.1, q.2⟩
  rw [add_right_comm, allWorth]; nth_rw 1 [← List.map_fst_zip (l₂ := own) like.length_eq.ge]; rw [List.map_map]; rfl
theorem goes_idle {β} {m : OV β} (h : ∀ w r {K}, I K w r → go (fromO m) w fun _ w' => I K w' r) (s : StandsOn I d w r) {Q}
    (g : ∀ b w', StandsOn I d w' r → Q b d w') : Goes (StateT.lift (fromO m)) d w Q := .lift (Walk.mono (h _ _ s.2.2) fun _ _ i => g _ _ ⟨s.1, s.2.1, i⟩)
/-- **Oracle by oracle.** J is the invariant while these constraints are still to come. -/
theorem goes_oracles {J : List Tensor.V → Order} {rules advice} {oracles : List (ℕ × Kept.V)} {words : List Words} {copy : Tie.V} (B : ∀ l, Bears (J l) leaves trees idle)
    (down : ∀ l due later, due ⊆ rules → l ⊆ due ++ later → Lowers d₀ (J l) (J later) due) (kept : ∀ q ∈ oracles, idle (Kept.close.V q.2))
    (closes : ∀ y, idle (Words.close.V y)) (apart : (advice :: oracles.map (·.1)).Nodup) (all : ∀ q ∈ trees, q.1 ∈ advice :: oracles.map (·.1))
    (s : StandsOn (J rules) d₀ w fun θ => r θ + (trees.map fun q => allWorth c (q.2.map (·.1)) (leaves θ)).sum) :
    Goes (do bringToRows.V trees (fun _ => pure ()) advice (← oracles.foldlM (openKept.V trees fun _ => pure ()) rules)
             words.forM fun y => StateT.lift (fromO (Words.close.V y))
             pure copy) d₀ w fun b d w => (b = copy ∧ d₀.Near d) ∧ StandsOn (J []) d w r := by
  refine (Goes.foldlM (fun done l d w => l ⊆ rules ∧ d₀.Near d ∧ StandsOn (J l) d w fun θ => r θ + treesOn leaves trees advice θ +
      ((oracles.drop done.length).map (treesOn leaves trees ·.1 θ)).sum) ⟨fun _ => id, .refl, s.congr fun θ => ?_⟩ ?_).then fun l d w ⟨sub, n, s⟩ => ?_
  · rw [← sum_byKey apart all]; simp [treesOn, Function.comp_def, add_assoc]
  · rintro done q rest l d w rfl ⟨sub, n, s⟩
    unfold openKept.V
    refine (goes_bringToRows (r := fun θ => r θ + treesOn leaves trees advice θ + (rest.map (treesOn leaves trees ·.1 θ)).sum) (B _) (down l _ (l.filter (q.1 ∉ Tensor.reads.V ·)) (List.Subset.trans (List.filter_subset_self _) sub) fun a m => by simp [m, em]) n
      (s.congr fun θ => by rw [List.drop_left, List.map_cons, List.sum_cons, ← add_assoc, add_right_comm])).then fun _ d w ⟨n, s⟩ => ?_
    goes
    refine goes_idle ((B _).idle _ (kept q (by simp))) s fun _ _ s => .bind (.bind (goes_idle (B _).flush s fun _ _ s => .pure (.pure
      ⟨List.Subset.trans (List.filter_subset_self _) sub, n, s.congr (by simp)⟩)))
  refine (goes_bringToRows (r := r) (B []) (down l l [] sub (by simp)) n (s.congr (by simp))).then fun _ d w s => ?_
  exact (Goes.forM (fun _ d w => d₀.Near d ∧ StandsOn (J []) d w r) s fun _ y _ _ _ _ s => goes_idle ((B _).idle _ (closes y)) s.2 fun _ _ => (⟨s.1, ·⟩)).then
    fun _ _ _ s => .pure ⟨⟨rfl, s.1⟩, s.2⟩
/-! ## The whole -/
def registered (d : Descent.V) (oracles : NumberedKept) : Descent.V :=
  oracles.foldl (fun d q => { d with commitments := d.commitments.insert q.2 (.inl (q.1.2, q.1.1)) }) d
abbrev Front := (List ℕ × Format.V) × List Words × (List SetPoints.V × List Products.V) × Tie.V
variable (f : Frame) (oracles : List (List Shape × Kept.V)) (format : (String → Atom.V) → StateT Format.V V Unit)
/-- The steps up to the tie, which are steps on oracles. -/
def frontFrom (first : V (List ℕ × (String → Atom.V) × Format.V)) : OV Front := do
  let y ← .lift first; let x := y.2.2
  .lift (V.ghost (·.format (x, f, oracles.zip y.1)))
  let all := x.advice :: (y.1.zip (oracles.map (·.2))).map (·.1)
  .lift (V.require (all.Nodup ∧ ∀ q ∈ Format.byOracle.V x, q.1.reads.head! ∈ all))
  let advice ← commitWords.V "advice" ((Format.reading.V x x.advice).map (Atom.rowsOnCard.V ·.1))
  let q ← batchInSets.V (membersOf x) (Format.sets.V x)
  return ((y.1, x), advice, q, ← tie.V (← StateT.get).stack[0]!.oracle)
abbrev front : OV Front := frontFrom f oracles (stateFormat.V oracles format)
def Front.state (y : Front) (d : Descent.V) : Descent.V := let d := registered d (oracles.zip y.1.1)
  { d with commitments := d.commitments.insert y.1.2.advice (.inr (.inl y.2.1)) }
def Front.rest (y : Front) : FV Tie.V := let x := y.1.2; let trees := treesOf x y.2.2.1.1 y.2.2.1.2
  do bringToRows.V trees (fun _ => pure ()) x.advice (← (y.1.1.zip (oracles.map (·.2))).foldlM (openKept.V trees fun _ => pure ()) x.rules.toList)
     y.2.1.forM fun w => StateT.lift (fromO (Words.close.V w))
     pure y.2.2.2
omit [Walk] in
theorem proveFormat_eq (d) : proveFormat.V f oracles format (fun _ _ => pure ()) d = fromO (front f oracles format) >>= fun y => y.rest oracles (y.state oracles d) := by
  have a (l : NumberedKept) : (l.forM fun q => registerRows.V q.2 (.inl (q.1.2, q.1.1))) = StateT.modifyGet fun d => ((), registered d l) := by
    induction l with
    | nil => rfl
    | cons q l ih => rw [List.forM, ih]; rfl
  have b β (y : β) : (StateT.lift (.lift (.lift (.lift (.lift (.lift (pure y)))))) : FV β) = pure y := rfl
  unfold proveFormat.V prove.V front frontFrom Front.rest treesOf membersOf
  simp only [a, Atom.counted.V, List.zip_map_left, List.mapM_map, List.map_map, Function.comp_def, decide_eq_true_eq, List.all_eq_true, List.forall_mem_map, Prod.map, id,
    b, pure_bind, List.mapM_pure]
  have step {α} {m : OV α} {k : α → FV Tie.V} {g : α → OV Front} {h d} (e : ∀ y, k y d = fromO (g y) >>= h) :
      (StateT.lift (fromO m) >>= k) d = fromO (m >>= g) >>= h := congrArg (fromO m >>= ·) (funext e)
  have set {u : Descent.V → Descent.V} {k : Unit → FV Tie.V} {d z} (e : k () (u d) = z) : (StateT.modifyGet (fun d => ((), u d)) >>= k) d = z := e
  exact step fun _ => set (step fun _ => step fun _ => step fun _ => set (step fun _ => step fun _ => step fun _ => rfl))
variable {oracles} in
theorem Front.stands {y : Front} {least : ℕ} (kept : ∀ q ∈ oracles.zip y.1.1, Takes I q.2 (takeRows.V (.inl (q.1.2, q.1.1))))
    (words : Takes I y.1.2.advice (takeRows.V (.inr (.inl y.2.1)))) : let d := y.state oracles (Descent.start.V least)
    Taking I d ∧ (I [] w r → StandsOn I d w r) := by
  have a (l : NumberedKept) (h : ∀ q ∈ l, Takes I q.2 (takeRows.V (.inl (q.1.2, q.1.1)))) (d) (t : Taking I d) :
      Taking I (registered d l) ∧ ∃ e, registered d l = { d with commitments := e } := by
    induction l generalizing d with
    | nil => exact ⟨t, _, rfl⟩
    | cons q l ih => exact ih (fun q m => h q (.tail _ m)) _ (t.insert (h q (.head _)) nofun)
  obtain ⟨t, e, k⟩ := a _ kept (Descent.start.V least) ⟨nofun, nofun⟩
  have t : Taking I (y.state oracles (Descent.start.V least)) := t.insert words nofun
  exact ⟨t, fun h => by
    rw [state, k] at t ⊢
    exact ⟨⟨nofun, nofun, nofun, nofun, rfl⟩, t, same_rider h fun _ => by simp [Descent.V.owed, Descent.start.V]⟩⟩
end Readable.Direct
