-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The honest prover of the commit proof of a class, up to the delegation. -/
import Direct.ClassFront
import Direct.HonestFormatText
import Direct.TilesServing
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical
attribute [-instance] Readable.Direct.decoded Readable.Direct.strict
namespace Readable.Direct
open Finset Model Menu
variable [Setting] [M : Outline] {A : Aim} {o : Oracles.V} {s : State} {L : Ledger} {f : Frame} {trees : List (ℕ × Readable.Tree)}
  {sets : List (String × Readable.Values)} {within : List (String × String)} {stated : V (Array Tensor.V × Format.V)} {worded C : Values → Prop}
  {ids : Array Tensor.V} {x : Format.V}
local notation "c" => cardCount
section
variable {tiled : List Chunk}
local notation "L₁" => L.think (Mind.tiled · (ids, x, trees, tiled))
theorem tiled_entries (n h l) : (L₁).mind.get "entries" n h l = let q := tiledEntries x tiled ((L₁).tables h) n l[0]! l[1]! l[2]!
    if l.length = 3 then (q.1 : F) else q.2.headD 0 := rfl
theorem entries_tiled (ready : Primed trees sets within ids x) (few : (Format.sets.V x).length ≤ 1024) (h) :
    (L₁).mind.entries (Format.sets.V x) h = tiledEntries x tiled ((L₁).tables h) := by
  funext n card row i
  have w (k : ℕ) : (Format.sets.V x)[k]!.width = 0 := by
    by_cases lt : k < (Format.sets.V x).length; swap; · rw [getElem!_neg (Format.sets.V x) k lt]; rfl
    have := (ready.set (List.getElem_mem lt)).2
    rw [getElem!_pos (Format.sets.V x) _ (ready.set (List.getElem_mem lt)).1, List.getElem_idxOf] at this; rw [getElem!_pos (Format.sets.V x) k lt, this]; rfl
  have lt own := (List.idxOf_le_length (a := own)).trans few
  simp only [Mind.entries, tiled_entries, List.getElem!_cons_zero, List.getElem!_cons_succ, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceEqDiff, if_true, if_false]
  obtain e | ⟨own, v, e⟩ : tiledEntries x tiled ((L₁).tables h) n card row i = (2 ^ 11, []) ∨
      ∃ own v, tiledEntries x tiled ((L₁).tables h) n card row i = ((Format.sets.V x).idxOf own, [v]) := by
    unfold tiledEntries; cases tiled[n]?; · exact .inr ⟨_, _, rfl⟩
    dsimp only [Option.elim_some]; cases Chunk.setAt ..; exacts [.inl rfl, .inr ⟨_, _, rfl⟩]
  · rw [e, ZMod.val_cast_of_lt (by decide)]; rfl
  · rw [e, ZMod.val_cast_of_lt ((lt own).trans_lt (by decide)), limbCount, if_neg ((lt own).trans_lt (by decide)).ne, w]; rfl
end
variable (f trees sets within o s L) in
/-- What holds behind the tie. -/
structure Tilled (y : Opener) (o' : Oracles.V) (s' : State) (L' : Ledger) : Prop extends Beyond o s L o' s' L' where
  (ready : Primed trees sets within y.1.1 y.1.2) (tables : L'.Settled L'.tables) (leaves : L'.Settled L'.mind.leaves)
  all : ∀ q ∈ y.2.2.2.1, q.1 ∈ y.1.2.advice :: trees.map (·.1) ∧ Sprouted trees sets y.1.2 y.2.2.1.1 q.2
  gaps : ∀ h, ∀ n ≥ 2, L'.mind.leaves h n = gapLeaves y.2.2.1.1 (tiledEntries y.1.2 (tiledOf trees sets y.1.2) (L'.tables h)) n
  right : ∀ h, L.path h → Obtains y.1.1 y.1.2 (L'.tables h) ∧ ∀ i ≠ y.1.2.advice, L'.tables h i = tiledTabs trees (L.matrix f h) i
  words : ∀ h (D : Decoding) μ, L'.Allows h D μ → ∀ part < y.2.1.length, let w := y.2.1[part]!; ∀ card < c, ∀ i < w.places, ∀ j < w.width,
    L'.tables h y.1.2.advice [part, w.width * (w.places * card + i) + j] = μ w.key [card, i, j]
  holds : ∀ h (D : Decoding) μ, L'.Allows h D μ → L'.valid h → ∀ r, o.Holds μ s r → o'.Holds μ s' (r + (y.2.2.2.1.map fun q =>
    allWorth c (q.2.map (·.1)) (gapLeaves y.2.2.1.1 (tiledEntries y.1.2 (tiledOf trees sets y.1.2) (L'.tables h)))).sum)
variable (st : StatesTiled trees sets within stated worded C) (cards : c = M.cards) (rand : f.randomness = 2 ^ 20)
include st cards rand
theorem hp_opener (sure : o.Sure s L) (settled : L.Settled (L.matrix f)) (right : ∀ h, L.path h → worded (L.matrix f h) ∧ C (L.matrix f h))
    (copy : L.Copies o.stack[0]!.oracle) (only : ∀ z ∈ o.stack, 0 < z.oracle.code.randomness → z.oracle = o.stack[0]!.oracle) :
    hp A (opener trees sets stated) (o, s) L fun y p L' => Tilled o s L f trees sets within y p.1 p.2 L' := by
  let _ := A.judge
  have neat h p := st.neat _ (right h p).1 (right h p).2
  obtain ⟨_, p₀⟩ := sure.some; have bits := (neat _ p₀).bits
  unfold opener
  refine hp_bind (hp_lift (hp_of ((st.makes _ (right _ p₀).1 bits.sane).sure (Led.start sure).state) fun ⟨ids, x⟩ s₁ ⟨g, q, enough⟩ => ?_))
  refine hp_bind (hp_lift (hp_wp (wp_require fun a => hp_bind (hp_lift (hp_ghost (hp_bind (hp_lift (hp_wp (wp_require fun b => ?_)))))))))
  have ready : Primed trees sets within ids x := ⟨q, ⟨a, b⟩, st.fine, bits, cards⟩
  obtain ⟨u, grown, -⟩ := sure_think sure (f := (·.tiled (ids, x, trees, tiledOf trees sets x))) (by
    simp only [List.forall_mem_cons]; exact ⟨rfl, rfl, rfl, nofun⟩)
  have is h : (L.think (·.tiled (ids, x, trees, tiledOf trees sets x))).tables h =
      Offer.pick h.leaves Offer.joined fun θ => Obtains ids x θ ∧ ∀ i ≠ x.advice, θ i = tiledTabs trees (L.matrix f h) i := by unfold Ledger.matrix; rw [rand]; rfl
  have truth h (p : L.path h) := Offer.pick_spec (σ := h.leaves) (view := Offer.joined) (((enough _ (right h p).1 _ (ready.asked.tabs fun _ _ => rfl).2).2 (right h p).2).imp fun _ => And.symm)
  have tabs h h' e := (is h).trans ((by rw [settled.mono grown.le h h' e, e.leaves] : _ = _).trans (is h').symm)
  simp only [← is] at truth
  have op j h l : (L.think (·.tiled (ids, x, trees, tiledOf trees sets x))).mind.operand j 0 h l = (Format.reading.V x x.advice)[j]!.1.inRow
    ((L.think (·.tiled (ids, x, trees, tiledOf trees sets x))).tables h) l[0]! l[1]! l[2]! := congrFun₂ (operand_operands ..) h l
  have en := entries_tiled (L := L) (tiled := tiledOf trees sets x) ready
  have se : let L₁ := L.think (·.tiled (ids, x, trees, tiledOf trees sets x)); L₁.Settled (L₁.mind.entries (Format.sets.V x)) := fun h h' e => by
    unfold Mind.entries; simp only [tiled_entries, tabs h h' e]
  clear is; dsimp only at *
  generalize L.think _ = L₁ at u grown tabs truth op en se ⊢
  have far {o' s' L' t} (k : Led o s L₁ o' s' L' t) : Beyond o s L o' s' L' ∧ L'.tables = L₁.tables ∧ L₁ ≤ L' :=
    have le := (Ledger.le_think _).trans k.after.le
    ⟨⟨k.sure, grown.le.trans le, fun h D μ p => (k.after.allows h D μ p).imp_left fun a => grown.allows { a with }⟩,
      by unfold Ledger.tables; rw [k.after.registers _ (by decide)]; rfl, le⟩
  refine hp_bind (((Led.start u).gains g).pass (serves_commitWords fun j _ l _ h h' e => by simp only [op, tabs h h' e])
    fun words o₂ s₂ L₂ k₂ a ⟨_, _, sizes, each⟩ => ?_)
  refine hp_then ((Led.start k₂.sure).batchInSets (entry := L₁.mind.entries _) (by unfold Mind.entries; rw [a.registers _ (by decide)]) (se.mono a.le)
    fun few h v => have p := grown.le.path (a.le.path v.1); en few h ▸ ready.listed.2
      ⟨(ready.asked.tabs (truth h p).2).1 ▸ List.forall_mem_map.1 (neat h p).rows, (truth h p).1.members⟩) ?_
  rintro y ⟨o₃, s₃⟩ L₃ ⟨k₃, ⟨few, pointed, topped⟩, leaves, gaps⟩
  refine hp_bind (hp_lift (hp_of (ready.grow pointed topped k₃.state) fun out _ ⟨δ, g', all, worth⟩ => ?_))
  replace k₃ := k₃.gains g'
  have b := (far (k₂.trans k₃)).1; have same := (stack_same b.stacks 0).1
  refine hp_bind (hp_get (hp_bind (k₃.pass (serves_tie ?_ fun z m pos => ?_) fun t o₄ s₄ L₄ k₄ a₄ _ => hp_pure ?_)))
  · obtain ⟨v, m, a, d, e, f⟩ := copy
    exact same ▸ ⟨v, b.le.words _ v m, a, d.mono b.le, e, fun g D μ u => f g D μ (b.allows g D μ u).1⟩
  · obtain ⟨z', m', e⟩ := Array.mem_map.1 (b.stacks ▸ Array.mem_map_of_mem m)
    have e : z'.oracle = z.oracle := congrArg (·.1) e
    rw [same, ← e]; exact only _ m' (e ▸ pos)
  obtain ⟨b, e, le⟩ := far (k₂.trans k₄)
  refine ⟨b, ready, e ▸ Ledger.Settled.mono tabs le, leaves_after a₄ ▸ leaves.mono a₄.le, all, fun h n m => ?_, e ▸ truth,
    fun h D μ p part lt card hc i hi j hj => ?_, fun h D μ p v r z => ?_⟩
  · rw [leaves_after a₄, gaps h n m, en few, e]
  · have m : words[part]? = some words[part]! := by simp [show part < words.length from lt]
    obtain ⟨-, -, room, written, val⟩ := each part _ m
    have n := congrArg List.length sizes; rw [List.length_map, List.length_map] at n
    have size : (words[part]!.places, words[part]!.width) = Atom.rowsOnCard.V (Format.reading.V x x.advice)[part]!.1 := by
      simpa [show part < words.length from lt, n ▸ lt] using congrArg (·[part]?) sizes
    rw [(k₄.after.allows h D μ p).1.secret _ _ (written _)]
    refine ((val h _ hc _ (hi.trans_le room) _ hj).trans ?_).symm
    rw [if_pos hi, op, Atom.V.inRow, advice_part q.order (n ▸ lt), ← size, e]; rfl
  · simpa [en few, e, worth] using (k₂.trans k₄).holds h D μ p v r z
omit st cards rand
variable {a : Spot'} {y : Owing}
theorem Firm.probe {m P R K w r} (h : Firm a False y K w r) (p : ∀ [Judge], Probes m P R) (k : P) : A.walk.go (fromP m) w fun _ w' => Firm a False y K w' r :=
  letI := A.judge; A.walk.mono (h.idle (P := fun _ => True) fun _ f => hp_of (p _ 0 f) fun _ _ ⟨_, _, g, e, _⟩ => ⟨rfl, g.congr fun _ => e k, trivial⟩) fun _ _ => And.right
theorem firm_cells {n} (h : ∀ g (D : Decoding) μ, a.L.Allows g D μ → a.L.tables g n = stackRows a.o.stack[0]!) : @TakesCells _ A.walk (Firm a False y) n :=
  letI := A.walk; fun z x t ok size ended twice => .lift fun w r _ g => by
    obtain ⟨_, u, v⟩ := ok.claimLeaves (x := x) (o := w.1.2.o) (s := w.1.2.s) size
    exact g.serves (Serves.recast (Exact.servesTile u fun _ _ _ => id) fun _ _ _ _ k D μ p => by
      rw [v ended twice, rows_same (g.since k D μ p).2, ← h k D μ (g.since k D μ p).1]) fun _ _ _ _ _ _ _ _ => ⟨nofun, r, fun _ _ _ _ _ _ => add_zero _, id⟩
omit M in
theorem Delivers.lead {α limbs} {m : V α} {g} (h : Makes m fun y => Delivers f limbs C (g y)) : Delivers f limbs C (StateT.lift (fromP m) >>= g) :=
  fun A i o s L sure holds right z known copy only => letI := A.judge
  show hp A (StateT.lift (StateT.lift m) >>= fun y => toDelegation.V (g y) 0 0) _ _ _ from hp_bind (hp_lift (hp_lift (hp_of (h.sure (Led.start sure).state)
    fun _ _ ⟨k, q⟩ => let ⟨u, v, _⟩ := sure_gains sure k
      hp_mono (q A i o _ L u (fun x D μ p => (holds_gains (sure.fine x D μ p).1 k).2 (by simpa using holds x D μ p)) right z known copy only) fun _ _ _ =>
        .imp_right (.imp_left fun b => ⟨b.sure, b.le, fun x D μ p => let ⟨p, l⟩ := b.allows x D μ p; ⟨p, later_trans (v.allows x D μ p).2 l⟩⟩))))
include st cards rand
theorem delivers_tiled : Delivers f 1 (fun u => worded u ∧ C u) (proveTiled.V trees sets within stated) :=
    fun A i o s L sure holds right ⟨id, _, tail, _⟩ known copy only => by
  let _ := A.judge; let _ := A.walk
  refine hp_toDelegation ?_
  rw [Goes, proveTiled_eq]
  refine hp_bind (hp_lift (hp_lift (hp_lift (hp_lift (hp_mono (hp_opener st cards rand sure (fun h h' e => by
    unfold Ledger.matrix; rw [← id, known.2.2 h h' e]) right copy only) fun y ⟨o', s'⟩ L' F => ?_)))))
  obtain ⟨_, p⟩ := sure.some; have neat := st.neat _ (right _ p).1 (right _ p).2
  let a : Spot' := ⟨.start 0 i o' s', L', 0⟩; let I := Firm a False fun _ _ _ => 0
  have tabs g (D : Decoding) μ (u : L'.Allows g D μ) := F.ready.asked.tabs (u := stackRows o'.stack[0]!) (θ := L'.tables g) (by
    obtain ⟨u, l⟩ := F.allows g D μ u
    rw [rows_same l]; convert (F.right g u.path).2; funext _; rw [Ledger.matrix, ← tail, ← id, ← known.2.1.value u]; rfl)
  have stands r := Opener.stands (I := I) (w := (a.w, a.L)) (r := r) (y := y) (fun q m => Supplies.tiles
    (supplies_tree (st.fine q m) (F.ready.tame m) fun g D μ u => (tabs g D μ u).2 q m) _ rfl) (supplies_words F.words).takes
  have zero b m R (z : ∀ θ, Tensor.V.Zero b θ → R θ = 0) : Joins I I R := Firm.joins fun x g => z _ ((F.right x (F.le.path g.1)).1.zero b m)
  have numbers : (trees.map fun q => (q.1, Tree.kept.V q.2)).map (·.1) = trees.map (·.1) := List.map_map
  have B : Bears I (fun θ => gapLeaves y.2.2.1.1 (tiledEntries y.1.2 (tiledOf trees sets y.1.2) θ)) y.2.2.2.1 fun m => ∀ o s L, ∃ facts, Serves A m o s L 0 0 facts := by
    refine ⟨fun ts w _ _ b g => ?_, fun q m p k => ((F.all q m).2 p k).imp_right fun b t u v => b t u v _ _ Firm.floor (firm_cells (tabs · · · · |>.1)),
      fun _ b _ _ _ g => Walk.mono (g.pass (b ..).choose_spec nofun) fun _ _ => And.right, fun _ _ _ g => Walk.mono (g.pass serves_flush nofun) fun _ _ => And.right⟩
    obtain ⟨_, p, -⟩ := _root_.id g; have e := leaves_after p.after
    refine g.serves (serves_descendTrees (fun t m => (b t m).1) (e ▸ F.leaves.mono p.after.le)) fun _ _ _ ts' _ _ _ k => ⟨nofun, _, fun x _ _ _ _ _ => ?_, fun u => ⟨k, u⟩⟩
    rw [e, allWorth_congr (fun t m => (b t m).2) (F.gaps x), allWorth_congr (fun t m => ?_) (F.gaps x), add_right_comm]
    obtain ⟨n, lt, rfl⟩ := List.getElem_of_mem m
    exact ((List.forall₂_iff_get.1 k.1).2 n (k.1.length_eq ▸ lt) lt).2.2.2.2.1 ▸ (b _ (List.get_mem ..)).2
  have rule {b} (m : b ∈ y.1.2.rules.toList) := Array.mem_append_left y.1.1 (Array.mem_toList_iff.1 m)
  change Goes (y.rest trees within) _ (a.w, a.L) fun _ d w => Descent.empty.V d → w.1.Empty → w.1.2.i = i ∧ Beyond o s L w.1.2.o w.1.2.s w.2 ∧ Paid w.1.2.o w.1.2.s w.2 0
  refine (goes_oracles (J := fun _ => I) (r := 0) (fun _ => B) (fun l due later sub _ d _ _ _ k => (goes_descend (I := I) (wholes := []) Firm.floor
      (fun b m => F.ready.sound b (rule (sub m))) nofun (fun _ _ k => (k.ne rfl).elim) (fun b m => zero b (rule (sub m))) k).mono fun _ _ _ q => ⟨q.1, q.2.1⟩)
    (List.forall_mem_map.2 fun q m _ _ _ => ⟨_, Exact.serves (exact_closeTame (F.ready.tame m)) fun _ _ _ q => ⟨by rw [q.2], by rw [q.1]⟩⟩)
    (fun _ _ _ _ => ⟨_, Exact.serves exact_closeWords fun _ _ _ q => ⟨by rw [show _ = _ from q.2], q.1 ▸ rfl⟩⟩) (numbers ▸ F.ready.asked.2.1)
    (fun q m => numbers ▸ (F.all q m).1) ((stands _).2 (.start (base_start F.sure F.tables) ((Spot'.claim_empty All.empty_start).2 fun x D μ u v => by
      simpa using! F.holds x D μ u.1 v _ (holds x D μ (F.allows x D μ u.1).1))))).then ?_
  rintro _ d w ⟨-, k⟩
  refine .bind (.lift (Walk.mono (k.2.2.probe (probes_first (List.forall_mem_map.2 st.fine)) ⟨neat.tiles, fun z m => (neat.pages z m).2⟩) fun _ w g => ?_))
  refine (Goes.forM (fun _ d w => StandsOn I d w 0) ⟨k.1, k.2.1, g⟩ fun _ b _ d _ e k => ?_).then fun _ d w k =>
    .bind (.lift (Walk.mono (k.2.2.probe probes_last neat.bits) fun _ w g => ?_))
  · have m := Array.mem_append_right y.1.2.rules (Array.mem_toList_iff.1 (show b ∈ y.1.1.toList by simp [e]))
    have n : d.Near { d with vectors := #[] } := ⟨_, _, _, _, rfl⟩
    exact .bind (.modifyGet (.bind (Firm.floor.make makes_fresh ⟨{ k.1 with vectors := nofun }, k.2.1.near n, k.2.2⟩ fun _ _ _ k =>
      (goes_batchIn (T := ⟨b, [], 0⟩) Firm.floor Firm.floor (F.ready.sound b m) nofun (fun R z _ => zero b m R z) k.2.1 k).mono fun _ _ _ q => q.2.2)))
  refine .pure fun e e' => ?_
  obtain ⟨ν, p, b, k⟩ := Firm.exit ⟨k.1, k.2.1, g⟩ e
  exact ⟨p.i, F.toBeyond.after b.sure p.after, fun x g => ⟨ν x, fun D μ u z => (Spot'.claim_empty e').1 k x D μ ⟨u, fun n m _ => z n m⟩ g.2⟩⟩
end Readable.Direct
