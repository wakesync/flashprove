-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The honest prover of a commit proof, up to the tie. -/
import Direct.HonestSets
import Direct.HonestRows
import Direct.HonestStart
import Direct.CommitSteps
import Direct.CommitNames
import Direct.Serving
import Direct.HonestOffer
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical
attribute [-instance] Readable.Direct.decoded Readable.Direct.strict
namespace Readable.Direct
open Finset Model
variable [Setting] [M : Outline] {A : Aim} {o : Oracles.V} {s : State} {L : Ledger} {f : Frame} {oracles : List (List Shape × Readable.Kept)}
  {format : (String → Atom.V) → StateT Format.V V Unit} {C : Values → Prop} {x : Format.V} {given : Atom.V → Prop} {numbers : List ℕ}
local notation "c" => cardCount
/-- The committed matrix. -/
def Ledger.matrix (L : Ledger) (f : Frame) (h : Hid) : Values := fun l => L.mind.rows KL.given h ((f.randomness + l.headD 0) :: l.tail)
section
variable {ns : NumberedKept}
local notation "L₁" => L.think (Mind.format · (x, f, ns))
theorem format_tables (h) : (L₁).tables h = Offer.pick h.leaves Offer.joined fun θ => x.Holds θ ∧ ∀ i ≠ x.advice, θ i = ns.tensors f (L.matrix f h) i := rfl
theorem format_settled (a : L.Settled (L.matrix f)) : (L₁).Settled (L₁).tables := fun h h' e => by
  rw [format_tables, format_tables, a.mono (Ledger.le_think _) h h' e, e.leaves]
theorem format_entries (n h l) : (L₁).mind.get "entries" n h l = let q := (Format.byOracle.V x)[n]!
    if l.length = 3 then ((Format.sets.V x).idxOf q.2 : F) else (q.1.limbsInRow q.2 ((L₁).tables h) l[0]! l[1]! l[2]!).getD l[3]! 0 := rfl
theorem format_operand (j h l) : (L₁).mind.operand j 0 h l = (Format.reading.V x x.advice)[j]!.1.inRow ((L₁).tables h) l[0]! l[1]! l[2]! :=
  congrFun₂ (operand_operands ..) h l
theorem entries_settled (a : (L₁).Settled (L₁).tables) : (L₁).Settled ((L₁).mind.entries (Format.sets.V x)) := fun h h' e => by
  unfold Mind.entries; simp only [format_entries, a h h' e]
theorem entries_format (fine : x.Fine given) (few : (Format.sets.V x).length ≤ 1024) (h) :
    (L₁).mind.entries (Format.sets.V x) h = entriesOf x ((L₁).tables h) := by
  funext n card row i
  have w : let q := (Format.byOracle.V x)[n]!; (Format.sets.V x)[(Format.sets.V x).idxOf q.2]! = q.2 := by
    by_cases lt : n < (Format.byOracle.V x).length; · exact (set_of fine (by simp [lt])).2
    rw [getElem!_neg (Format.byOracle.V x) n lt]; intro q
    by_cases k : (Format.sets.V x).idxOf q.2 < (Format.sets.V x).length; exacts [by simp [k], getElem!_neg _ _ k]
  have lt := List.idxOf_le_length (a := (Format.byOracle.V x)[n]!.2).trans few
  simp only [Mind.entries, format_entries, entriesOf, List.length_cons, List.length_nil, if_true, ZMod.val_natCast, limbCount,
    Nat.mod_eq_of_lt (lt.trans_lt (by decide : 1024 < prime)), if_neg (lt.trans_lt (by decide : 1024 < 2 ^ 11)).ne, w, Atom.V.limbsInRow, Values.width]
  cases Values.unit _ <;> rfl
end
theorem advice_part (order : (Format.reading.V x x.advice).map (·.1.part) = List.range x.parts) {j} (lt : j < (Format.reading.V x x.advice).length) (θ n) :
    (Format.reading.V x x.advice)[j]!.1.entry θ n = θ x.advice [j, n] := by
  have e := congrArg (·[j]?) order; have n := congrArg List.length order
  unfold Format.reading.V at *
  have r := of_decide_eq_true (List.mem_filter.1 (List.getElem_mem lt)).2
  simp only [List.length_map, List.length_range] at n
  simp only [List.getElem?_map, List.getElem?_eq_getElem lt, List.getElem?_range (n ▸ lt), Option.map_some, Option.some.injEq] at e
  simp only [Atom.V.entry, lt, getElem!_pos, r, e, List.headD_cons]
/-- A later state, whatever the registers hold. -/
structure Beyond (o : Oracles.V) (s : State) (L : Ledger) (o' : Oracles.V) (s' : State) (L' : Ledger) : Prop where
  (sure : o'.Sure s' L') (le : L ≤ L')
  allows : ∀ h (D : Decoding) μ, L'.Allows h D μ → L.Allows h D μ ∧ o.Later μ s μ o' s'
theorem Beyond.stacks {o' s' L'} (a : Beyond o s L o' s' L') :
    o'.stack.map (fun z => (z.oracle, z.width, z.limbs)) = o.stack.map fun z => (z.oracle, z.width, z.limbs) :=
  let ⟨_, p⟩ := a.sure.some; (a.allows _ _ _ (L'.allows p)).2.stack
theorem Beyond.after {o' s' L' o'' s'' L''} (a : Beyond o s L o' s' L') (u : Oracles.V.Sure o'' s'' L'') (b : o'.After s' L' o'' s'' L'') : Beyond o s L o'' s'' L'' :=
  ⟨u, a.le.trans b.le, fun h D μ p => let ⟨q, l⟩ := b.allows h D μ p; (a.allows h D μ q).imp_right (later_trans · l)⟩
variable (f oracles C o s L) in
/-- What holds behind the tie. -/
structure Fronted (y : Front) (o' : Oracles.V) (s' : State) (L' : Ledger) : Prop extends Beyond o s L o' s' L' where
  (stated : Stated f oracles C y.1.1 y.1.2) (all : ∀ q ∈ Format.byOracle.V y.1.2, q.1.reads.head! ∈ y.1.2.advice :: y.1.1)
  (pointed : Pointed (Format.sets.V y.1.2) y.2.2.1.1) (topped : OnTops (membersOf y.1.2) y.2.2.1.2)
  (tables : L'.Settled L'.tables) (leaves : L'.Settled L'.mind.leaves)
  gaps : ∀ h, ∀ n ≥ 2, L'.mind.leaves h n = gapLeaves y.2.2.1.1 (entriesOf y.1.2 (L'.tables h)) n
  right : ∀ h, L.path h → y.1.2.Holds (L'.tables h) ∧ Holding f oracles y.1.1 (L.matrix f h) (L'.tables h)
  words : ∀ h (D : Decoding) μ, L'.Allows h D μ → ∀ part < y.2.1.length, let w := y.2.1[part]!; ∀ card < c, ∀ i < w.places, ∀ j < w.width,
    L'.tables h y.1.2.advice [part, w.width * (w.places * card + i) + j] = μ w.key [card, i, j]
  holds : ∀ h (D : Decoding) μ, L'.Allows h D μ → L'.valid h → ∀ r, o.Holds μ s r →
    o'.Holds μ s' (r + allWorth c y.2.2.1.2 (gapLeaves y.2.2.1.1 (entriesOf y.1.2 (L'.tables h))))
theorem hp_frontFrom {first} {P : List ℕ → Prop} (st : Makes first fun y => Stated f oracles C y.1 y.2.2 ∧ P y.1) (cards : c = M.cards) (sure : o.Sure s L) (settled : L.Settled (L.matrix f))
    (right : ∀ h, L.path h → C (L.matrix f h)) (copy : L.Copies o.stack[0]!.oracle)
    (only : ∀ z ∈ o.stack, 0 < z.oracle.code.randomness → z.oracle = o.stack[0]!.oracle) :
    hp A (frontFrom f (plainly oracles) first) (o, s) L fun y p L' => Fronted o s L f oracles C y p.1 p.2 L' ∧ P y.1.1 := by
  let _ := A.judge
  unfold frontFrom
  refine hp_bind (hp_lift (hp_of (st.sure (Led.start sure).state) fun ⟨numbers, _, x⟩ s₁ ⟨g, q, more⟩ => ?_))
  obtain ⟨given, fine⟩ := q.fine
  refine hp_bind (hp_lift (hp_ghost (hp_bind (hp_lift (hp_wp (wp_require fun ⟨_, all⟩ => ?_))))))
  rw [List.map_fst_zip (by simp [q.length])] at all
  obtain ⟨u, grown, -⟩ := sure_think sure (f := (·.format (x, f, (plainly oracles).zip numbers))) (by
    simp only [List.forall_mem_cons]; exact ⟨rfl, rfl, rfl, nofun⟩)
  have tabs := format_settled (x := x) (ns := (plainly oracles).zip numbers) settled
  have truth h (p : L.path h) := Offer.pick_spec (σ := h.leaves) (view := Offer.joined) (((q.means _ _ (holding_tensors q.apart.of_cons)).2 (right h p)).imp fun _ => And.symm)
  simp only [← format_tables] at truth
  have op := format_operand (L := L) (x := x) (f := f) (ns := (plainly oracles).zip numbers)
  have en := entries_format (L := L) (f := f) (ns := (plainly oracles).zip numbers) fine
  have se := entries_settled tabs
  dsimp only at *
  generalize L.think _ = L₁ at u grown tabs truth op en se ⊢
  have far {o' s' L' t} (k : Led o s L₁ o' s' L' t) : Beyond o s L o' s' L' ∧ L'.tables = L₁.tables ∧ L₁ ≤ L' :=
    have le := (Ledger.le_think _).trans k.after.le
    ⟨⟨k.sure, grown.le.trans le, fun h D μ p => (k.after.allows h D μ p).imp_left fun a => grown.allows { a with }⟩,
      by unfold Ledger.tables; rw [k.after.registers _ (by decide)]; rfl, le⟩
  refine hp_bind (((Led.start u).gains g).pass (serves_commitWords fun j _ l _ h h' e => by simp only [op, tabs h h' e])
    fun words o₂ s₂ L₂ k₂ a ⟨_, _, sizes, each⟩ => ?_)
  refine hp_then ((Led.start k₂.sure).batchInSets (entry := L₁.mind.entries _) (by unfold Mind.entries; rw [a.registers _ (by decide)]) (se.mono a.le)
    fun few h v => en few h ▸ cards ▸ (entries_listed fine _).2 (truth h (grown.le.path (a.le.path v.1))).1.members) ?_
  rintro y ⟨o₃, s₃⟩ L₃ ⟨k₃, ⟨few, pointed, topped⟩, leaves, gaps⟩
  have b := (far (k₂.trans k₃)).1; have same := (stack_same b.stacks 0).1
  refine hp_bind (hp_get (hp_bind (k₃.pass (serves_tie ?_ fun z m pos => ?_) fun t o₄ s₄ L₄ k₄ a₄ _ => hp_pure ⟨?_, more⟩)))
  · obtain ⟨v, m, a, d, e, f⟩ := copy
    exact same ▸ ⟨v, b.le.words _ v m, a, d.mono b.le, e, fun g D μ u => f g D μ (b.allows g D μ u).1⟩
  · obtain ⟨z', m', e⟩ := Array.mem_map.1 (b.stacks ▸ Array.mem_map_of_mem m)
    have e : z'.oracle = z.oracle := congrArg (·.1) e
    rw [same, ← e]; exact only _ m' (e ▸ pos)
  obtain ⟨b, e, le⟩ := far (k₂.trans k₄)
  refine ⟨b, q, all, pointed, topped, e ▸ tabs.mono le, leaves_after a₄ ▸ leaves.mono a₄.le, fun h n m => ?_, fun h p => ⟨e ▸ (truth h p).1, fun r m => ?_⟩,
    fun h D μ p part lt card hc i hi j hj => ?_, fun h D μ p v r z => ?_⟩
  · rw [leaves_after a₄, gaps h n m, en few, e]
  · rw [e, (truth h p).2 _ fun e => (List.nodup_cons.1 q.apart).1 (e ▸ (List.of_mem_zip m).2)]; exact holding_tensors q.apart.of_cons r m
  · have m : words[part]? = some words[part]! := by simp [show part < words.length from lt]
    obtain ⟨-, -, room, written, val⟩ := each part _ m
    have n := congrArg List.length sizes; rw [List.length_map, List.length_map] at n
    have size : (words[part]!.places, words[part]!.width) = Atom.rowsOnCard.V (Format.reading.V x x.advice)[part]!.1 := by
      simpa [show part < words.length from lt, n ▸ lt] using congrArg (·[part]?) sizes
    rw [(k₄.after.allows h D μ p).1.secret _ _ (written _)]
    refine ((val h _ hc _ (hi.trans_le room) _ hj).trans ?_).symm
    rw [if_pos hi, op, Atom.V.inRow, advice_part fine.order (n ▸ lt), ← size, e]; rfl
  · simpa [en few, e] using (k₂.trans k₄).holds h D μ p v r z
end Readable.Direct
