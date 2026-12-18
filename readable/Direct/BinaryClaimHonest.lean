-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The honest side of the binary claim. -/
import Direct.BinarySure
import Direct.BinaryClaim
import Direct.BinaryRootSumcheckHonest
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical
attribute [-instance] Readable.Direct.decoded
namespace Readable.Direct
open KL hiding State
open Finset Binary.V Three
variable [Setting] {A : Aim} {Ω : Hid → Hashes} {b : Binary.V} {q : QueryState.V} {i : IndexState.V} {o : Oracles.V} {s : State} {L : Ledger} {sheet : Sheet}
local notation "c" => Setting.parameters.cards
attribute [local irreducible] Three.summed Lines.fold Bin.word Bin.ext bitsOfE Direct.spell BinaryRoot.V.weight rowWeight
def Mind.owed (m : Mind) (folded : List FoldedRoot.V) (h : Hid) : E := owedBy (m.under h) folded
theorem Mind.keeps_operands (m : Mind) (vs) : m.Keeps (m.operands vs) := fun _ _ ne => Function.update_of_ne ne ..
theorem Mind.operand_operands (m : Mind) (vs n j) : (m.operands vs).operand n j = vs n j := by simp [operand, operands]
theorem Ledger.Spells.element {F : Spelled.V} {v n h D μ} (a : L.Spells F.bits v) (shape : F.bits.shape = [c, n, 128]) (u : L.Allows h D μ) {card j}
    (hc : card < c) (hj : j < n) : F.element μ card j = v h card j := by
  rw [← spell_bitsOfE (p := prime) (v h card j), Spelled.V.element]
  exact spell_congr fun k hk => a h D μ u _ (by rw [shape]; exact .cons hc (.cons hj (.cons hk .nil)))
theorem bits_weighed (k w) : (b.weigh k w).spelled.toList.map (·.bits) = b.spelled.toList.map (·.bits) := List.ext_getElem? fun j => by
  simp only [weigh, Array.toList_modify, List.getElem?_map, List.getElem?_modify]; cases b.spelled.toList[j]? <;> simp; split <;> rfl
/-- The same elements are spelled. -/
theorem _root_.Readable.Binary.V.Fresh.same {b' : Binary.V} {K m} (f : b.Fresh o L K m) (e : b.spelled.toList.map (·.bits) <+: b'.spelled.toList.map (·.bits))
    (held : ∀ j, b.holds j ≤ b'.holds j) : b'.Fresh o L K m :=
  let ⟨x, u, f1, f2, ⟨j, y, v, k, p⟩, f4⟩ := f
  ⟨x, by
    rw [← Array.getElem?_toList, ← List.getElem?_map] at u ⊢; obtain ⟨t, e⟩ := e
    rw [← e, List.getElem?_append_left (List.getElem?_eq_some_iff.1 u).1]; exact u, f1, f2, ⟨j, y, v, k, p.trans_le (held j)⟩, f4⟩
variable (below : o.Sure s L) (ok : b.Sure Ω o s L)
include below
theorem fineP : s.Fine := let ⟨_, _, f⟩ := below.shape; f.state.1
include ok
theorem carries_think {f} (keeps : L.mind.Keeps (f L.mind)) (R) : b.Carries Ω o s L R b Ω o s (L.think f) R :=
  have a := sure_keeps below keeps; ok.carries a.1 a.2.1 a.2.2.1 (fun _ _ _ _ _ _ => id) R
theorem carries_still {L'} (a : RootStill o s L L') (R) : b.Carries Ω o s L R b Ω o s L' R := ok.carries a.1 a.2.1 a.2.2.1 (fun _ _ _ _ _ _ => id) R
theorem carries_gains {s'} (g : Gains s s' 0) (R) : b.Carries Ω o s L R b Ω o s' L R :=
  have a := sure_gains below g; ok.carries a.1 a.2.1 a.2.2.1 (fun h D μ u _ r x => (holds_gains (below.fine h D μ u).1 g).2 (by simpa using x)) R
theorem carries_changes {b' : Binary.V} {R R'} (ok' : b'.Sure Ω o s L) (same : b'.hashed = b.hashed ∧ b'.held = b.held ∧ b'.parities = b.parities)
    (e : ∀ h (D : Decoding) μ, L.Allows h D μ → L.valid h → b'.worthAt Ω L h μ + R' h = b.worthAt Ω L h μ + R h) : b.Carries Ω o s L R b' Ω o s L R' :=
  ⟨Sure.changes below ok' (fun _ _ m => ⟨same.1 ▸ m, rfl⟩) same.2.1, same.2.2, fun h D μ u v => ⟨fun _ => id, e h D μ u v⟩⟩
/-- A lemma on O, used on B. -/
theorem Serves.carries {β} {m : StateT Oracles.V V β} {facts} (f : Serves A m o s L 0 0 facts) (R) :
    hp A m (o, s) L fun x p L' => b.Carries Ω o s L R b Ω p.1 p.2 L' R ∧ o.Frame L p.1 p.2 L' ∧ facts x p.1 p.2 L' := by
  let _ := A.judge
  refine hp_mono (f below) ?_
  rintro x p L' ⟨a, d, e, g, k⟩
  exact ⟨ok.carries a d e (fun h D μ u v r z => by simpa using k h D μ u v r (by simpa using z)) R, e, g⟩

/-- Room in a sheet, which may be filled at once. -/
theorem hp_add {shape} : hp A (Sheet.add.V sheet shape) (o, s) L fun x p L' => L' = L ∧ p.2 = s ∧ p.1 = { o with sheets := p.1.sheets } ∧ (x.Reads ∧ x.Stops shape) ∧
    Even x.key ∧ ¬s.Fixed x.key ∧ x.shape = c :: shape ∧ (∃ y ∈ p.1.sheets[sheet.number]?, y.all.key = x.key) ∧ ∀ v, L.SettledWords x.key v →
      (L.think (·.fill x v)).Has x v ∧ ∀ R, b.Carries Ω o s L R b Ω p.1 s (L.think (·.fill x v)) R := by
  let _ := A.judge
  refine hp_mono (serves_add.carries below ok 0) ?_
  rintro x ⟨o₁, s₁⟩ L₁ ⟨one, -, rfl, rfl, picks, even, -, pending, sized, y, mem, first, le, -, ex, eo, area, blank, stops⟩
  dsimp only at *
  have mem₁ : ({ y with size := first + shape.prod } : SheetState.V) ∈ o₁.sheets[sheet.number]? := by
    rw [eo, Option.mem_def, Array.getElem?_modify, if_pos rfl, mem]; rfl
  have key : x.key = y.all.key := ex ▸ rfl
  refine ⟨rfl, rfl, by rw [eo], ⟨picks, stops⟩, even, pending, sized, ⟨_, mem₁, key.symm⟩, fun v words => ?_⟩
  obtain ⟨below₂, after, has, blanks⟩ := sure_fill (v := v) one.below mem₁ key area le_rfl blank fun l _ h h' e w =>
    congrFun (words h h' e fun _ => w _ _ _ (key ▸ .head _)) l
  refine ⟨has, ok.carries below₂ (after_trans one.after after) (fun j z u z' u' => ⟨fun _ lo hi a => blanks _ _ _ ?_, by have := (one.frame j z u z' u').1; omega,
    fun _ _ _ => id⟩) fun h D μ u v => (one.keeps h D μ (after.allows h D μ u).1 v).1⟩
  obtain ⟨D, μ, f⟩ := below.shape
  refine or_iff_not_imp_left.2 fun e => .inl ?_
  cases key_apart f u mem (.head _) ((not_not.1 e).trans key ▸ .head _); cases u.symm.trans mem; omega
theorem hp_holdToEnd {y Q} (mem : y ∈ o.sheets[sheet.number]?) (h : ∀ o', o' = { o with sheets := o'.sheets } →
    (∀ R, b.Carries Ω o s L R { b with held := sheet :: b.held } Ω o' s L R) → Q () ({ b with held := sheet :: b.held }, q, i, o', s) L) :
    hp A (Sheet.holdToEnd.V sheet) (b, q, i, o, s) L Q := by
  let _ := A.judge
  delta Sheet.holdToEnd.V; hp_use hp_hold below
  rintro - ⟨o', s'⟩ L' ⟨rfl, rfl, below', after, rfl⟩; hp_step
  have held (j : ℕ) (z z' : SheetState.V) (u : z ∈ o.sheets[j]?) (u' : z' ∈ (o.sheets.modify sheet.number fun y => { y with held := y.held + 1 })[j]?) :
      z'.held + b.holds j = z.held + holds { b with held := sheet :: b.held } j := by
    rw [Option.mem_def, Array.getElem?_modify, u] at u'
    split at u' <;> cases u' <;> simp [holds, List.countP_cons, *]; omega
  have more (j) : b.holds j ≤ holds { b with held := sheet :: b.held } j := (List.sublist_cons_self ..).countP_le
  have := (ok.stable below' after fun j z u z' u' => ⟨by have := held j z z' u u'; have := more j; exact Nat.add_le_add_right (by omega) _, fun _ _ => id⟩).1
  refine h _ rfl fun R => ⟨⟨below', after, { this with masks := fun m u => (this.masks m u).same (List.prefix_refl _) more, held := fun j => ?_ }, fun _ => .refl,
    fun j z u z' u' => ⟨by have := held j z z' u u'; exact (add_right_comm ..).trans (this ▸ add_right_comm ..), fun _ _ _ _ => id⟩⟩, rfl,
    fun h D μ _ _ => ⟨fun _ x => ⟨x.1, { x.2 with }⟩, rfl⟩⟩
  cases e : o.sheets[j]? with
  | none => exact .inl ((List.countP_cons_of_neg (by rintro g; cases of_decide_eq_true g; cases e.symm.trans mem)).trans
      ((ok.held j).resolve_right fun ⟨_, u, _⟩ => by cases e.symm.trans u))
  | some z =>
    obtain ⟨z', u', -⟩ := after.sheets j z e
    have := held j z z' e u'; have := (below.sheets j z e).1
    exact .inr ⟨z', u', show o.bounds j + _ ≤ _ from (ok.held j).elim (by omega) fun ⟨_, u, _⟩ => by cases e.symm.trans u; omega⟩
def _root_.Readable.Binary.V.spelling (b : Binary.V) (sheet : Sheet) (x : SecretV) : Binary.V := { b with spelled := b.spelled.push ⟨x, []⟩, held := sheet :: b.held }
theorem hp_spell {n masks Q} (settled : masks = false → L.Settled (L.mind.operand 0 0)) (h : ∀ x o' L', x.shape = [c, n, 128] →
    o' = { o with sheets := o'.sheets } → L'.Spells x (L.mind.toSpell x.key b.spelled.size n masks) →
    (masks → ∀ K first, first + 27 * K ≤ c * n → (b.spelling sheet x).Fresh o' L' K (b.spelled.size, first)) →
    (∀ R, b.Carries Ω o s L R (b.spelling sheet x) Ω o' s L' R) → Q b.spelled.size (b.spelling sheet x, q, i, o', s) L') :
    hp A (Sheet.spell.V sheet n masks) (b, q, i, o, s) L Q := by
  let _ := A.judge
  delta Sheet.spell.V; hp_step
  have sizes := of_decide_eq_true ‹_›
  hp_use hp_add below ok
  rintro x ⟨o₁, s₁⟩ L₁ ⟨rfl, rfl, eo, picks, even, pending, shape, ⟨y, mem₁, key⟩, fill⟩
  have words : L₁.SettledWords x.key (L₁.mind.toSpell x.key b.spelled.size n masks) := fun g g' e w => by
    unfold Mind.toSpell Hid.maskE maskWord; cases masks; exacts [by simp only [settled rfl g g' e, Bool.false_eq_true, if_false], by simp only [w, if_true]]
  obtain ⟨has, two⟩ := fill (fun h l => bitsOfE (L₁.mind.toSpell x.key b.spelled.size n masks h l[0]! l[1]!) l[2]!) fun h h' e w => by simp only [words h h' e w]
  hp_step
  rw [show (L₁.think fun m => m.spelled (x, b.spelled.size, masks)) = L₁.think (·.fill x fun h l =>
    bitsOfE (L₁.mind.toSpell x.key b.spelled.size n masks h l[0]! l[1]!) l[2]!) from by simp only [Ledger.think, Mind.spelled, shape]; rfl]
  generalize L₁.think _ = L₂ at *
  have below₂ := (two 0).below; have after := (two 0).after
  refine hp_holdToEnd below₂ (two 0).sure mem₁ fun o' e three => ?_
  hp_step
  have ok₃ := (three 0).sure; have has := has.after (three 0).after
  have pre : b.spelled.toList.map (·.bits) <+: (b.spelling sheet x).spelled.toList.map (·.bits) := by simp [spelling]
  refine h x o' L₂ shape (by rw [e]; dsimp only at eo; rw [eo]) has (fun yes K at' fit => ?_) fun R => ((two R).trans (three R)).trans
    (carries_changes (three 0).below ok₃ { ok₃ with spelled := ?_, spelt := ?_, masks := fun m u => (ok₃.masks m u).same pre fun _ => le_rfl } ⟨rfl, rfl, rfl⟩ fun _ _ _ _ _ => ?_)
  · obtain ⟨z, u, e, -⟩ := (three 0).after.sheets _ _ mem₁
    subst yes
    exact ⟨x, by simp [spelling], by rw [shape]; exact ⟨⟨sizes.1, fit, sizes.2⟩, has, ⟨_, z, u, e ▸ key, by simp [holds, spelling]⟩,
      fun t _ j _ g => pending (below₂.barred _ _ _ g).2⟩⟩
  · simp only [spelling, Array.toList_push, List.forall_mem_append, List.forall_mem_singleton]
    exact ⟨ok₃.spelled, shape ▸ picks, even, fun e => absurd rfl e⟩
  · simp only [spelling, Array.toList_push, List.map_append, List.forall_mem_append, List.map_singleton, List.forall_mem_singleton]
    exact ⟨ok₃.spelt, ⟨n, shape⟩, _, has, fun h h' e => words h h' (after.le.same h h' e)⟩
  · simp [worthAt, worth, onBits, spelling, Spelled.V.worth, Spelled.V.under]
theorem hp_addMasksE {count K Q} (h : ∀ x o' L', let out := (List.range count).map (b.spelled.size, 27 * K * ·); o' = { o with sheets := o'.sheets } →
    (∀ m ∈ out, (b.spelling sheet x).Fresh o' L' K m) → (∀ R, b.Carries Ω o s L R (b.spelling sheet x) Ω o' s L' R) → Q out (b.spelling sheet x, q, i, o', s) L') :
    hp A (Sheet.addMasksE.V sheet count K) (b, q, i, o, s) L Q := by
  let _ := A.judge
  delta Sheet.addMasksE.V; hp_step
  refine hp_spell below ok nofun fun x o' L' _ e _ fresh g => hp_pure (h x o' L' e (List.forall_mem_map.2 fun j hj => fresh rfl _ _ ?_) g)
  obtain ⟨_, _, f⟩ := below.shape
  exact (Nat.mul_le_mul_left (27 * K) (List.mem_range.1 hj)).trans (not_lt.1 (mt (under_ceilDiv f.state.2.1).2 (lt_irrefl _)))
omit below in
theorem masks_lt : ∀ m ∈ b.masks, m.1 < b.spelled.size := fun m u => by
  obtain ⟨_, e, -⟩ := ok.masks m u; obtain ⟨_, e, -⟩ := Option.map_eq_some_iff.1 e; exact (Array.getElem?_eq_some_iff.1 e).1
/-- New masks join the list. -/
theorem carries_masks {k count} (new : ∀ m ∈ b.masks, m.1 < k) (fresh : ∀ m ∈ (List.range count).map (k, 27 * 2 * ·), b.Fresh o L 2 m) (R) :
    b.Carries Ω o s L R { b with masks := b.masks ++ (List.range count).map (k, 27 * 2 * ·) } Ω o s L R := carries_changes below ok
  { ok with
    masks := List.forall_mem_append.2 ⟨ok.masks, fresh⟩
    ahead := List.pairwise_append.2 ⟨ok.ahead, List.pairwise_map.2 (List.pairwise_lt_range.imp fun _ => .inr (by dsimp only; omega)),
      fun m u => List.forall_mem_map.2 fun _ _ => .inl (new m u).ne⟩ } ⟨rfl, rfl, rfl⟩ fun _ _ _ _ _ => rfl

theorem hp_maskedE {ι : Type} (J : Finset ι) {K bits further masks Q} (pos : 0 < K) (w x : Hid → ι → ℕ → E) {f₀} (set : f₀ L.mind = L.mind.sums J (3 * K) w x) (fresh : b.Fresh o L K masks)
    (ahead : ∀ m ∈ b.masks, Ahead K masks m) (settled : L.Settled w ∧ L.Settled x) (h : ∀ y s' L', y.point.length = 3 * K → Gains s s' 0 →
      b.Carries Ω o s L (fun h => ∑ j ∈ J, ∑ e ∈ range (2 ^ (3 * K)), w h j e * x h j e) (b.masked masks K y) Ω o s' L'
        (fun h => y.factor * ∑ j ∈ J, Lines.fold y.point (w h j) 0 * Lines.fold y.point (x h j) 0) → Q y (b.masked masks K y, q, i, o, s') L') :
    hp A (maskedSumcheckE.V masks K bits further) (b, q, i, o, s) (L.think f₀) Q := by
  let _ := A.judge
  rw [show L.think f₀ = L.think (·.sums J (3 * K) w x) by rw [Ledger.think, set]; rfl]
  obtain ⟨_, e₀, sizes, spells, ⟨_, z, u, key, -⟩, free⟩ := fresh
  obtain ⟨F, e, rfl⟩ := Option.map_eq_some_iff.1 e₀
  have mem := List.mem_of_getElem? (Array.getElem?_toList.trans e)
  obtain ⟨⟨n, shape⟩, -⟩ := ok.spelt _ (List.mem_map_of_mem mem)
  have count : F.bits.shape[1]! = n := by rw [shape]; rfl
  have at' : b.spelled[masks.1]! = F := by simp only [getElem!_def, e]
  rw [count] at sizes spells
  delta maskedSumcheckE.V; hp_step
  let f (m : Mind) := (m.sums J (3 * K) w x).masksInE (b.spelled[masks.1]!.bits, masks)
  have one := carries_think below ok (f := f) (Mind.keeps_operands _ _)
  let cells (l : List ℕ) := maskWord F.bits.key masks.1 (masks.2 + l[0]!) l[1]!
  have two {l} (hl : In l (tops [27 * K, 2])) : ∃ t < 27 * K, ∃ j ≤ 1, l = [t, j] := let ⟨t, a, j, d, e⟩ := hl.two; ⟨t, by dsimp only at a; omega, j, d, e⟩
  have held : (L.think f).mind.operand 0 0 = fun h l => h.tape (cells l) := (Mind.operand_operands ..).trans (by rw [at'])
  refine hp_mono (hp_sumcheckE (L := L.think f) (cells := cells) pos (one 0).below.calm ⟨fun l p l' p' g => ?_, fun l p => ?_⟩ (fun _ _ _ => held ▸ rfl)
    ((settled.1.map₂ (fun (w x : ι → ℕ → E) r => summed J (Lines.fold r <| w ·) (Lines.fold r <| x ·) (3 * K - r.length)) settled.2).mono (Ledger.le_think f)) J w x fun _ _ _ => rfl) ?_
  · obtain ⟨t, -, j, a, rfl⟩ := two p; obtain ⟨t', -, j', a', rfl⟩ := two p'
    have : _ + 2 * (_ + t) + j = _ + 2 * (_ + t') + j' := (maskCell_inj g).2.2
    rw [show t = t' by omega, show j = j' by omega]
  · obtain ⟨t, a, j, d, rfl⟩ := two p; have := (below.sheets _ z u).2.key
    exact ⟨free t a j d, ⟨show 2 * F.bits.key + 2 < _ by omega, show _ + 2 * (_ + t) + j < _ by omega⟩, _, _, rfl⟩
  rintro y _ L' ⟨rfl, len, uses, calm, worth⟩
  refine hp_some fun h₀ path => ?_
  hp_step
  refine hp_wp (wp_weighSpelled (s := s.at none false) (fineP below :) fun _ s' e' g fixed => ?_)
  cases e.symm.trans e'; hp_step
  have two := carries_gains (one 0).below (one 0).sure g.at
  obtain ⟨below', after⟩ := sure_spent (two 0).below (uses.spent calm) ⟨_, path⟩ uses.keeps uses.words uses.own (by
    rintro _ _ _ ⟨t, -, -, j, -, d⟩; obtain ⟨rfl, rfl, -⟩ := maskCell_inj d
    exact ⟨(ok.spelled F mem).2.1, fixed, fun ⟨_, _, d, _⟩ => nomatch (maskCell_inj d).1⟩)
  obtain ⟨ok', same⟩ := (two 0).sure.grown below' after (fun m v => ((two 0).sure.masks m v).mono after fun _ _ _ _ _ _ _ _ _ t _ j _ d =>
    ((uses.barred _).1 d).resolve_right fun ⟨t', _, _, j', _, d⟩ => by
      have : _ + 2 * (_ + t') + j' = _ := (maskCell_inj d).2.2
      have := ahead m v; unfold Ahead at this; omega) fun _ _ v _ v' => by cases v.symm.trans v'; rfl
  refine h y s' L' len g.at (((one _).trans (two _)).trans (.trans ⟨⟨below', after, ok', fun _ => .refl, fun _ _ v _ v' => ?_⟩, rfl,
    fun h D μ _ _ => ⟨fun _ => id, by rw [same]⟩⟩ (carries_changes below' ok' { ok'.weigh e fixed, ok' with
      spelt := (bits_weighed ..).symm ▸ ok'.spelt, masks := fun m v => (ok'.masks m v).same (bits_weighed .. ▸ List.prefix_refl _) fun _ => le_rfl }
      ⟨rfl, rfl, rfl⟩ fun h D μ a v => (worth_masked e _).trans (congrArg _ (.trans ?_ (worth h ⟨a.path, v⟩))))))
  · cases v.symm.trans v'; exact ⟨rfl, fun _ _ _ _ d => by simpa only [Mind.Blank, Mind.written, uses.get "written" (by decide)] using d⟩
  · refine congrArg (_ + · + _) (sum_congr rfl fun t ht => congrArg _ ?_)
    have a := ((after_trans ((one 0).trans (two 0)).after after).allows h D μ a).1
    have lt : masks.2 + t < c * n := by have := mem_range.1 ht; omega
    have pos : 0 < n := Nat.pos_of_mul_pos_left (lt.pos)
    rw [Binary.V.mask, at', Spelled.V.under, count, sum_congr rfl fun _ d => sum_congr rfl fun _ d' => by rw [spells.element shape a (mem_range.1 d) (mem_range.1 d')],
      ← sum_range_mul (fun j => (if masks.2 + t = j then 1 else 0) * h.maskE F.bits.key masks.1 j), Mind.masksE, held]
    simp [lt, Hid.maskE, Bin.ext, cells]

structure _root_.Readable.FoldedRoot.V.Known (x : FoldedRoot.V) (L : Ledger) : Prop where
  (knows : L.KnowsRoot x.root) (weighedRow : Weighed x.root x.terms) (six : x.fold.point.length = 6)
omit below ok in
theorem known_later {folded : List FoldedRoot.V} {L'} (all : ∀ x ∈ folded, x.Known L) (g : L.Grown L') :
    (∀ x ∈ folded, x.Known L' ∧ ∀ h, L'.mind.foldedRow h x = L.mind.foldedRow h x) ∧ L'.mind.owed folded = L.mind.owed folded :=
  ⟨fun x m => ⟨{ all x m with knows := ((all x m).knows.later g).1 }, fun h => by unfold Mind.foldedRow; rw [((all x m).knows.later g).2]⟩,
    funext fun h => congrArg List.sum (List.map_congr_left fun x m => by unfold FoldedRoot.V.owed; rw [((all x m).knows.later g).2])⟩
theorem hp_foldRoots {Q} (h : ∀ out b' s' L', b'.hashed = b.hashed → Gains s s' 0 → b.Carries Ω o s L 0 b' Ω o s' L' (L'.mind.owed out) → (∀ x ∈ out, x.Known L') →
    Q out (b', q, i, o, s') L') : hp A foldRoots.V (b, q, i, o, s) L Q := by
  let _ := A.judge
  delta foldRoots.V; hp_step
  refine hp_ite (fun _ => hp_pure (h _ _ _ _ rfl (.refl (fineP below)) (carries_still below ok ⟨below, after_refl⟩ _) nofun))
    fun _ => hp_listCases (fun _ => by hp_step) fun mask masks e => ?_
  simp only [List.partition_eq_filter_filter]
  obtain rfl : masks = b.masks.tail := by rw [e]; rfl
  hp_step
  refine hp_bind (hp_wp (wp_choice fun _ => ?_)); hp_step
  have sub {x} (m : x ∈ b.ready) := ok.known x (List.mem_of_mem_filter m)
  have left : b.left.Sure Ω o s L := { ok.left, ok with
    known x m := ok.known x (List.mem_of_mem_filter m), laid h x m := ok.laid h x (List.mem_of_mem_filter m)
    masks m u := ok.masks m (List.mem_of_mem_tail u), ahead := ok.ahead.tail }
  refine hp_maskedE below left (columnsIn b.ready) two_pos (fun _ j => b.ready[j.1.1].weight b.taken j.2.1 j.2.2)
    (fun h j => L.mind.under h b.ready[j.1.1] j.2.1 j.2.2) rfl (ok.masks mask (e ▸ .head _)) (List.pairwise_cons.1 (e ▸ ok.ahead :)).1
    ⟨.const _, .pi fun j => (sub (List.getElem_mem _)).settled.map (· j.2.1 j.2.2)⟩ fun y s' L' six g step => ?_
  have := known_later (folded := b.ready.map (⟨·, b.taken, y⟩)) (List.forall_mem_map.2 fun x m => ⟨sub m, ok.weighed x m, six⟩) (step.after.grown step.below)
  refine hp_pure (h _ _ _ _ rfl g (((carries_changes (R := 0) below ok left ⟨rfl, rfl, rfl⟩ fun h _ μ _ _ => ?_).trans step).riders fun h _ _ _ => ?_) fun x m => (this.1 x m).1)
  · exact (congrArg _ (sum_columnsIn _ fun x a e => ∑ r ∈ range _, x.weight b.taken a e r * L.mind.under h x a e r)).trans
      ((worth_left ok.toShaped (ok.laid h)).symm.trans (add_zero _).symm)
  · refine (add_comm ..).trans (congrArg _ ((congrFun this.2 h).trans (.symm ((congrArg _ (sum_columnsIn _ fun x a e =>
      Lines.fold _ (x.weight b.taken a e) 0 * Lines.fold _ (L.mind.under h x a e) 0)).trans ?_))))
    rw [← List.sum_map_mul_left, Mind.owed, owedBy, List.map_map]; rfl
theorem hp_openRoots {Q} (folded : List FoldedRoot.V) (all : ∀ x ∈ folded, x.Known L) (h : ∀ out known s' L', Gains s s' 0 → o.Frame L o s' L' →
    out.map (·.1) = folded.map (·.root.length) → (∀ y ∈ out, RowLinear y.1 y.2) → b.Carries Ω o s L (L.mind.owed folded) { b with known } Ω o s' L'
      (fun h => (out.zipWith rowValue (folded.map (L.mind.foldedRow h))).sum) → Q out ({ b with known }, q, i, o, s') L') :
    hp A (openRoots.V folded) (b, q, i, o, s) L Q := by
  let _ := A.judge
  induction folded generalizing b s L Q with
  | nil => exact hp_pure (h [] _ _ _ (.refl (fineP below)) after_refl.2.1 rfl nofun (carries_still below ok ⟨below, after_refl⟩ _))
  | cons x l ih =>
    obtain ⟨⟨knows, weighedRow, six⟩, all⟩ := List.forall_mem_cons.1 all
    delta openRoots.V; rw [List.mapM_cons]; hp_use hp_openRoot below knows weighedRow six
    rintro y _ L' ⟨rfl, still, linear, same⟩; hp_step
    refine hp_wp (wp_absorbE fun _ _ _ => ?_); hp_step
    have one := carries_still below ok still; have g := (Gains.refl (fineP below)).to_at none false
    have two := carries_gains still.1 (one 0).sure g
    have later := known_later all (still.2.1.grown still.1)
    have three := carries_changes (two 0).below (two 0).sure (b' := { b with known := [y.1 + b.known.sum] }) (R := fun _ => y.1) (R' := 0) { (two 0).sure with }
      ⟨rfl, rfl, rfl⟩ fun _ _ _ _ _ => by simp only [worthAt, worth, onBits, List.sum_singleton, Pi.zero_apply]; ring
    refine ih three.below three.sure (fun z m => (later.1 z m).1) fun out known s' L'' gains frame lens rows step => hp_pure (h _ known s' L'' gains.at
      (frame_trans still.2.1 ((two 0).toGoes.trans (three.toGoes.trans step.toGoes)).after still.2.2.1 frame) (congrArg _ lens) (List.forall_mem_cons.2 ⟨linear, rows⟩)
      (((one (fun h => y.1 + L'.mind.owed l h)).trans ((two _).trans ((three.riders fun _ _ _ _ => by simp [add_comm]).trans step))).riders fun h _ _ a => ?_))
    have : y.1 + rowValue (x.root.length, y.2) (L.mind.foldedRow h x) = x.owed (L.mind.under h) := same h (step.after.le.path a.path)
    rw [later.2, List.map_congr_left fun z m => (later.1 z m).2 h]
    simp only [Mind.owed, owedBy, List.map_cons, List.zipWith_cons_cons, List.sum_cons]
    linear_combination this
omit below ok in
theorem rows_settled {folded : List FoldedRoot.V} (all : ∀ x ∈ folded, x.Known L) (j : ℕ) : L.Settled ((L.mind.foldedRows folded).operand j 0) ∧
    ∀ x ∈ folded[j]?, ∀ h card e, Bin.ext ((L.mind.foldedRows folded).operand j 0 h) [card, e] = L.mind.foldedRow h x card e := by
  rw [Mind.foldedRows, Mind.operand_operands]
  cases e : folded[j]? with
  | none => exact ⟨fun _ _ _ => rfl, nofun⟩
  | some x => exact ⟨fun h h' u => by simp only [Option.elim, Mind.foldedRow, show L.mind.under h x.root = L.mind.under h' x.root from
      (all x (List.mem_of_getElem? e)).knows.settled h h' u], by
      rintro _ ⟨⟩ h card e; rw [← Bin.words (L.mind.foldedRow h x card e), Bin.ext]
      exact sum_congr rfl fun _ _ => congrArg (_ * Bin.word ·) (ZMod.val_cast_of_lt ((Bin.co_lt ..).trans (by decide)))⟩
theorem hp_commitWithFolded {tables folded Q} (all : ∀ x ∈ folded, x.Known L) (bits : ∀ t ∈ tables, L.Settled (L.mind.get "table" t.id))
    (h : ∀ b' Ω' s' L', b'.hashed = tables ++ b.hashed → Gains s s' 0 → b.Carries Ω o s L (L.mind.owed folded) b' Ω' o s' L' 0 → (∀ t ∈ tables, t ∈ b'.hashed ∧ ∀ h, ∀ card < c,
      ∀ j1 < t.J1, ∀ a < t.A, ∀ k < t.J2 * t.rows / 2, Ω' h t card j1 a k = L.mind.tableWord h t card j1 a k) → Q () (b', q, i, o, s') L') :
    hp A (commitWithFolded.V tables folded) (b, q, i, o, s) L Q := by
  let _ := A.judge
  delta commitWithFolded.V; hp_step
  have new := List.all_eq_true.1 ‹_›
  replace new t m := of_decide_eq_true (new t m)
  have nodup : tables.Nodup := List.nodup_iff_count_eq_one.2 fun t u => by
    have := new t u; have := List.count_pos_iff.2 u; simp only [List.count_append] at *; omega
  have one := carries_think below ok (f := (·.foldedRows folded)) (Mind.keeps_operands _ _)
  refine hp_mono (hp_commitRoot (one 0).below nodup (fun t m => (bits t m).mono (Ledger.le_think _)) fun j => (rows_settled all j).1.mono (Ledger.le_think _)) ?_
  rintro x _ L₁ ⟨rfl, still, rfl, -, ⟨tails, fits⟩, knows, laid⟩; hp_step
  have two R := (one R).trans (carries_still (one 0).below (one 0).sure still R)
  replace two R := (two R).trans (carries_gains still.1 (two 0).sure ((Gains.refl (fineP below)).to_at none false) R)
  have later := known_later all ((two 0).after.grown (two 0).below)
  refine hp_openRoots (two 0).below (two 0).sure folded (fun z m => (later.1 z m).1) fun out known s' L' g _ lens rows step => ?_
  hp_step
  let x' : BinaryRoot.V := { x with folded := out }; have ok' := step.sure
  have same := knows.later (step.after.grown step.below)
  have kept (h) : L'.mind.under h x' = L₁.mind.elements h x.oracle.id := same.2 h
  refine h (joined { b with known } x') (fun h => (Ω h).lay (L'.mind.under h) x') s' L' rfl g.at (later.2 ▸ ((two _).trans step).trans ⟨Sure.changes step.below
    { Shaped.joined (b := { b with known }) (x := x') new ok'.toShaped ⟨⟨tails, lens ▸ fits⟩, nodup, nofun, rows⟩, ok' with
      known := List.forall_mem_append.2 ⟨ok'.known, List.forall_mem_singleton.2 same.1⟩, laid h := .joined (b := { b with known }) (x := x') new ok'.toShaped (ok'.laid h) }
    (fun _ => later_joined (x := x') new) rfl, rfl, fun h D μ _ _ => ⟨fun _ => id, (add_zero _).trans ((worth_joined (b := { b with known }) (x := x') new ok'.toShaped).trans (congrArg _ ?_))⟩⟩)
    fun t m => ⟨List.mem_append_left _ m, fun h card hc j1 h1 a h2 k h3 => ?_⟩
  · have len := congrArg List.length lens; have := fits.count; simp only [List.length_map] at len this
    refine congrArg _ (List.ext_getElem (by simp [x', len, this]) fun j a d => ?_)
    simp only [List.length_zipWith, List.length_map, lt_min_iff] at d
    simp only [List.getElem_map, List.getElem_zip, List.getElem_zipWith]
    refine sum_congr rfl fun card hc => sum_congr rfl fun e he => congrArg (rowWeight _ _ card e * ·) ?_
    rw [(later.1 _ (List.getElem_mem _)).2, ← (rows_settled all j).2 _ (List.getElem?_eq_getElem d.2)]
    refine (congrArg (rowIn · _ card e) (kept h)).trans ?_
    exact (laid h card (mem_range.1 hc)).2 j _ _ (List.getElem?_eq_getElem _) (by rw [← lens, List.getElem?_map, List.getElem?_eq_getElem d.1]; rfl) e (mem_range.1 he)
  · rw [Hashes.lay, if_pos m, kept h]; exact (laid h card hc).1 t m j1 h1 a h2 k h3
omit below ok
/-- A table of bits is read back from its words. -/
theorem Hashes.bits_eq {Ω : Hashes} {t : Hashed} {m : Mind} {h} (even : 2 ∣ t.J2 * t.rows) (words : ∀ card < c, ∀ j1 < t.J1, ∀ a < t.A, ∀ k < t.J2 * t.rows / 2,
    Ω t card j1 a k = m.tableWord h t card j1 a k) (bits : ∀ l, InBox l [c, t.J1, t.A, t.J2 * t.rows, 32] → IsBit (t.of (m.get "table" t.id h) l)) :
    ∀ l, InBox l [c, t.J1, t.A, t.J2 * t.rows, 32] → Ω.bits t l = t.of (m.get "table" t.id h) l := by
  rintro _ (_ | @⟨card, _, _, _, h1, _ | @⟨j1, _, _, _, h2, _ | @⟨a, _, _, _, h3, _ | @⟨r, _, _, _, h4, _ | @⟨u, _, _, _, h5, ⟨⟩⟩⟩⟩⟩⟩)
  have := bits_of_spell (fun j hj => bits _ (.cons h1 (.cons h2 (.cons h3 (.cons (by omega) (.cons (by omega) .nil))))))
    (words card h1 j1 h2 a h3 (r / 2) (by omega)).symm (32 * (r % 2) + u) (by omega)
  rw [if_pos (by omega), show 2 * (r / 2) + (32 * (r % 2) + u) / 32 = r by omega, show (32 * (r % 2) + u) % 32 = u by omega] at this
  exact (if_pos (.cons (by omega) (.cons (by omega) (.cons (by omega) (.cons (by omega) (.cons (by omega) .nil)))))).trans this
theorem serves_hashTables {tables rootA} (bits : ∀ t ∈ tables, L.Settled (L.mind.get "table" (Table.asHashed.V t).id)) :
    ServesB A (hashTables.V tables rootA) b Ω q o s L fun _ b' Ω' o' s' _ => o' = o ∧ Gains s s' 0 ∧
      b'.hashed = tables.map Table.asHashed.V ++ b.hashed ∧ ∀ t ∈ tables.map Table.asHashed.V, t ∈ b'.hashed ∧
      ∀ h, ∀ card < c, ∀ j1 < t.J1, ∀ a < t.A, ∀ k < t.J2 * t.rows / 2, Ω' h t card j1 a k = L.mind.tableWord h t card j1 a k := fun i below ok => by
  let _ := A.judge
  refine (fun go : ∀ folded (b' : Binary.V) s' L', b'.hashed = b.hashed → Gains s s' 0 → b.Carries Ω o s L 0 b' Ω o s' L' (L'.mind.owed folded) → (∀ x ∈ folded, x.Known L') → _ =>
    hp_ite (fun _ => hp_bind (hp_foldRoots below ok fun l b' s' L' => go l b' s' L')) fun _ => hp_bind (hp_pure (go [] b s L rfl (.refl (fineP below))
      (carries_still below ok ⟨below, after_refl⟩ _) nofun))) fun folded b' s' L' e g one all => ?_
  have same := one.after.registers "table" (by decide)
  exact hp_commitWithFolded one.below one.sure all (List.forall_mem_map.2 fun t m => same ▸ (bits t m).mono one.after.le) fun _ _ _ _ e' g' two laid =>
    ⟨_, _, _, _, rfl, (one.trans two).toGoes, ⟨rfl, g.then g', e'.trans (congrArg _ e), by simpa only [Mind.tableWord, same] using laid⟩, fun _ _ _ a v _ => (one.trans two).owes a v⟩
end Readable.Direct
