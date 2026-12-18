-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The honest side of the binary end. -/
import Direct.BinaryClaimHonest
import Direct.BinaryEnd
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical
attribute [-instance] Readable.Direct.decoded
namespace Readable.Direct
open KL hiding State
open Finset Binary.V
variable [Setting] {A : Aim} {Ω : Hid → Hashes} {b : Binary.V} {q : QueryState.V} {i : IndexState.V} {o : Oracles.V} {s : State} {L : Ledger}
local notation "c" => Setting.parameters.cards
attribute [local irreducible] Three.summed Lines.fold Bin.word Bin.ext bitsOfE Direct.spell BinaryRoot.V.weight rowWeight
variable (below : o.Sure s L) (ok : b.Sure Ω o s L)
include below ok
theorem hp_foldAllRoots {Q} (h : ∀ x b' Ω' s' L', b'.hashed = b.hashed → b.Carries Ω o s L 0 b' Ω' o s' L' (L'.mind.owed [x]) → x.Known L' → Q x (b', q, i, o, s') L') :
    hp A foldAllRoots.V (b, q, i, o, s) L Q := by
  let _ := A.judge
  delta foldAllRoots.V; hp_step
  refine hp_foldRoots below ok fun l b' s' L' e _ g all => ?_
  hp_step
  refine hp_forIn (fun _ l p L' => ∃ Ω' b' s', p = (b', q, i, o, s') ∧ b'.hashed = b.hashed ∧ b.Carries Ω o s L 0 b' Ω' o s' L' (L'.mind.owed l) ∧ ∀ x ∈ l, x.Known L')
    ⟨_, _, _, rfl, e, g, all⟩ ?_ ?_
  · rintro - - - l _ _ - ⟨Ω', b', s', rfl, e, g, all⟩
    exact hp_ite (fun _ => hp_bind (hp_commitWithFolded g.below g.sure all nofun fun _ _ _ _ d _ u _ => hp_bind (hp_foldRoots u.below u.sure
      fun _ _ _ _ f _ v all => hp_pure ⟨_, _, _, rfl, f.trans (d.trans e), (g.trans u).trans v, all⟩))) fun _ => hp_pure ⟨_, _, _, rfl, e, g, all⟩
  · rintro (_ | ⟨x, _ | _⟩) _ _ ⟨Ω', b', s', rfl, e, g, all⟩ <;> hp_step
    exact h x _ _ _ _ e g (all x (.head _))
theorem hp_weighLastRow {row masks n ψ Q} {F : Spelled.V} {x : FoldedRoot.V} (linear : RowLinear n ψ) (at' : b.spelled[row]? = some F)
    (shape : F.bits.shape = [c, n, 128]) (known : x.Known L) (spells : L.Spells F.bits (L.mind.foldedRow · x)) (fresh : b.Fresh o L 5 masks)
    (ahead : ∀ m ∈ b.masks, Ahead 5 masks m) (h : ∀ b' s' L', b'.hashed = b.hashed → b.Carries Ω o s L (fun h => rowValue (n, ψ) (L.mind.foldedRow h x)) b' Ω o s' L' 0 →
      Q () (b', q, i, o, s') L') : hp A (weighLastRow.V row masks n ψ) (b, q, i, o, s) (L.think (·.lastRow (x, n, ψ))) Q := by
  let _ := A.judge
  delta weighLastRow.V; hp_step
  have short := of_decide_eq_true ‹_›
  refine hp_maskedE below ok {()} (by decide) (fun _ _ => flatRow n (rowWeight n ψ)) (fun h _ => flatRow n (L.mind.foldedRow h x)) rfl fresh ahead ⟨.const _, known.knows.settled.map fun W _ => flatRow n fun card j => Lines.fold _ (W card j) 0⟩
    fun y s' L' len g one => hp_wp (wp_lastWeights short linear len g.fine fun G w s'' a u f e => ?_)
  have two := carries_gains one.below one.sure u; have ok' := (two 0).sure
  have same : G.bits = F.bits := by simpa [at'] using (congrArg (·.map (·.bits)) a).symm.trans bits_weigh
  simp only [sum_singleton, flatRow_value short, ← e] at one
  refine h _ _ _ rfl ((one.trans (two _)).trans (carries_changes (two 0).below ok' { ok'.weigh a f, ok' with
    spelt := (bits_weighed ..).symm ▸ ok'.spelt, masks := fun m v => (ok'.masks m v).same (bits_weighed .. ▸ List.prefix_refl _) fun _ => le_rfl }
    ⟨rfl, rfl, rfl⟩ fun h D μ z _ => (add_zero _).trans ((worth_weigh a).trans (congrArg _ ?_))))
  rw [← same] at spells shape; rw [Spelled.V.under, shape]
  exact sum_congr rfl fun _ d => sum_congr rfl fun _ d' => by rw [spells.element shape (one.after.allows h D μ z).1 (mem_range.1 d) (mem_range.1 d')]
theorem hp_closeRoots {Q} (h : ∀ b' Ω' o' s' L', b'.hashed = b.hashed → b.Carries Ω o s L 0 b' Ω' o' s' L' 0 → o'.ending = o.ending → Q () (b', q, i, o', s') L') :
    hp A closeRoots.V (b, q, i, o, s) L Q := by
  let _ := A.judge
  delta closeRoots.V; hp_step
  refine hp_foldAllRoots below ok fun x b₁ Ω' s₁ L₁ kept g known => ?_
  replace known : ∀ y ∈ [x], y.Known L₁ := List.forall_mem_singleton.2 known
  hp_use serves_newSheet.carries g.below g.sure (L₁.mind.owed [x])
  rintro sheet ⟨o₁, s₁⟩ L₁ ⟨u, -, rfl, -, -, _, e₁, -⟩; hp_step
  replace u := u.trans (carries_think u.below u.sure (f := (·.foldedRows [x])) (Mind.keeps_operands _ _) _)
  refine hp_spell u.below u.sure (fun _ => (rows_settled known 0).1.mono (Ledger.le_think _)) fun bits o₂ L₂ shape e₂ spells _ v => ?_
  hp_step
  refine hp_addMasksE (v 0).below (v 0).sure fun _ o₃ L₃ e₃ fresh w => ?_
  simp only [List.range_one, List.map_singleton, List.forall_mem_singleton] at fresh ⊢
  hp_use serves_commit.carries (w 0).below (w 0).sure (L₁.mind.owed [x])
  rintro - ⟨o₄, s₄⟩ L₄ ⟨z, frame, done⟩; hp_step
  replace u := ((u.trans (v _)).trans (w _)).trans z
  have later := known_later known (u.after.grown u.below)
  refine hp_openRoots z.below z.sure [x] (fun y m => (later.1 y m).1) ?_
  rintro (_ | ⟨y, _ | _⟩) known' s₅ L₅ - frame' lens rows step <;> hp_step
  have last := (known_later known ((after_trans u.after step.after).grown step.below)).1 x (.head _)
  refine hp_weighLastRow step.below step.sure (F := ⟨bits, []⟩) (rows y (.head _)) (by simp [spelling, Array.getElem_push]) (by rw [shape, show y.1 = _ from (List.cons.inj lens).1]) last.1 ?_
    ((fresh.holding (w 0).sure z.after frame.holding).holding z.sure step.after frame'.holding) (fun m a => .inl (masks_lt (v 0).sure m a).ne')
    fun _ _ _ e fin => h _ _ _ _ _ (e.trans kept) ((g.trans u).trans ((step.riders fun h _ _ _ => ?_).trans fin)) (by rw [done.quiet.2.2.1, e₃, e₂]; dsimp only at e₁; rw [e₁])
  · rw [funext last.2, ← funext₃ ((rows_settled known 0).2 x rfl)]
    exact (spells.after (w 0).after).after (after_trans z.after step.after)
  · rw [later.2, last.2, List.map_singleton, (later.1 x (.head _)).2]; simp [add_comm]

theorem hp_fixedAll (l : List Spelled.V) {b'} : hp A (forIn l PUnit.unit fun F _ => (StateT.lift (StateT.lift (StateT.lift (StateT.lift (V.fixed F.bits)))) : BV Unit) >>= fun _ =>
    pure (ForInStep.yield PUnit.unit)) (b', q, i, o, s) L fun _ p L' => L' = L ∧ ∃ s', p = (b', q, i, o, s') ∧ Gains s s' 0 ∧ ∀ F ∈ l, s'.Fixed F.bits.key := by
  let _ := A.judge
  refine hp_for (fun (l : List Spelled.V) p L' => L' = L ∧ ∃ s', p = (b', q, i, o, s') ∧ Gains s s' 0 ∧ ∀ F ∈ l, s'.Fixed F.bits.key) ⟨rfl, _, rfl, .refl (fineP below), nofun⟩ ?_
  rintro l F - _ _ - ⟨rfl, s', rfl, g, all⟩
  hp_sure wp_fixed g.fine
  rintro - s'' ⟨u, f⟩; hp_step
  exact ⟨rfl, rfl, _, rfl, g.then u, List.forall_mem_append.2 ⟨fun x m => u.keeps _ (all x m), List.forall_mem_singleton.2 f⟩⟩
theorem carries_spare (R) : b.Carries Ω o s L R b Ω { o with spare := none } s L R :=
  have sub : (Oracles.V.pools { o with spare := none }).Sublist o.pools := (List.nil_sublist _).append_left _
  ok.carries (o' := { o with spare := none }) { below with
      fine h D μ a := let ⟨u, v⟩ := below.fine h D μ a; ⟨{ u with pools x m := u.pools x (sub.subset m) }, { v with }⟩
      pools := ⟨below.pools.1.sublist (sub.map _), fun p m => below.pools.2 p (sub.subset m)⟩ }
    { (after_refl (o := o) (s := s) (L := L)).1 with allows _ _ μ a := ⟨a, { (later_refl : o.Later μ s μ o s) with }⟩ } (after_refl (o := o)).2.1
    (fun _ _ _ _ _ _ x => ⟨x.1, { x.2 with }⟩) R
theorem hp_releaseAll (none : b.masks = []) {b'} (l : List Sheet) (held : b.held = l) :
    hp A (forIn l PUnit.unit fun x _ => (StateT.lift (StateT.lift (StateT.lift (Sheet.release.V x))) : BV Unit) >>= fun _ => pure (ForInStep.yield PUnit.unit))
      (b', q, i, o, s) L fun _ p L' => L' = L ∧ ∃ o', p = (b', q, i, o', s) ∧ o'.ending = o.ending ∧ b.Carries Ω o s L 0 { b with held := [] } Ω o' s L 0 := by
  let _ := A.judge
  induction l generalizing b o with
  | nil => exact hp_pure ⟨rfl, _, rfl, rfl, held ▸ carries_still below ok ⟨below, after_refl⟩ _⟩
  | cons x l ih =>
    have count (j) : b.holds j = holds { b with held := l } j + if x.number = j then 1 else 0 := by simp [holds, held, List.countP_cons]
    have room (j : ℕ) (z : SheetState.V) (u : z ∈ o.sheets[j]?) (e : x.number = j) : o.bounds j + b.holds j ≤ z.held ∧ 0 < b.holds j := by
      have := count j; rw [if_pos e] at this
      obtain ⟨_, v, _⟩ := (ok.held j).resolve_left (by omega); cases u.symm.trans v; omega
    rw [List.forIn_cons]; hp_use hp_release below fun z u => by have := room _ z u rfl; omega
    rintro - ⟨o', s'⟩ L' ⟨rfl, rfl, below', after, rfl⟩; hp_step
    have less (j : ℕ) (z z' : SheetState.V) (u : z ∈ o.sheets[j]?) (u' : z' ∈ (o.sheets.modify x.number fun y => { y with held := y.held - 1 })[j]?) :
        z'.held + b.holds j = z.held + holds { b with held := l } j := by
      have := count j; have := room j z u
      rw [Option.mem_def, Array.getElem?_modify, u] at u'
      split at u' <;> cases u' <;> simp only [*, if_true, if_false, forall_const] at * <;> omega
    have one : b.Carries Ω o s' L' 0 { b with held := l } Ω _ s' L' 0 := ⟨⟨below', after, { ok with
        masks := none ▸ nofun, held j := (ok.held j).imp (by have := count j; omega) fun ⟨z, u, le⟩ => let ⟨z', u', _⟩ := after.sheets j z u
          ⟨z', u', show o.bounds j + _ ≤ _ by have := less j z z' u u'; omega⟩ }, fun _ => .refl,
      fun j z u z' u' => ⟨(add_right_comm ..).trans (less j z z' u u' ▸ add_right_comm ..), fun _ _ _ _ => id⟩⟩, rfl,
      fun h D μ _ _ => ⟨fun _ x => ⟨x.1, { x.2 with }⟩, rfl⟩⟩
    exact hp_mono (ih below' one.sure none rfl) fun _ _ _ g => g.imp_right (.imp fun _ g => ⟨g.1, g.2.1, one.trans g.2.2⟩)
omit below in
/-- T reads only what was written. -/
theorem wholeSum_congr (dvd : c ∣ 128) {μ ν : Meanings} (e : ∀ x ∈ b.spelled.toList.map (·.bits) ++ b.parities.map (·.1), ∀ l, InBox l x.shape → x.at μ 1 l = x.at ν 1 l) :
    trueT (elements b.spelled.toList b.parities μ) = trueT (elements b.spelled.toList b.parities ν) := by
  simp only [List.forall_mem_append, List.forall_mem_map] at e
  rw [trueT, trueT, elements_sum, elements_sum]
  refine congrArg₂ _ (congrArg _ (List.map_congr_left fun F m => sum_congr rfl fun _ a => sum_congr rfl fun _ d => congrArg _ (sum_congr rfl fun _ j => ?_)))
    (congrArg _ (List.map_congr_left fun x m => congrArg _ (sum_congr rfl fun k j => ?_))) <;> simp only [mem_range] at *
  · obtain ⟨⟨n, shape⟩, -⟩ := ok.spelt _ (List.mem_map_of_mem m)
    rw [Spelled.V.count, shape] at d; rw [e.1 F m _ (shape ▸ .cons a (.cons d (.cons j .nil)))]
  · rw [← Nat.div_mul_cancel dvd] at j
    rw [SecretV.numbered, e.2 x m _ ((ok.odd x m).1 ▸ .cons (Nat.div_lt_of_lt_mul j) (.cons (Nat.mod_lt _ (Nat.pos_of_mul_pos_right j.pos)) (.cons one_pos .nil)))]; rfl
omit below ok
theorem serves_endBinary {first G} (test : @Testing _ A.judge first G) (old : ∀ h D μ, L.Allows h D μ → L.valid h → G μ) :
    ServesB A (endBinary.V first) b Ω q o s L fun _ b' _ o' _ _ =>
    Binary.empty.V b' ∧ b'.masks = [] ∧ b'.held = [] ∧ o'.ending = o.ending ∧ b'.hashed = b.hashed := fun i below ok => by
  let _ := A.judge
  delta endBinary.V; hp_step
  refine hp_closeRoots below ok fun b₁ Ω' o₁ s₁ L₁ kept g e₁ => ?_
  hp_sure test _ 0 0 (fineP g.below)
  rintro - s₁ ⟨⟨δ, gain⟩, -, same⟩; have z := sure_gains g.below gain
  replace g := g.trans (g.sure.carries z.1 z.2.1 z.2.2.1 (fun h D μ u v r x => (holds_gains (g.below.fine h D μ u).1 gain).2 (by
    rwa [add_eq_left.1 ((gain.worth μ).symm.trans (same μ (old h D μ (g.after.allows h D μ u).1 (g.after.le.good h ⟨u.path, v⟩).2))), add_zero])) _)
  hp_step
  obtain ⟨terms, roots, dvd⟩ := of_decide_eq_true ‹_›
  refine hp_mono (hp_fixedAll g.below g.sure _) ?_
  rintro - _ L₁ ⟨rfl, s₂, rfl, u, fixed⟩
  replace g := g.trans (carries_gains g.below g.sure u _)
  replace g := g.trans (carries_changes g.below g.sure (b' := { b₁ with masks := [] }) { g.sure with masks := nofun, ahead := .nil } ⟨rfl, rfl, rfl⟩ fun _ _ _ _ _ => rfl)
  let C (z : Cell) := ∃ F ∈ b₁.spelled.toList, ∃ j, maskCell true F.bits.key j = z
  obtain ⟨below', after⟩ := sure_spent g.below (L' := L₁.bar C) ⟨Ledger.le_bar _, g.below.calm.bar _, fun _ => id⟩ g.below.some (fun _ _ _ => rfl) rfl rfl (by
    rintro _ _ _ ⟨F, m, j, d⟩; obtain ⟨rfl, rfl, -⟩ := maskCell_inj d
    exact ⟨(g.sure.spelled F m).2.1, fixed F m, fun ⟨_, _, d, _⟩ => nomatch (maskCell_inj d).1⟩)
  have ok' := (g.sure.grown below' after nofun fun _ _ v _ v' => by cases v.symm.trans v'; rfl).1
  replace g := g.trans ⟨⟨below', after, ok', fun _ => .refl, fun _ _ v _ v' => by cases v.symm.trans v'; exact ⟨rfl, fun _ _ _ _ => id⟩⟩, rfl, fun _ _ _ _ _ => ⟨fun _ => id, rfl⟩⟩
  refine hp_bar C ?_
  have values : ∀ x ∈ b₁.spelled.toList.map (·.bits) ++ b₁.parities.map (·.1), ∃ v, (L₁.bar C).Settled v ∧ (L₁.bar C).Has x v :=
    List.forall_mem_append.2 ⟨List.forall_mem_map.2 fun F m => (ok'.spelt _ (List.mem_map_of_mem m)).2.elim fun v d => ⟨_, .symm ⟨d.1, fun h h' e => by
      simp only [d.2 h h' e fun j => below'.calm.barred (.inr ⟨F, m, j, rfl⟩) h h' e]⟩⟩, List.forall_mem_map.2 fun x m => (ok'.odd x m).2⟩
  generalize L₁.bar C = L₂ at *
  let P := L₂.mind.wholeSum (b₁.spelled.toList, b₁.parities)
  have allowed {h D μ} (a : L₂.Allows h D μ) : trueT (elements b₁.spelled.toList b₁.parities μ) = P h :=
    wholeSum_congr ok' dvd fun x m l z => let ⟨_, _, d⟩ := values x m; (d h D μ a l z).trans (d.of a.path z).symm
  have settled : L₂.Settled P := fun h h' e => wholeSum_congr ok' dvd fun x m l z => let ⟨_, a, d⟩ := values x m; d.settled a z h h' e
  have u := carries_spare below' ok' 0
  hp_use serves_newSheet.carries u.below u.sure 0
  rintro sheet ⟨o₃, s₃⟩ L₂ ⟨v, -, rfl, -, -, _, e₃, -⟩
  replace u := (u.trans v).trans (carries_think v.below v.sure (f := (·.sumT (b₁.spelled.toList, b₁.parities))) (fun _ ne _ => Mind.get_set_ne ne) _)
  delta Sheet.addPolynomial.V
  hp_use (serves_addShared fun j _ => by rw [Ledger.think, Mind.sumT, Mind.next_say]; exact (
    settled.map fun P : Bivariate => ((P.co (j / 128) (j % 128) : ℕ) : F)).mono u.after.le).carries u.below u.sure 0
  rintro T ⟨o₄, s₄⟩ L₄ ⟨v, -, e₄, -, whole, -, sized, hasT⟩
  rw [Ledger.think, Mind.sumT, Mind.next_say] at hasT
  replace u := u.trans v
  hp_use hp_add u.below u.sure
  rintro D ⟨o₅, _⟩ L₄ ⟨rfl, rfl, e₅, reads, -, -, shape, -, fill⟩
  have now {h} (p : L₄.path h) : L₄.mind.wholeSum (b₁.spelled.toList, b₁.parities) h = P h := allowed (u.after.allows _ _ _ (L₄.allows p)).1
  obtain ⟨hasD, v⟩ := fill (fun h l => digitOfReduced 3 128 (L₄.mind.wholeSum (b₁.spelled.toList, b₁.parities) h) (128 / c * l[0]! + l[1]!) l[2]!)
    fun h h' e _ => by simp only [now e.left, now e.right, settled h h' (u.after.le.same h h' e)]
  hp_step
  rw [show L₄.think _ = L₄.think (·.fill D fun h l => digitOfReduced 3 128 (L₄.mind.wholeSum (b₁.spelled.toList, b₁.parities) h) (128 / c * l[0]! + l[1]!) l[2]!) by
    simp only [Ledger.think, Mind.digitsT]]
  hp_use serves_commit.carries (v 0).below (v 0).sure 0
  rintro - ⟨o₆, s₆⟩ L₆ ⟨w, -, done⟩; hp_step
  refine hp_wp (wp_absorbE fun phi two value => ?_)
  hp_sure wp_testEnd (fineP w.below) ((SecretV.reads_of_id whole).part ..) reads (fun F m => (w.sure.spelled F m).1)
    (fun x m => ⟨(w.sure.parities x m).1, (w.sure.parities x m).2.2.2⟩) two rfl 0 0
  rintro - s₇ ⟨-, ⟨δ, gains⟩, -, honest⟩; hp_step
  have z := sure_gains w.below gains; have z := w.sure.goes z.1 z.2.1 z.2.2.1
  refine hp_mono (hp_releaseAll z.below z.sure rfl _ rfl) ?_
  rintro - _ L₆ ⟨rfl, o₈, rfl, e₈, y⟩; hp_step
  have late := (v 0).trans w; have all := g.trans (u.trans late)
  have empty : Binary.empty.V { b₁ with known := [], spelled := #[], parities := [], masks := [], held := [] } := by simp [Binary.empty.V, *]
  have fin := Sure.of_empty (Ω := Ω') (o := o₈) (s := s₇) (L := L₆) empty rfl rfl
  refine ⟨_, _, _, _, rfl, (all.toGoes.trans z).trans (y.toGoes.trans (Sure.changes y.below fin.1 (fun _ _ m => ⟨m, rfl⟩) rfl)),
    ⟨empty, rfl, rfl, by dsimp only at *; rw [e₈, done.quiet.2.2.1, e₅, e₄, e₃, e₁], kept⟩, fun h D' μ a valid _ r x => ⟨(y.keeps h D' μ a valid).1 r ?_, fin.2 h μ⟩⟩
  obtain ⟨holds, worth, bits⟩ := all.owes a valid r x
  have a₄ := (late.after.allows h D' μ a).1; have same := allowed (u.after.allows h D' μ a₄).1
  have : δ μ = 0 := add_eq_left.1 ((gains.worth μ).symm.trans (honest μ ⟨⟨fun F m card hc j hj k hk => ?_, fun x m card hc j hj k hk => ?_⟩, ?_,
    fun k hk j hj => ?_, fun card hc j hj k hk => ?_⟩))
  · exact (holds_gains (w.below.fine h D' μ a).1 gains).2 (by rwa [this, add_zero])
  · obtain ⟨⟨n, shape⟩, _, d, -⟩ := w.sure.spelt _ (List.mem_map_of_mem m)
    rw [Spelled.V.count, shape] at hj; rw [d h D' μ a _ (shape ▸ .cons hc (.cons hj (.cons hk .nil)))]; exact bitsOfE_bit ..
  · have := bits.1 x m (128 / c * card + j) (by have := Nat.div_mul_cancel dvd; nlinarith)
    rwa [SecretV.numbered, Nat.mul_add_mod, Nat.mod_eq_of_lt hj, Nat.mul_add_div hj.pos, Nat.div_eq_of_lt hj, add_zero, ← Nat.lt_one_iff.1 hk] at this
  · rw [value, zero_add, spelledSum, elements_sum]
    rw [worthAt, Binary.V.worth, List.isEmpty_iff.1 terms, List.isEmpty_iff.1 roots] at worth
    exact (CharTwo.add_eq_zero.1 (by simpa only [termsWorth, List.map_nil, List.sum_nil, add_zero, onBits, Spelled.V.worth,
      Spelled.V.under, Spelled.V.element, Spelled.V.count, Spelled.V.weight] using worth)).symm
  · have := hasT h D' μ a₄ [128 * k + j] (sized ▸ .cons (by omega) .nil)
    rw [same]; simp only [List.getElem!_cons_zero, show (128 * k + j) / 128 = k by omega, show (128 * k + j) % 128 = j by omega] at this
    simpa [SecretV.at, Secret.part.V, Secret.view.V, sized, digits.V] using this
  · rw [same, ← now a₄.path]; exact hasD h D' μ (w.after.allows h D' μ a).1 _ (shape ▸ .cons hc (.cons hj (.cons hk .nil)))
end Readable.Direct
