-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The honest prover shows the last oracles. -/
import Direct.HonestShown
import Direct.HonestBits
import Direct.Conclude
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical
attribute [-instance] Readable.Direct.decoded
namespace Readable.Direct
open KL hiding State
open Finset Mind
variable [Setting] {A : Aim} {o o' : Oracles.V} {s s' : State} {L L' : Ledger} {r r' : Meanings → F}
local notation "c" => cardCount

/-- In right states the claim holds, with some meanings at odd keys. -/
def Paid (o : Oracles.V) (s : State) (L : Ledger) (r : Meanings → F) : Prop :=
  ∀ h, L.good h → ∃ μ : Meanings, ∀ (D : Decoding) μ', L.Allows h D μ' → (∀ k, Odd k → μ' k = μ k) → o.Holds μ' s (r μ')
theorem Paid.step (a : Paid o s L r) (l : o.After s L o' s' L')
    (k : ∀ h (D : Decoding) μ, L'.Allows h D μ → L'.valid h → o.Holds μ s (r μ) → o'.Holds μ s' (r' μ)) : Paid o' s' L' r' :=
  fun h g => (a h (l.le.good h g)).imp fun _ u D μ x y => k h D μ x g.2 (u D μ (l.allows h D μ x).1 y)
theorem Paid.some (a : Paid o s L r) (sure : o.Sure s L) {h} (g : L.good h) : ∃ μ, L.Allows h (L.decoding h) μ ∧ @Oracles.V.Holds _ μ (L.decoding h) o s (r μ) :=
  let ⟨μ, u⟩ := a h g
  have x : L.Allows h (L.decoding h) fun k => if Odd k then μ k else L.mind.meanings h k := { L.allows g.1 with
    secret k l m := by rw [if_neg (Nat.not_odd_iff_even.2 (sure.written k l m).1)]; rfl }
  ⟨_, x, u _ _ x fun _ k => if_pos k⟩
theorem hp_weighAll {last : List Sheet} (sure : o.Sure s L) (paid : Paid o s L 0) (empty : Oracles.empty.V o) :
    hp A (last.mapM (Sheet.weights.V ·)) (o, s) L fun W p L' => let ys := last.map (p.1.sheets[·.number]!)
      p.1.Sure p.2 L' ∧ o.After s L p.1 p.2 L' ∧ Oracles.empty.V p.1 ∧ W.length = last.length ∧ (∀ x ∈ last, x.number < p.1.sheets.size) ∧
      (∀ y ∈ ys, p.2.Fixed y.all.key) ∧ Paid p.1 p.2 L' fun μ => (ys.zipWith (weighedSheet μ) W).sum := by
  let _ := A.judge
  refine hp_mapM (fun (l : List Sheet) W (p : Oracles.V × State) (L' : Ledger) => let ys := l.map (p.1.sheets[·.number]!)
    p.1.Sure p.2 L' ∧ o.After s L p.1 p.2 L' ∧ Oracles.empty.V p.1 ∧ W.length = l.length ∧ (∀ x ∈ l, x.number < p.1.sheets.size) ∧
      (∀ y ∈ ys, p.2.Fixed y.all.key) ∧ Paid p.1 p.2 L' fun μ => (ys.zipWith (weighedSheet μ) W).sum) ⟨sure, after_refl.1, empty, rfl, nofun, nofun, paid⟩ ?_
  rintro done x - W ⟨o₁, s₁⟩ L₁ - ⟨sure, after, empty, len, inside, fixed, paid⟩
  refine hp_mono (hp_weights sure) ?_
  rintro w ⟨o₂, s₂⟩ L₂ ⟨m, -, sure', after', -, -, -, fix, -, -, e, k⟩
  dsimp only at *
  have same (i : ℕ) : undealt o₂.sheets[i]! = undealt o₁.sheets[i]! := by
    rw [e]; simp only [getElem!_def, Array.getElem?_modify]
    split_ifs <;> cases o₁.sheets[i]? <;> rfl
  have keys (i : ℕ) : o₂.sheets[i]!.all.key = o₁.sheets[i]!.all.key := congrArg (·.all.key) (same i)
  have worth μ (i : ℕ) : weighedSheet μ o₂.sheets[i]! = weighedSheet μ o₁.sheets[i]! := (congrArg (weighedSheet μ) (same i) :)
  refine ⟨sure', after_trans after after', e ▸ empty, by simp [len], ?_, ?_, paid.step after' fun h D μ a _ u => ?_⟩
  · rw [e, Array.size_modify]; exact List.forall_mem_append.2 ⟨inside, List.forall_mem_singleton.2 (Array.getElem?_eq_some_iff.1 m).1⟩
  · simp only [List.map_append, List.forall_mem_append, List.forall_mem_map, List.map_cons, List.map_nil, List.forall_mem_singleton, keys] at fixed ⊢
    exact ⟨fun y m => after'.fixed _ (fixed y m), after'.fixed _ fix⟩
  · have := k h D μ a _ u
    simp only [List.zipWith_map_left, worth] at this ⊢
    rw [List.zipWith_append len.symm]; simpa [weighedSheet] using this
/-- The ledger's rows of an oracle. -/
structure BackedRows (L : Ledger) (x : Oracle.V) (w : Rows) : Prop where
  (word : w ∈ L.words x.word.id) (own : x.word.id ≠ indexWord) (code : x.code.decoded.johnson)
  fit : x.word.n = w.n ∧ x.word.rows = w.rows ∧ x.code.n = w.n ∧ x.code.randomness + x.code.length = w.length ∧ w.narrow = false
theorem hp_openSealed {all : List Oracle.V} {w : Oracle.V → Rows} (calm : L.Calm) (h : ∀ x ∈ all, BackedRows L x (w x)) :
    hp A (openSealed.V all) s L fun columns _ L' => L.Ending L' ∧ columns.length = all.length ∧ ∀ i < all.length, ∃ place,
      Marks all[i]! columns[i]!.1 place ∧ SealedAt L' (w all[i]!) columns[i]!.2 all[i]!.code.t 0 (domLeaf Setting.ground [place ·]) := by
  let _ := A.judge
  refine hp_bind (hp_of (wp_positionsOf_all fun x m => (h x m).code) fun Ms s ⟨_, len, place, marks, _⟩ => ?_)
  refine hp_mono (hp_mapM (fun l bs _ (L' : Ledger) => (L ≤ L' ∧ L'.Calm ∧ L'.own = L.own) ∧ List.Forall₂ (fun (a : Oracle.V × LeafV) (b : LeafV × SealedV) =>
    b.1 = a.2 ∧ ∀ place, Marks a.1 a.2 place → SealedAt L' (w a.1) b.2 a.1.code.t 0 (domLeaf Setting.ground [place ·])) l bs) ⟨⟨le_rfl, calm, rfl⟩, .nil⟩ ?_) ?_
  · rintro done ⟨x, M⟩ _ bs s L₁ cut ⟨⟨le, calm, own⟩, old⟩
    have b := h x (List.of_mem_zip (cut ▸ by simp : (x, M) ∈ all.zip Ms)).1
    obtain ⟨n, rows, n', -, plain⟩ := b.fit
    refine hp_bind (hp_queryAs calm.going b.own (le.words _ _ b.word) ⟨n, rows⟩ (.inl rfl) fun t y hM hy new => hp_pure
      ⟨⟨le.trans (Ledger.le_seal new ..), calm.seal new .., own⟩, List.rel_append (old.imp fun _ _ u => ⟨u.1, fun p v => (u.2 p v).mono (Ledger.le_seal new ..)⟩)
        (.cons ⟨rfl, fun place marks => ?_⟩ .nil)⟩)
    obtain rfl : x.code.t = t := (List.cons.inj (marks.1.symm.trans hM)).1
    refine ⟨rows ▸ hy, _, Function.update_self .., fun l => rows ▸ id, fun g j hj row hr => ?_⟩
    rw [← Rows.word_at plain g _ (n' ▸ (marks.2 j hj).1) hr, ← marks.columns (f := (w x).word g _) hj hr, n', ← n, ← rows]
  · rintro bs _ L' ⟨⟨le, calm, own⟩, rel⟩
    have l : bs.length = all.length := by simpa [len] using rel.length_eq.symm
    refine ⟨⟨le, calm.closed, own⟩, l, fun i hi => ⟨place i, ?_⟩⟩
    have := (List.forall₂_iff_get.1 rel).2 i (by simpa [len] using hi) (l ▸ hi)
    have m := marks i hi
    simp only [List.get_eq_getElem, List.getElem_zip] at this
    rw [getElem!_pos all i hi, getElem!_pos bs i (l ▸ hi), this.1]
    rw [getElem!_pos all i hi, getElem!_pos Ms i (len ▸ hi)] at m
    exact ⟨m, this.2 _ m⟩
instance : Inhabited Rows := ⟨⟨⟨0, 0, 0, 0, (0, 0)⟩, 0, 0, 0, false, 0⟩⟩
/-- What is known of a last sheet once all masks of sheets are given up. -/
theorem last_sheet (sure : o.Sure s L) {i : ℕ} {y} (m : y ∈ o.sheets[i]?) (fixed : s.Fixed y.all.key) (last : y.last) :
    let w := (L.words y.oracle.word.id).get!; let L' := L.bar (Ledger.under Even)
    BackedRows L' y.oracle w ∧ LastRows L' w (y.all.key + 1) ∧ SealedAt L' w y.answers 2 y.oracle.code.padStart (y.oracle.points [·]) ∧
      L.mind.rows y.oracle.word.id = w.value ∧ (∀ j, ¬L'.barred (maskCell false (y.all.key + 1) j)) ∧
      ∀ h μ, L.Allows h (L.decoding h) μ → ∀ W, weighedSheet μ y W = weighedRows y.oracle W (w.value h) 0 := by
  have mem := Array.mem_of_getElem? m
  obtain ⟨D, μ, fine⟩ := sure.shape
  have f := fine.sheets.1 y mem
  obtain ⟨ok, -, -, sizes⟩ := f.committed fixed
  have a := (sure.sheets i y m).2
  obtain ⟨-, own, knows, more⟩ := a.fixed fixed
  rw [Ledger.Knows, if_neg own] at knows
  obtain ⟨w, hw, n, rows, len, skip, points, plain, uniform, -⟩ := knows
  obtain ⟨-, more⟩ := more w hw
  simp only [SheetState.V.answered, last, if_true] at ok sizes more uniform
  obtain ⟨sealed, small, load⟩ := more
  obtain ⟨value, id⟩ := sure.rows _ w hw
  have even : Even y.all.key := f.all.2.2.1
  have settled := sure.calm.settle (a.settled.mono le_rfl (K' := Even) fun k u =>
    (List.mem_cons.1 u).elim (· ▸ even) fun u => let ⟨q, v, e⟩ := List.mem_map.1 u; e ▸ (f.dealt q v).2.2.2.1)
  rw [Option.mem_def.1 hw, Option.get!_some]
  refine ⟨⟨hw, own, ok.code.1, ok.word.1.trans n.symm, ok.word.2.1.trans rows.symm, n.symm, len.symm, plain⟩,
    ⟨id ▸ hw, ⟨uniform, plain, rows ▸ sizes.2.1, fine.state.2.1, len ▸ (CodesKit.exact_iff.1 (CodesKit.johnson_iff.1 ok.code.1).1).1, small, by have := a.key; omega⟩,
      fun e row u h h' same => by simp only [load, if_pos u, settled h h' same], fun h e row u v => by rw [load, if_neg u.not_gt, if_pos v]⟩,
    ⟨rows ▸ sizes.2.2 ▸ ok.word.2.2, _, sealed, fun _ => _root_.id, fun h j u row v => skip ▸ Rows.answers_last plain h _ (points ▸ sizes.2.2 ▸ u) v⟩,
    value, fun j u => Nat.even_add_one.1 (u.elim (sure.barred _ _ _ · |>.1) fun ⟨_, _, _, e, v⟩ => (maskCell_inj v).2.1 ▸ e) even, fun h μ x W => ?_⟩
  letI := L.decoding h
  have := (((sure.fine h _ μ x).1.sheets.1 y mem).committed fixed).2.2.1
  rw [weighedSheet, weighedRows, sizes.1]
  refine sum_congr rfl fun _ a => sum_congr rfl fun _ b => ?_
  simp [this, SheetState.V.value, SheetState.V.answered, last, mem_range.1 a, mem_range.1 b, ← value]; exact .inl rfl
theorem worth_of_empty [Decoding] {μ} (empty : Oracles.empty.V o) : o.worth μ = 0 := by
  simp only [Oracles.empty.V, decide_eq_true_eq, List.isEmpty_iff, List.append_eq_nil_iff, Array.all_eq_true', Option.isNone_iff_eq_none] at empty
  obtain ⟨-, a, -, ⟨⟨b, -⟩, -⟩, g, t, -, stack⟩ := empty
  rw [Oracles.V.worth, List.sum_eq_zero (l := o.stack.toList.map _) (List.forall_mem_map.2 fun z m => by simp [Stack.V.worth, stack z (Array.mem_def.2 m)])]
  simp [a, b, g, t]
theorem zipWith_congr {α β γ} {f g : α → β → γ} {l : List α} {l'} (h : ∀ a ∈ l, ∀ b, f a b = g a b) : l.zipWith f l' = l.zipWith g l' :=
  List.ext_getElem (by simp) fun _ _ _ => by simp [h]
theorem hp_conclude {last} (sure : o.Sure s L) (paid : Paid o s L 0) (empty : Oracles.empty.V o) :
    hp A (conclude.V last) (o, s) L fun _ _ => L.Ending := by
  let _ := A.judge
  unfold conclude.V
  hp_use hp_weighAll sure paid empty
  rintro W ⟨o, s⟩ L₁ ⟨sure, after, empty, len, inside, fixed, paid⟩
  refine hp_bind (hp_wp (wp_states (·.oracle) (fun _ _ q => wp_bind (wp_sheet (wp_pure q))) (hp_bind (hp_wp (wp_states id (fun _ _ => wp_sheet) ?_)))))
  dsimp only at sure after empty inside fixed paid
  refine hp_bind (hp_lift (hp_wp (wp_require fun all => hp_bind (hp_lift (hp_wp (wp_absorb fun known _ hk => hp_bind (hp_lift (hp_wp (wp_noTermsLeft fun none => ?_)))))))))
  obtain ⟨all, apart⟩ := of_decide_eq_true all
  have keys : ((last.map (o.sheets[·.number]!)).map (·.all.key)).Nodup := by
    obtain ⟨_, _, fine⟩ := sure.shape
    have := (fine.apart.sublist (List.map_eq_flatMap ▸ List.Sublist.flatMap_right _ fun y _ => by simp) : (o.sheets.toList.map (·.all.key)).Nodup)
    rw [List.map_map]
    refine (List.pairwise_map.1 apart).imp_of_mem (fun a b ne e => ne ?_) |> List.pairwise_map.2
    exact (this.getElem_inj_iff (hi := by simpa using inside _ a) (hj := by simpa using inside _ b)).1 (by simpa [inside _ a, inside _ b] using e)
  have good := fun y (m : y ∈ last.map (o.sheets[·.number]!)) => let ⟨x, u, e⟩ := List.mem_map.1 m
    last_sheet sure (i := x.number) (by simp [← e, inside x u]) (fixed y m) (List.all_eq_true.1 all y (by rwa [List.map_id]))
  generalize hy : last.map (o.sheets[·.number]!) = ys at *
  let w (x : Oracle.V) := (L₁.words x.word.id).get!
  refine hp_bar (Ledger.under Even) (hp_bind (hp_lift (hp_ghost (hp_bind (hp_lift (hp_solved sure.calm.going fun masked hm new => ?_))))))
  have calm := ((sure.calm.bar (Ledger.under Even)).think _).seal new
  have le a b := (Ledger.le_think _).trans (Ledger.le_seal new a b)
  generalize h₂ : Ledger.seal _ masked.id _ _ = L₂
  replace calm : L₂.Calm := h₂ ▸ calm ..
  replace le : L₁.bar (Ledger.under Even) ≤ L₂ := h₂ ▸ le ..
  have total : ∃ q ∈ L₂.sealed masked.id, q.2 = (¬In · [1]) ∧ ∀ h, ∀ f < 2,
      q.1 h [f] = (ys.zipWith (fun y W => weighedRows y.oracle W ((w y.oracle).value h) (c * (1 + f))) W).sum :=
    h₂ ▸ ⟨_, Function.update_self .., rfl, fun h f hf => (clip_in _ (.cons (Nat.le_of_lt_succ hf) .nil)).trans (by
      rw [Ledger.think, maskedTotals, next_say, List.zipWith_map_left]
      exact congrArg _ (zipWith_congr fun y m W => by rw [← (good y m).2.2.2.1]; rfl))⟩
  have barred : L₂.barred = (L₁.bar (Ledger.under Even)).barred := h₂ ▸ rfl
  have rows : L₂.mind.rows = L₁.mind.rows := h₂ ▸ get_set_ne (by decide)
  refine hp_bind (hp_lift (hp_wp (wp_coins_all fun e _ _ _ _ => ?_)))
  rw [List.mapM_map]
  refine hp_then (hp_mapM (fun l vs (p : Oracles.V × State) (L₃ : Ledger) => o = p.1 ∧ L₂.Spent L₃ (∃ y ∈ l, ∃ i, · = maskCell false (y.all.key + 1) i) ∧
    L₃.mind.rows = L₁.mind.rows ∧ L₃.own = L₁.own ∧ List.Forall₂ (fun y (v : LeafV) => y ∈ ys ∧ ShowsRows L₃ (w y.oracle) e v) l vs)
    ⟨rfl, ⟨le_rfl, calm, fun _ => .inl⟩, rows, h₂ ▸ rfl, .nil⟩ ?_) ?_
  · rintro done y rest vs ⟨_, s₃⟩ L₃ cut ⟨rfl, spent, rows, own, old⟩
    have m : y ∈ ys := by simp [cut]
    obtain ⟨b, a, -, value, free, -⟩ := good y m
    have free i (u : L₃.barred (maskCell false (y.all.key + 1) i)) : False := by
      obtain u | ⟨y', m', j, u⟩ := spent.barred _ u; · exact free i (barred ▸ u)
      rw [cut, List.map_append, List.nodup_append] at keys
      exact keys.2.2 _ (List.mem_map_of_mem m') _ (.head _) (Nat.succ.inj (maskCell_inj u).2.1).symm
    rw [Function.comp, b.fit.2.2.2.1]
    refine hp_lifts (hp_mono (hp_shown spent.calm (a.mono (le.trans spent.le)) ((congrFun rows _).trans value) free) ?_)
    rintro v _ L₄ ⟨u, x, z, k⟩
    exact ⟨rfl, { spent.trans u with barred d t := by simpa [or_and_right, exists_or] using (spent.trans u).barred d t }, x.trans rows, z.trans own,
      List.rel_append (old.imp fun _ _ t => ⟨t.1, t.2.mono u.le⟩) (.cons ⟨m, k⟩ .nil)⟩
  rintro shown ⟨_, s₃⟩ L₃ ⟨rfl, spent, -, own, shows⟩
  replace le := le.trans spent.le
  refine hp_bind (hp_lift (hp_mono (hp_openSealed (w := w) spent.calm (List.forall_mem_map.2 fun y m =>
    { (good y m).1 with word := le.words _ _ (good y m).1.word })) ?_))
  rintro columns s₄ L₄ ⟨ending, hc, opened⟩
  have hs : shown.length = ys.length := shows.length_eq.symm
  have hl : last.length = ys.length := by simp [← hy]
  rw [List.length_map] at hc opened
  obtain ⟨q, hq, outside, total⟩ := total
  have first := (L₁.le_bar _).trans (le.trans ending.le)
  refine hp_bind (hp_lift (hp_wp (wp_define fun totals _ ht => hp_revealed (hp_reveal ending.closed ((spent.le.trans ending.le).sealed _ _ hq)
    (fun y z _ _ agree a b => funext fun l => (em _).elim (fun m => ?_) (agree l <| outside ▸ ·)) (fun h y g _ val l m => ?_) fun y => ?_))))
  · have := (a l m).trans (b l m).symm
    obtain _ | ⟨_, ⟨⟩⟩ := m; simpa using this
  · obtain _ | @⟨f, _, _, _, hf, ⟨⟩⟩ := m
    replace hf : f < 2 := Nat.lt_succ_of_le hf
    obtain ⟨μ, x, holds, -⟩ := paid.some sure (first.good h g)
    rw [s.worth_of_none none, @worth_of_empty _ _ (L₁.decoding h) _ empty, zipWith_congr fun y m => (good y m).2.2.2.2.2 h μ x] at holds
    simp only [onFirst, onNone, ht [f] (by simpa using hf), hk, val, total h f hf]
    rw [sum_zip (u' := fun y W => weighedRows y.oracle W ((w y.oracle).value h) (c * (1 + f)) + e f * weighedRows y.oracle W ((w y.oracle).value h) 0)
      (fun y W v k => ?_) shows, sum_zipWith]
    · linear_combination e f * holds
    simp only [weighedRows, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun _ a => sum_congr rfl fun _ b => ?_
    rw [k.2 h (ending.le.path g.1) _ (mem_range.1 a) f hf _ ((good y k.1).1.fit.2.2.2.1 ▸ Nat.add_lt_add_left (mem_range.1 b) _)]
    simp [Mind.shown]; ring
  refine hp_then (hp_for (fun _ (p : Oracles.V × State) (L₅ : Ledger) => o = p.1 ∧ L₄.Ending L₅) ⟨rfl, .reveal ⟨le_rfl, ending.closed, rfl⟩ ..⟩ ?_)
    fun _ _ _ ⟨_, a⟩ => hp_pure ⟨after.le.trans (first.trans a.le), a.closed, a.own.trans (ending.own.trans (own.trans after.own))⟩
  rintro done a rest ⟨_, s₅⟩ L₅ cut ⟨rfl, now⟩
  have hi : done.length < ys.length := by have := congrArg List.length cut; simp [hl, hs, hc] at this; omega
  obtain rfl : a = (last[done.length]!, ys[done.length]!.oracle, shown[done.length]!, columns[done.length]!) := by
    have := congrArg (·[done.length]?) cut; simpa [hi, hl, hs, hc, List.getElem?_eq_getElem, eq_comm] using this
  generalize done.length = i at hi ⊢
  have st : o.sheets[last[i]!.number]! = ys[i]! := by simp [← hy, hl ▸ hi]
  obtain ⟨place, marks, sealed⟩ := opened i hi
  rw [show (ys.map (·.oracle))[i]! = ys[i]!.oracle by simp [hi]] at marks sealed
  obtain ⟨m, v⟩ : ys[i]! ∈ ys ∧ ShowsRows L₃ (w ys[i]!.oracle) e shown[i]! := by
    simpa [hi, hs] using (List.forall₂_iff_get.1 shows).2 i hi (hs ▸ hi)
  obtain ⟨b, a, answers, -⟩ := good _ m
  have a := a.mono (le.trans ending.le)
  refine hp_bind (hp_bind (hp_lift (hp_wp (wp_coins_of fun _ _ => wp_strings_all fun _ pos => hp_pure
    (hp_bind (hp_bind (hp_lift (hp_wp (wp_coins_all fun _ _ _ _ _ => hp_pure ?_)))))))))
  refine hp_revealed (hp_mono (hp_gap (power := fun k j => ∑ y ∈ range ys[i]!.oracle.code.n, columns[i]!.1 [j, y] * domainV [y] ^ k) now a pos sealed
    (v.mono ending.le) (fun j hj i => ?_) fun y => ⟨rfl, fun _ _ _ => by rw [← b.fit.2.2.2.1]; rfl⟩) ?_)
  · simp only [(marks.2 j hj).2, sum_tied (marks.2 j hj).1]; rfl
  rintro _ _ L₆ ⟨rfl, now⟩
  refine hp_bind (hp_wp (wp_sheet ?_))
  rw [st]
  exact hp_revealed (hp_mono (hp_gap now a two_pos (answers.mono (le.trans ending.le)) (v.mono ending.le) (fun _ _ _ => rfl)
    fun y => ⟨rfl, fun _ _ _ => by rw [← b.fit.2.2.2.1]; rfl⟩) fun _ _ _ k => hp_pure ⟨rfl, rfl, k.2⟩)
end Readable.Direct
