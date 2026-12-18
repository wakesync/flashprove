-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The honest prover commits words. -/
import Direct.HonestCommit
import Direct.SheetWords
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical
attribute [-instance] Readable.Direct.decoded
namespace Readable.Direct
open KL Finset
variable [Setting] {A : Aim} {o : Oracles.V} {s : State} {L : Ledger}
local notation "c" => cardCount
theorem scanl_apart {α} (g : α → ℕ) : ∀ (l : List α) n, let z := l.zip (l.scanl (· + g ·) n); (∀ q ∈ z, n ≤ q.2) ∧ z.Pairwise fun a b => a.2 + g a.1 ≤ b.2
  | [], _ => ⟨nofun, .nil⟩
  | a :: l, n => by
    obtain ⟨u, v⟩ := scanl_apart g l (n + g a)
    rw [List.scanl_cons, List.zip_cons_cons]
    exact ⟨List.forall_mem_cons.2 ⟨le_rfl, fun q m => (Nat.le_add_right ..).trans (u q m)⟩, .cons u v⟩
theorem Mind.writeAll (v : Words → Hid → Values) : ∀ (all : List Words) (m : Mind), (all.map (·.key)).Nodup →
    let M := all.foldl (fun m' w => m'.write (v w) w.key ⊤) m
    (∀ name, name ≠ "secret" → name ≠ "written" → M.get name = m.get name) ∧ (∀ k l, M.written k l ↔ m.written k l ∨ k ∈ all.map (·.key)) ∧
    (∀ k ∉ all.map (·.key), M.secret k = m.secret k) ∧ ∀ w ∈ all, (∀ l, ¬m.written w.key l) → M.secret w.key = v w
  | [], _, _ => ⟨fun _ _ _ => rfl, by simp, fun _ _ => rfl, nofun⟩
  | w :: all, m, apart => by
    obtain ⟨new, apart⟩ := List.nodup_cons.1 apart
    obtain ⟨a, b, d, e⟩ := writeAll v all (m.write (v w) w.key ⊤) apart
    refine ⟨fun n x y => (a n x y).trans (get_write x y), fun k l => (b k l).trans (by simp [written_write, or_assoc]),
      fun k n => (d k (List.not_mem_of_not_mem_cons n)).trans (funext₂ fun h l => (secret_write h).trans (if_neg fun u => n (List.mem_cons.2 (.inl u.1)))),
      List.forall_mem_cons.2 ⟨fun n => (d _ new).trans (funext₂ fun h l => (secret_write h).trans (if_pos ⟨rfl, trivial, n l⟩)),
        fun z u n => e z u fun l x => (written_write.1 x).elim (n l) fun x => new (List.mem_map.2 ⟨z, u, x.1⟩)⟩⟩
theorem wordRows_at {Z : List ((ℕ × ℕ) × ℕ)} {code : Readable.Code} {rows j card p e places width first : ℕ} {m : Mind} (h)
    (apart : Z.Pairwise fun a b => a.2 + ceilDiv a.1.1 rows * a.1.2 ≤ b.2) (at' : Z[j]? = some ((places, width), first))
    (a : card < c) (b : 0 < ceilDiv places rows) (d : e < width) : let run := ceilDiv places rows
    (m.wordRows Z code rows).next h [code.randomness + (c * (first + width * (p % run) + e) + card), p / run] =
      if p < places then m.operand j 0 h [card, p, e] else 0 := by
  intro run; obtain ⟨lt, is⟩ := List.getElem?_eq_some_iff.1 at'
  have := Nat.mod_lt p b
  have low : width * (p % run) + e < run * width := by nlinarith
  simp only [Mind.wordRows, Mind.next_say, List.getElem!_cons_zero, List.getElem!_cons_succ, Nat.add_sub_cancel_left,
    Nat.mul_add_div (Nat.zero_lt_of_lt a), Nat.div_eq_of_lt a, Nat.mul_add_mod, Nat.mod_eq_of_lt a, add_zero]
  rw [sum_eq_single_of_mem j (mem_range.2 lt) fun i u ne => if_neg fun v => ?_, getElem!_pos Z j lt, is]
  · simp [add_assoc, Nat.mul_add_div (Nat.zero_lt_of_lt d), Nat.div_eq_of_lt d, Nat.mod_eq_of_lt d, low, run, Nat.div_add_mod]
  · have u := mem_range.1 u; rw [getElem!_pos Z i u] at v; obtain ⟨v, v', -⟩ := v
    rcases Nat.lt_or_gt_of_ne ne with k | k
    · have := List.pairwise_iff_getElem.1 apart _ _ u lt k; rw [is] at this; exact (v'.trans_le this).not_ge (by dsimp only; omega)
    · have := List.pairwise_iff_getElem.1 apart _ _ lt u k; rw [is] at this; exact (this.trans v).not_gt ((Nat.add_assoc ..).trans_lt (Nat.add_lt_add_left low _))
/-- Array j is the register operand j 0, on (card, place, word). -/
theorem serves_commitWords {name} {arrays : List (ℕ × ℕ)}
    (settled : ∀ j < arrays.length, ∀ l, InBox l [c, arrays[j]!.1, arrays[j]!.2] → L.Settled (L.mind.operand j 0 · l)) :
    Serves A (commitWords.V name arrays) o s L 0 0 fun all o' s' L' => o' = { o with words := o'.words, openWords := o'.openWords } ∧ Gentle o s L o' s' L' ∧
      all.map (fun w => (w.places, w.width)) = arrays ∧ ∀ j : ℕ, ∀ w ∈ all[j]?, Even w.key ∧ s'.Fixed w.key ∧ w.places ≤ w.rows * w.run ∧
        (∀ l, L'.mind.written w.key l) ∧ ∀ h, ∀ card < c, ∀ p < w.rows * w.run, ∀ e < w.width,
          L'.mind.secret w.key h [card, p, e] = if p < w.places then L.mind.operand j 0 h [card, p, e] else 0 := serves_of fun h => by
  let _ := A.judge; obtain ⟨D₀, μ₀, h₀⟩ := h.shape; have pos := h₀.state.2.1
  unfold commitWords.V
  hp_sure wp_chooseCode h₀.state.1; rintro ⟨code, rows⟩ t ⟨g, two, points, length, -⟩; hp_step
  dsimp only at length two
  set Z := arrays.zip (arrays.scanl (fun n a => n + ceilDiv a.1 rows * a.2) 0); set L₁ := L.think (Mind.wordRows Z code rows)
  have get name (a : name ≠ "next") : L₁.mind.get name = L.mind.get name := Mind.get_set_ne a
  have g₁ : L.Grown L₁ := (sure_think h fun n m => get n (by rintro rfl; simp at m)).2.1
  have load : L₁.Settled L₁.mind.next := fun u w e => by
    rw [show L₁.mind.next = _ from Mind.next_say]
    refine funext fun l => sum_congr rfl fun j m => ?_
    have m : j < arrays.length := by simpa [Z] using m
    have is : Z[j]!.1 = arrays[j]! := by simp [Z, m]
    generalize Z[j]! = q at is ⊢
    refine if_ctx_congr .rfl (fun k => settled j m _ (.cons (Nat.mod_lt _ pos) (.cons (is ▸ k.2.2) (.cons (is ▸ Nat.mod_lt _ (Nat.pos_of_ne_zero fun z => ?_)) .nil)))
      u w (g₁.le.same u w e)) fun _ => rfl
    rw [z] at k; omega
  refine hp_mono (hp_commitOracle g₁.self load.but g.fine) ?_
  rintro x t' L₂ ⟨g', rfl, rfl, e, fine⟩
  hp_sure wp_newWords g'.fine; rintro all ⟨o', s'⟩ ⟨n, is, each⟩; hp_step
  have G := (g.trans g').congr (δ' := 0) (by simp); have G' := G.trans n.gains.1; have g₂ := g₁.trans e.grown
  have get₂ name (a : name ≠ "rows") (b : name ≠ "next") := (e.registers name a).trans (get name b)
  have h₂ : o.Sure t' L₂ := g₂.still (sure_gains h G).1 (get₂ _ (by decide) (by decide)) (get₂ _ (by decide) (by decide)) fun _ _ _ u => .inl (e.barred ▸ u :)
  obtain ⟨a1, a2, a3, a4⟩ := Mind.writeAll (fun w h l => L₂.mind.rows x.word.id h
    [x.code.randomness + c * (w.first + w.width * (l[1]! % w.run) + l[2]!) + l[0]!, l[1]! / w.run]) all L₂.mind n.keys.1
  set L₃ := L₂.think (Mind.words x all)
  have old {k} (u : k < 2 * t'.count) : k ∉ all.map (·.key) := fun m => let ⟨w, m, e⟩ := List.mem_map.1 m; u.not_ge (e ▸ (n.keys.2 w m).2.1)
  have rows : L₃.mind.rows = L₂.mind.rows := a1 _ (by decide) (by decide)
  have g₃ : L₂.Grown L₃ := ⟨Ledger.le_think _, h₂.calm.think _, h₂.some, fun k l u => ⟨(a2 k l).2 (.inl u), fun h => congrFun₂ (a3 k (old (h₂.written k l u).2)) h l⟩,
    fun _ _ => congrFun rows _, rows ▸ h₂.rows, fun k l u h => have u := not_or.1 (mt (a2 k l).2 u); (congrFun₂ (a3 k u.2) h l).trans (h₂.blank k l u.1 h)⟩
  have written w (m : w ∈ all) l : L₃.mind.written w.key l := (a2 _ l).2 (.inr (List.mem_map_of_mem m))
  have secret w (m : w ∈ all) := a4 w m fun l u => (h₂.written _ l u).2.not_ge (n.keys.2 w m).2.1
  have inside w (m : w ∈ all) : c * (w.first + w.width * w.run) ≤ x.code.length := by
    have := scanl_le (fun a : ℕ × ℕ => ceilDiv a.1 x.rows * a.2) arrays 0 _ (is ▸ List.mem_map_of_mem m : _ ∈ Z)
    rw [length, (each w m).2, mul_comm w.width]; exact Nat.mul_le_mul_left _ (by simpa using this)
  have step g (D : Decoding) μ (a : L₃.Allows g D μ) := n.fine (h₂.fine _ _ _ (g₃.allows a)).1 (fun _ _ => rfl)
    ⟨(fine _ _ _ (g₃.allows a)).1, length ▸ Dvd.intro _ rfl, points⟩ fun w m => ⟨(each w m).1, funext fun l => (a.secret _ l (written w m l)).trans
      ((congrFun₂ (secret w m) g l).trans (congrFun ((g₃.allows a).rows x (.inl (Option.isSome_of_mem e.word))).symm _)), inside w m⟩
  have named y (m : y ∈ o.sheets) := old ((fine_gains h₀ G).1.sheets.1 y m).all.2.2.2
  obtain ⟨h', -⟩ := sure_gains h₂ n.gains.1
  have h₃ : o.Sure s' L₃ := g₃.sure h' _ (fun _ _ _ a => h'.fine _ _ _ (g₃.allows a)) (fun k l u => ((a2 k l).1 u).elim (h'.written k l) fun m =>
      let ⟨w, m, e⟩ := List.mem_map.1 m; e ▸ (n.keys.2 w m).imp_right (·.2)) (fun _ => id) (fun _ _ _ => .inl) (fun i y m => (h'.sheets i y m).imp_right fun a =>
      have u := named y (Array.mem_of_getElem? m); g₃.sheet a .rfl fun k => ⟨(a3 _ u).symm ▸ a.settled.mono g₃.le fun _ => id,
        fun l w => (a.pending k).2 l (((a2 _ l).1 w).resolve_right u)⟩) le_rfl fun _ _ y m => ⟨y, m, fun _ => id⟩
  have known : L₃.Known x := g₃.keeps ⟨e.rows, e.knows, (e.grown.rows _ _ e.word).1 ▸ .rows e.word (load.mono e.grown.le) (Nat.pos_of_ne_zero e.rows)⟩
  have registers name (u : name ∉ ["next", "secret", "written", "rows"]) : L₃.mind.get name = L.mind.get name := by
    simp only [List.mem_cons, not_or] at u; exact (a1 _ u.2.1 u.2.2.1).trans (get₂ _ u.2.2.2.1 u.1)
  obtain ⟨-, b2, -, b4⟩ := sure_gains h G'
  have after := after_trans b2 ((g₂.trans g₃).after (fun n u => registers n (by simp at u ⊢; tauto)) e.own)
  obtain ⟨_, p⟩ := h₃.some; have fixed := (step _ _ _ (L₃.allows p)).2.2.1
  obtain rfl : o' = _ := n.state
  refine ⟨⟨{ h₃ with
      fine g D μ a := ⟨(step g D μ a).2.1, have r := (h₃.fine g D μ a).2; { r with answered := ⟨r.answered.1,
        List.forall_mem_append.2 ⟨r.answered.2.1, List.forall_mem_singleton.2 (fine _ _ _ (g₃.allows a)).2⟩, r.answered.2.2⟩ }⟩
      opening := ⟨fun z u => (em (z = x)).elim (· ▸ known) fun ne => h₃.opening.1 z (by simpa [ne] using u), h₃.opening.2⟩
      words w u := (em (w ∈ all)).elim (written w) fun ne => h₃.words w (by simpa [ne] using u) },
    { after with allows g D μ a := (after.allows g D μ a).imp_right fun l => { l with } }, fun i y m _ m' => ?_, fun g D μ a _ r v => ?_⟩,
    rfl, ⟨fun z u => b4 z (u.imp_left (congrFun e.barred _).mp), G'.pending ▸ fun _ => id, registers _ (by simp)⟩, ?_, fun j w m => ?_⟩
  · cases m.symm.trans m'
    refine ⟨fun _ _ _ _ u card i a b w => u card i a b ?_, rfl, fun _ _ _ => (congrFun e.barred _).mp⟩
    rw [Mind.written, ← get₂ _ (by decide) (by decide)]; exact ((a2 _ _).1 w).resolve_right (named y (Array.mem_of_getElem? m))
  · exact ((step g D μ a).2.2.2 _).2 ((holds_gains (h.fine _ _ _ (after.allows g D μ a).1).1 G).2 (by simpa using v))
  · simpa [List.map_fst_zip, Function.comp_def, Z] using congrArg (List.map Prod.fst) is
  have u := List.mem_of_getElem? m; obtain ⟨e1, e2⟩ := each w u
  refine ⟨(n.keys.2 w u).1, fixed w u, ?_, written w u, fun g card a p b i d => (congrFun₂ (secret w u) g _).trans ?_⟩
  · rw [e1, e2, ceilDiv]
    have := Nat.div_add_mod (w.places + x.rows - 1) x.rows; have := Nat.mod_lt (w.places + x.rows - 1) (show 0 < x.rows by omega); omega
  have run : 0 < w.run := Nat.pos_of_ne_zero fun z => by rw [z] at b; omega
  have := Nat.mod_lt p run; have := inside w u
  have low : w.first + w.width * (p % w.run) + i + 1 ≤ w.first + w.width * w.run := by nlinarith
  rw [(e.grown.rows _ _ e.word).1, add_assoc]
  refine (Ledger.Entered.entry g (show c * (w.first + w.width * (p % w.run) + i) + card < _ by nlinarith) (Nat.div_lt_of_lt_mul (e1 ▸ mul_comm w.rows _ ▸ b))).trans ?_
  rw [e2] at run ⊢
  exact wordRows_at g (scanl_apart (fun a : ℕ × ℕ => ceilDiv a.1 x.rows * a.2) arrays 0).2 (by rw [← show _ = Z from is, List.getElem?_map, show all[j]? = _ from m]; rfl) a run d
end Readable.Direct
