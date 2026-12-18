-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The page Sheet: words. -/
import Direct.SheetFrame
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical
namespace Readable.Direct
open KL Finset
variable [Setting] {μ : Meanings} {o : Oracles.V} {s : State} {sheet : Sheet}
local notation "c" => cardCount
variable {α : Type} {w : Words}
theorem scanl_le (g : α → ℕ) : ∀ (l : List α) n, ∀ q ∈ l.zip (l.scanl (· + g ·) n), q.2 + g q.1 ≤ n + (l.map g).sum
  | [], _ => nofun
  | a :: l, n => by
    rw [List.scanl_cons, List.zip_cons_cons, List.forall_mem_cons, List.map_cons, List.sum_cons]
    exact ⟨by dsimp only; omega, fun q m => (scanl_le g l _ q m).trans (by omega)⟩
theorem sum_once [DecidableEq α] {l : List α} {a} (h : l.Nodup) (m : a ∈ l) (x : F) : (l.map fun b => if b = a then x else 0).sum = x := by
  rw [← List.sum_toFinset _ h]; simp [m]
theorem words_worth (g : Words → F) : (o.openWords.map fun q => (q.2.map g).sum).sum = ((o.openWords.flatMap (·.2)).map g).sum := by
  induction o.openWords <;> simp [*]
/-- Numbers and keys of new words. -/
structure Newly (o : Oracles.V) (s : State) (all : List Words) (o' : Oracles.V) (s' : State) : Prop where
  state : o' = { o with words := o.words ++ Array.replicate all.length (#[], false) }
  gains : Gains s s' 0 ∧ s.count ≤ s'.count
  numbers : all.map (·.number) = List.range' o.words.size all.length
  keys : (all.map (·.key)).Nodup ∧ ∀ w ∈ all, Even w.key ∧ 2 * s.count ≤ w.key ∧ w.key < 2 * s'.count
theorem wp_newWords [Judge] {l : List ((ℕ × ℕ) × ℕ)} {rows} (fine : s.Fine) : wp (l.mapM fun x => (do
      let n ← StateT.lift V.fresh
      StateT.modifyGet fun z => (⟨z.words.size, x.1.1, x.1.2, rows, ceilDiv x.1.1 rows, x.2, 2 * n⟩, { z with words := z.words.push (#[], false) }) :
      StateT Oracles.V V Words)) (o, s) fun all p => Newly o s all p.1 p.2 ∧ all.map (fun w => ((w.places, w.width), w.first)) = l ∧
        ∀ w ∈ all, w.rows = rows ∧ w.run = ceilDiv w.places rows := by
  refine wp_mapM (fun l all (p : Oracles.V × State) => Newly o s all p.1 p.2 ∧ all.map (fun w : Words => ((w.places, w.width), w.first)) = l ∧
    ∀ w ∈ all, w.rows = rows ∧ w.run = ceilDiv w.places rows) ⟨⟨by simp, ⟨.refl fine, le_rfl⟩, rfl, .nil, nofun⟩, rfl, nofun⟩ ?_
  rintro _ x _ all ⟨_, t⟩ - ⟨⟨rfl, ⟨g, le⟩, a, b, d⟩, rfl, e⟩
  refine wp_bind (wp_lift (wp_fresh fun n m => wp_modifyGet ⟨⟨by simp [Array.replicate_succ], ⟨(g.trans (g.fine.more (Nat.le_succ_of_le m))).congr (by simp), ?_⟩,
    by simp [a, List.range'_concat], ?_, List.forall_mem_append.2 ⟨fun w u => ?_, ?_⟩⟩, by simp, List.forall_mem_append.2 ⟨e, by simp⟩⟩))
  all_goals dsimp only at *
  · omega
  · simp only [List.map_append, List.nodup_append, b, List.forall_mem_map]; exact ⟨trivial, by simp, fun w u => by have := d w u; simp; omega⟩
  · exact (d w u).imp_right (.imp_right (by omega))
  · simp; omega
theorem Newly.fine [Decoding] {all o' s' μ'} {x : Oracle.V} (n : Newly o s all o' s') (h : o.Fine μ s) (old : ∀ k ∉ all.map (·.key), μ' k = μ k)
    (oracle : x.Fine ∧ c ∣ x.code.length ∧ (2 < x.code.points ↔ Setting.parameters.folds = 1))
    (new : ∀ w ∈ all, w.rows = x.rows ∧ μ' w.key = w.value x ∧ c * (w.first + w.width * w.run) ≤ x.code.length) :
    let o'' := { o' with openWords := o'.openWords ++ [(x, all)] }
    o.Later μ s μ' o'' s' ∧ o''.Fine μ' s' ∧ (∀ w ∈ all, s'.Fixed w.key) ∧ ∀ r, o''.Holds μ' s' r ↔ o.Holds μ s r := by
  obtain ⟨rfl, ⟨g, le⟩, numbers, -, keys⟩ := n
  have kept : Keeps μ s μ' s' := fun k u => ⟨g.keeps k u, old k (by simpa using fun w m e => by have := keys w m; have := u.1; omega)⟩
  obtain ⟨h', worth, owes⟩ := stable h g.fine g.pending le fun k _ u => (kept k u).2
  have fixed w (m : w ∈ all) : s'.Fixed w.key := ⟨(keys w m).2.2, fun u => by have := h.pending _ (g.pending ▸ u); have := keys w m; omega⟩
  have high w (m : w ∈ all) := List.mem_range'_1.1 (numbers ▸ List.mem_map_of_mem (f := Words.number) m)
  have low {i} (m : i < o.words.size) : (o.words ++ Array.replicate all.length (#[], false))[i]! = o.words[i]! := by simp [m, getElem!_def, Array.getElem?_append]
  have none w (m : w ∈ all) : (o.words ++ Array.replicate all.length (#[], false))[w.number]! = (#[], false) := by
    have := high w m; simp [getElem!_def, Array.getElem?_append, show ¬ w.number < o.words.size by omega, show w.number - o.words.size < all.length by omega]
  refine ⟨⟨kept, fun k u => old k (by simpa using fun w m (e : w.key = k) => Nat.not_odd_iff_even.2 (keys w m).1 (e ▸ u)), rfl, fun _ => rfl, fun _ y u => ⟨y, u, rfl, rfl, rfl⟩⟩,
    { h' with words := ⟨?_, List.forall_mem_append.2 ⟨fun q m => ?_, List.forall_mem_singleton.2 ⟨oracle.1, oracle.2.1, oracle.2.2, fun w m => ?_⟩⟩⟩ },
    fixed, fun r => and_congr ?_ (.trans owes_of owes)⟩
  · simp only [List.flatMap_append, List.nodup_append, h.words.1, List.flatMap_singleton, numbers, List.mem_flatMap, List.mem_map, true_and]
    refine ⟨List.nodup_range', ?_⟩; rintro _ ⟨q, m, w, u, rfl⟩ j v; have := ((h.words.2 q m).2.2.2 w u).1; have := List.mem_range'_1.1 v; omega
  · obtain ⟨a, b, d, e⟩ := h'.words.2 q m
    exact ⟨a, b, d, fun w u => ⟨by have := (e w u).1; simp; omega, by dsimp only; rw [low (e w u).1]; exact (e w u).2⟩⟩
  · exact ⟨by simpa using (high w m).2, (new w m).1, (keys w m).1, fixed w m, (new w m).2.1, (new w m).2.2, by dsimp only; rw [none w m]; simp⟩
  · rw [g.worth, h.state.1.worth kept, ← worth, Pi.zero_apply, add_zero]
    unfold Oracles.V.worth; dsimp only
    rw [List.map_append, List.sum_append, List.map_singleton, List.sum_singleton, List.sum_eq_zero (l := List.map _ all) (by simp +contextual [none]),
      add_zero, List.map_congr_left fun q m => congrArg _ (List.map_congr_left fun w u => by rw [low ((h.words.2 q m).2.2.2 w u).1])]
theorem commitWords_spec {name arrays} : Spec (commitWords.V name arrays) μ o s 0 0 fun all _ o' s' =>
    o' = { o with words := o'.words, openWords := o'.openWords } ∧ s'.pending = s.pending ∧
    all.map (fun w => (w.places, w.width)) = arrays ∧ ∀ w ∈ all, Even w.key ∧ s'.Fixed w.key ∧ w.places ≤ w.rows * w.run := by
  intro r h; unfold commitWords.V
  wp_use wp_chooseCode h.state.1; rintro ⟨code, rows⟩ t ⟨g, two, points, length, -⟩; wp_steps
  wp_use wp_commitOracle g.fine; rintro x t' ⟨g', fine, rfl, rfl⟩
  wp_use wp_newWords g'.fine; rintro all ⟨o', s'⟩ ⟨n, e, each⟩; wp_steps
  have G := g.trans g'
  obtain ⟨a, b, d, e'⟩ := n.fine (μ' := fun k => if m : ∃ w ∈ all, w.key = k then m.choose.value x else μ k) (fine_gains h G).1
    (fun k m => dif_neg (by simpa using m)) ⟨fine, length ▸ Dvd.intro _ rfl, points⟩ fun w m => ⟨(each w m).1, by
      have u : ∃ v ∈ all, v.key = w.key := ⟨w, m, rfl⟩
      simp only [dif_pos u, List.inj_on_of_nodup_map n.keys.1 u.choose_spec.1 m u.choose_spec.2], by
      have := scanl_le (fun a : ℕ × ℕ => ceilDiv a.1 x.rows * a.2) arrays 0 _ (e ▸ List.mem_map_of_mem m)
      rw [length, (each w m).2, mul_comm w.width]; exact Nat.mul_le_mul_left _ (by simpa using this)⟩
  refine ⟨_, later_trans (fine_gains h G).2 a, b, ⟨by rw [show o' = _ from n.state], n.gains.1.pending.trans G.pending, ?_, fun w m => ⟨(n.keys.2 w m).1, d w m, ?_⟩⟩,
    fun u => ⟨by simpa using (holds_gains h G).1 ((e' _).1 u), trivial⟩⟩
  · simpa [List.map_fst_zip, Function.comp_def] using congrArg (List.map Prod.fst) e
  · rw [(each w m).1, (each w m).2, ceilDiv]
    have := Nat.div_add_mod (w.places + x.rows - 1) x.rows; have := Nat.mod_lt (w.places + x.rows - 1) (show 0 < x.rows by dsimp only at two; omega); omega
variable [Judge]
theorem exact_claimWords {onPlace onWord : ArrV} {onCard : Option ArrV} (places : onPlace.shape.length = 2 → onPlace.shape[0]! = c)
    (cards : ∀ a ∈ onCard, a.shape = [c]) (words : onWord.shape.length = 1) : Exact (Words.claim.V w onPlace onCard onWord) o s
    (fun μ => ∑ card ∈ range c, ∑ p ∈ range onPlace.shape.getLast!, ∑ j ∈ range w.width,
      onPlace ([card].take (onPlace.shape.length - 1) ++ [p]) * onCard.elim 1 (· [card]) * onWord [j] * μ w.key [card, p, j])
    0 fun _ o' s' => s' = s ∧ s.Fixed w.key ∧ o' = { o with words := o'.words } := by
  intro _ _ _; unfold Words.claim.V; wp_steps; rename_i a b P sP hP W _ hW
  obtain ⟨-, room, width⟩ := of_decide_eq_true a; obtain ⟨opened, length⟩ := of_decide_eq_true b
  refine wp_mono (Q := fun C p => p = (o, s) ∧ ∀ card < c, Option.elim C 1 (· [card]) = onCard.elim 1 (· [card]))
    (wp_optionMapM (fun e => by simp [e]) fun a e => wp_lift (wp_define fun y _ u => ⟨rfl, fun card m => e ▸ u _ (by simp [cards a e, m])⟩)) ?_
  rintro C _ ⟨rfl, hC⟩; wp_steps; intro _ μ h
  have shape : P.shape = onPlace.shape.dropLast ++ [w.rows * w.run] ∧ ∀ card < c, ∀ p < w.rows * w.run, let i := [card].take (onPlace.shape.length - 1) ++ [p]
      P i = if p < onPlace.shape.getLast! then onPlace i else 0 := by
    obtain ⟨_ | ⟨m, _ | ⟨n, _ | _⟩⟩, e⟩ := onPlace <;> simp at length
    all_goals
      unfold Arr.padded.V at sP hP; simp at places
      split at sP <;> rename_i u <;> simp only [u, if_true, if_false] at hP <;> simp at u <;>
        exact ⟨by simp [sP, u], fun card a p b => (hP _ (by simp [*])).trans (by simp [*])⟩
  have len : P.shape.length = onPlace.shape.length := by simp [shape.1] at length ⊢; omega
  obtain ⟨q, m, u⟩ := List.any_eq_true.1 opened; replace u := of_decide_eq_true u
  have own := (h.words.2 q m).2.2.2 w u
  have get (f) i : (o.words.modify w.number f)[i]! = if i = w.number then f o.words[i]! else o.words[i]! := by
    split; · simp [*, own.1, Array.getElem_modify]
    · simp [getElem!_def, Array.getElem?_modify, Ne.symm ‹_›]
  refine ⟨later_of .refl, { h with words := ⟨h.words.1, fun q m => let ⟨a, b, d, e⟩ := h.words.2 q m; ⟨a, b, d, fun v u => ?_⟩⟩ },
    ⟨rfl, own.2.2.2.1, rfl⟩, fun r => and_congr ?_ owes_of⟩
  · obtain ⟨a, b, d, e, f, g, i⟩ := e v u
    refine ⟨by simpa using a, b, d, e, f, g, ?_⟩
    dsimp only; rw [get]; split; exacts [fun t n => (Array.mem_push.1 n).elim (i t) (by rintro rfl; exact len ▸ length), i]
  · have apart := h.words.1; rw [← List.map_flatMap] at apart
    have mem := List.mem_flatMap_of_mem (f := (·.2)) m u
    have one : WordTerm.V.worth μ ⟨P, W, C⟩ w = ∑ card ∈ range c, ∑ p ∈ range onPlace.shape.getLast!, ∑ j ∈ range w.width,
        onPlace ([card].take (onPlace.shape.length - 1) ++ [p]) * onCard.elim 1 (· [card]) * onWord [j] * μ w.key [card, p, j] := by
      refine sum_congr rfl fun card a => (sum_subset (range_mono room) fun p b d => ?_).symm.trans (sum_congr rfl fun p b => sum_congr rfl fun j d => ?_)
      · simp only [len, shape.2 card (mem_range.1 a) p (mem_range.1 b), if_neg (mt mem_range.2 d), zero_mul, sum_const_zero]
      · obtain ⟨n, e⟩ := List.length_eq_one_iff.1 words
        dsimp only
        rw [len, shape.2 card (mem_range.1 a) p ((mem_range.1 b).trans_le room), if_pos (mem_range.1 b), hC _ (mem_range.1 a),
          hW _ (by simpa [e, ← width, Arr.size.V] using d)]
    unfold Oracles.V.worth; dsimp only
    rw [words_worth, words_worth, List.map_congr_left (g := fun v : Words => (o.words[v.number]!.1.toList.map (·.worth μ v)).sum +
      if v = w then WordTerm.V.worth μ ⟨P, W, C⟩ w else 0) fun v n => ?_, List.sum_map_add, sum_once apart.of_map mem, one]
    · simp only [Pi.zero_apply]; constructor <;> intro e <;> linear_combination e
    · rw [get]; by_cases e : v = w
      · simp [e]
      · rw [if_neg e, if_neg fun x => e (List.inj_on_of_nodup_map apart n mem x), add_zero]
theorem exact_closeWords : Exact (Words.close.V w) o s 0 0 fun _ o' s' => s' = s ∧ o' = { o with words := o'.words } := by
  intro _ _ _; refine wp_modifyGet fun μ h => ?_
  have get (i : ℕ) : (o.words.modify w.number (·.1, true))[i]!.1 = o.words[i]!.1 := by
    simp only [getElem!_def, Array.getElem?_modify]; split_ifs <;> cases o.words[i]? <;> rfl
  exact ⟨later_of .refl, { h with words := by simpa only [get, Array.size_modify] using h.words }, ⟨rfl, rfl⟩,
    fun r => and_congr (by simp only [Oracles.V.worth, get]; rfl) owes_of⟩
end Readable.Direct
