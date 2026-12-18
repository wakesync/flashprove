-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/CardsMenu.lean: models of each family lie in one class. -/
import KL.CardsThinHide
import KL.MenuSame
namespace KL.Cards
open _root_.KL.Even Spec Ends Klv Bridge
variable (T : Papers) (laid : Bridge.Setup)
def blankAt [Menu.Depth] (D : Llama.Dial) (s : Menu.Shape) : Blank := Menu.blank (Menu.families D) s (Menu.more D) ++ ((Menu.lined D oneSlot).at (unshared T laid) T.terms.toManner).endsBlank
/-- Three at a time. -/
def threes {α : Type} (f : α → List String) : (l : List α) → List String
  | a :: b :: c :: l => beside (fun _ => f a) (fun _ => beside (fun _ => f b) fun _ => f c) ++ threes f l
  | [a, b] => beside (fun _ => f a) fun _ => f b
  | l => l.flatMap f
theorem threes_eq {α f} (l : List α) : threes f l = l.flatMap f := by fun_induction threes f l <;> simp [Bridge.beside, Task.spawn, *]
def shapeFaults (list : Option String := none) : List String := match laid.lineup with
  | .menu P D => let fs := Menu.families D; let m := T.pair.modulus; let own := laid.laid.getD 0 []
    need (Menu.fulfilled D ∧ Menu.aloof D ∧ (if P.reach.long then T.terms.rows else 1024) ≤ P.rows) (fun _ => "line-up") ++ need ((P.spec = "" ∨ list.isSome → 2 ≤ (Menu.Shape.chosen P list).length) ∧ (Menu.Shape.chosen P list).Pairwise (Menu.Shape.differ fs · ·)) (fun _ => "shapes that differ") ++
    T.part.door.spares True (need (P.far → Menu.plain fs) (fun _ => "line-up") ++ if P.spec ≠ "" then threes (l := Menu.Shape.lines P list) fun line => let all := laidFor D T.terms.toManner line
      need (Menu.shaped (Menu.levels all) (Menu.places all) fs (.ofLine line)) (fun _ => "a shape") ++ sampleOf laid D T.pair.shape T.terms.toManner (unshared T laid) line
    else threes (l := Menu.Shape.chosen P list) fun s => let b := blankAt T laid D s
      need (Menu.plain fs s (Menu.more D)) (fun _ => "a shape") ++ blankFaults m wts T.pair.shape own laid.word 0 ((laid.empty 0).map fun q => [var ⟨q.1, 0⟩, shift q.2.1 ⟨q.2.2, 1⟩]) b [] (laid.laid.headD []) (labelled m own b))
  | _ => []
theorem secretAt {P : Menu.Depth} {D} (e : laid.lineup = .menu P D) {x : List ℕ → ZMod HashCore.F128.p128} (a : clip T.pair.shape x = x ∧ Bridge.Tidy (neat (laid.laid.headD [])) x) (v : ((Menu.lined D oneSlot).at (unshared T laid) T.terms.toManner).Format (tensors .weight (laid.laid.getD 0 []) x))
    (word : ∀ e, Ok e → sumT (fun _ => x) e laid.word 0 = 0 ∧ ∀ a ∈ (laid.empty 0).map fun q => [var ⟨q.1, 0⟩, shift q.2.1 ⟨q.2.2, 1⟩], x (a.map (Aff.val e)) = 0) (y : (pairOf T laid).Secrets) :
    ∃ z : (pairOf T laid).Secrets, z.2 = y.2 ∧ read T laid z = tensors .weight (laid.laid.getD 0 []) x := by
  have b : laid.branch x = 0 := by rw [Layout.branch, (word _ ok_zero).1]; simp
  have u : laid.at .weight x x = tensors .weight (laid.laid.getD 0 []) x := by rw [Layout.at, b]
  rw [← b] at v
  refine ⟨(⟨x, a.1, ⟨⟨_, by rw [b, pair, pairAt, Setup.members, e]; rfl, v⟩, a.2⟩, fun e he => b ▸ (word e he).1.trans Nat.cast_zero.symm, fun q hq j hj r hr => ?_⟩, y.2), rfl, u⟩
  rw [b] at hq; simpa using (word _ ((ok_zero.update (v := ⟨q.1, 0⟩) hj).update (v := ⟨q.2.2, 1⟩) hr)).2 _ (List.mem_map_of_mem hq)
theorem shapedAt {P : Menu.Depth} {list D} (e : laid.lineup = .menu P D) (no : P.spec = "") (shut : ¬T.part.door.lets True) (c : shapeFaults T laid list = []) (y : (pairOf T laid).Secrets) :
    ∀ s ∈ Menu.Shape.chosen P list, ∃ x : (pairOf T laid).Secrets, (x.2 = y.2 ∧ s.Has (Menu.families D) (read T laid x)) ∧ let b := blankAt T laid D s; let own := laid.laid.getD 0 []
      read T laid x = tensors .weight own (laidWord (p := HashCore.F128.p128) T.pair.shape [] (labelled HashCore.F128.p128 own b)) ∧ ∃ W, Lies b W ∧ W.weights = read T laid x := fun s m => by
  simp only [shapeFaults, Door.spares_shut shut, if_neg (not_not.2 no), threes_eq, e, show T.pair.modulus = HashCore.F128.p128 from rfl, List.append_eq_nil_iff, need_nil, List.flatMap_eq_nil_iff] at c; replace c := And.intro c.1 c.2.2
  obtain ⟨a, ⟨W, lies, w, -⟩, word⟩ := blank_ok prime_eq (c.2 s m).2
  have f := Menu.whole_shape (of_decide_eq_true c.1.1).1 (c.2 s m).1 (lies.mono (List.subset_append_left ..))
  have v := (ends_valid (H := Menu.linedHonest D) _ (lies.mono (List.subset_append_right ..)) f.1 f.1 (by simp [Model.at, Model.narrowed, Menu.entire, Menu.model, Model.ofPair])).2
  obtain ⟨z, k, u⟩ := secretAt T laid e a (w ▸ v) (fun e he => ⟨(word e he).1.trans Nat.cast_zero, (word e he).2⟩) y
  exact ⟨z, ⟨k, u ▸ w ▸ f.2⟩, u, W, lies, w.trans u.symm⟩
theorem gates_eq {own : List Entry} {x x' : List ℕ → ZMod HashCore.F128.p128} (agree : Agree ((proper own).filter (·.n.gate)) (tensors .weight own x) (tensors .weight own x')) {i k} (gate : Nm.gate ⟨.weight, i, k⟩ ∧ k ∉ ["unused", "tidy"]) (l) :
    tensors .weight own x i k l = tensors .weight own x' i k l := by
  cases e : own.find? (·.n = ⟨.weight, i, k⟩) with
  | none => simp only [tensors, Bridge.read, e, Option.elim]
  | some q =>
    by_cases a : List.Forall₂ (· ≤ ·) l (tops q.axes); swap; · simp only [tensors, Bridge.read, e, Option.elim, if_neg (mt axes_iff.2 a)]
    have n : q.n = ⟨.weight, i, k⟩ := by simpa using List.find?_some e
    have free : k ≠ "unused" ∧ k ≠ "tidy" := by simpa using gate.2
    have := agree q (by simp [freed, proper, List.mem_of_find?_eq_some e, n, free.1, free.2, gate.1]) l a
    rwa [n] at this
/-- The rows of words with a shape's masks and switches, beside which the layout holds all tensors in the format. -/
def Beside (S : Player) (z : Tensors) : Prop := let own := laid.laid.getD 0 []; let m := HashCore.F128.p128; let once := S.branch.once
  ∃ r off, Agree ((proper own).filter (·.n.gate)) (tensors .weight own fun l => (FewRows.entry r l : ZMod m)) z ∧
    estateFaults (survey r m T.pair.shape own once ((aliases m own once)[·]?)) m T.pair.shape own ((laid.empty 0).map fun q => [var ⟨q.1, 0⟩, shift q.2.1 ⟨q.2.2, 1⟩]) once (comparing S.branch) ((aliases m own once)[·]?) off = []
theorem sampleShaped {P : Menu.Depth} {list D} (e : laid.lineup = .menu P D) (some : P.spec ≠ "") (shut : ¬T.part.door.lets True) (c : shapeFaults T laid list = []) (y : (pairOf T laid).Secrets) :
    ∀ s ∈ Menu.Shape.chosen P list, ∃ x : (pairOf T laid).Secrets, (x.2 = y.2 ∧ s.Has (Menu.families D) (read T laid x)) ∧ Beside T laid ((Menu.lined D oneSlot).at (unshared T laid) T.terms.toManner).player (read T laid x) := fun s m => by
  rw [Menu.Shape.chosen, if_neg fun k => some k.2] at m; obtain ⟨line, m, rfl⟩ := List.mem_map.1 m; replace m : line ∈ Menu.Shape.lines P list := ‹_›
  simp only [shapeFaults, Door.spares_shut shut, if_pos some, threes_eq, e, List.append_eq_nil_iff, need_nil, List.flatMap_eq_nil_iff] at c; replace c := And.intro c.1 c.2.2
  obtain ⟨⟨s, g, -⟩, -⟩ := And.intro (of_decide_eq_true c.1.1) trivial; replace g := of_decide_eq_true g; have h := of_decide_eq_true (c.2 line m).1
  obtain ⟨x, ⟨a, f, word⟩, r, V, ⟨ok, lies, v⟩, agree, k⟩ := sample_all laid (Menu.longest s).1.narrowed.format (c.2 line m).2
  obtain ⟨z, same, u⟩ := secretAt T laid e a f word y
  have K {i key q} (gate : Nm.gate ⟨.weight, i, key⟩ ∧ key ∉ ["unused", "tidy"]) (at' : Menu.levelOf (Menu.levels (laidFor D T.terms.toManner line)) (Menu.places (laidFor D T.terms.toManner line)) ⟨.weight, i, key⟩ = Option.some q) (l) (hl : List.Forall₂ (· ≤ ·) l q.1) :
      read T laid z i key l = q.2.at [l.headD 0] := by
    obtain ⟨p, mp, n, rfl⟩ := Menu.level_of at'
    rw [u, ← gates_eq (v ▸ agree) gate, ← v, World.weights, ← n]
    exact Menu.Laid.lies (ok p mp) lies (List.mem_map_of_mem (List.mem_filter.2 ⟨Array.mem_toList_iff.2 mp, by rw [n]; exact gate.1⟩)) l hl
  exact ⟨z, ⟨same, fun m x j hj => (K (g.2.1 m x) (h.1 m x) _ (.cons hj .nil)).trans (by simp [Level.at, List.getElem?_replicate]; split_ifs <;> rfl), fun i hi k x => K (g.2.2 i hi k x) (h.2 i hi k x) _ (.cons le_rfl .nil)⟩, r, _, u ▸ v ▸ agree, k⟩
theorem aloof_of {P : Menu.Depth} {list D} (e : laid.lineup = .menu P D) (c : shapeFaults T laid list = []) : Menu.fulfilled D ∧ Menu.aloof D ∧ (if P.reach.long then T.terms.rows else 1024) ≤ P.rows := by
  simp only [shapeFaults, e, List.append_eq_nil_iff, need_nil] at c; exact of_decide_eq_true c.1.1
/-- The listed shapes are two or more, and no tensors have two of them. -/
theorem differ_of {P : Menu.Depth} {list D} (e : laid.lineup = .menu P D) (c : shapeFaults T laid list = []) :
    (P.spec = "" ∨ list.isSome → 2 ≤ (Menu.Shape.chosen P list).length) ∧ (Menu.Shape.chosen P list).Pairwise fun s t => ∀ w, ¬(s.Has (Menu.families D) w ∧ t.Has (Menu.families D) w) := by
  simp only [shapeFaults, e, List.append_eq_nil_iff, need_nil] at c
  exact (of_decide_eq_true c.1.2).imp_right (·.imp fun h _ k => Menu.Shape.differ_ok h k.1 k.2)

/-- The tensors in tiles or under masks. -/
def matrices : List Entry := (freed (proper (laid.laid.getD 0 []))).filter fun x => x.gated ∧ ¬ x.n.gate
/-- No rule of the class far reads wide's matrices. -/
def unserved (P : Menu.Depth) (n : Nm) : Bool := P.far ∧ n.key.startsWith "wide/"
/-- Tensors in the format, with the masks and switches of z, whose matrices are 0 where no rule of comparing reads. -/
def Like (S : Player) (z w : Tensors) : Prop := ((∀ i k l, 2 * |w i k l| < prime) ∧ S.branch.Format w) ∧ Agree ((proper (laid.laid.getD 0 [])).filter (·.n.gate)) z w ∧
  ∀ x ∈ matrices laid, ∀ l, w x.n.layer x.n.key l ≠ 0 → (comparing S.branch).Reads w x.n l
/-- **What a text owes for a class**: each listed shape has weights. -/
def ShapesFilled (P : Menu.Depth) (D : Llama.Dial) (list : Option String) : Prop := Formed T laid → ∀ _ : (pairOf T laid).Secrets,
    ∀ s ∈ Menu.Shape.chosen P list, ∃ z : (pairOf T laid).Secrets, (s.Has (Menu.families D) (read T laid z) ∧ (P.spec = "" → ∀ x ∈ matrices laid, read T laid z x.n.layer x.n.key = 0))
def estates (list : Option String := none) : List String := match laid.lineup, (pair T laid)[0]? with
  | .menu P D, some S => let m := T.pair.modulus; let own := laid.laid.getD 0 []; let once := S.branch.once; let data := S.branch.onceData; let made := aliases m own once
    need ((withinAxes (proper own) once (setsOf T laid) ∧ laid.word = []) ∧ (data.map (·.1)).Nodup ∧ ∀ q ∈ data, q.1.kind = .data ∧ allIn q.2.1 fun l => |q.2.2 l| ≤ 2 ^ 126) (fun _ => "the format's reach") ++
    T.part.door.spares (ShapesFilled T laid P D list) (threes (l := if P.spec = "" then Menu.Shape.chosen P list else []) fun s => let b := blankAt T laid D s; need ((matrices laid).all fun x => b.any fun q => q.1 = x.n ∧ q.2.1.Nodup ∧ q.2.2 matches .num 0) (fun _ => "zeros") ++ (labelled m own b).elim ["no labels"] fun r =>
      estateFaults (survey r m T.pair.shape own once (made[·]?)) m T.pair.shape own ((laid.empty 0).map fun q => [var ⟨q.1, 0⟩, shift q.2.1 ⟨q.2.2, 1⟩]) once (comparing S.branch) (made[·]?) (unserved P))
  | _, _ => []
theorem filledAt {P : Menu.Depth} {list D} (e : laid.lineup = .menu P D) (formed : Formed T laid) (c : shapeFaults T laid list ++ estates T laid list = []) (y : (pairOf T laid).Secrets) :
    ∀ s ∈ Menu.Shape.chosen P list, ∃ z : (pairOf T laid).Secrets, (s.Has (Menu.families D) (read T laid z) ∧ (P.spec = "" → ∀ x ∈ matrices laid, read T laid z x.n.layer x.n.key = 0)) ∧
      (¬T.part.door.lets True → ∀ S ∈ (pair T laid)[0]?, ∀ w, Like laid S (read T laid z) w → ∃ x : (pairOf T laid).Secrets, x.2 = y.2 ∧ Agree (proper (laid.laid.getD 0 [])) (read T laid x) w) := fun s m => by
  obtain ⟨c₀, c⟩ := List.append_eq_nil_iff.1 c
  have hS : (pair T laid)[0]? = some ((Menu.lined D oneSlot).at (unshared T laid) T.terms.toManner).player := by rw [pair, pairAt, Setup.members, e]; rfl
  generalize hP : Model.player _ = S at hS
  by_cases shut : T.part.door.lets True
  · simp only [estates, e, hS, List.append_eq_nil_iff, Door.spares_open shut] at c; exact (c.2 formed y s m).imp fun _ k => ⟨k, (absurd shut ·)⟩
  simp only [estates, Door.spares_shut shut, threes_eq, e, hS, show T.pair.modulus = HashCore.F128.p128 from rfl, List.append_eq_nil_iff, need_nil, List.flatMap_eq_nil_iff, decide_eq_true_eq, List.all_eq_true, List.any_eq_true] at c
  obtain ⟨⟨⟨r, word⟩, one, kinds⟩, c⟩ := c
  have kind {x} (m : x ∈ freed (proper (laid.laid.getD 0 []))) : ⟨.weight, x.n.layer, x.n.key⟩ = x.n := by rw [← (of_decide_eq_true (List.mem_filter.1 m).2).1]
  obtain ⟨z, has, nil, o, _, is, c⟩ : ∃ z : (pairOf T laid).Secrets, s.Has (Menu.families D) (read T laid z) ∧ (P.spec = "" → ∀ x ∈ matrices laid, read T laid z x.n.layer x.n.key = 0) ∧ Beside T laid S (read T laid z) := by
    by_cases no : P.spec = ""; swap; · obtain ⟨z, ⟨-, has⟩, k⟩ := sampleShaped T laid e no shut c₀ y s m; exact ⟨z, has, (absurd · no), hP ▸ k⟩
    obtain ⟨z, ⟨-, has⟩, is, V, lies, v⟩ := shapedAt T laid e no shut c₀ y s m; obtain ⟨nil, c⟩ := c s (by rwa [if_pos no])
    refine ⟨z, has, fun _ x k => funext fun l => ?_, ?_⟩; swap
    · generalize labelled _ _ _ = o at is c; obtain _ | o := o; · cases c
      exact ⟨o, _, fun _ _ _ _ => by rw [is]; rfl, c⟩
    obtain ⟨⟨_, vs, a⟩, j, rfl, n, o⟩ := nil x k; rw [← v, World.weights, kind (List.mem_filter.1 k).1]
    refine (em _).elim (fun u => ?_) ((lies.2 _ j).2 l); obtain ⟨e, he, rfl⟩ := exists_env n u
    split at o; swap; · cases o
    exact Int.eq_zero_of_abs_lt_dvd (by simpa [show a = _ from ‹_›] using (lies.2 _ j).1 e he) (by have := lies.1 x.n (vs.map e); have := abs_nonneg (V x.n (vs.map e)); dsimp only; omega)
  refine ⟨z, ⟨has, nil⟩, fun _ S' u w ⟨⟨small, f⟩, same, idle⟩ => ?_⟩
  obtain rfl := Option.some.inj (hS.symm.trans u)
  obtain ⟨back, forth⟩ := formed _ (List.mem_of_getElem? hS); obtain ⟨sets, p⟩ := forth w f
  replace p := p.elim id (fills_pass one kinds small)
  have ⟨W, B, u, hold⟩ := p; subst u
  obtain ⟨x, a, tidy, agree, zero⟩ := estates_ok prime_eq c B.small hold (fun x m l hl => (is x m l hl).trans (same x m l hl)) fun x i j k l n => idle x (List.mem_filter.2 ⟨i, decide_eq_true ⟨j, k⟩⟩) l (by rwa [World.weights, kind i])
  have d : laid.branch x = 0 := by simp [Layout.branch, word]
  have v := agree_passes r agree (fun i k l => least_small prime_eq _) (fun q m => (kinds q m).1) sets p
  refine ⟨(⟨x, a, ⟨⟨_, by rw [d, List.getElem?_map, hS]; rfl, back _ (by rw [Layout.at, d]; exact v.1) (by rw [Layout.at, d]; exact v.2)⟩, by rwa [Layout.tidy, List.headD_eq_head?_getD, List.head?_eq_getElem?]⟩,
    fun e he => by simp [word, d], fun q hq j hj r hr => ?_⟩, y.2), rfl, show Agree _ (laid.at .weight x x) _ by rwa [Layout.at, d]⟩
  rw [d] at hq; simpa using zero _ ((ok_zero.update (v := ⟨q.1, 0⟩) hj).update (v := ⟨q.2.2, 1⟩) hr) _ (List.mem_map_of_mem hq)
end KL.Cards
