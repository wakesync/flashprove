-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/BridgeKlvBlank.lean: each branch has valid weights, and there is a valid safeguard. -/
import KL.BridgeKlvBack
import KL.BridgeTurns
import KL.FarHush
import KL.BridgeEstates
import KL.MenuSample
namespace KL.Bridge
open _root_.KL.Even Spec Ends Klv

variable (T : Papers) (L : Setup)
def plainest : List (Player × Blank) := (honesty T L).map (fun q => (q.1.player, q.2.blank ++ q.1.endsBlank)) ++ (L.lineup.late (unshared T L) T.terms.toManner).toList.map fun W => (W.1, (L.lineup.lateMore (unshared T L) T.terms.toManner).2)
/-- The rules of a batch, and the one-time rules that compare entries of one tensor. -/
def comparing (b : Branch) : Rules := {zero := b.rules.zero ++ b.once.zero.filter fun a => match a.names.filter (!·.gate) with | [n, n'] => n = n' | _ => false}
/-- Past one slot no rule reads wide's matrices. -/
def unread (S : Model) (n : Nm) : Bool := S.spread ∧ n.key.startsWith "wide/"
def gatesOf (all : Array Menu.Laid) : Blank := (all.toList.filter (·.name.gate)).map fun q => (q.name, q.axes, q.value)
/-- A class's sample passes the one-time rules, has matrices of zeros, and its masks and switches lie in a row of words beside which the layout holds all such tensors. -/
def sampleAt (shape : List ℕ) (q : Manner) (B : Batch) (S : Model) (all : Array Menu.Laid) (tables : Menu.Given) (fill : World → Menu.Given) : List String := let M := S.at oneSlot q; let once := M.branch.once; let m := HashCore.F128.p128; let own := L.laid.getD 0 []
  let gates := all.toList.filter (·.name.gate); let b := gatesOf all
  let zeros := (L.empty 0).map fun q => [var ⟨q.1, 0⟩, shift q.2.1 ⟨q.2.2, 1⟩]; let made := aliases m own once; let l := Menu.levels all; let at' := Menu.places all
  let first := Menu.sampled all tables []; let busy := (freed (proper own)).filter fun x => x.gated ∧ ¬x.n.gate ∧ (tables.any (·.1 = x.n) ∨ ∃ q ∈ Menu.levelOf l at' x.n, q.2 ≠ (0, []))
  let names := Std.HashSet.ofList (busy.map (·.n))
  let rules := comparing (S.at B q).branch
  let uses := (par (·.behind []) rules.zero).flatten.filter (names.contains ·.1)
  let given := busy.map (fun x => let u := uses.filter (·.1 = x.n); let f := first x.n.layer x.n.key; (x.n, fun l => if Menu.reads u first l then f l else 0)) ++ tables
  let t := Menu.tabled given; let w := Menu.sampled all given M.branch.onceData
  need ((withinAxes (proper own) once [] ∧ L.word = []) ∧ M.ok) (fun _ => "the format's reach") ++ need (Menu.passes all given M.branch.onceData fill once) (fun _ => s!"the sample: {Menu.misses all given M.branch.onceData fill once}") ++
  ((freed (proper own)).flatMap fun x => need (if x.n.gate then t.find x.n = none ∧ ∃ q ∈ gates, q.name = x.n ∧ tops q.axes = tops x.axes ∧ Menu.levelOf l at' x.n = some (tops q.axes, q.level) else x.gated → ∀ q ∈ Menu.levelOf l at' x.n,
    t.find x.n = none ∧ q.2 = (0, []) ∨ let u := uses.filter (·.1 = x.n); let f := w x.n.layer x.n.key; allIn q.1 fun l => f l = 0 ∨ Menu.reads u w l) fun _ => s!"gates and zeros: {x.n.layer}:{x.n.key} {tops x.axes} {(Menu.levelOf l at' x.n).map (·.1)}") ++
  blankFaults m wts shape own L.word 0 zeros b [] [] (labelled m own b) ++
  (labelled m own b).elim ["no labels"] fun r => estateFaults (survey r m shape own once (made[·]?)) m shape own zeros once rules (made[·]?) (unread S)
theorem sample_all {shape q B S all given fill} (back : ∀ U, Spec.Based S.body.onceData U → S.body.once.Hold U → S.body.Format U.weights) (c : sampleAt L shape q B S all given fill = []) : let own := L.laid.getD 0 []
    let zeros := (L.empty 0).map fun q => [var ⟨q.1, 0⟩, shift q.2.1 ⟨q.2.2, 1⟩]; let once := (S.at oneSlot q).branch.once; let m := HashCore.F128.p128
    ∃ x : List ℕ → ZMod m, ((clip shape x = x ∧ Tidy (neat (L.laid.headD [])) x) ∧ (S.at B q).Format (tensors .weight own x) ∧ ∀ e, Ok e → sumT (fun _ => x) e L.word 0 = 0 ∧ ∀ a ∈ zeros, x (a.map (Aff.val e)) = 0) ∧
      ∃ r V, ((∀ y ∈ all, y.ok) ∧ Lies (gatesOf all) V ∧ V.weights = tensors .weight own fun l => (FewRows.entry r l : ZMod m)) ∧ Agree ((proper own).filter (·.n.gate)) V.weights (tensors .weight own x) ∧
        estateFaults (survey r m shape own once ((aliases m own once)[·]?)) m shape own zeros once (comparing (S.at B q).branch) ((aliases m own once)[·]?) (unread S) = [] := by
  simp only [sampleAt, List.append_eq_nil_iff, List.flatMap_eq_nil_iff, need_nil, decide_eq_true_eq] at c
  intro own zeros once m; generalize List.map _ _ ++ given = given at c; obtain ⟨⟨⟨⟨⟨⟨r, word⟩, ok⟩, p⟩, z⟩, b⟩, c⟩ := c
  obtain ⟨⟨fine, -, kinds⟩, -⟩ := of_decide_eq_true p; replace p := Menu.passes_ok p; have ⟨W, B, u, hold⟩ := p
  obtain ⟨-, ⟨V, lies, v, -⟩, -⟩ := blank_ok prime_eq b
  generalize labelled _ _ _ = o at v c; obtain _ | o := o; · cases c
  have kind {x} (m : x ∈ freed (proper (L.laid.getD 0 []))) : ⟨.weight, x.n.layer, x.n.key⟩ = x.n := by rw [← (of_decide_eq_true (List.mem_filter.1 m).2).1]
  have same : Agree ((proper own).filter (·.n.gate)) V.weights W.weights := fun x m l hl => by
      have m : x ∈ freed (proper (L.laid.getD 0 [])) ∧ x.n.gate := by simp only [freed, List.mem_filter] at m ⊢; tauto
      have y := z x m.1; rw [if_pos m.2] at y; obtain ⟨no, q, mq, n, t, y⟩ := of_decide_eq_true y
      rw [u, Menu.sampled, World.weights, kind m.1, Menu.ground_at fine y no (t ▸ hl), ← n]
      exact Menu.Laid.lies (fine q (Array.mem_toList_iff.1 (List.mem_filter.1 mq).1)) lies (List.mem_map_of_mem mq) l (t ▸ hl)
  obtain ⟨x, a, tidy, agree, zero⟩ := estates_ok (off := unread S) prime_eq c B.small hold (v ▸ same :) fun x i j k l n => by
      have y := z x i; rw [if_neg k] at y; replace n : W.weights x.n.layer x.n.key l ≠ 0 := by rwa [World.weights, kind i]
      rw [u] at n ⊢; obtain ⟨q, a, b⟩ := Menu.ground_in rfl n; rw [kind i] at a
      obtain ⟨no, y⟩ | y := of_decide_eq_true y j q a; · rw [Menu.sampled, kind i, Menu.ground_at fine a no b, y] at n; exact absurd rfl n
      exact Menu.reads_ok ((of_decide_eq_true (allIn_at y b)).resolve_left n) fun _ m => have m := List.mem_filter.1 m; ⟨by simpa [List.flatMap] using (List.mem_filter.1 m.1).1, of_decide_eq_true m.2⟩
  obtain ⟨⟨U, D', e, H⟩, -⟩ := agree_passes (sets := []) r (u ▸ agree) (fun i k l => least_small prime_eq _) (fun q m => (kinds q m).1) nofun p
  have f := Model.format ok (back U) D' H
  refine ⟨x, ⟨⟨a, by rwa [List.headD_eq_head?_getD, List.head?_eq_getElem?]⟩, ?_, fun e he => ⟨by simp [word], zero e he⟩⟩, o, V, ⟨fine, lies, v⟩, fun y m l hl => (same y m l hl).trans (agree y (by simp only [freed, List.mem_filter] at m ⊢; tauto) l hl).symm, c⟩
  rw [e] at f; exact f
def laidFor [Menu.Depth] (D : Llama.Dial) (q : Manner) (line : String) := let fs := Menu.families D; let once := ((Menu.lined D oneSlot).at oneSlot q).branch.once
  Menu.laidBy fs (.ofLine (Menu.fuller D line (Menu.laidBy fs (.ofLine line) once))) once
def sampleOf [Menu.Depth] (D : Llama.Dial) (shape : List ℕ) (q : Manner) (B : Batch) (line : String) : List String := let all := laidFor D q line
  sampleAt L shape q B (Menu.lined D oneSlot) all (Menu.tables D line all) fun W => (Menu.more D).fill W ++ (all.toList.filter (·.name.key = "floor")).map fun q => (⟨.cell, q.name.layer, "floor/limbs0"⟩, fun l => W q.name l.tail / 2 ^ l.headD 0 % 2)
/-- The sample's line stands in the layout's text, outside its digest; without one it is empty. -/
def sampledAt (shape : List ℕ) (q : Manner) (B : Batch) : Option (List String) := match L.lineup with
  | .menu P D => if P.spec = "" then none else some (sampleOf L D shape q B ((((L.laid.headD []).find? (·.n.kind = .data)).map (·.n.key.replace "~" " ")).getD ""))
  | _ => none
def sampled := sampledAt L T.pair.shape T.terms.toManner (unshared T L)
/-- The frame in bf16, whose format both functions have. -/
def framing : Option Bf16.Whole := L.lineup.whole (unshared T L) T.terms.toManner <|> (L.lineup.distant (unshared T L) T.terms.toManner).map (·.near)
def pairTurns : List String := (framing T L).toList.flatMap (turnFaults T.pair.modulus T.pair.shape (L.laid.getD 0 []) L.word 0 ((L.empty 0).map fun q => [var ⟨q.1, 0⟩, shift q.2.1 ⟨q.2.2, 1⟩]) (L.laid.headD []) · T.part.door)
def blendTurns : List String := (L.lineup.blend (unshared T L) T.terms.toManner).toList.flatMap fun Y => need (L.lineup.suits (unshared T L) ∧ Y.toWhole.ok) (fun _ => "line-up") ++
  blendFaults T.pair.modulus T.pair.shape (L.laid.getD 0 []) L.word 0 ((L.empty 0).map fun q => [var ⟨q.1, 0⟩, shift q.2.1 ⟨q.2.2, 1⟩]) (L.laid.headD []) Y T.part.door
/-- **What a text owes for some weights of branch d**: rows with the plainest tensors, or any rows in the format. -/
def Blanked (d : ℕ) (q : Player × Blank) : Prop := Lying HashCore.F128.p128 T.pair.shape (L.laid.getD d []) L.word d ((L.empty d).map fun q => [var ⟨q.1, 0⟩, shift q.2.1 ⟨q.2.2, 1⟩]) q.2 (L.laid.headD []) ∨
  ∃ x : List ℕ → ZMod HashCore.F128.p128, (clip T.pair.shape x = x ∧ Tidy (neat (L.laid.headD [])) x) ∧ q.1.branch.Format (tensors .weight (L.laid.getD d []) x) ∧
    ∀ e, Ok e → sumT (fun _ => x) e L.word 0 = d ∧ ∀ a ∈ ((L.empty d).map fun q => [var ⟨q.1, 0⟩, shift q.2.1 ⟨q.2.2, 1⟩]), x (a.map (Aff.val e)) = 0
def plainClass : Bool := match L.lineup with | .menu P D => (P.far → Menu.plain (Menu.families D)) ∧ (P.spec = "" → Menu.plain (Menu.families D) .least (Menu.more D)) | _ => true
def pairBlank : List String := let m := T.pair.modulus; need (L.lineup.served && (L.lineup.whole (unshared T L) T.terms.toManner).toList.all (decide ·.ok) && (L.lineup.distant (unshared T L) T.terms.toManner).toList.all (decide ·.ok)) (fun _ => "line-up") ++ ((pairTurns T L ++ blendTurns T L) ++
  ((plainest T L).mapIdx fun d q => let laid := L.laid.getD d []; let shape := T.pair.shape; let S := q.1.ends; let b := q.2
  T.part.door.spares (Blanked T L d q) (need (plainClass L) (fun _ => "line-up") ++ match sampled T L with | some l => l | none => blankFaults m wts shape laid L.word d ((L.empty d).map fun q => [var ⟨q.1, 0⟩, shift q.2.1 ⟨q.2.2, 1⟩]) b (if L.tidy.isEmpty then spread m shape laid L.word d b else []) (L.laid.headD []) (labelled m laid b)) ++
  need (laid.all fun x => x.n.kind = .guard → x.body.all fun t => t.fs.any fun f => f.1 = .leaf guardWts) (fun _ => "a constant in the safeguard") ++
  need ((0 < S.vocabulary ∧ S.vocabulary ≤ 2 ^ 20) ∧ S.embedding.1 ≤ 0 ∧ 0 ≤ S.embedding.2 ∧ S.head.1 ≤ 0 ∧ 0 ≤ S.head.2) fun _ => "the ends' ranges").flatten)
theorem framing_far {X} (j : X ∈ L.lineup.distant (unshared T L) T.terms.toManner) : X.near ∈ (framing T L).toList := by unfold framing; revert j; cases L.lineup <;> rintro ⟨⟩ <;> exact .head _
theorem pair_blank (c : pairBlank T L = []) : ∀ d < (pair T L).length, ∃ x : (T.guarded (pairMeaning T L)).Secrets, L.branch x.1.1 = d := fun d hd => by
  have pr : ((HashCore.F128.p128 : ℕ) : ℤ) = prime := by decide +kernel
  have m : T.pair.modulus = HashCore.F128.p128 := by rfl
  simp only [pairBlank, m, List.flatten_eq_nil_iff, List.append_eq_nil_iff, need_nil] at c
  obtain ⟨s, ⟨tu, tb⟩, c⟩ := c
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at s
  have fst : (plainest T L).map (·.1) = pair T L := by rw [plainest, List.map_append, List.map_map, List.map_map]; exact honesty_fst T L _
  have len : (pair T L).length = (plainest T L).length := by rw [← fst, List.length_map]
  have at' (d) (hd : d < (pair T L).length) : (pair T L)[d] = ((plainest T L)[d]'(len ▸ hd)).1 := by simp [← fst]
  have c (d) (hd : d < (pair T L).length) := List.append_eq_nil_iff.1 (c _ (List.mem_mapIdx.2 ⟨d, len ▸ hd, rfl⟩))
  have ends (d hd) := of_decide_eq_true (need_nil.1 (c d hd).2)
  replace c (d hd) := List.append_eq_nil_iff.1 (c d hd).1
  have three : (pair T L).length ≤ 3 := Lineup.length_members.2
  obtain ⟨x, a, v, word⟩ : ∃ x : List ℕ → ZMod HashCore.F128.p128, (clip T.pair.shape x = x ∧ Tidy (neat (L.laid.headD [])) x) ∧ ((plainest T L)[d]'(len ▸ hd)).1.branch.Format (tensors .weight (L.laid.getD d []) x) ∧
      ∀ e, Ok e → sumT (fun _ => x) e L.word 0 = d ∧ ∀ a ∈ (L.empty d).map fun q => [var ⟨q.1, 0⟩, shift q.2.1 ⟨q.2.2, 1⟩], x (a.map (Aff.val e)) = 0 := by
    have bl : Blanked T L d ((plainest T L)[d]'(len ▸ hd)) := by
      obtain ⟨-, bl⟩ | ⟨-, bl⟩ := Door.spares_nil.1 (c d hd).1; · exact bl
      replace bl := (List.append_eq_nil_iff.1 bl).2
      split at bl; swap; · exact .inl ⟨_, blank_ok pr bl⟩
      right; rename_i y; unfold sampled sampledAt at y; split at y; swap; · cases y
      rename_i P D U; split at y <;> cases y
      have one : pair T L = [((Menu.lined D oneSlot).at (unshared T L) T.terms.toManner).player] := by rw [pair, pairAt, Setup.members, U]; rfl
      obtain rfl : d = 0 := by simpa [one] using hd
      rw [← at' 0 hd]; simp only [one, List.getElem_cons_zero, Nat.cast_zero]
      have y := s.1.1; rw [U] at y; exact (sample_all L (Menu.longest (of_decide_eq_true y).1).1.narrowed.format bl).imp fun _ => And.left
    obtain bl | bl := bl; swap; · exact bl
    have e := ends d hd; have m := List.getElem_mem (len ▸ hd); generalize (plainest T L)[d]'_ = q at *
    rcases List.mem_append.1 m with m | m <;> obtain ⟨q, k, rfl⟩ := List.mem_map.1 m
    · obtain ⟨_, a, ⟨W, lies, w, -⟩, word⟩ := bl
      have y := (honesty_total T L s.1.1 _ k).1; exact ⟨_, a, w ▸ (ends_valid _ (lies.mono (List.subset_append_right ..)) (y.valid _ (y.blank _ lies)) (y.blank _ lies) e.2).2, word⟩
    obtain rfl : d = 0 := by have := congrArg List.length (Lineup.late_members (three := L.laid.length == 3) (Option.mem_toList.1 k)).1; exact Nat.lt_one_iff.1 (hd.trans_eq this)
    rcases Lineup.late_cases (Option.mem_toList.1 k) with ⟨W, j, rfl⟩ | ⟨X, j, rfl⟩ | ⟨Y, j, rfl⟩; rotate_right
    · obtain ⟨u, -, t⟩ := Lineup.late_blend j; rw [u] at bl
      obtain ⟨a, b⟩ := List.append_eq_nil_iff.1 (List.flatMap_eq_nil_iff.1 tb Y (Option.mem_toList.2 j)); replace a := of_decide_eq_true (need_nil.1 a)
      exact blank_blend pr a.2.2.1 (t s.1.1 a.1 a.2) (e.1.2.trans_lt (by norm_num)) bl b
    · rw [(Lineup.late_whole j).2.1] at bl
      obtain ⟨x, a, b, c⟩ := blank_turns pr (s.1.2 W (Option.mem_toList.2 j)).2.1 (e.1.2.trans_lt (by norm_num)) bl (List.flatMap_eq_nil_iff.1 tu W (by rw [framing, show _ = some W from j]; exact .head _)); exact ⟨x, a, b.1, c⟩
    · rw [(Lineup.late_distant j).2.1] at bl
      obtain ⟨x, a, b, c⟩ := blank_turns (Y := X.near) pr (s.2 X (Option.mem_toList.2 j)).2.1.1 (e.1.2.trans_lt (by norm_num)) bl (List.flatMap_eq_nil_iff.1 tu _ (framing_far T L j)); exact ⟨x, a, b.1, c⟩
  have b : L.branch x = d := by rw [Layout.branch, (word _ ok_zero).1, ZMod.val_cast_of_lt (by have := Big.low (p := HashCore.F128.p128); omega)]
  subst b
  refine ⟨(⟨x, a.1, ⟨⟨_, by rw [List.getElem?_map, List.getElem?_eq_getElem hd, at']; rfl, v⟩, a.2⟩, fun e he => (word e he).1, fun q hq j hj r hr => ?_⟩,
    ⟨0, funext fun _ => ite_self _, ?_⟩), rfl⟩
  · simpa using (word _ ((ok_zero.update (v := ⟨q.1, 0⟩) hj).update (v := ⟨q.2.2, 1⟩) hr)).2 _ (List.mem_map_of_mem hq)
  have zero (j) (hj : j < (pair T L).length) : tensors .guard (L.laid.getD j []) (0 : List ℕ → ZMod HashCore.F128.p128) = 0 := funext₃ fun i key l => by
    have := need_nil.1 (c j hj).2
    simp only [tensors, read]; cases k : List.find? _ (L.laid.getD j []) with
    | none => simp
    | some y =>
      have a := List.all_eq_true.1 (of_decide_eq_true (List.all_eq_true.1 this y (List.mem_of_find?_eq_some k)) (by have := List.find?_some k; rw [of_decide_eq_true this]))
      simp only [Option.elim]; split_ifs; swap; · simp
      rw [show sumT (fun _ => (0 : List ℕ → ZMod HashCore.F128.p128)) _ y.body 0 = 0 from List.sum_eq_zero (List.forall_mem_map.2 fun t m => ?_)]; · simp
      obtain ⟨f, b, d⟩ := List.any_eq_true.1 (a t m)
      rw [Term.val, show prodF (fun _ => (0 : List ℕ → ZMod HashCore.F128.p128)) 0 t.fs = fun _ => 0 from funext fun e => List.prod_eq_zero (List.mem_map.2 ⟨f, b, by simp only [of_decide_eq_true d]; rfl⟩), sumOver_zero, mul_zero]
  have voc (j : ℕ) (S : Model) (m : S ∈ ((pairAt T L oneSlot).map (·.ends))[j]?) : j < (pair T L).length ∧ 0 < S.vocabulary ∧ S.vocabulary ≤ 2 ^ 20 := by
    have e : ((pair T L).map (·.ends.vocabulary))[j]? = some S.vocabulary := by
      rw [show (pair T L).map _ = (pairAt T L oneSlot).map (·.ends.vocabulary) from Lineup.same_words]; simpa using congrArg (Option.map (·.vocabulary)) (Option.mem_def.1 m)
    obtain ⟨k, e⟩ := List.getElem?_eq_some_iff.1 e
    rw [List.length_map] at k; rw [List.getElem_map, at' j k] at e; exact ⟨k, e ▸ (ends j k).1⟩
  refine ⟨?_, fun j _ S m => ?_⟩
  · rw [zero 0 (by omega)]; have := voc 0; unfold guarding; generalize (pairAt T L oneSlot).map (·.ends) = l at this
    cases l; exacts [⟨0, ⟨by simp [Spec.prime], nofun⟩, rfl, fun _ _ => ⟨nofun, nofun, nofun⟩⟩, Model.raw_zero _ _ (this _ rfl).2]
  · rw [zero j (voc j S m).1]
    exact guard_blank S (W := 0) ⟨by simp [Spec.prime], by simp [Model.guardBlank]⟩ (voc j S m).2.1
end KL.Bridge
