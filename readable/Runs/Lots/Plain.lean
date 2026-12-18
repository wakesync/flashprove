-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Consts.Reach
import KL.ReachNear
/- Members of a class with matrices of zeros: a few listed tensors, and 0 elsewhere. -/
open KL KL.Bridge KL.Spec KL.Ends KL.Menu KL.Klv
namespace Consts
abbrev ByLayer (α : Type) := List (ℕ × List (String × α))
def ByLayer.find {α} (T : ByLayer α) (n : Nm) : Option α := (T.lookup n.layer).bind (·.lookup n.key)
/-- The tensors that aren't 0, by their first index, and what limbs spell. -/
structure Sketch where
  (listed : ByLayer (List ℕ × Level)) (spelt : ByLayer Level)
namespace Sketch
variable (S : Sketch)
def level (n : Nm) : Option (List ℕ × Level) := if n.kind = .weight then S.listed.find n else none
def last (n : Nm) : Option (List ℕ × Level) := (S.level n).filter fun x => x.2.2 = [] ∨ x.1.length = 1
def advice (n : Nm) : Level := (S.spelt.find n).getD (if n.key ∈ ["q/root", "k/root", "wide/q/root", "wide/k/root"] then 2 ^ 40 else 0, [])
def off (n : Nm) (_ : List Spec.Ix := []) : Bool := n.kind = .weight && (S.level n).isNone
def world : World := fun n l => (S.level n).elim 0 fun q => if List.Forall₂ (· ≤ ·) l q.1 then q.2.at [l.headD 0] else 0
def keeps (a : Ex) (lo hi : ℤ) : Bool := (a.eased S.level).always S.last S.advice lo hi || a.names.any (·.key ∈ ["wide/words/last", "wide/words/rule"]) && a.tried S.level lo hi
def zero (a : Ex) : Bool := let b := pruned (S.off · ·) a; b = .num 0 || S.keeps b 0 0 || S.keeps a 0 0
def within (q : Nm × List Spec.Ix × ℤ × ℤ) : Bool := if q.1.kind = .cell then q.2.2.1 ≤ 0 && (127 ≤ q.2.2.2 || S.advice q.1 = (0, []) && 0 ≤ q.2.2.2)
  else S.off q.1 && (q.2.2.1 ≤ 0 && 0 ≤ q.2.2.2) || S.keeps (.leaf q.1 q.2.1) q.2.2.1 q.2.2.2
def small : Bool := S.listed.all (·.2.all fun q => (q.2.2.1 :: q.2.2.2).all (|·| ≤ 2 ^ 100))
def bare : Bool := ["embedding/lines", "head/lines", "head/unused", "model/gain", "model/capped"].all fun k => S.off ⟨.weight, 0, k⟩
section
variable [Depth] (D : Llama.Dial) (s : Shape)
def shaped : Bool := (masks (families D)).all (fun m => S.level m.name = if s.count m = 0 then none else some ([m.axis.top], 0, .replicate (s.count m) 1)) &&
  (List.range (Menu.layers + 1)).all fun i => (switches (families D) i).all fun k => S.level ⟨.weight, i, k⟩ = if s.isOn i k then some ([0], 1, []) else none
def wordsAt (i : ℕ) : List (String × String × List ℕ) := stock.flatMap fun F => (F.2.2 i).flatMap fun x => x.2.map (x.1, ·)
variable (free : List (ℕ × String × List ℕ))
def sparse : Bool := S.listed.all fun (i, mine) => let us := free.filter (·.1 == i); mine.all fun (k, t, _) => us.any (fun x => x.2.1 == k && List.Forall₂ (· ≤ ·) t x.2.2) ||
  i ≤ Menu.layers && (wordsAt i).any fun x => x.2.1 == k && (S.world ⟨.weight, i, "mask/" ++ x.1⟩ [0] ≠ 0 && List.Forall₂ (· < ·) t x.2.2)
def fits : Bool := (S.small && S.bare) && (S.shaped D s && S.sparse free)
end
variable {S}
theorem found {n q} (h : S.level n = some q) : n.kind = .weight ∧ ∃ o, (n.layer, o) ∈ S.listed ∧ (n.key, q) ∈ o := by
  obtain ⟨k, h⟩ := Option.ite_none_right_eq_some.1 h; obtain ⟨o, a, b⟩ := Option.bind_eq_some_iff.1 h; exact ⟨k, o, looked a, looked b⟩
theorem world_off {n i} (h : S.off n i) : S.world n = 0 := funext fun _ => by rw [world, Option.isNone_iff_eq_none.1 (Bool.and_eq_true_iff.1 h).2]; rfl
theorem world_small (c : S.small) (n l) : 2 * |S.world n l| < prime := by
  unfold world; cases h : S.level n with | none => simp [Spec.prime_val] | some q => ?_
  obtain ⟨-, o, a, b⟩ := found h; have c := List.all_eq_true.1 (List.all_eq_true.1 (List.all_eq_true.1 c _ a) _ b)
  have : |q.2.at [l.headD 0]| ≤ 2 ^ 100 := of_decide_eq_true <| c _ <| by
    rw [Level.at, List.getD_eq_getElem?_getD]; cases e : q.2.2[[l.headD 0].getLastD 0]?; exacts [.head _, .tail _ (List.mem_of_getElem? e)]
  rw [Option.elim_some, Spec.prime_val]; split_ifs; exacts [by omega, by simp]
theorem passes (c : S.small) {R : Rules} {D : Spec.Data} (one : (D.map (·.1)).Nodup) (low : Small D) (z : R.zero.all S.zero) (b : R.bits = []) (w : R.within.all S.within) : R.Passes D S.world.weights := by
  obtain ⟨V, B, e⟩ := based_in (world_small c) one low
  have K m q (f : S.level m = some q) l (hl : List.Forall₂ (· ≤ ·) l q.1) : V m l = q.2.at [l.headD 0] := by rw [e m (by simp [(found f).1]), world, f]; exact if_pos hl
  have U {m} (k : m.kind = .weight) : inLimbs S.advice V m = V m := funext fun _ => if_neg (by simp [k])
  have L m q (f : S.last m = some q) l (hl : List.Forall₂ (· ≤ ·) l q.1) : V m l = q.2.at l := by
    obtain ⟨f, z⟩ := Option.filter_eq_some_iff.1 f
    rw [K m q f l hl]; obtain z | z := of_decide_eq_true z; · simp [Level.at, z]
    obtain ⟨_, rfl⟩ := List.length_eq_one_iff.1 (hl.length_eq.trans z); rfl
  have H m q (f : S.level m = some q) (k : m.kind = .weight) l hl := (congrFun (U k) l).trans (K m q f l hl)
  have O n i (h : S.off n i) : inLimbs S.advice V n = 0 := have k := of_decide_eq_true (Bool.and_eq_true_iff.1 h).1; by rw [U k, e n (by simp [k]), world_off h]
  have keep {a lo hi x} (c : S.keeps a lo hi) (he : Ok x) : lo ≤ a.val (inLimbs S.advice V) x ∧ a.val (inLimbs S.advice V) x ≤ hi :=
    (Bool.or_eq_true_iff.1 c).elim (fun c => a.val_eased H he ▸ Ex.always_le L c he) fun c => Ex.tried_le H (Bool.and_eq_true_iff.1 c).2 he
  refine ⟨inLimbs S.advice V, ⟨fun n l => ?_, fun q m l hl => (if_neg (by simp [(low q m).1])).trans (B.data q m l hl)⟩, funext₂ fun i k => e ⟨.weight, i, k⟩ nofun, fun x he => ⟨fun a m => ?_, b ▸ nofun, fun q m => ?_⟩⟩
  · unfold inLimbs; split_ifs; exacts [by rw [Spec.prime_val, abs_of_nonneg] <;> omega, B.small ..]
  · have p := pruned_val (fun n l x h => congrFun (O n l h) (vals x l)) a x
    have c := List.all_eq_true.1 z a m; simp only [zero, Bool.or_eq_true, decide_eq_true_eq] at c
    obtain (c | c) | c := c
    exacts [by rw [← p, c]; exact dvd_zero _, by have := keep c he; rw [← p, this.2.antisymm this.1]; exact dvd_zero _, by have := keep c he; rw [this.2.antisymm this.1]; exact dvd_zero _]
  have c := List.all_eq_true.1 w q m; unfold within at c
  split_ifs at c with k <;> simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at c
  · obtain ⟨a, b | b⟩ := c <;> rw [inLimbs, if_pos k]; exacts [by omega, by simp [Level.at, a, b]]
  exact c.elim (fun c => by rw [O _ _ c.1]; exact c.2) (keep · he)
variable [Depth] {D : Llama.Dial} {s : Shape}
theorem has (c : S.shaped D s) : s.Has (families D) S.world.weights := by
  simp only [shaped, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, List.mem_range] at c
  refine ⟨fun m k j hj => ?_, fun i hi k m => ?_⟩
  · show S.world m.name [j] = _; rw [world, c.1 m k]; by_cases z : s.count m = 0; · simp [z]
    simp [z, hj, Level.at, List.getElem?_replicate]; split_ifs <;> rfl
  · rw [World.weights, world, c.2 i (by omega) k m]; split_ifs <;> simp [Level.at]
theorem sparse_ok (c : S.sparse (ungated D)) : Sparse D S.world.weights := fun i k l n => by
  rw [World.weights, world] at n; cases h : S.level ⟨.weight, i, k⟩ with | none => simp [h] at n | some q => ?_
  rw [h, Option.elim_some] at n; have le := (ite_ne_right_iff.1 n).1
  obtain ⟨-, o, a, b⟩ := found h; have c := List.all_eq_true.1 (List.all_eq_true.1 c _ a) _ b
  simp only [Bool.or_eq_true, List.any_eq_true, List.mem_filter, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at c
  have up {r : ℕ → ℕ → Prop} {t} (f : ∀ a b c, a ≤ b → r b c → r a c) (u : List.Forall₂ r q.1 t) : List.Forall₂ r l t :=
    List.forall₂_iff_get.2 ⟨le.length_eq.trans u.length_eq, fun j x y => f _ _ _ (le.get x (le.length_eq ▸ x)) (u.get _ y)⟩
  obtain ⟨⟨_, _, t⟩, ⟨m, rfl⟩, rfl, y⟩ | ⟨hi, ⟨s, _, t⟩, m, rfl, x, y⟩ := c; · exact .inl ⟨t, m, up (fun _ _ _ => le_trans) y⟩
  refine .inr (.inl ⟨s, t, ?_, x, up (fun _ _ _ => lt_of_le_of_lt) y⟩)
  simp only [wordsAt, words, List.mem_flatMap, List.mem_map, List.mem_range] at m ⊢; obtain ⟨F, a, b, c, d, e, f⟩ := m; exact ⟨F, a, i, by omega, b, c, d, e, congrArg _ f⟩
/-- What the kernel finds of a sketch, on the one-time rules of the body. -/
structure Good (S : Sketch) (D : Llama.Dial) (s : Shape) (R : Rules) (free := ungated D) : Prop where
  (fits : S.fits D s free) (zero : R.zero.all S.zero) (bits : R.bits = []) (within : R.within.all S.within)
theorem Good.member (c : S.Good D s (narrow D).once) (ok : fulfilled D) (one : ((narrow D).onceData.map (·.1)).Nodup) (low : Small (narrow D).onceData) (B q) : let w := S.world.weights
    (∀ i k l, 2 * |w i k l| < prime) ∧ ((lined D oneSlot).at B q).Format w ∧ s.Has (families D) w ∧ Sparse D w := by
  have f := c.fits; simp only [Sketch.fits, Bool.and_eq_true] at f; obtain ⟨⟨a, b⟩, x, y⟩ := f
  obtain ⟨U, u, e, h⟩ := passes a one low c.zero c.bits c.within
  have F : (narrow D).Format S.world.weights := e ▸ (longest ok).1.narrowed.format U u h
  have lies : Lies ((lined D oneSlot).at B q).endsBlank S.world := ⟨world_small a, fun z m => by
    have : S.world z.1 = 0 ∧ z.2.2 = 0 := by
      simp only [bare, List.all_cons, List.all_nil, Bool.and_eq_true] at b
      generalize Model.at _ _ _ = M at m; simp only [Model.endsBlank, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_ite_nil_right] at m
      obtain (rfl | rfl) | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ := m
      exacts [⟨world_off b.1, rfl⟩, ⟨world_off b.2.1, rfl⟩, ⟨world_off b.2.2.1, rfl⟩, ⟨world_off b.2.2.2.1, rfl⟩, ⟨world_off b.2.2.2.2.1, rfl⟩]
    rw [this.1, this.2]; exact ⟨fun _ _ => dvd_zero _, fun _ _ => rfl⟩⟩
  exact ⟨fun _ _ => world_small a _, (ends_valid (H := linedHonest D) _ lies (F.imp_left (congrFun (valid_is.trans format_is.symm) _).mpr) F (by simp [Model.at, Model.narrowed, entire, model, Model.ofPair])).2, has x, sparse_ok y⟩
end Sketch

/-! ## The doors -/
section
variable (T : Papers) (L : Bridge.Setup) [P : Depth] (D : Llama.Dial)
/-- Rows in the format, as pair_blank asks for them. -/
def Rowed (x : List ℕ → ZMod HashCore.F128.p128) : Prop := (clip T.pair.shape x = x ∧ Bridge.Tidy (neat (L.laid.headD [])) x) ∧ ((lined D oneSlot).at (unshared T L) T.terms.toManner).Format (tensors .weight (L.laid.getD 0 []) x) ∧
  ∀ e, Ok e → sumT (fun _ => x) e L.word 0 = 0 ∧ ∀ a ∈ (L.empty 0).map fun q => [var ⟨q.1, 0⟩, shift q.2.1 ⟨q.2.2, 1⟩], x (a.map (Aff.val e)) = 0
/-- roomed, without a secret ahead. -/
def Roomy : Prop := ∀ w : Tensors, (∀ i k l, 2 * |w i k l| < prime) → ((lined D oneSlot).at (unshared T L) T.terms.toManner).Format w → Sparse D w → (P.budgets = [] → Afford.Lean (families D) w) →
  ∃ x, Rowed T L D x ∧ Agree (proper (L.laid.getD 0 [])) (tensors .weight (L.laid.getD 0 []) x) w
variable {T L D} (room : Roomy T L D)
include room
theorem Roomy.roomed (e : L.lineup = .menu P D) (y : (Cards.pairOf T L).Secrets) {w : Tensors} (small : ∀ i k l, 2 * |w i k l| < prime) (f : ((lined D oneSlot).at (unshared T L) T.terms.toManner).Format w) (sparse : Sparse D w) (lean : P.budgets = [] → Afford.Lean (families D) w) :
    ∃ x : (Cards.pairOf T L).Secrets, x.2 = y.2 ∧ Agree (proper (L.laid.getD 0 [])) (Cards.read T L x) w :=
  let ⟨_, a, b⟩ := room w small f sparse lean; let ⟨z, u, v⟩ := Cards.secretAt T L e a.1 a.2.1 a.2.2 y; ⟨z, u, v ▸ b⟩
variable {S : Sketch} {s} (c : S.Good D s (narrow D).once) (ok : fulfilled D) (one : ((narrow D).onceData.map (·.1)).Nodup) (low : Small (narrow D).onceData) (paid : P.budgets ≠ [])
include c ok one low paid
theorem Roomy.blank : ∃ x, Rowed T L D x := let ⟨a, b, _, d⟩ := c.member ok one low _ _; (room _ a b d (absurd · paid)).imp fun _ => And.left
theorem Roomy.shaped (e : L.lineup = .menu P D) (lie : Shapes.Lie (shapes D) (proper (L.laid.getD 0 []))) (g : aloof D) (dark : ∀ x ∈ Cards.matrices L, S.off x.n) (y : (Cards.pairOf T L).Secrets) :
    ∃ z : (Cards.pairOf T L).Secrets, s.Has (families D) (Cards.read T L z) ∧ ∀ x ∈ Cards.matrices L, Cards.read T L z x.n.layer x.n.key = 0 := by
  obtain ⟨a, b, h, d⟩ := c.member ok one low (unshared T L) T.terms.toManner; obtain ⟨x, r, agree⟩ := room _ a b d (absurd · paid)
  obtain ⟨z, -, v⟩ := Cards.secretAt T L e r.1 r.2.1 r.2.2 y; have t := Shapes.twins (fun _ _ _ => d.shaped) (Shapes.same lie agree) agree
  have free {key : String} (y : key ∉ ["unused", "tidy"]) : key ≠ "unused" ∧ key ≠ "tidy" := by simpa using y
  replace g := of_decide_eq_true g
  refine ⟨z, v ▸ ⟨fun q m j le => (congrFun (t _ _ (free (g.2.1 q m).2)) _).trans (h.1 q m j le), fun i le k m => (congrFun (t _ _ (free (g.2.2 i le k m).2)) _).trans (h.2 i le k m)⟩, fun u m => ?_⟩
  have k := m; simp only [Cards.matrices, freed, proper, List.mem_filter, decide_eq_true_eq] at k
  rw [v, t _ _ ⟨k.1.2.2, k.1.1.2⟩]; show S.world ⟨.weight, _, _⟩ = _; rw [← k.1.2.1]; exact Sketch.world_off (dark u m)
end

/-- Untrusted: the blank of KL, without the words of kinds that are off. -/
@[noinline] def sketch [Depth] (D : Llama.Dial) (R : Rules) (un : Std.HashSet (ℕ × String)) (wd : Table String) (s : Shape) : Sketch :=
  let all := (Menu.laidBy (families D) s R).map fun q => if un.contains (Menu.tag q.name) || (wd.get? (Menu.tag q.name)).any (s.isOn q.name.layer <| "mask/" ++ ·) then q else { q with x := 0, n := 0 }
  let l := all.map fun q => (q.name, tops q.axes, q.level); let at' : Table ℕ := .ofList (all.toList.zipIdx.map fun q => (Menu.tag q.1.name, q.2))
  let A := lacks (R.eased (levelOf l at') (·.key ∈ ["wide/words/last", "wide/words/rule"])) l at'
  let group {α : Type} (l : List ((ℕ × String) × α)) : ByLayer α := (((l.map (·.1.1)).eraseDups).mergeSort).map fun i => (i, ((l.filter (·.1.1 = i)).map fun q => (q.1.2, q.2)).mergeSort (·.1 ≤ ·.1))
  ⟨group ((all.toList.filter (·.x ≠ 0)).map fun q => (Menu.tag q.name, tops q.axes, q.level)), group (A.toList.filter fun q => q.2.1 ≠ 0 ∨ q.2.2.any (· ≠ 0) ∨ q.1.2.endsWith "root")⟩
deriving instance Lean.ToExpr for Sketch
def sketches (n : Lean.Name) (P : Depth) (D : Llama.Dial) : Lean.CoreM Unit := do
  let R := (narrow D).once; let free := ungated D; let un := Std.HashSet.ofList (free.map fun q => (q.1, q.2.1)); let wd : Table String := .ofList (words.map fun q => ((q.1, q.2.2.1), q.2.1))
  for (S, i) in ((Shape.usual P).map (sketch D R un wd)).zipIdx do quoted (n.str s!"sketch{i}") S
end Consts
