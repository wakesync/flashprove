-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/AskPrograms.lean: programs that open parts by the ask, side by side and behind a party. After KL/SlotAskGame. -/
import KL.SlotAsk
import KL.KeyedRootSlot
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.ambiguousOpen false
noncomputable section
open scoped ENNReal Classical
namespace FlashProve.Compiler.OwnSlot
open VerifiableInference Prob Later Star Function
section
variable {κ α : Type} [DecidableEq κ] (i : κ)
/-- The entries at the places of i. -/
def only : List κ → List α → List α
  | j :: who, a :: l => if j = i then a :: only who l else only who l
  | _, _ => []
variable {i}
theorem only_mem {a : α} : ∀ {who l}, a ∈ only i who l → a ∈ l
  | [], _, m | _ :: _, [], m => by simp [only] at m
  | _ :: _, _ :: _, m => by
    rw [only] at m; split at m
    exacts [(List.mem_cons.1 m).elim (· ▸ .head _) fun m => .tail _ (only_mem m), .tail _ (only_mem m)]
theorem only_length : ∀ {who : List κ} {l : List α}, l.length = who.length → (only i who l).length = who.count i
  | [], [], _ => rfl
  | j :: _, _ :: _, e => by by_cases c : j = i <;> simp [only, c, only_length (Nat.succ.inj e)]
theorem only_append {j} {a : α} : ∀ {who l}, l.length = List.length who → only i (who ++ [j]) (l ++ [a]) = only i who l ++ if j = i then [a] else []
  | [], [], _ => by simp [only]
  | k :: _, _ :: _, e => by by_cases c : k = i <;> simp [only, c, only_append (Nat.succ.inj e)]
theorem only_get : ∀ {who : List κ} {l : List α} {t}, who[t]? = some i → (only i who l)[(who.take t).count i]? = l[t]?
  | _ :: _, [], _, _ => by simp [only]
  | _ :: _, _ :: _, 0, e => by cases e; simp [only]
  | j :: _, _ :: _, _ + 1, e => by by_cases c : j = i <;> simp [only, c, only_get (by simpa using e)]
theorem only_set {a : α} : ∀ {who : List κ} {l : List α} {t}, only i who (l.set t a) = if who[t]? = some i then (only i who l).set ((who.take t).count i) a else only i who l
  | [], _, _ | _ :: _, [], _ => by simp [only]
  | j :: _, _ :: _, 0 => by by_cases c : j = i <;> simp [only, c]
  | j :: who, _ :: l, t + 1 => by by_cases c : j = i <;> by_cases d : who[t]? = some i <;> simp [only, c, d, only_set (who := who)]
end
variable {I : Interface} {A B B' Ask : Type}
/-- A program that makes each turn's part at once, and one that opens parts by the ask and is told less. "Ahead H σ τ": H has for each turn its hidden draws and what σ was told. -/
structure Lazy (P : Program I A B) (Q : Program (I.asking Ask) A B') (ask : I.Ask) (cut : Ask → I.Part → I.Part) (less : B → B') (ok : A → B → Prop) (most : ℕ) where
  Ahead : List (List Bytes × B) → P.State → Q.State → Prop
  laid : ∀ H σ τ y, Ahead H σ τ → (∀ h ∈ H, ∀ x ∈ h.1, x ∉ Hit y) → P.laid σ y = Q.laid τ y
  turns : ∀ H σ τ m l a b T, ok a b → Ahead H σ τ → Over ((lazily (P.batch σ m l a) T).bind fun x => (lazily (P.part x.1.2.2 H.length ask b) x.2).map fun p => (x.1.1, x.1.2.1, p.1.2, p.2))
    ((lazily (Q.batch τ m l a) T).bind fun y => (draws (List.replicate most (lawOf (drawBytes 32)))).map (y, ·)) fun x y => y.2.length = most ∧ ((y.2.Nodup ∧ ∀ h ∈ H, ∀ s ∈ y.2, s ∉ h.1) →
      x.1 = y.1.1.1 ∧ x.2.1 = y.1.1.2.1 ∧ x.2.2.2 = y.1.2 ∧ Ahead (H ++ [(y.2, b)]) x.2.2.1 y.1.1.2.2)
  part : ∀ τ i a b', ∃ (R : ℕ → Prop) (K : List Bytes → Option I.Part × Q.State), (∀ T, lazily (Q.part τ i a b') T = (draws (List.replicate most (lawOf (drawBytes 32)))).map (K ·, T)) ∧
    ∀ H σ y w s b, Ahead H σ τ → H[i]? = some (s, b) → less b = b' → w.length = most → (∀ j < most, s.getD j [] = if R j then y.getD j [] else w.getD j []) →
      ∃ p, P.part σ i ask b = .done (p, σ) ∧ p.map (cut a) = (K y).1 ∧ Ahead (H.set i (w, b)) σ (K y).2
variable {Ask' : Type} {less : B → B'} {ok : A → B → Prop} {most : ℕ}
theorem spare {α β : Type} {a : α} {b : β} {R : α → β × List Bytes → Prop} (r : ∀ y : List Bytes, y.length = most → R a (b, y)) : Over (PMF.pure a) ((draws (List.replicate most (lawOf (drawBytes 32)))).map (b, ·)) R :=
  .of ((supported _).bind fun x _ ⟨e, m⟩ => e ▸ .pure (r x ((draws_length m).trans List.length_replicate))) (PMF.bind_const ..).symm rfl
theorem reread {α β : Type} [Inhabited β] (l : List α) (f : ℕ → β) : l.zipIdx.map (fun m => (m.1, (l.zipIdx.map fun r => (r.1, f r.2))[m.2]?.elim default (·.2))) = l.zipIdx.map fun m => (m.1, f m.2) :=
  List.map_congr_left fun m k => by simp [List.mem_zipIdx_iff_getElem?.1 k]
theorem undrawn' {α β : Type} (p : PMF β) (a : α) : PMF.pure a = p.map fun _ => a := (PMF.map_const ..).symm
def Lazy.all {ask : I.Ask} {cut : Ask → I.Part → I.Part} {n} {M : Fin n → Type} {P : ∀ i, Program (I.moded (M i)) A B} {Q : ∀ i, Program ((I.asking Ask).moded (M i)) A B'} (g : ∀ i, Lazy (P i) (Q i) ask cut less ok most) (start start') :
    Lazy (I := I.all M) { Program.all P with start } { Program.all (I := I.asking Ask) Q with start := start' } ask cut less ok most where
  Ahead H σ τ := σ.2 = τ.2 ∧ H.length = σ.2.length ∧ ∀ i, (g i).Ahead (only i σ.2 H) (σ.1 i) (τ.1 i)
  laid _ _ _ y r u := congrArg (List.findSome? · _) (funext fun i => (g i).laid _ _ _ y (r.2.2 i) fun h m => u h (only_mem m))
  turns := by
    rintro H ⟨σ, who⟩ ⟨τ, _⟩ ⟨i, m⟩ l a b T fine ⟨⟨⟩, e, r⟩
    dsimp only at e r
    simp only [Program.all, lazily, answeredBy_map', PMF.bind_map, comp_def, e, List.getElem?_concat_length, Option.elim_some, List.take_left', update_self, PMF.map_comp, update_idem, ← only_length (i := i) e]
    refine .of (((g i).turns _ _ _ m l a b T fine (r i)).map (f := fun x => (x.1, x.2.1, (update σ i x.2.2.1, who ++ [i]), x.2.2.2)) (g := fun y => (((y.1.1.1, y.1.1.2.1, update τ i y.1.1.2.2, who ++ [i]), y.1.2), y.2)) fun x y k => ⟨k.1, fun new => ?_⟩)
      (by simp only [PMF.map_bind, PMF.map_comp, comp_def]) (by simp only [PMF.map_bind, PMF.map_comp, comp_def])
    replace k := k.2 ⟨new.1, fun h m => new.2 h (only_mem m)⟩
    refine ⟨k.1, k.2.1, k.2.2.1, rfl, by simp [e], fun j => ?_⟩
    dsimp only; rw [only_append e]
    by_cases c : i = j
    · subst c; simpa using k.2.2.2
    · simpa [update_of_ne (Ne.symm c), c] using r j
  part := by
    rintro ⟨τ, who⟩ t a b'
    rcases e : who[t]? with _ | i
    · refine ⟨fun _ => False, fun _ => (none, τ, who), fun T => by simp only [Program.all, e]; exact undrawn' .., ?_⟩
      rintro H ⟨σ, _⟩ y w s b ⟨rfl : _ = who, long, r⟩ at' - - -
      exact absurd (List.getElem?_eq_none_iff.1 e) (by have := (List.getElem?_eq_some_iff.1 at').1; exact Nat.not_le.2 (long ▸ this))
    obtain ⟨R, K, law, lies⟩ := (g i).part (τ i) ((who.take t).count i) a b'
    refine ⟨R, fun y => ((K y).1, update τ i (K y).2, who), fun T => by simp only [Program.all, e, Option.elim_some, lazily, answeredBy_map', law T, PMF.map_comp]; rfl, ?_⟩
    rintro H ⟨σ, _⟩ y w s b ⟨rfl : _ = who, long, r⟩ at' u lw v
    obtain ⟨p, x, c, d⟩ := lies _ _ y w s b (r i) ((only_get e).trans at') u lw v
    refine ⟨p, by simp only [Program.all, e, Option.elim_some, x, RandomizedOracleAlgorithm.bind, update_eq_self], c, rfl, by simpa using long, fun j => ?_⟩
    dsimp only; rw [only_set, e]
    by_cases k : i = j
    · subst k; simpa using d
    · simpa [k, update_of_ne (Ne.symm k)] using r j
/-- The party keeps a log of the turns that it passes on, and its places follow the log. -/
structure Logs {M X : Type} (w : Wrap I M X) where
  log : w.State → List Bool
  place : ∀ s, w.place s = Kits.placed (log s)
  next : ∀ s m, log (w.next s m) = log s ++ [(w.pass s m).isLeft]
/-- The same party for other asks. -/
def _root_.FlashProve.Compiler.Star.Wrap.asking {M X : Type} (w : Wrap I M X) (Ask : Type) : Wrap (I.asking Ask) M X := { w with }
def Lazy.before {ask : I.Ask} {cut : Ask → I.Part → I.Part} {M X : Type} {w : Wrap I M X} (c : Logs w) {P : Program I A B} {Q} (g : Lazy P Q ask cut less ok most) :
    Lazy (Kits.before w P) (Kits.before (w.asking Ask) Q) ask cut less ok most where
  Ahead H σ τ := σ.1 = τ.1 ∧ H.length = (c.log σ.1).length ∧ g.Ahead (only true (c.log σ.1) H) σ.2 τ.2
  laid _ _ _ y r u := congrArg₂ Option.or (congrArg (w.top · y) r.1) (g.laid _ _ _ y r.2.2 fun h m => u h (only_mem m))
  turns := by
    rintro H ⟨s, σ⟩ ⟨_, τ⟩ m l a b T fine ⟨⟨⟩, e, r⟩
    have v := c.next s m; dsimp only at e r
    simp only [Kits.before, Wrap.asking]
    revert v; obtain m' | no := w.pass s m <;> intro v
    · simp only [Sum.elim_inl, lazily, answeredBy_map', PMF.bind_map, comp_def, c.place, v, e, Kits.placed, List.getElem?_concat_length, List.take_left', Sum.isLeft_inl, if_true, Option.elim_some, PMF.map_comp, ← only_length (i := true) e]
      refine .of ((g.turns _ _ _ m' l a b T fine r).map (f := fun x => (x.1, x.2.1, (w.next s m, x.2.2.1), x.2.2.2)) (g := fun y => (((y.1.1.1, y.1.1.2.1, w.next s m, y.1.1.2.2), y.1.2), y.2)) fun x' y k => ⟨k.1, fun new => ?_⟩)
        (by simp only [PMF.map_bind, PMF.map_comp, comp_def]) (by simp only [PMF.map_bind, PMF.map_comp, comp_def])
      replace k := k.2 ⟨new.1, fun h m => new.2 h (only_mem m)⟩
      exact ⟨k.1, k.2.1, k.2.2.1, rfl, by simp [v, e], by dsimp only; rw [v, only_append e]; simpa using k.2.2.2⟩
    simp only [Sum.elim_inr, lazily, RandomizedOracleAlgorithm.answeredBy, PMF.pure_bind, c.place, v, e, Kits.placed, List.getElem?_concat_length, Sum.isLeft_inr, Option.some.injEq, Bool.false_eq_true, if_false, Option.elim_none, PMF.pure_map, pure]
    exact spare fun y k => ⟨k, fun _ => ⟨rfl, rfl, rfl, rfl, by simp [v, e], by dsimp only; rw [v, only_append e]; simpa using r⟩⟩
  part := by
    rintro ⟨s, τ⟩ t a b'
    by_cases e : (c.log s)[t]? = some true; swap
    · refine ⟨fun _ => False, fun _ => (none, s, τ), fun T => by simp only [Kits.before, Wrap.asking, c.place, Kits.placed, if_neg e]; exact undrawn' .., ?_⟩
      rintro H ⟨_, σ⟩ y w' x b ⟨rfl : _ = s, long, r⟩ - - - -
      exact ⟨none, by simp only [Kits.before, c.place, Kits.placed, if_neg e]; rfl, rfl, rfl, by simpa using long, by dsimp only; rw [only_set, if_neg e]; exact r⟩
    obtain ⟨R, K, law, lies⟩ := g.part τ (((c.log s).take t).count true) a b'
    refine ⟨R, fun y => ((K y).1, s, (K y).2), fun T => by simp only [Kits.before, Wrap.asking, c.place, Kits.placed, if_pos e, Option.elim_some, lazily, answeredBy_map', law T, PMF.map_comp]; rfl, ?_⟩
    rintro H ⟨_, σ⟩ y w' x b ⟨rfl : _ = s, long, r⟩ at' u lw v
    obtain ⟨p, k, d, f⟩ := lies _ _ y w' x b r ((only_get e).trans at') u lw v
    exact ⟨p, by simp only [Kits.before, c.place, Kits.placed, if_pos e, Option.elim_some, k, RandomizedOracleAlgorithm.bind], d, rfl, by simpa using long, by dsimp only; rw [only_set, if_pos e]; exact f⟩
/-- Both start alike. -/
def Lazy.Starts {ask : I.Ask} {cut : Ask → I.Part → I.Part} {P : Program I A B} {Q} (g : Lazy P Q ask cut less ok most) : Prop :=
  ∀ T, Over (lazily P.start T) (lazily Q.start T) fun x y => x.1.1 = y.1.1 ∧ x.1.2.1 = y.1.2.1 ∧ x.2 = y.2 ∧ g.Ahead [] x.1.2.2 y.1.2.2
/-- The draws of each turn beside what was told. -/
def blocks (most : ℕ) (z : List Bytes) (kept : List B) : List (List Bytes × B) := kept.zipIdx.map fun x => ((z.drop (x.2 * most)).take most, x.1)
theorem blocks_get {z} {kept : List B} {i} : (blocks most z kept)[i]? = kept[i]?.map ((z.drop (i * most)).take most, ·) := by simp [blocks, List.getElem?_zipIdx]; cases kept[i]? <;> rfl
theorem block_get {z : List Bytes} {a j} (lt : j < most) : ((z.drop a).take most).getD j [] = z.getD (a + j) [] := by simp [List.getD_eq_getElem?_getD, lt]
/-- From programs to worlds, with the first answers kept. -/
def Lazy.world [Inhabited I.Package] {ask : I.Ask} {cut : Ask → I.Part → I.Part} {P : Program I A B} {Q} (g : Lazy P Q ask cut less ok most) {T₀}
    (fresh : Over (lazily P.start T₀) (lazily Q.start T₀) fun x y => x.1.1 = y.1.1 ∧ x.1.2.1 = y.1.2.1 ∧ x.2 = y.2 ∧ g.Ahead [] x.1.2.2 y.1.2.2)
    (leak : VerifiableInference.Batch I.Mode → PMF (A × B)) (fine : ∀ b, ∀ told ∈ (leak b).support, ok told.1 told.2) (count) :
    Ajar (eagerWorld ask cut (((P.simulatorFrom T₀).extend (same I).remembering).world leak count)) (((Q.simulatorFrom T₀).extend (same (I.asking Ask)).remembering).world (fun b => (leak b).map (Prod.map id less)) count) (lawOf (drawBytes 32)) [] Hit count most where
  Ahead n z σ τ := (σ.1.1.1 = τ.1.1 ∧ σ.1.1.2.2 = τ.1.2.2 ∧ σ.2 = σ.1.2.length ∧ τ.2 = σ.1.2.map less) ∧ (z.length = σ.2 * most ∧ σ.2 + n = count) ∧ g.Ahead (blocks most z σ.1.2) σ.1.1.2.1 τ.1.2.1
  made τ := τ.2.length * most
  long _ _ _ _ r := ⟨by rw [r.2.1.1, r.1.2.2.2, List.length_map, r.1.2.2.1], by rw [r.2.1.1, ← add_mul, r.2.1.2]⟩
  start := by
    simp only [eagerWorld, ServiceSimulator.world, ServiceSimulator.extend, Program.simulatorFrom, Program.simulator, same, Extension.remembering, bind, pure, RandomizedOracleAlgorithm.bind, RandomizedOracleAlgorithm.answeredBy, PMF.bind_map, PMF.pure_bind, PMF.map_bind, PMF.pure_map, comp_def]
    exact fresh.bind fun x y k => .pure ⟨k.1, k.2.1, ⟨rfl, k.2.2.1, rfl, rfl⟩, by simp, k.2.2.2⟩
  draw := rfl
  query := by
    rintro n z ⟨⟨⟨⟨log, _⟩, σ, T⟩, kept⟩, t⟩ ⟨⟨_, τ, _⟩, _⟩ y ⟨⟨⟨⟩, ⟨⟩, w⟩, v, r⟩ u
    have e := g.laid _ _ _ y r fun h m x k => u x (by obtain ⟨_, -, rfl⟩ := List.mem_map.1 m; exact List.mem_of_mem_drop (List.mem_of_mem_take k))
    simp only [eagerWorld, ServiceSimulator.world, ServiceSimulator.extend, Program.simulatorFrom, Program.simulator, same, Extension.remembering] at e ⊢
    obtain _ | d := List.lookup y log <;> simp only [e, Option.elim, bind, pure, RandomizedOracleAlgorithm.bind, RandomizedOracleAlgorithm.answeredBy, PMF.bind_map, PMF.pure_bind, PMF.bind_bind, PMF.map_bind, PMF.pure_map, comp_def]
    · obtain _ | d := Q.laid τ y <;> simp only [Star.ask, Option.elim, bind, pure, RandomizedOracleAlgorithm.answeredBy, PMF.pure_bind, PMF.bind_bind]
      exacts [.both fun _ => .pure ⟨rfl, ⟨rfl, rfl, w⟩, v, r⟩, .pure ⟨rfl, ⟨rfl, rfl, w⟩, v, r⟩]
    · exact .pure ⟨rfl, ⟨rfl, rfl, w⟩, v, r⟩
  batch := by
    rintro ⟨⟨⟨log, _⟩, τ, T⟩, kept'⟩ b n z ⟨⟨⟨_, σ, _⟩, kept⟩, t⟩ ⟨⟨⟨⟩, ⟨⟩, w, w'⟩, v, r⟩
    dsimp only at w w' v r; subst w w'
    simp only [eagerWorld, ServiceSimulator.world, ServiceSimulator.extend, Program.simulatorFrom, Program.simulator, same, Extension.remembering, bind, pure, RandomizedOracleAlgorithm.bind, RandomizedOracleAlgorithm.answeredBy, PMF.bind_map, PMF.pure_bind, PMF.bind_bind, comp_def,
      List.getElem?_concat_length, Option.elim_some, PMF.map_bind, PMF.pure_map]
    refine (supported _).bind ?_
    rintro told _ ⟨rfl, m⟩
    simp only [reread]
    have k := g.turns _ σ τ b.mode b.corrupted told.1 told.2 T (fine _ _ m) r
    rw [show (blocks most z kept).length = kept.length by simp [blocks]] at k
    refine .of (k.map (f := fun x => ((b.mode, x.1, b.corrupted.zipIdx.map fun m => (m.1, x.2.1 m.2)), (((log, ()), x.2.2.1, x.2.2.2), kept ++ [told.2]), kept.length + 1))
      (g := fun y => (((b.mode, y.1.1.1, b.corrupted.zipIdx.map fun m => (m.1, y.1.1.2.1 m.2)), ((log, ()), y.1.1.2.2, y.1.2), kept.map less ++ [less told.2]), y.2)) fun x y k new => ?_)
      (by simp only [PMF.map_bind, PMF.map_comp, comp_def]; rfl) (by simp only [PMF.map_bind, PMF.map_comp, comp_def]; rfl)
    have u := k.2 ⟨new.1, fun h m s a c => new.2 s a (by obtain ⟨_, -, rfl⟩ := List.mem_map.1 m; exact List.mem_of_mem_drop (List.mem_of_mem_take c))⟩
    have e : blocks most (z ++ y.2) (kept ++ [told.2]) = blocks most z kept ++ [(y.2, told.2)] := by
      simp only [blocks, List.zipIdx_append, List.map_append, List.zipIdx_singleton, List.map_cons, List.map_nil, zero_add, ← v.1, List.drop_left, List.take_of_length_le k.1.le]
      refine congrArg (· ++ _) (List.map_congr_left fun x m => ?_)
      have := Nat.mul_le_mul_right most (Nat.succ_le_of_lt (List.snd_lt_of_mem_zipIdx m)); rw [Nat.succ_mul, add_zero] at this
      rw [List.drop_append_of_le_length (by omega), List.take_append_of_le_length (by rw [List.length_drop]; omega)]
    exact ⟨by rw [u.1, u.2.1], ⟨rfl, u.2.2.1, by simp, by simp⟩, ⟨by rw [List.length_append, v.1, k.1, add_one_mul], by have := v.2; dsimp only; omega⟩, e ▸ u.2.2.2⟩
  part := by
    rintro ⟨⟨⟨log, _⟩, τ, T⟩, kept'⟩ i a
    rcases e : kept'[i]? with _ | b'
    · refine ⟨fun _ => False, fun _ => (none, ((log, ()), τ, T), kept'), by simp only [ServiceSimulator.world, e]; exact undrawn' .., ?_⟩
      rintro n z ⟨⟨⟨_, σ, _⟩, kept⟩, t⟩ y w ⟨⟨⟨⟩, ⟨⟩, c, rfl⟩, v, r⟩ lw same'
      obtain rfl : w = z := List.ext_getElem lw fun j u u' => by simpa [List.getD_eq_getElem?_getD, u, u'] using (same' j).symm
      have e' : kept[i]? = none := by simpa using e
      exact ⟨_, by simp only [eagerWorld, ServiceSimulator.world, e']; exact PMF.pure_map .., ⟨rfl, rfl, c, rfl⟩, v, r⟩
    obtain ⟨R, K, law, lies⟩ := g.part τ i a b'
    have lt := Nat.mul_le_mul_right most (Nat.succ_le_of_lt (List.getElem?_eq_some_iff.1 e).1); rw [Nat.succ_mul] at lt
    let at' (y : List Bytes) := (y.drop (i * most)).take most
    refine ⟨fun j => i * most ≤ j ∧ j < i * most + most ∧ R (j - i * most), fun y => ((K (at' y)).1, ((log, ()), (K (at' y)).2, T), kept'), ?_, ?_⟩
    · simp only [ServiceSimulator.world, ServiceSimulator.extend, Program.simulatorFrom, Program.simulator, same, Extension.remembering, bind, pure, RandomizedOracleAlgorithm.bind, RandomizedOracleAlgorithm.answeredBy, PMF.bind_map, PMF.pure_bind, comp_def, e, Option.elim_some, law T, PMF.map_comp, PMF.map_bind, PMF.pure_map]
      exact draws_block _ (show _ = i * most + (most + (kept'.length * most - (i * most + most))) by omega) fun y => ((K y).1, ((log, ()), (K y).2, T), kept')
    rintro n z ⟨⟨⟨_, σ, _⟩, kept⟩, t⟩ y w ⟨⟨⟨⟩, ⟨⟩, c, rfl⟩, v, r⟩ lw same'
    obtain ⟨b, e', rfl⟩ := Option.map_eq_some_iff.1 (List.getElem?_map .. ▸ e)
    dsimp only at c v r; rw [List.length_map] at lt; dsimp only at lt
    obtain ⟨p, k, d, f⟩ := lies _ σ (at' y) (at' w) (at' z) b r (blocks_get.trans (by rw [e']; rfl)) rfl (by simp only [at', List.length_take, List.length_drop]; rw [lw, v.1, c]; omega) fun j u => by
      simp only [at', block_get u, same' (i * most + j), Nat.le_add_right, Nat.add_lt_add_iff_left, u, true_and, Nat.add_sub_cancel_left]
    refine ⟨_, ?_, ⟨rfl, rfl, c, rfl⟩, ⟨lw.trans v.1, v.2⟩, Eq.mp (congrArg (g.Ahead · _ _) ?_) f⟩
    · simp only [eagerWorld, ServiceSimulator.world, ServiceSimulator.extend, Program.simulatorFrom, Program.simulator, same, Extension.remembering, bind, pure, RandomizedOracleAlgorithm.bind, RandomizedOracleAlgorithm.answeredBy, PMF.pure_bind, PMF.pure_map, e', Option.elim_some, k, d]; rfl
    refine List.ext_getElem? fun j => ?_
    by_cases u : i = j
    · subst u; rw [List.getElem?_set_self (by simpa [blocks] using (List.getElem?_eq_some_iff.1 e').1), blocks_get, e']; rfl
    rw [List.getElem?_set_ne u, blocks_get, blocks_get]
    refine congrArg (fun x => Option.map (x, ·) _) (List.ext_getElem (by simp [lw]) fun x a a' => ?_)
    have lx : x < most := by simp at a; omega
    have := same' (j * most + x)
    rw [if_neg (by rintro ⟨h₁, h₂, -⟩; exact u (by have := Nat.div_add_mod' (j * most + x) most; nlinarith [Nat.lt_of_mul_lt_mul_right (show i * most < (j + 1) * most by rw [add_one_mul]; omega), Nat.lt_of_mul_lt_mul_right (show j * most < (i + 1) * most by rw [add_one_mul]; omega)])), ← block_get lx, ← block_get lx] at this
    rwa [List.getD_eq_getElem _ _ a, List.getD_eq_getElem _ _ a'] at this
end FlashProve.Compiler.OwnSlot
