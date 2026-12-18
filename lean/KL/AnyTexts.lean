-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/AnyTexts.lean: equal files give equal programs. -/
import KL.FirstBytes
import KL.AnyPrograms
namespace KL.Bridge
open Klv Main _root_.KL.Run
open Quick.Run (L)
theorem bind_ok {ε α β} {x : Except ε α} {f : α → Except ε β} {b} : x >>= f = .ok b ↔ ∃ a, x = .ok a ∧ f a = .ok b := by cases x <;> simp [bind, Except.bind]
theorem ite_bind {ε α β} {c} [Decidable c] {x y : Except ε α} {f : α → Except ε β} : (if c then x >>= f else y >>= f) = (if c then x else y) >>= f := by split <;> rfl
theorem data_eq {F : Sheet} {t t'} (e : tapesIn (F.data t) = tapesIn (F.data t')) : F.data t = F.data t' := by
  unfold tapesIn Sheet.data at *; generalize F.given = l at e ⊢
  induction l with
  | nil => rfl
  | cons q l ih => obtain ⟨_, _ | _ | _ | _ | _ | _⟩ := q <;> simp only [List.filterMap_cons, List.cons.injEq] at e ⊢ <;> simp only [*, and_self]
def onceOf (k : String) (a b : Option ByteArray) : Except String (Option (Sheet × Tie)) := do
  (← a.mapM fun a => (Parse.read Sheet a).mapError (s!"{k}: " ++ ·)).mapM fun F => do let (r, a, z) ← Parse.read (ℕ × ℕ × ℕ) (b.getD .empty); pure (F, (⟨F.moves, r, a, z⟩ : Tie))
variable {src src' : Sources} {T T' : Papers} (a : papers src = .ok (T, true))
include a
theorem halves : let o k := (onceOf k (src k) (src (k ++ ".tie"))).toOption.join; ∃ t c r l f b i c' r' l' f' b' i',
    T.model = half t (Main.bare c r l f b i) (o "once") (o "once2") (o "link") (o "link2") ∧ T.guard = half t (Main.bare c' r' l' f' b' i') (o "gonce") (o "gonce2") (o "glink") (o "glink2") := by
  unfold papers at a; dsimp only at a; split at a; swap; · cases a
  simp only [ite_bind, bind_ok] at a
  obtain ⟨_, -, o, e, _, -, _, -, _, -, a⟩ := a
  replace e : programs.mapM (fun k => onceOf k (src k) (src (k ++ ".tie"))) = .ok o := List.mapM_map.symm.trans e
  simp only [programs, List.mapM_cons, List.mapM_nil, bind_ok] at e
  obtain ⟨_, e0, _, ⟨_, e1, _, ⟨_, e2, _, ⟨_, e3, _, ⟨_, e4, _, ⟨_, e5, _, ⟨_, e6, _, ⟨_, e7, _, ⟨⟩, ⟨⟩⟩, ⟨⟩⟩, ⟨⟩⟩, ⟨⟩⟩, ⟨⟩⟩, ⟨⟩⟩, ⟨⟩⟩, ⟨⟩⟩ := e
  simp only [e0, e1, e2, e3, e4, e5, e6, e7]
  split at a <;> simp only [bind_ok, pure_bind] at a
  · obtain ⟨_, -, a⟩ := a; cases (Prod.mk.inj (Except.ok.inj a)).1; exact ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, rfl, rfl⟩
  · obtain ⟨_, -, _, -, a⟩ := a; cases (Prod.mk.inj (Except.ok.inj a)).1; exact ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, rfl, rfl⟩
variable (b : papers src' = .ok (T', true))
include b
theorem half_same (guard : Bool) (files : ∀ r ∈ rolesOf guard.toNat, src r = src' r) : let h := if guard then T.guard else T.model; let h' := if guard then T'.guard else T'.model
    tapesIn h.data = tapesIn h'.data → (h.code, h.rows, h.tail) = (h'.code, h'.rows, h'.tail) → { h with frame := h'.frame, bound := h'.bound, indexFrame := h'.indexFrame } = h' := by
  have k {t t' c r l f b i c' r' l' f' b' i'} (w x y z) : let h := half t (Main.bare c r l f b i) w x y z; let h' := half t' (Main.bare c' r' l' f' b' i') w x y z
      tapesIn h.data = tapesIn h'.data → (h.code, h.rows, h.tail) = (h'.code, h'.rows, h'.tail) → { h with frame := h'.frame, bound := h'.bound, indexFrame := h'.indexFrame } = h' := by
    cases w <;> simp +contextual only [half, Main.bare, Option.elim_none, Option.elim_some, Prod.mk.injEq, Half.mk.injEq, true_and, and_true, and_self, implies_true]
    exact fun e _ => data_eq e
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, x, y⟩ := halves a; obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, x', y'⟩ := halves b
  cases guard <;> simp only [rolesOf, Bool.toNat, cond, List.flatMap_cons, List.flatMap_nil, List.cons_append, List.nil_append, List.forall_mem_cons] at files <;> simp only [files] at x y
  · simp only [Bool.false_eq_true, if_false, x, x']; exact k _ _ _ _
  · simp only [if_true, y, y']; exact k _ _ _ _
theorem half_eq (guard : Bool) (files : ∀ r ∈ rolesOf guard.toNat, src r = src' r) (keyed : keyedAt T guard.toNat = keyedAt T' guard.toNat) : let h := if guard then T.guard else T.model; let h' := if guard then T'.guard else T'.model
    tapesIn h.data = tapesIn h'.data → (h.code, h.rows, h.tail) = (h'.code, h'.rows, h'.tail) → { h with frame := h'.frame, bound := h'.bound } = h' := fun x y => by
  have := half_same a b guard files x y; rwa [← keyed_once guard keyed] at this
theorem batch_eq (files : ∀ r ∈ rolesOf 2, src r = src' r) (tapes : tapesIn T.data = tapesIn T'.data) :
    T' = { T with model := T'.model, guard := T'.guard, certs := T'.certs, kinds := T'.kinds, describe := T'.describe, states := T'.states, indexFrame := T'.indexFrame } := by
  simp only [rolesOf, List.forall_mem_cons] at files
  unfold papers shutIn listedIn at a b; dsimp only at a b; simp only [files] at a
  cases e : src' "batch" <;> rw [e] at a b; · cases a
  simp only [ite_bind, bind_ok] at a b
  obtain ⟨_, u, _, -, _, v, _, -, _, w, a⟩ := a; obtain ⟨_, u', _, -, _, v', _, -, _, w', b⟩ := b
  cases u.symm.trans u'; cases v.symm.trans v'; cases w.symm.trans w'
  split at a <;> rename_i k <;> [rw [if_pos k] at b; rw [if_neg k] at b] <;> simp only [bind_ok, pure_bind] at a b
  · obtain ⟨_, u, a⟩ := a; obtain ⟨_, u', b⟩ := b; cases u.symm.trans u'
    cases (Prod.mk.inj (Except.ok.inj a)).1; cases (Prod.mk.inj (Except.ok.inj b)).1; dsimp only at *; rw [data_eq tapes]
  · obtain ⟨_, v, _, u, a⟩ := a; obtain ⟨_, v', _, u', b⟩ := b; cases u.symm.trans u'; cases v.symm.trans v'
    cases (Prod.mk.inj (Except.ok.inj a)).1; cases (Prod.mk.inj (Except.ok.inj b)).1; dsimp only at *; rw [data_eq tapes]
omit a b
theorem draws_eq {K K' : Kinds} {all ms} (e : drawnKinds K all = drawnKinds K' all) (m : ms ∈ all) {G G' : Ground HashCore.F128.p128} (g : G.gen = K.gen _) (g' : G'.gen = K'.gen _) : Draws G G' ms := fun d q k => funext fun _ => val_congr fun kind s b x => by
  have := List.map_inj_left.1 e kind (List.mem_eraseDups.2 (List.mem_flatMap.2 ⟨ms, m, List.mem_flatMap.2 ⟨_, d, List.mem_filterMap.2 ⟨q, k, by obtain ⟨_, _, _⟩ := q; cases x; rfl⟩⟩⟩))
  simp only [Prod.mk.injEq, true_and] at this
  rw [g, g', gen_congr this.1 this.2]
theorem tries_mem (h : Half) (l s) : ((h.tries l).at s).moves ∈ movesOf h := by
  obtain ⟨_, _, _, _, _, ⟨_, _ | _⟩, _, _ | ⟨_, _ | _⟩⟩ := h <;> cases l <;> cases s <;> simp [movesOf, Half.tries, Tries.at]
/-- All that an index's text holds but the digests of its data. -/
def indexHead (T : Papers) := let I := T.index; ((I.labels, I.made, kindsOf T), (frontOf T, I.words), (readsOf T).map (T.part.data.lookup ·))
theorem feeds_eq (e : indexHead T = indexHead T') {G G' : Ground HashCore.F128.p128} (g : G.gen = T.kinds.gen _) (g' : G'.gen = T'.kinds.gen _) (f : _ → FlashProve.Compiler.Bytes) :
    make G (rawOf T.index.counts (T.index.pieces.map f)) T.index.made = make G' (rawOf T'.index.counts (T'.index.pieces.map f)) T'.index.made := by
  simp only [indexHead, Prod.mk.injEq] at e
  obtain ⟨⟨labels, made, kinds⟩, -⟩ := e
  rw [kindsOf, kindsOf, ← made, List.map_inj_left] at kinds
  simp only [Index.counts, Index.pieces, ← labels, ← made]
  refine make_congr (fun q m => funext fun _ => val_congr fun kind s b x => ?_) _
  have := kinds q m; obtain ⟨_, _, _⟩ := q; cases x
  rw [g, g', gen_congr (Prod.mk.inj this).1 (Prod.mk.inj this).2]
end KL.Bridge
