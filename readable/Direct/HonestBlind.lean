-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- No step sees a reader's array, so the readers' checks of a run have their form. -/
import Direct.HonestReaders
import Direct.Played
import Direct.Twins.Readers
noncomputable section
namespace Readable.Direct
open KL
variable [Setting] {i : ℕ}
theorem Acted.unseen {last result c ω t} (h : Acted last result c ω t) (low : i < 2 ^ 25 ∧ i ≠ indexAns)
    (new : (∀ a ∈ [Seen.leaf i, .sealed i], ¬ω.seen a) ∧ (∀ q ∈ c.data, q.1 ≠ i) ∧ .leaf i ∉ c.marks) : .leaf i ∉ last.marks := by
  have next (c : Script) b : i ≠ c.next b := by unfold Script.next; omega
  have computed (c : Script) : i ≠ c.computed := by unfold Script.computed; omega
  have more {ω : World} {l p} (x : ∀ a ∈ [Seen.leaf i, .sealed i], ¬ω.seen a) (y : .leaf i ∉ l ∧ .sealed i ∉ l) :
      ∀ a ∈ [Seen.leaf i, .sealed i], ¬(ω.and l p).seen a := fun a m u => u.elim (x a m) (by simp at m; rcases m with rfl | rfl; exacts [y.1, y.2])
  induction h
  case accept => exact new.2.2
  case mark a _ seen _ ih => exact ih ⟨new.1, new.2.1, fun m => (List.mem_cons.1 m).elim (fun e => new.1 _ (.head _) (e ▸ seen)) new.2.2⟩
  case send sealed _ _ _ _ _ _ ih => exact ih 0 ⟨more new.1 (by cases sealed <;> simp [next]), new.2⟩
  case query sealed _ _ _ _ _ _ _ _ _ ih => exact ih 0 ⟨more new.1 (by cases sealed <;> simp [next]), new.2⟩
  case reveal seen _ _ ih => exact ih 0 ⟨more new.1 (by simpa using fun e : i = _ => new.1 _ (.tail _ (.head _)) (e ▸ seen.1)), new.2⟩
  case listed m _ ih => exact ih 0 ⟨more new.1 (by simpa using (new.2.1 _ m.1).symm), new.2⟩
  case list ih => exact ih ⟨new.1, fun q m => (Array.mem_push.1 m).elim (new.2.1 q) fun e => by rw [e]; unfold listedNumber; dsimp only; omega, new.2.2⟩
  case index le _ _ _ _ ih => exact ih 0 0 ⟨more (fun a m u => new.1 a m (le.1.2.2.1 a u)) (by simp [low]), new.2⟩
  case advise ih => exact ih ⟨more (p := ⊤) new.1 (by simp; omega), new.2⟩
  all_goals rename_i ih; first | exact ih new | exact ih ⟨more new.1 (by simp [next, computed]), new.2⟩ | exact ih 0 ⟨more new.1 (by simp [next, computed]), new.2⟩
variable {α β : Type} [Sem α β] {m : P α} {v : V β} {choices a s}
theorem unseen (h : den .bare m v) (run : m (opening choices) = .ok a s) (low : i < 2 ^ 25 ∧ i ≠ indexAns) (hidden : i ∉ Setting.shown) :
    ∃ ω b st, den ω a b ∧ Means ω s st ∧ ¬ω.seen (.leaf i) := by
  by_contra! no
  exact (h _ le_rfl _ _ _ _ (fun _ _ => .accept []) { s.script with marks := [.leaf i] } [] .start run
    fun _ _ _ _ d e => .mark (no _ _ _ d e) (.accept .nil)).unseen low ⟨List.forall_mem_cons.2 ⟨hidden, List.forall_mem_singleton.2 id⟩, by simp [opening, Transcript.script], nofun⟩ (.head _)
omit [Setting] in
theorem forM_checkOwn {l : List ((Own → Leaf) → Ex)} {s s' : Transcript} (run : l.forM (fun e => checkOwn fun read => arr ; e read) s = .ok () s') :
    s.checks.toList ++ l.map (fun e => ⟨[], settle s.classed (e (fun x => { x with number := x.number % (s.owns + 1) }.leaf) 0).1⟩) ⊆ s'.checks.toList := by
  induction l generalizing s with
  | nil => cases run; simp
  | cons e l ih =>
    by_cases n : 1 < s.owns + 1
    · have := ih (s := { s with checks := s.checks.push ⟨[], settle s.classed (e (fun x => { x with number := x.number % (s.owns + 1) }.leaf) 0).1⟩ }) (by
        rw [← run, settle]; simp only [List.forM, checkOwn, require, bind, EStateM.bind, get, getThe, MonadStateOf.get, EStateM.get, n]; rfl)
      simpa using this
    · simp [List.forM, checkOwn, require, bind, EStateM.bind, get, getThe, MonadStateOf.get, EStateM.get, n, throw, throwThe, MonadExceptOf.throw, EStateM.throw] at run
/-- **The checks of a run that ends with those of its readers.** -/
theorem pinned_run {m : P (α × List OwnCheck)} {v : V (β × List OwnCheck.V)} {a s'} {bits : Own} (h : den .bare m v) (run : m (opening choices) = .ok a s)
    (hidden : ∀ n, ownNumber n ∉ Setting.shown) (last : checkReaders bits a.2 s = .ok () s') :
    Fastened ((List.range (bits.number + 1)).map ownNumber) bits.leaf.id s'.checks.toList ∧ 0 < bits.number := by
  obtain ⟨_, _, _, -, means⟩ := means_last h run
  simp only [checkReaders, parameters, require, bind, EStateM.bind, get, getThe, MonadStateOf.get, EStateM.get, pure, EStateM.pure] at last
  split at last; swap; · cases last
  rename_i e; split at e; swap; · cases e
  cases e
  obtain ⟨owns, small, some, each⟩ := of_decide_eq_true ‹_›
  simp only [List.any_eq_true, List.all_eq_true, decide_eq_true_eq] at some each
  replace last := forM_checkOwn last
  rw [← owns] at last
  generalize rd : (fun x : Own => { x with number := x.number % (bits.number + 1) }.leaf) = read at last
  have id o : (read o).id = ownNumber (o.number % (bits.number + 1)) := rd ▸ rfl
  have told : (read bits).id = bits.leaf.id := by rw [id, Nat.mod_eq_of_lt (Nat.lt_succ_self _)]; rfl
  have pos : 0 < bits.number := let ⟨x, m, _⟩ := some; (each x m).2.2.pos
  have range n : ownNumber n < 2 ^ 25 ∧ ownNumber n ≠ indexAns := by unfold ownNumber; split; exacts [by decide, by unfold indexAns; omega]
  have other {o : Own} (x : 0 < o.number ∧ o.number < bits.number) : (read o).id ∉ [mask, (read bits).id] := by
    simp only [id, Nat.mod_eq_of_lt (Nat.lt_succ_self _), Nat.mod_eq_of_lt (x.2.trans (Nat.lt_succ_self _)), ownNumber, if_neg x.1.ne', if_neg pos.ne', mask]
    simp; omega
  have seen n : ∀ x ∈ a.2, ∃ ω y, den ω x y ∧ ω.level = 0 ∧ ¬ω.seen (.leaf (ownNumber n)) := fun x m => by
    obtain ⟨ω, b, _, d, u, w⟩ := unseen h run (range n) (hidden n)
    obtain ⟨j, lt, rfl⟩ := List.getElem_of_mem m
    exact ⟨ω, _, List.Forall₂.get d.2 lt (d.2.length_eq ▸ lt), u.level.1, w⟩
  obtain ⟨reads, sub, k⟩ := told ▸ pinned_checks (all := a.2) (own := (List.range (bits.number + 1)).map ownNumber)
    (fun o => ⟨id o ▸ (range _).1.trans (by decide), id o ▸ List.mem_map_of_mem (List.mem_range.2 (Nat.mod_lt _ (Nat.succ_pos _)))⟩) (id _)
    (by rw [told, Own.leaf, ownNumber, if_neg pos.ne', mask]; dsimp only; omega)
    (by rw [told, Own.leaf, ownNumber, if_neg pos.ne', mask, wordsNumber]; simp; omega) some fun x m => ⟨(each x m).1, other (each x m).2, fun p => by
      obtain ⟨_, _, d, -⟩ := seen 0 x m
      exact ((OwnCheck.coin.den d).2.resolve_left fun z => p.ne' z.1).1, fun i mi j u => by
      obtain ⟨n, rfl⟩ : ∃ n, i = ownNumber n := by simp only [List.mem_cons, List.not_mem_nil, or_false] at mi; exact mi.elim (⟨0, ·⟩) (⟨_, ·.trans (id _)⟩)
      obtain ⟨ω, y, d, level, w⟩ := seen n x m
      let l := ((List.range (2 ^ 25)).filter (· ≠ ownNumber n)).map Seen.leaf
      have := (OwnCheck.rest.den d _ (ω.le_and l fun _ _ _ _ => False) _ (fun o => ⟨⟨(if 0 < o.number ∧ o.number < bits.number then o else x.holder).shape, 0⟩, none⟩)
        (fun ω' le o _ e => by
          cases den_eq e
          have ne : (read (if 0 < o.number ∧ o.number < bits.number then o else x.holder)).id ≠ ownNumber n := fun z => by
            split at z; exacts [other ‹_› (z ▸ mi), other (each x m).2 (z ▸ mi)]
          exact ⟨rd ▸ rfl, ⟨.inl (id _ ▸ (range _).1.trans (by decide)), le.2.2.1 _ (.inr (List.mem_map_of_mem (List.mem_filter.2
            ⟨List.mem_range.2 (id _ ▸ (range _).1), decide_eq_true ne⟩))), nofun⟩, fun z t => (le.2.1 z t).2.elim⟩) j (level.trans_le j.zero_le)).1.2
      obtain ⟨t, b, f, c, u⟩ := mem_ids.1 u
      have r := (range n).1
      obtain ⟨_, rfl⟩ | ⟨_, _, _, z⟩ | ⟨z, -⟩ := (this t b).1 f c
      · have := List.mem_singleton.1 u; omega
      · rw [z] at u; have := List.mem_singleton.1 u; omega
      · refine ((z _ u).resolve_right fun a => by have := a.2.1; omega).2.elim w fun z => ?_
        obtain ⟨_, z, ⟨⟩⟩ := List.mem_map.1 z
        exact of_decide_eq_true (List.mem_filter.1 z).2 rfl⟩
  exact ⟨⟨reads, fun _ m => last (List.mem_append_right _ (sub m)), k⟩, pos⟩
end Readable.Direct
