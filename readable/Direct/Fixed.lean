-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Rules for the index and the delegation point. -/
import Direct.Logic
import Direct.Choices
import Protocol.Circuit
set_option linter.unusedSectionVars false
noncomputable section
namespace Readable.Direct
open KL
variable [Setting] {ω ω' : World} {s : Transcript} {st : State}
instance : Plain Circuit := {}
theorem bind_ok {α β} {m : P α} {f : α → P β} {b t} (h : (m >>= f) s = .ok b t) : ∃ a u, m s = .ok a u ∧ f a u = .ok b t := by
  cases e : m s <;> simp [bind, EStateM.bind, e] at h; exact ⟨_, _, rfl, h⟩
theorem require_ok {β b why y t} {f : Unit → P β} (h : (require b why >>= f) s = .ok y t) : b ∧ f () s = .ok y t := by
  cases b; exacts [(nomatch h), ⟨rfl, h⟩]

def V.handOver (x : Circuit) (outputs : LeafV) (more : List LeafV) : V LeafV := fun k s =>
  .given (fun y => Setting.parameters.direct ∨ x.Holds (y :: more.map (·.entry)) outputs) fun y =>
    k { shape := [x.cards * x.fed], entry := y } { s with known := 0 }
@[den] theorem den_handOver {x a b l m} (h : den ω a b) (g : den ω l m) : den ω (handOver x a l) (V.handOver x b m) := by
  intro ω' le s st y s' k last result means run go
  obtain ⟨p, ⟨⟩⟩ := require_ok run
  simp only [means.handed, decide_eq_true_eq, Bool.not_eq_true', Option.isSome_eq_false_iff, Option.isNone_iff_eq_none] at p
  have holds {a : Leaf} {b} (h : den ω a b) : ω'.Holds a.id b.entry := let h := Sem.mono le h; ⟨h.2.1.2.1, h.2.2⟩
  let X : Circuit := { x with inputs := s.script.next :: l.map (·.id), outputs := a.id, words := if s.share != 0 then some wordsNumber else none }
  have := Acted.handOver (last := last) (result := result) (X := X) (more := m.map (·.entry)) (next := fun y => k { shape := [x.cards * x.fed], entry := y } { st with known := 0 })
    p.1 (by simp [X, means.plain.2.2.1]) (by simpa [p.2] using means.unread.1) rfl (List.forall₂_map_left_iff.2 (List.forall₂_map_right_iff.2 (g.imp fun _ _ => holds))) (holds h) fun y => by
    have up := ω'.le_and [.leaf s.script.next] fun τ _ _ _ => τ s.script.next = y
    convert go _ up { shape := [x.cards * x.fed], entry := y } { st with known := 0 }
      ⟨rfl, ⟨.inl (by simp; omega), .inr (.head _), nofun⟩, fun z u => u.2⟩ { Means.shows (s := { s with names := #[default] }) (sealed := false) { means with early := by simp } (by simp) with
      early := by simp, known := ⟨[], .nil, rfl⟩, handed := rfl } using 1
    exacts [by simp [X, Script.next, Transcript.script, Script.named], rfl]
  rwa [show X.Holds = x.Holds from funext₂ fun _ _ => propext ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.1, h.2⟩⟩] at this

def V.sealIndex (n : ℕ) (kinds : Run.Kinds) (a : ArrV) : V (WordV × LeafV) := fun k s =>
  let length := a.shape[0]!; let rows := a.shape[1]!; let v := clip (tops a.shape) a
  if 0 < n ∧ 0 < length ∧ 0 < rows then
    .given (fun f => f = coded n length rows (Setting.start 0) v (Setting.start indexErrors) ∧ Generates kinds ∧ Setting.rows = rows) fun f =>
      .given (· = coded 2 length rows (Setting.start indexZ) v 0) fun y =>
        k (⟨⟨indexWord, n, rows, true⟩, f⟩, { shape := [2, rows], entry := y }) s
  else .fail
theorem den_index {n length width all v} (lay : ∀ ω, den ω (layIndex length width all) v) :
    den ω (defineIndex n length width all) (v >>= V.sealIndex n (all.flatMap (·.2.kinds))) := by
  intro ω₀ _ s st y s' k last result means run go
  obtain ⟨p, r₀⟩ := require_ok run
  obtain ⟨_, _, r₁, ⟨⟩⟩ := bind_ok r₀
  obtain ⟨a, t, q, r₂⟩ := bind_ok r₁
  clear run r₀ r₁
  simp only [decide_eq_true_eq, Array.isEmpty_iff] at p
  rw [← p.2.1] at q
  refine lay ω₀ ω₀ le_rfl { s with defined := {} } st _ _ _ last result
    { means with defined := by simp, binary := by simp, late := by simp } q fun ω le b st' h now => ?_
  obtain ⟨_, _, ⟨⟩, r⟩ := bind_ok r₂
  obtain ⟨len, rows, shape⟩ : ∃ u v, a.shape = [u, v] := by
    rcases e : a.shape with _ | ⟨_, _ | ⟨_, _ | _⟩⟩ <;> rw [e] at r <;> first | exact ⟨_, _, rfl⟩ | cases r
  rw [shape] at r
  obtain ⟨u, ⟨⟩⟩ := require_ok r
  simp only [decide_eq_true_eq, Array.isEmpty_iff,
    Option.isNone_iff_eq_none] at u
  obtain ⟨u1, u2, u3, u4, u5, ⟨u6, u9⟩, pos, ⟨u7, few, digit⟩, u8⟩ := u
  have value := body_means now.level h
  have vars : a.body.1 = [⟨len - 1, 0⟩, ⟨rows - 1, 1⟩] := by simp [Arr.body, shape]
  have all : ∀ x ∈ t.steps, x matches .define .. := fun x m => by
    have := Array.all_eq_true'.1 u8 x (Array.mem_push_of_mem _ m); cases x <;> simp_all
  simp only [V.sealIndex, ← h.1, shape, List.getElem!_cons_zero, List.getElem!_cons_succ, pos.1, pos.2.1, pos.2.2.1, and_self, if_true]
  rw [vars, ← h.1, shape] at value; rw [vars] at go; rw [← show t.classed = _ from now.plain.2.2.2.2] at value
  refine .index ⟨u1, u2, u3, u7, u4⟩ ⟨le, means.early p, rfl⟩ all ⟨pos.1, pos.2.1, pos.2.2.1, by simpa only [← now.parameters, List.isEmpty_iff] using pos.2.2.2, ?_⟩
    (fun t => (value t).imp_right fun v x m => (v x m).1) fun f y => ?_
  · simp only [apartIndex, Bool.and_eq_true, decide_eq_true_eq, Array.all_eq_true', Array.mem_push, forall_eq_or_imp, or_comm (b := _ = _)] at u8 digit ⊢
    exact ⟨⟨u8, few⟩, fun q m => by have := digit q m; split at this <;> simp_all⟩
  rw [p.2.1] at go
  have cold : t.script.hot = false := Bool.eq_false_iff.2 fun c => now.unread.2.1 c u1
  refine go (World.and { ω₀ with advised := ω.advised } _ _) ⟨le_rfl, fun _ => And.left, fun _ => .inl, fun _ _ => id⟩ _ _ ⟨⟨⟨rfl, fun _ => rfl⟩, fun _ => ⟨.inr (by simp), fun _ u => u.2.1⟩⟩,
    rfl, ⟨.inl (show indexAns < _ by decide), .inr (by simp), nofun⟩, fun _ u => u.2.2⟩ { now with
      level := ⟨means.level.1, fun v u => u.elim (means.level.2 v) (by simp)⟩, early := by simp
      unread := ⟨now.unread.1.trans (congrArg _ cold), nofun, now.unread.2.2⟩
      count := ⟨now.count.1, now.count.2.1, fun n u => Option.eq_none_iff_forall_not_mem.2 fun x m => by
        simpa [now.count.2.2 n u] using le.2.2.2 n x m⟩
      index := by simp [Script.Opened, Script.Picked, Transcript.script]
      known := now.known.imp fun _ => .imp_left fun d => by rw [u5] at d ⊢; cases d; exact .nil
      terms := fun k => (now.terms k).imp fun _ => .imp_left fun d => by
        rw [Assoc.getD, (Assoc.isEmpty_iff _).1 u6] at d ⊢; cases d; exact .nil
      defined := fun _ _ _ u => let ⟨a, b, c⟩ := means.defined _ _ _ u; ⟨a, .inl b, fun x v => c x v.1⟩
      binary := fun _ _ _ u => let ⟨a, b, c⟩ := means.binary _ _ _ u; ⟨a, .inl b, fun x v => c x v.1⟩
      late := fun _ _ _ _ l u => let ⟨a, b, c⟩ := means.late _ _ _ _ l u; ⟨a, .inl b, fun x v => c x v.1⟩
      advised := by simp [u9], steady x y a b := (means.steady x y a.1 b.1).or (by simpa [Steady] using a.2.2.trans b.2.2.symm), steps := by simp }
end Readable.Direct
