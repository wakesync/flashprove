-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Lower/Rounds.lean is sound. -/
import FV.Lower.Rounds
import FV.Sound.Beside
import FV.Sound.Exact
import FV.Sound.Steps
namespace FV.Low
open HashCore.F128 (p128)
variable {ν : Values} {k : Known} {σ : KL.Leaves Z} {ρ : KL.Coins Z}

theorem named_ok {α : Type} {name} {m : M α} {Q} (h : m.Post ν Q) : (named name m).Post ν Q := M.Post.any.bind fun _ _ => h.tryCatch fun _ => .throw

namespace Steps
open Op.Step (Accepts)
variable {proof t : Reg}

/-- If the register u holds a transcript, then so does t, and f leads from that one to u's. -/
def Follows (ν : Values) (f : Transcript → Option Transcript) (t u : Reg) : Prop := ∀ b, ν u = .transcript b → ∃ a, ν t = .transcript a ∧ f a = some b

theorem next_ok {code args words} (h : 2 ≤ code := by decide) : (next proof code t args words).Post ν
    (Follows ν (Op.Step.next code (((t :: proof :: args).map ν).getD · .none) words) t) := emit_ok.mono fun u e b hb => by
  rw [e, OpGroup.eval, Op.Step.eval, if_neg (by omega)] at hb
  split at hb; swap; cases hb
  rename_i a ha
  rw [if_neg (by omega)] at hb
  refine ⟨a, ha, ?_⟩
  revert hb; cases Op.Step.next _ _ _ a <;> rintro ⟨⟩; rfl

theorem picked_ok (h : k.Holds ν σ ρ) {id count n} : (picked k id count n).Post ν fun r => ∀ s < count, (ν r).nat s = KL.placeOf (σ id) n s := by
  unfold picked; split; swap; exact .throw
  rename_i count' n' r known
  obtain ⟨-, under, e⟩ := h.leaves known
  mb need_ok => _ ⟨few, wide⟩
  refine .pure fun s hs => ?_
  have lt := under s (by omega)
  have entry (i) : σ id [s, i] ≠ 0 ↔ i = (ν r).nat s := by
    by_cases same : i = (ν r).nat s
    · rw [e, KL.clip, if_pos (by simp; omega)]; simp [same]
    · simp [e, KL.clip, same]
  have : (List.range n).find? (fun i => σ id [s, i] ≠ 0) = some ((ν r).nat s) :=
    List.find?_range_eq_some.2 ⟨decide_eq_true ((entry _).2 rfl), List.mem_range.2 (by omega), fun j hj => by
      rw [Bool.not_eq_true', decide_eq_false_iff_not, entry]; omega⟩
  exact (congrArg (·.getD 0) this).symm

theorem checks_ok : ∀ claims number t, (checks proof k claims number t).Post ν fun u => ∀ b, ν u = .transcript b →
    ∃ a, ν t = .transcript a ∧ a.pos = b.pos ∧ ∀ σ ρ, k.Holds ν σ ρ → claims.all (·.check σ ρ)
  | [], _, _ => .pure fun b hb => ⟨b, hb, rfl, fun _ _ _ => rfl⟩
  | c :: claims, number, t => by
    unfold checks
    mb named_ok .self => r hr
    mb next_ok => u step
    refine (checks_ok claims _ u).mono fun v rest b hb => ?_
    obtain ⟨m, hm, same, rest⟩ := rest b hb
    obtain ⟨a, ha, step⟩ := step m hm
    obtain ⟨zero, ⟨⟩⟩ := Option.ite_none_right_eq_some.1 (show Op.Step.zero (ν r.1).f r.2 a = _ from step)
    exact ⟨a, ha, same, fun σ ρ h => by rw [List.all_cons, rest σ ρ h, ((residual_ok h).out hr).2 zero]; rfl⟩

theorem ghost_ok (h : k.Holds ν σ ρ) {g} : (ghost k g).Post ν (·.Is ν (g.val σ)) := by
  unfold ghost; split
  · exact exactDigits_ok h
  · exact ghostSum_ok h
  · exact residue_ok h
  · exact found_ok.bind fun _ e => anyBits_ok (h.leaves e)
  · exact sumG_ok h
  · exact exps_ok h
  · exact .throw

def rootsIn (ν : Values) (roots : Roots) := roots.map fun t => (t.1, t.2.1, (ν t.2.2).bytes)
theorem lookup_rootsIn {roots : Roots} {f root} (h : roots.lookup f = some root) : (rootsIn ν roots).lookup f = some (root.1, (ν root.2).bytes) := by
  induction roots with
  | nil => cases h
  | cons x roots ih =>
    obtain ⟨name, x⟩ := x
    simp only [rootsIn, List.map_cons, List.lookup_cons] at h ⊢
    split at h
    · cases h; rfl
    · exact ih h

theorem rawOf_strings (seed counts) : KL.rawOf counts (Op.Step.strings seed counts.sum) = rawAt seed counts := by
  funext l i; simp only [KL.rawOf, rawAt, Op.Step.number_strings]

/-- The run leads from a to e, and has its places right. -/
def Run.Leads (r : Run) (ν : Values) (proof : Reg) (a e : Transcript) : Prop := Op.Step.turns (ν proof).bytes (r.todo.map (·.1)) a = some e ∧
  (r.todo ≠ [] → a.got.length = r.first ∧ (ν r.table).fs.drop r.place = Op.Coin.heard (e.got.drop r.first) (spelled r.todo))
theorem Run.Leads.same {r : Run} {a e} (h : r.Leads ν proof a e) (none : r.todo = []) : a = e := by simpa [none, Op.Step.turns] using h.1
theorem Run.leads {r : Run} (none : r.todo = []) (e) : r.Leads ν proof e e := ⟨by rw [none]; rfl, (absurd none ·)⟩

theorem turns_cons {b x l a e} (h : Op.Step.turns b (x :: l) a = some e) :
    ∃ u, Op.Step.turn b x a = some u ∧ u.got.length = Op.Step.size x ∧ Op.Step.turns b l { u with got := a.got ++ u.got } = some e := by
  obtain ⟨_, first, rest⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨u, step, rfl⟩ := Option.map_eq_some_iff.1 first
  exact ⟨u, (Option.filter_eq_some_iff.1 step).1, of_decide_eq_true (Option.filter_eq_some_iff.1 step).2, rest⟩
theorem turns_got {b e} : ∀ {l a}, Op.Step.turns b l a = some e → a.got <+: e.got
  | [], _, h => by cases h; rfl
  | _ :: _, _, h => let ⟨_, _, _, rest⟩ := turns_cons h; (List.prefix_append ..).trans (turns_got rest)

theorem begun_ok {works ops j x run} : (begun works proof ops j x t run).Post ν fun (t', r, b, n, m) => ∀ e', ν t' = .transcript e' →
    ∃ e, ν t = .transcript e ∧ ∀ a, run.Leads ν proof a e → ∃ u more got, Op.Step.turn (ν proof).bytes x a = some u ∧ (ν b).bytes = u.got ∧ u.got.length = Op.Step.size x ∧
      let made := Op.Coin.piece (u.got ++ more) x n m
      (∀ i < made.length, (ν r.table).f (r.place + i) = made.getD i 0) ∧ (r.behind x made.length).Leads ν proof { u with got } e' := by
  refine M.Post.bind (P := fun q : Reg × Run => ∀ e', ν q.1 = .transcript e' → ∃ e, ν t = .transcript e ∧ ∀ a, run.Leads ν proof a e → ∃ got, q.2.Leads ν proof { a with got } e')
    (.ite (fun _ => .pure fun e he => ⟨e, he, fun a h => ⟨a.got, h⟩⟩) fun none => ?_) ?_
  · mb next_ok => u step
    mb emit_ok => table made
    refine .pure fun e' he => (step e' he).imp fun e ⟨ht, step⟩ => ⟨ht, fun a h => ⟨[], h.same (not_not.1 none) ▸ step, fun _ => ⟨rfl, ?_⟩⟩⟩
    rw [made, List.map_singleton, he]; rfl
  rintro ⟨t', todo, table, size, first, place⟩ leads
  dsimp only
  generalize (todo.headD default).2 = q
  mb need_ok => _ next
  mb emit_ok => b cut
  refine .pure fun e' he => (leads e' he).imp fun e ⟨ht, leads⟩ => ⟨ht, fun a h => ?_⟩
  obtain ⟨got, all, places⟩ := leads a h
  generalize same : todo.tail = rest at next; subst next
  obtain ⟨u, step, long, later⟩ := turns_cons all
  obtain ⟨rfl, entries⟩ := places nofun
  obtain ⟨more, whole⟩ := turns_got later
  have left : e'.got.drop got.length = u.got ++ more := by simp [← whole]
  replace entries : (ν table).fs.drop place = Op.Coin.piece (u.got ++ more) x q.1 q.2 ++ Op.Coin.heard (e'.got.drop (got.length + Op.Step.size x)) (spelled rest) := by
    rw [← List.drop_drop, ← left]; exact entries
  refine ⟨u, more, _, ?_, ?_, long, fun i hi => ?_, later, fun _ => ⟨by simp [Run.behind, long], ?_⟩⟩
  · revert step; unfold Op.Step.turn; split_ifs <;> exact id
  · rw [cut, List.map_singleton, he]; exact (congrArg (List.take _) left).trans (List.take_left' long)
  · simpa [Val.f, List.getElem?_append_left hi] using congrArg (·.getD i 0) entries
  · exact (List.drop_drop.symm.trans (congrArg _ entries)).trans List.drop_left

theorem all_ok (G : KL.Ground p128) {works tree wanted} (ops : KL.Ops) : ∀ k roots t run i j, (all works tree proof wanted ops k roots t run i j).Post ν fun r =>
    ∀ b, ν r.2 = .transcript b → ∃ e, ν t = .transcript e ∧ ∀ a, run.Leads ν proof a e → ∀ σ ρ queries, k.Holds ν σ ρ → ∃ σ' ρ', r.1.Holds ν σ' ρ' ∧
      ∀ {α : Type} (out : KL.Leaves Z → KL.Coins Z → α),
        Accepts (ν proof).bytes ((ops.verifier G out σ ρ).dress (KL.Act.layout works tree) i j queries) a (rootsIn ν roots) (out σ' ρ', b.pos) := by
  induction ops <;> intro k roots t run i j <;> unfold all
  case reject | routine => exact .throw
  case check claims =>
    mb need_ok => _ none
    mb checks_ok _ _ _ => u checked
    refine .pure fun b hb => (checked b hb).imp fun a ⟨ha, same, yes⟩ => ⟨ha, fun _ g σ ρ _ h => ⟨σ, ρ, h, fun out => ?_⟩⟩
    rw [g.same none, KL.Ops.verifier, if_pos (yes σ ρ h), ← same]; exact .accept _
  case define id params body rest ih =>
    mb M.Post.self => k' made
    exact (ih ..).mono fun r later b hb => (later b hb).imp fun a ⟨ha, later⟩ => ⟨ha, fun _ g σ ρ n h => later _ g _ ρ n ((Known.renew_ok h (named_ok (defineBeside_ok h))).out made)⟩
  case ghost id g rest ih =>
    mb M.Post.self => k' made
    exact (ih ..).mono fun r later b hb => (later b hb).imp fun a ⟨ha, later⟩ => ⟨ha, fun _ g σ ρ n h => later _ g _ ρ n ((Known.renew_ok h (named_ok (ghost_ok h))).out made)⟩
  case send id shape rest ih =>
    mb named_ok begun_ok => ⟨t', r, b, n, m⟩ step
    refine (ih ..).mono fun r later b hb => ?_
    obtain ⟨e', he, later⟩ := later b hb
    refine (step e' he).imp fun e ⟨ht, step⟩ => ⟨ht, fun a g σ ρ n h => ?_⟩
    obtain ⟨u, more, got, step, cut, long, entries, leads⟩ := step a g
    simp only [Op.Step.turn, Op.Coin.piece, Op.Step.size, Nat.mul_mod_right, if_true, Nat.mul_div_cancel_left _ two_pos, List.length_map, List.length_range] at step long entries leads
    obtain ⟨σ', ρ', holds, later⟩ := later _ leads _ ρ n (h.set id (x := KL.readAt (KL.width id) shape u.got) (by
      split; swap; rw [Leaf.Is, cut]
      obtain ⟨wide, rfl⟩ := ‹_ ∧ _›
      refine KL.clip_congr fun l hl => ?_
      have := KL.flat_lt hl
      rw [wide] at long ⊢
      simp [entries _ this, this, Op.View.entry, List.drop_append_of_le_length (show 16 * KL.flat shape l ≤ u.got.length by omega),
        List.take_append_of_le_length (show 16 ≤ (u.got.drop (16 * KL.flat shape l)).length by rw [List.length_drop]; omega)]))
    exact ⟨σ', ρ', holds, fun out => .send step (later out)⟩
  case commit id n rows rest ih =>
    mb need_ok => _ none
    mb named_ok next_ok => u step
    refine (ih ..).mono fun r later b hb => ?_
    obtain ⟨m, hm, later⟩ := later b hb
    obtain ⟨a, ha, step⟩ := step m hm
    refine ⟨a, ha, fun _ g σ ρ n h => ?_⟩
    obtain ⟨σ', ρ', holds, later⟩ := later _ (Run.leads none m) σ ρ n h
    rw [rootsIn, List.map_cons, hm] at later
    exact ⟨σ', ρ', holds, fun out => .commit (g.same none ▸ step) (later out)⟩
  case draw now counts made rest ih =>
    mb begun_ok => ⟨t', r, seed, n, m⟩ step
    mb named_ok .self => k' drawn
    refine (ih ..).mono fun r later b hb => ?_
    obtain ⟨e', he, later⟩ := later b hb
    refine (step e' he).imp fun e ⟨ht, step⟩ => ⟨ht, fun a g σ ρ queries h => ?_⟩
    obtain ⟨u, more, got, step, cut, long, entries, leads⟩ := step a g
    have half (w) : (2 * w + 1) % 2 ≠ 0 ∧ (2 * w + 1) / 2 = w := by omega
    simp only [Op.Step.turn, Op.Step.size, half, if_false] at step long
    simp only [Op.Coin.piece, half, if_false, List.take_left' long, List.length_append, List.length_map, List.length_range] at entries leads
    obtain ⟨σ', ρ', holds, later⟩ := later _ leads _ _ queries ((draw_ok h G ⟨fun i (hi : i < n) => by rw [entries _ (by omega), cut]; simp [List.getElem?_append_left, hi],
      fun i (hi : i < m) => by rw [add_assoc, entries _ (Nat.add_lt_add_left hi n), cut]; simp [hi]⟩).out drawn)
    rw [cut, ← rawOf_strings] at later
    obtain ⟨c, worked, step⟩ := Option.bind_eq_some_iff.1 step
    refine ⟨σ', ρ', holds, fun out => (?_ : ∀ {R result}, Accepts _ R c _ result → Accepts _ (if works.getD j 0 = 0 then R else .work (works.getD j 0) R) a _ result) (.draw step (later out))⟩
    split_ifs at worked ⊢
    exacts [Option.some.inj worked ▸ id, .work worked]
  case query id f picks s n rows rest ih =>
    mb need_ok => _ none
    mb named_ok found_ok => root listed
    mb named_ok .self => places known
    mb next_ok => u step
    refine (ih ..).mono fun r later b hb => ?_
    obtain ⟨m, hm, later⟩ := later b hb
    obtain ⟨a, ha, step⟩ := step m hm
    refine ⟨a, ha, fun _ g σ ρ queries h => g.same none ▸ ?_⟩
    replace step : Op.Step.query (ν proof).bytes root.1 (ν root.2).bytes ((List.range (s + 1)).map (ν places).nat) (KL.width f * (rows + 1)) a = some m := by
      obtain ⟨⟨_, _, ⟨_, _ | _⟩ | _ | _, _ | _⟩, _⟩ := root <;> exact step
    rw [List.map_congr_left fun q hq => (picked_ok h).out known q (List.mem_range.1 hq)] at step
    obtain ⟨found, whole, got, opens⟩ := Accepts.query (lookup_rootsIn listed) step
    obtain ⟨σ', ρ', holds, later⟩ := later _ (Run.leads none m) _ ρ (queries + 1) (h.set id (x := KL.columnsLeaf (KL.width f) (σ picks) (s + 1) (n + 1) (rows + 1) found)
      (by rw [Leaf.Is, hm, Val.bytes_transcript, got]; exact Op.Step.columns_leaf whole))
    exact ⟨σ', ρ', holds, fun out => opens (later out)⟩
end Steps

def Ends (v : Val) (last : ℕ) : Prop := ∃ t, v = .transcript t ∧ t.pos = last

theorem rounds_ok (h : k.Holds ν σ ρ) (G : KL.Ground p128) {works tree ops roots proof state pos wanted} :
    (rounds works tree ops k roots proof state pos wanted).Post ν fun r => ∀ last, Ends (ν r.2) last → ∃ σ' ρ', r.1.Holds ν σ' ρ' ∧
      ∀ {α : Type} (out : KL.Leaves Z → KL.Coins Z → α) (q : KL.File.Q ℕ α),
        q.rounds = (ops.verifier G out σ ρ).dress (KL.Act.layout works tree) 0 0 0 →
        q.run (KL.Hash.blake true) (KL.Hash.drawn true) (ν proof).bytes.toByteArray (ν state).bytes.toByteArray .empty
          (roots.map fun t => (t.1, t.2.1, (ν t.2.2).bytes)) ((ν pos).nat 0) = some (out σ' ρ', last) := by
  unfold rounds
  mb emit_ok => t begun
  mb Steps.all_ok G _ _ _ _ _ _ _ => r steps
  mb emit_ok => e ended
  refine .pure fun last hlast => ?_
  obtain ⟨b, hb, rfl⟩ : ∃ b, ν r.2 = .transcript b ∧ b.pos = last := by
    rw [ended, List.map_singleton] at hlast
    revert hlast; cases ν r.2 <;> rintro ⟨_, ⟨⟩, rfl⟩; exact ⟨_, rfl, rfl⟩
  obtain ⟨a, ha, steps⟩ := steps b hb
  cases begun.symm.trans ha
  obtain ⟨σ', ρ', holds, accepts⟩ := steps _ (Steps.Run.leads rfl _) σ ρ 0 h
  refine ⟨σ', ρ', holds, fun out q same => ?_⟩
  rw [← accepts out q same, Op.Step.pending_none]; rfl

theorem literal_ok {b} : (literal b).Post ν fun r => (ν r).bytes = b :=
  emit_ok.mono fun r h => by rw [h]; simp [OpGroup.eval, Op.View.eval, Function.comp_def]
theorem fixed_ok : ∀ {l}, (fixed l).Post ν fun r => r.map (fun t => (t.1, t.2.1, (ν t.2.2).bytes)) = l
  | [] => .pure rfl
  | _ :: _ => literal_ok.bind fun _ a => fixed_ok.bind fun _ b => .pure (by simp [a, b])
end FV.Low
