-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The batch of a key of the function in bf16 is sound, and its prover completes it. -/
import Floats.HonestBatch
import Direct.BatchShown
import Direct.HonestBatchKey
noncomputable section
namespace Readable
open KL KL.Klv KL.Bridge Direct Roll Model Bfloat
variable [M : Bfloat] {K : Key} {file passes p choices recv N L J X q w l}
theorem Bfloat.stock_cases {q} (m : q ∈ Bfloat.stock) : q.1 ≠ [] ∧ (q.2.stack = 0 ∨ q.2.stack = 1) := by
  obtain rfl | m := List.mem_cons.1 m; · exact ⟨nofun, .inr rfl⟩
  obtain ⟨a, b⟩ := List.of_mem_zip m; refine ⟨?_, .inl (layout_stack _ b)⟩
  simp only [oracles, List.map_cons, List.map_append, List.map_map, List.cons_append, List.mem_append, List.mem_cons,
      List.mem_map,
    List.mem_eraseDups, List.not_mem_nil, or_false, List.map_nil] at a
  obtain e | e | ⟨_, ⟨y, u, rfl⟩, e⟩ | e := a
  exacts [e ▸ nofun, e ▸ nofun, e ▸ List.ne_nil_of_mem (List.mem_map_of_mem (List.mem_filter.2 ⟨u, by simp⟩)), by simp [e]]
section
variable [Setting] (eight : M.cards = 8) (cards : cardCount = 8)
include eight cards
theorem Bfloat.stock_serves {u v t t' z} (a : ∀ a t, stackRows (stackFrame.copy.stacked 1 a t) = u) (b : ∀ a t, stackRows
    (guardFrame.copy.stacked 8 a t) = v) :
    ∀ q ∈ Bfloat.stock, ∀ μ Ω (x : Low), x.o.stack = #[stackFrame.copy.stacked 1 1024 t 4,
        guardFrame.copy.stacked 8 guardWidth t', z] →
      Serves' (Bfloat.stocked u v q) (.inl (q.2.plain, q.1)) μ Ω x := fun q m μ Ω x st => by
  obtain ⟨some, e⟩ := stock_cases m; have := serving_cutOff some (μ := μ) (Ω := Ω) (u := x)
  rw [← a 1024 t, ← b guardWidth t']
  obtain e | e := e <;> simp only [st, e, stackLimbs, cards] at this <;> simp only [Bfloat.stocked, e, run, eight, one_ne_zero,
      if_false]
  exacts [this four_pos, (by norm_num : 2 ^ 23 / 8 = 2 ^ 20) ▸ this one_pos]
theorem Bfloat.stock_read {o : Oracles.V} {L : Direct.Ledger} (a : L.Reads o.stack[0]! stackFrame.length wts 4)
    (b : L.Reads o.stack[1]! (2 ^ 23) guardWts) :
    ∀ q ∈ Bfloat.stock, q.1 ≠ [] ∧ 0 < o.stack[q.2.stack]!.limbs ∧ ∀ h (D : Decoding) μ, L.Allows h D μ →
        (if q.2.stack = 0 then limbsIn q.2 q.1 M.cards run
      (h.leaves wts) else limbsIn q.2 q.1 8 (2 ^ 20) (h.leaves guardWts)) = stackLimbs o.stack[q.2.stack]! q.2 q.1 :=
          fun q m => by
  obtain ⟨some, e | e⟩ := stock_cases m <;> simp only [e, a.1, b.1, stackLimbs, a.2.1, b.2.1, cards, run, eight] <;>
    refine ⟨some, by decide, fun h D μ u => funext₃ fun _ _ _ => .symm ?_⟩
  exacts [a.2.2 h D μ u .., b.2.2 h D μ u ..]
end
variable (kind : FloatKind recv L J) (k : K.Batched seating (@body _) file passes p choices) (f : K.listing.Formed N L)
include kind
theorem FloatKind.reads : weightsAt L = Bfloat.weightsIn ∧ guardAt L = guardIn := by
  have e : L.laid.getD 0 [] = entries ++ guardLaid := by rw [kind.laid, Bfloat.laidOut, List.getD_cons_zero]
  exact ⟨funext fun _ => by rw [weightsAt, e]; rfl, funext fun _ => by rw [guardAt, e, Bfloat.guard_both]⟩
include k f
theorem FloatKind.shown (checked : ∀ P, passes P → ∀ c ∈ P.circuit, c.compiles (P.handed c) P.data
    (N.files c.file)) : K.listing.Shows N L J X := by
  have eight : M.cards = 8 := (of_decide_eq_true kind.fit.2).2.1.1
  refine k.shown f eight (.inr kind.cut) checked seats ⟨_, _, fun _ => ⟨seating.den, body.den⟩, fun m lay cards paging _ far => (kind.twins m lay).mono fun Q => .imp_right ?_⟩
  rintro ⟨G, T, heard, C⟩ hs u v t t' z few a b
  rw [kind.reads.1, kind.reads.2]
  exact Dy.proves_body C heard kind.fit (eight.trans cards.symm) kind.format kind.lines far few (stock_serves eight cards a b)
theorem FloatKind.proved {x} (hinted : ∀ [Setting], BatchHinted x file seating.V body.V) (moded : J.Moded K.listing N) : BatchProved x K N L J X (readerMask · M.terms M.slots (sizes names) (recv <| J.layoutIn ·))
    (Bfloat.batchText q file) choices := by
  have eight : M.cards = 8 := (of_decide_eq_true kind.fit.2).2.1.1
  refine k.proved f moded eight (.inr kind.cut) kind.even seats ⟨_, _, ⟨fun _ => ⟨seating.den, body.den⟩, hinted⟩, fun m lay cards paging _ => (kind.twins m lay).mono fun Q => .imp_right ?_⟩
  rintro ⟨G, T, heard, C⟩ A o L' fresh a b filled aim
  rw [kind.reads.1, kind.reads.2] at filled
  exact Dy.completes_body C heard kind.fit (eight.trans cards.symm) kind.format kind.lines fresh (stock_read eight cards a b)
      (fun h p => (filled h p).imp_right
    (.imp fun _ x => ⟨x.1, x.2.1, fun a y => (x.2.2 a y).imp_left (.imp_right fun z => (Ends.Model.hold_append z).1)⟩)) aim
end Readable
