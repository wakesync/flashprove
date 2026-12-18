-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/BridgeTape.lean: a tape's laws against the public data. -/
import KL.SceneOk
import KL.TapeRegrouped
import KL.TapeBox
namespace KL.Even
open Tape
variable (pub : Public) (src : List (ℕ × ℕ))
def tapeFile (i : ℕ) : Option Filed := ((src.lookup i).bind (pub[·]?)).bind (·.digit.map fun q => ⟨q.1.1, q.1.2.1, q.1.2.2.1, q.1.2.2.2⟩)
def plainData (i : ℕ) : Option Leaf := ((src.lookup i).bind (pub[·]?)).bind fun f => if f.digit.isSome then none else
  some (f.hot.elim (none, .table fun l => .const (cast (f l))) fun a => (some [a.1.1, a.1.2.1], .picks a.1.2.2))
def mapOf (i : ℕ) : Option (ℕ × ℕ × Array ℕ) := ((src.lookup i).bind (pub[·]?)).bind (·.hot.map (·.1))
/-- If a map has 2^15 rows or more, maps may be read as boxes where these are few (klv tape with the word boxes). -/
def boxes : List (ℕ × List Mono) := if src.all fun q => (mapOf pub src q.1).all (·.1 < 32767) then [] else
  (parAll (fun q => (mapOf pub src q.1).bind fun a => (Tape.boxed a.2.2 (a.1 + 1)).map (q.1, ·)) src).filterMap id
def tapeData (bs : List (ℕ × List Mono)) (i : ℕ) : Option Leaf := (plainData pub src i).map fun q => (bs.lookup i).elim q (q.1, .sum ·)
def taped (L : Law) : Bool := L.gives.debts matches [.follows ..]
/-- Laws that give nothing have definitions in another grouping. -/
def tapeLaw (m : ℕ) (laws : List Law) : Law → Bool
  | ⟨_, ⟨[], [.follows src ghosts needs gives]⟩⟩ => m = high + 2 && if ghosts.isEmpty then laws.any (fun L => L.gives matches ⟨[], []⟩ && regrouped (tapeData pub src []) (tapeFile pub src) needs gives L.needs.claims) || (let bs := boxes pub src; [true, false].any fun quick => (if bs.isEmpty then [bs] else if src.any fun q => (mapOf pub src q.1).any (32767 < ·.1) then [[], bs] else [bs, []]).any fun b => computes (tapeData pub src b) (tapeFile pub src) needs gives (16 * min b.length 1) quick) else solved (tapeFile pub src) ghosts gives
  | _ => false
theorem tapeLaw_ok {p : ℕ} [Big p] {σ : Leaves (ZMod p)} {pub laws L} (hp : Pub σ pub) (h : tapeLaw pub p laws L) {G : Ground p} : L.gives.Holds G σ 0 0 := by
  unfold tapeLaw at h; split at h; swap; · cases h
  rename_i src _ _ _
  replace h := Bool.and_eq_true_iff.1 h
  obtain ⟨e, h⟩ := h
  obtain rfl : p = HashCore.F128.p128 := (of_decide_eq_true e).trans HashCore.F128.p128_eq.symm
  refine ⟨nofun, List.forall_mem_singleton.2 fun τ ρ now same ghosts needs => ?_⟩
  have read {i f} (k : (src.lookup i).bind (pub[·]?) = some f) (l) : τ i l = (f l : ℤ) := let ⟨j, a, b⟩ := Option.bind_eq_some_iff.1 k; congrFun ((same _ (mem_of_lookup a)).trans (hp j f b)) l
  have file d : ∀ q ∈ tapeFile pub src d, q.Is τ d := fun q k i a v b => by
    obtain ⟨f, j, u⟩ := Option.bind_eq_some_iff.1 k
    obtain ⟨x, -, rfl⟩ := Option.map_eq_some_iff.1 u
    rw [read j, x.2 i a v b]; exact (Int.cast_ite ..).trans (by simp)
  split at h; swap; · exact solved_ok h file ghosts
  suffices data : ∀ bs ⊆ boxes pub src, ∀ w i, ∀ q ∈ tapeData pub src bs i, Leaf.Is (Ex.val w) τ i q by
    obtain h | h := Bool.or_eq_true_iff.1 h <;> obtain ⟨_, -, h⟩ := List.any_eq_true.1 h
    · exact regrouped_ok (Bool.and_eq_true_iff.1 h).2 (data _ nofun) file needs
    obtain ⟨bs, mb, h⟩ := List.any_eq_true.1 h
    exact computes_ok h (data _ (by split_ifs at mb <;> simp at mb <;> rcases mb with rfl | rfl <;> simp)) file needs
  intro bs mb w i q k l fit
  obtain ⟨q, d, rfl⟩ := Option.map_eq_some_iff.1 k
  obtain ⟨f, j, u⟩ := Option.bind_eq_some_iff.1 d
  cases (Option.ite_none_left_eq_some.1 u).2
  rw [read j]
  have box ps (m : bs.lookup i = some ps) : ∃ a ∈ f.hot, Tape.boxed a.1.2.2 (a.1.1 + 1) = some ps := by
    replace m := mb (mem_of_lookup m)
    unfold boxes at m; split at m; · cases m
    simp only [parAll, List.map_map, Function.comp_def, Task.spawn, List.mem_filterMap, List.mem_map, id] at m
    obtain ⟨_, ⟨s, -, rfl⟩, m⟩ := m
    obtain ⟨a, o, m⟩ := Option.bind_eq_some_iff.1 m; obtain ⟨_, b, ⟨⟩⟩ := Option.map_eq_some_iff.1 m
    rw [mapOf, j] at o; obtain ⟨c, o', rfl⟩ := Option.map_eq_some_iff.1 o; exact ⟨c, o', b⟩
  rcases f with ⟨f, _ | a, _⟩ <;> cases e : bs.lookup i <;> rw [e] at fit
  · exact toZ_cast _
  · obtain ⟨_, ⟨⟩, -⟩ := box _ e
  all_goals obtain ⟨x, hx, y, hy, rfl⟩ := (fit _ rfl).two
  · simp [Held.val, a.2, hx, hy]
  obtain ⟨_, ⟨⟩, b⟩ := box _ e
  exact (boxed_ok toZ_one b (Nat.lt_succ_of_le hx) y).trans (by simp [a.2, hx, hy])
end KL.Even
