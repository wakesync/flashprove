-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Consts.OpenFloat
import Consts.Pieced
import KL.BridgeKlvHush
/- The checks on a layout without tidy lines, behind an open door. -/
open KL KL.Even KL.Klv KL.Bridge KL.Spec KL.Ends HashCore.F128
namespace Consts
abbrev zeros (L : Setup) : List (List Aff) := (L.empty 0).map fun q => [var ⟨q.1, 0⟩, shift q.2.1 ⟨q.2.2, 1⟩]
/-- What a text shows of its layout. -/
structure Laid (T : Papers) (L : Setup) (laid : List Entry) (s : Shapes) : Prop where
  door : T.part.door.lets True
  one : L.laid = [laid]
  bare : neat laid = []
  exact : Exact s laid
  onto : Onto p128 T.pair.shape laid L.word 0 (zeros L)
  guard : ∀ x ∈ laid, x.n.kind = .guard → ∀ t ∈ x.body, ∃ f ∈ t.fs, f.1 = .leaf guardWts
def Ranged (S : Ends.Model) : Prop := (0 < S.vocabulary ∧ S.vocabulary ≤ 2 ^ 20) ∧ S.embedding.1 ≤ 0 ∧ 0 ≤ S.embedding.2 ∧ S.head.1 ≤ 0 ∧ 0 ≤ S.head.2
variable {T L laid s} (h : Laid T L laid s)
include h
namespace Laid
theorem by_door : ontoBy T.part.door T.pair.modulus T.pair.shape laid L.word 0 (zeros L) = [] := (Door.spares_open h.door).2 h.onto
theorem onto_of {P} (e : pair T L = [P]) (r : Reaches laid P.branch (setsOf T L)) : pairOnto T L = [] := by
  simp only [pairOnto, e, List.mapIdx_cons, List.mapIdx_nil, List.flatten_singleton, List.append_eq_nil_iff, need_nil, decide_eq_true_eq, h.one, List.getD_cons_zero]
  exact ⟨⟨⟨r.1, by rw [Layout.tidy, h.one]; exact List.isEmpty_iff.2 h.bare⟩, r.2⟩, h.by_door⟩
theorem blank_of {q} (e : plainest T L = [q]) (c : L.lineup.served && (L.lineup.whole (unshared T L) T.terms.toManner).toList.all (decide ·.ok) && (L.lineup.distant (unshared T L) T.terms.toManner).toList.all (decide ·.ok))
    (t : pairTurns T L = []) (t' : blendTurns T L = []) (b : Lying p128 T.pair.shape laid L.word 0 (zeros L) q.2 laid) (r : Ranged q.1.ends) : pairBlank T L = [] := by
  simp only [pairBlank, e, t, t', List.mapIdx_cons, List.mapIdx_nil, List.flatten_singleton, List.append_eq_nil_iff, need_nil, Door.spares_open h.door, Blanked, h.one, List.getD_cons_zero, List.headD_cons]
  exact ⟨c, by simp, ⟨.inl b, List.all_eq_true.2 fun x m => decide_eq_true fun k => by simpa using h.guard x m k⟩, decide_eq_true r⟩
theorem zero {b : Blank} (c : ∀ q ∈ b, q.1.kind = .weight ∧ q.1.key ≠ "unused" ∧ q.2.2 = 0) : Lying p128 T.pair.shape laid L.word 0 (zeros L) b laid := by
  obtain ⟨w, a, same, z⟩ := h.onto 0 (by simp [Spec.prime])
  refine ⟨w, ⟨a, h.bare ▸ nofun⟩, ⟨fun n => tensors n.kind laid w n.layer n.key, ⟨fun _ _ => least_small prime_eq _, fun q m => ?_⟩, rfl, rfl⟩, z⟩
  obtain ⟨k, u, v⟩ := c q m; simp only [k, v, same.zero u rfl]; simp
/-- The body of hasFreeTensor. -/
theorem free {name index top} (m : (0, name, top) ∈ s) (le : List.Forall₂ (· ≤ ·) index top) (once : (laid.map (·.n)).Nodup) : ((L.laid.headD []).find? (·.n = ⟨.weight, 0, name⟩)).any fun x =>
    List.Forall₂ (· ≤ ·) index (x.axes.map (·.top)) ∧ ontoBy T.part.door T.pair.modulus T.pair.shape [x] [] 0 [] = [] := by
  obtain ⟨x, a, n, t⟩ := h.exact _ m; have f := found once (List.mem_filter.1 a).1; rw [n] at f
  rw [h.one, List.headD_cons, f]; exact decide_eq_true ⟨by rwa [← show tops x.axes = top from t] at le, (Door.spares_open h.door).2 (single h.onto f)⟩
section
variable {n S} (t : TenTests (byLayer n s) S) (ok : S.ok) (full : S.full) (heats : T.terms.heats = 0)
omit h
include t
theorem plain_ten {M : Ends.Model} (e : M.endsBlank = M.endsBlank.take 2) : ∀ q ∈ Ten.blank S ++ M.endsBlank, q.1.kind = .weight ∧ q.1.key ≠ "unused" ∧ q.2.2 = 0 :=
  List.forall_mem_append.2 ⟨fun q m => by
    have := List.all_eq_true.1 t.used.1 q m; obtain ⟨_, -, m⟩ := List.mem_flatMap.1 m; obtain ⟨_, -, rfl⟩ := List.mem_map.1 m; exact ⟨rfl, by simpa using this, rfl⟩, by rw [e]; simp [Ends.Model.endsBlank]⟩
theorem ranged : Ranged (.ofTen S) := have : (0 : ℤ) < 2 ^ (S.embedding - 1) := by positivity
  ⟨t.used.2, show -(2 : ℤ) ^ _ ≤ 0 by omega, show 0 ≤ (2 : ℤ) ^ _ - 1 by omega, show (-128 : ℤ) ≤ 0 by omega, show (0 : ℤ) ≤ 127 by omega⟩
include h ok full heats
theorem ten (U : L.lineup = .ten S) : pairOnto T L = [] ∧ pairBlank T L = [] :=
  ⟨h.onto_of (by rw [pair, pairAt, Setup.members, U]; rfl) (by rw [setsOf, U]; exact ten_reaches t (h.exact.lie n) ok full heats (congrArg Lineup.cards U)),
    h.blank_of (by rw [plainest, honesty, honestyAt, Setup.models, U]; rfl) (by rw [U]; simp [Lineup.served, Lineup.whole, Lineup.distant, ok, full]) (by rw [pairTurns, framing, U]; rfl) (by rw [blendTurns, U]; rfl) (h.zero (plain_ten t rfl)) (ranged t)⟩
theorem every {l P k} (U : L.lineup = .every ⟨S, l⟩ P k) (far : Every.full S) : pairOnto T L = [] ∧ pairBlank T L = [] :=
  ⟨h.onto_of (by rw [pair, pairAt, Setup.members, U]; rfl) (by rw [setsOf, U]; exact every_reaches t (h.exact.lie n) ok full heats P k),
    h.blank_of (by rw [plainest, honesty, honestyAt, Setup.models, U]; rfl) (by rw [U]; simp [Lineup.served, Lineup.whole, Lineup.distant, far]) (by rw [pairTurns, framing, U]; rfl) (by rw [blendTurns, U]; rfl) (h.zero (plain_ten t rfl)) (ranged t)⟩
end
variable {n} (once : (laid.map (·.n)).Nodup)
theorem turns {X} (t : FloatTests (byLayer n s) X) (g : gains X.Z) : turnFaults T.pair.modulus T.pair.shape laid L.word 0 (zeros L) laid X T.part.door = [] := by
  simp [turnFaults, need_nil, t.keepable, h.by_door, h.bare, whole_pieced g, t.reach.within_axes (h.exact.lie n)]
omit h in
theorem float_ranged {A X} (t : FloatTests A X) (c : X.B.cards = 8) : Ranged X.ends := by
  have := (of_decide_eq_true (of_decide_eq_true t.keepable).1.1).2.2.2; have e : X.ends.vocabulary = X.ends.lines := by obtain ⟨_, ⟨⟩, _⟩ := X; cases c; rfl
  exact ⟨e ▸ ⟨this.1.trans_le this.2, t.few.1⟩, le_rfl, le_rfl, le_rfl, le_rfl⟩
include once
variable {Z b e} (g : gains Z)
include g
theorem exact' {k} (t : FloatTests (byLayer n s) (base Z b e)) (U : L.lineup = .exact Z b e k) (ok : ∀ X ∈ L.lineup.whole (unshared T L) T.terms.toManner, X.ok) : pairOnto T L = [] ∧ pairBlank T L = [] := by
  have c : (unshared T L).cards = 8 := congrArg Lineup.cards U
  have few := (of_decide_eq_true t.keepable).1.2.2
  replace t := FloatTests.at (X := ⟨Z, unshared T L, b, e, max ((64 * k + (unshared T L).spans) / (2 * (unshared T L).spans)) 1, T.terms.toManner, false⟩) t c
  exact ⟨h.onto_of (by rw [pair, pairAt, Setup.members, U]; rfl) (by rw [setsOf, U]; exact t.reaches (h.exact.lie n)),
    h.blank_of (by rw [plainest, honesty, honestyAt, Setup.models, U]; rfl) (by rw [U] at ok ⊢; simpa [Lineup.served, Lineup.whole, Lineup.distant] using ⟨few, ok _ rfl⟩)
      (by rw [pairTurns, framing, U, h.one]; exact (List.append_nil _).trans (h.turns t g)) (by rw [blendTurns, U]; rfl) (lying prime_eq h.onto h.bare (h.exact.lie n) once t.names t.blank) (float_ranged t c)⟩
theorem far {k K} (t : FloatTests (byLayer n s) (base Z b e)) (U : L.lineup = .far Z b e k K) (ok : ∀ X ∈ L.lineup.distant (unshared T L) T.terms.toManner, X.ok) :
    pairOnto T L = [] ∧ (K.total → pairBlank T L = []) ∧ ∃ w : (T.guarded (pairMeaning T L)).model.Weights, L.lineup.hushed (L.at .weight w.1 w.1) := by
  let X : Far.Whole := ⟨Z, K, b, e, k, 8, (unshared T L).slots, (unshared T L).spans, T.terms.toManner, false⟩
  replace t := FloatTests.at (X := X.near) t rfl
  replace ok : X.ok := ok _ (by rw [U]; rfl)
  have ly := lying prime_eq h.onto h.bare (h.exact.lie n) once t.names t.blank
  have ps : pair T L = [X.player] := by rw [pair, pairAt, Setup.members, U]; rfl
  refine ⟨h.onto_of ps (by rw [setsOf, U]; exact t.reaches (h.exact.lie n)), fun total => h.blank_of (q := (X.player, X.blank)) (by rw [plainest, honesty, honestyAt, Setup.models, U]; rfl) (by rw [U]; simpa [Lineup.served, Lineup.whole, Lineup.distant] using ⟨total, ok⟩)
      (by rw [pairTurns, framing, U, h.one]; exact (List.append_nil _).trans (h.turns t g)) (by rw [blendTurns, U]; rfl) ly (float_ranged t rfl), ?_⟩
  obtain ⟨w, a, ⟨v, V, lies, z⟩, word⟩ := blank_turns (Y := X.near) prime_eq ok.2.1.1 (t.few.1.trans_lt (by norm_num)) ly (h.turns t g)
  have br : L.branch w = 0 := by rw [Layout.branch, (word _ ok_zero).1]; simp
  have wt : L.at .weight w w = tensors .weight laid w := by rw [Layout.at, br, h.one]; rfl
  exact ⟨⟨w, a.1, ⟨⟨_, by rw [br, ps]; rfl, wt ▸ v⟩, by rw [Layout.tidy, h.one]; exact a.2⟩, fun e he => br ▸ (word e he).1, fun q hq j hj r hr => by
    have := (word _ ((ok_zero.update (v := ⟨q.1, 0⟩) hj).update (v := ⟨q.2.2, 1⟩) hr)).2 _ (List.mem_map_of_mem (br ▸ hq))
    simp at this; exact this⟩,
    (hushed_iff (X := X) (B := unshared T L) (q := T.terms.toManner) (by rw [U]; rfl) _).2 (wt ▸ fun i hi key m => z i key (by clear * - m; revert key; simp) (Far.Whole.hush_zero ok lies i hi key m))⟩
theorem hybrid {S k} (t : MixTests (byLayer n s) (base Z b e) (S.laid Z)) (U : L.lineup = .hybrid Z S b e k) (tidy : S.tidy Z) (suits : L.lineup.suits (unshared T L)) (ok : ∀ Y ∈ L.lineup.blend (unshared T L) T.terms.toManner, Y.toWhole.ok) :
    pairOnto T L = [] ∧ pairBlank T L = [] := by
  have c : (unshared T L).cards = 8 := congrArg Lineup.cards U
  let Y : Bf16.Mix.Whole := ⟨⟨Z, unshared T L, b, e, max ((64 * k + (unshared T L).spans) / (2 * (unshared T L).spans)) 1, T.terms.toManner, true⟩, S.laid Z⟩
  have y : L.lineup.blend (unshared T L) T.terms.toManner = some Y := by rw [U]; rfl
  replace t := MixTests.at (X := Y.toWhole) t c; obtain ⟨r, a, p⟩ := t.mixed (Y := Y) (h.exact.lie n)
  refine ⟨h.onto_of (by rw [pair, pairAt, Setup.members, U]; rfl) (by rw [setsOf, U]; exact r), h.blank_of (q := (Y.player, Y.blank)) (by rw [plainest, honesty, honestyAt, Setup.models, U]; rfl) (by rw [U]; simpa [Lineup.served, Lineup.whole, Lineup.distant] using tidy)
      (by rw [pairTurns, framing, U]; rfl) ?_ (lying prime_eq h.onto h.bare (h.exact.lie n) once a p) (float_ranged t.1 c)⟩
  simp only [blendTurns, y, blendFaults, Option.toList, List.flatMap_singleton, List.append_eq_nil_iff, need_nil, decide_eq_true_eq, h.one, List.getD_cons_zero, List.headD_cons]
  exact ⟨⟨suits, ok _ y⟩, t.keepable, ⟨⟨r.1, List.isEmpty_iff.2 h.bare⟩, whole_pieced g⟩, h.by_door⟩
end Laid
omit h
/-- For a class: one number at one place. -/
theorem free_cell {a b} (door : T.part.door.lets True) (f : (L.laid.headD []).find? (·.n = ⟨.weight, 0, "model/gain"⟩) = some ⟨⟨.weight, 0, "model/gain"⟩, [[]], [⟨1, [], [(.leaf wts, [num a, num b])]⟩]⟩) (i : In [a, b] T.pair.shape) :
    ((L.laid.headD []).find? (·.n = ⟨.weight, 0, "model/gain"⟩)).any fun x => List.Forall₂ (· ≤ ·) [0] (x.axes.map (·.top)) ∧ ontoBy T.part.door T.pair.modulus T.pair.shape [x] [] 0 [] = [] := by
  rw [f]; refine decide_eq_true ⟨.cons le_rfl .nil, (Door.spares_open door).2 (show Onto p128 _ _ _ _ _ from fun w small => ⟨clip T.pair.shape fun _ => w 0 "model/gain" [0], clip_clip .., fun x m l hl => ?_, by simp⟩)⟩
  cases List.mem_singleton.1 (List.mem_filter.1 m).1; obtain _ | ⟨⟨⟩, ⟨⟩⟩ := hl
  refine .trans ?_ (least_cast (p := p128) (prime_eq ▸ small 0 "model/gain" [0]))
  simp [tensors, Bridge.read, KL.Term.val, clip, i, volume, tops]
theorem class_blank {P : Menu.Depth} {D} (door : T.part.door.lets True) (U : L.lineup = .menu P D) (served : Menu.linedServed D) (few : 0 < Menu.tokens ∧ Menu.tokens ≤ 2 ^ 20) (b : ∀ q ∈ plainest T L, Blanked T L 0 q)
    (guard : ∀ x ∈ L.laid.getD 0 [], x.n.kind = .guard → ∀ t ∈ x.body, ∃ f ∈ t.fs, f.1 = .leaf guardWts) : pairBlank T L = [] := by
  obtain ⟨q, e, r⟩ : ∃ q, plainest T L = [q] ∧ Ranged q.1.ends := ⟨_, by rw [plainest, honesty, honestyAt, Setup.models, U]; rfl, by simpa [Ranged, Model.player, Model.at, Model.narrowed, Menu.entire, Menu.model, Model.ofPair] using few⟩
  simp only [pairBlank, e, show pairTurns T L = [] by rw [pairTurns, framing, U]; rfl, show blendTurns T L = [] by rw [blendTurns, U]; rfl, List.mapIdx_cons, List.mapIdx_nil, List.flatten_singleton, List.append_eq_nil_iff, need_nil, Door.spares_open door]
  exact ⟨by rw [U]; exact Bool.and_eq_true_iff.2 ⟨Bool.and_eq_true_iff.2 ⟨served, rfl⟩, rfl⟩, by simp, ⟨b q (e ▸ .head _), List.all_eq_true.2 fun x m => decide_eq_true fun k => by simpa using guard x m k⟩, decide_eq_true r⟩
end Consts
