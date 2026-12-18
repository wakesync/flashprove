-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Laws of regions. -/
import Direct.Stages
import Direct.StageLayout
import Direct.FingerprintWords
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical
namespace Readable.Direct
open KL Finset
variable [Setting] {R R' : Region.V} {θ θ' : Tabs F} {t u : Table.V} {i : ℕ} {Rs : List Region.V} {Ω : Hashes} {x : Stage.V}
local notation "c" => cardCount
section
open List
theorem mate_of {α β} {r : α → β → Prop} {l m b} (h : Forall₂ r l m) (k : b ∈ m) : ∃ a ∈ l, r a b := by
  obtain ⟨i, lt, rfl⟩ := getElem_of_mem k; exact ⟨_, get_mem .., h.get (h.length_eq ▸ lt) lt⟩
theorem one_region (h : (Rs.flatMap fun R => R.id :: R.ids).Nodup) (m : R ∈ Rs) (m' : R' ∈ Rs) (a : i ∈ R.id :: R.ids) (b : i ∈ R'.id :: R'.ids) :
    R = R' := by_contra fun ne =>
  have : Std.Symm (Function.onFun List.Disjoint fun R : Region.V => R.id :: R.ids) := ⟨fun _ _ => List.Disjoint.symm⟩
  (nodup_flatMap.1 h).2.forall m m' ne a b
theorem find_one {α} {l : List α} {p : α → Bool} {a} (one : ∀ a ∈ l, ∀ b ∈ l, p a → p b → a = b) : l.find? p = some a ↔ a ∈ l ∧ p a :=
  ⟨fun e => ⟨mem_of_find?_eq_some e, find?_some e⟩, fun ⟨m, k⟩ => by
    obtain ⟨b, e⟩ := Option.isSome_iff_exists.1 (find?_isSome.2 ⟨a, m, k⟩); rw [e, one b (mem_of_find?_eq_some e) a m (find?_some e) k]⟩
theorem of_cut (e : Table.cut.V u = Table.cut.V t) : u.id = t.id ∧ u.hashed = t.hashed ∧ u.slab = t.slab ∧ u.paged = t.paged ∧
    (u.coded = [] → t.coded = [] → Table.asHashed.V u = Table.asHashed.V t) := by
  simp only [Table.cut.V, Prod.mk.injEq, cons.injEq, and_true] at e
  obtain ⟨⟨a, b, d, f, g, i, j, k⟩, -, l⟩ := e
  have rows : Table.rows.V u = Table.rows.V t := by simp only [Table.rows.V, *]
  refine ⟨a, by revert k; cases u.hashed <;> cases t.hashed <;> simp, by simp only [Table.V.slab, *], l, fun p q => ?_⟩
  have := (hashed_rows p).trans (rows.trans (hashed_rows q).symm)
  show Hashed.mk _ _ _ _ (Table.asHashed.V u).rows _ _ _ _ = .mk _ _ _ _ (Table.asHashed.V t).rows _ _ _ _
  rw [this, a, b, d, f, g, i, rows, p, q]
theorem _root_.Readable.Region.V.Fine.each (h : R.Fine) (m : u ∈ R.members) : u.Housable ∧ u.paged.isSome :=
  let ⟨_, _, k⟩ := mate_of h.members.flip m; ⟨k.1, k.2.1 ▸ rfl⟩
theorem home_none (h : ∀ R ∈ Rs, i ∉ R.ids) : regionOf Rs i = none := by rw [regionOf, find?_eq_none.2 (by simpa using h)]; rfl
theorem home_some (h : (Rs.flatMap fun R => R.id :: R.ids).Nodup) (m : R ∈ Rs) (a : i ∈ R.ids) : regionOf Rs i = some (R, R.ids.idxOf i) := by
  rw [regionOf, (find_one (p := (i ∈ ·.ids)) fun _ m _ m' a b => one_region (i := i) h m m' (by simp_all) (by simp_all)).2 ⟨m, decide_eq_true a⟩]; rfl
end
theorem lives_iff (h : t.paged = none) : t.Lives θ ↔ t.Clean θ := by
  simp [Table.V.Lives, Table.V.Dark, Table.V.ByChunk, Table.V.liveAt, h, Table.V.Clean, Table.V.Columns]
theorem housable_iff (h : t.paged = none) : t.Housable ↔ t.Plain :=
  ⟨fun k => ⟨h, (k.1 · |>.2), k.2, k.3.imp_right (· <| .inl ·)⟩, fun k => ⟨(⟨h, k.2 ·⟩), k.3, by simpa [h] using k.4, by simp [h]⟩⟩
theorem lives_cut (e : Table.cut.V u = Table.cut.V t) (z : u.zeros = t.zeros) : u.Lives θ ↔ t.Lives θ := by
  obtain ⟨⟩ := t; obtain ⟨⟩ := u
  simp only [Table.cut.V, Prod.mk.injEq, List.cons.injEq] at e z
  obtain ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, -⟩, rfl, rfl⟩ := e; subst z; rfl
theorem lives_congr (e : θ' t.id = θ t.id) : t.Lives θ' ↔ t.Lives θ := by
  simp only [Table.V.Lives, Table.V.Dark, Table.V.ByChunk, Slab.entry, Table.V.slab, e]
theorem housed_off {id} (h : ∀ R ∈ Rs, id ∉ R.ids) : housed Rs θ id = θ id := by rw [housed, home_none h]; rfl
theorem member_mem (lt : i < R.members.length) : R.members[i]! ∈ R.members := by simp [lt]
theorem housed_viewed (apart : (Rs.flatMap fun R => R.id :: R.ids).Nodup) (m : R ∈ Rs) : R.Viewed (housed Rs θ) := fun i lt => by
  have own := List.nodup_cons.1 ((List.nodup_flatMap.1 apart).1 R m)
  rw [housed_off (id := R.id) fun R' m' a => own.1 (one_region apart m' m (.tail _ a) (.head _) ▸ a), housed,
    home_some apart m (List.mem_map_of_mem (member_mem lt))]
  exact congrArg (R.view _) (by simpa [lt] using own.2.idxOf_getElem i (by simpa))
theorem clip_slab {s : Slab} {f : Values} {card j a r l} (h : card < c ∧ j < s.J1 ∧ a < s.A ∧ r < s.J2 * s.rows ∧ l < 32) :
    clip (s.shape c) f [card, j, a, r, l] = f [card, j, a, r, l] := if_pos (by simp [Slab.shape]; omega)
theorem slab_ext {s : Slab} {f g : Values} (cards : 0 < c) (pos : 0 < s.J1 * s.A * s.J2 * s.rows) (h : ∀ card < c, ∀ j1 < s.J1, ∀ a < s.A,
    ∀ j2 < s.J2, ∀ r < s.rows, ∀ l < 32, let y := [card, j1, a, s.rows * j2 + r, l]; f y = g y) : clip (s.shape c) f = clip (s.shape c) g := by
  refine clip_congr fun l m => ?_
  simp only [CanonicallyOrderedAdd.mul_pos] at pos; have := Nat.mul_pos pos.1.2 pos.2
  rcases m with _ | ⟨u0, _ | ⟨u1, _ | ⟨u2, _ | @⟨n, _, _, _, u3, _ | ⟨u4, _ | _⟩⟩⟩⟩⟩
  simpa only [Nat.div_add_mod] using h _ (by omega) _ (by omega) _ (by omega) (n / s.rows)
    (Nat.div_lt_of_lt_mul (by rw [mul_comm]; omega)) _ (Nat.mod_lt n pos.2) _ (by omega)
namespace Fine
variable (h : R.Fine)
include h
theorem sizes : let t := R.toTable; t.J1 = R.labels.pages ∧ t.J2 = 1 ∧ t.slots = 256 ∧ t.width = 1 ∧ t.align = 4 ∧ t.zeros = 0 := by simpa using h.table.1
theorem plain : R.toTable.Plain ∧ Table.rows.V R.toTable = 256 := by
  have := sizes h; exact ⟨⟨h.table.2.2.2.1, (absurd h.table.2.2.1 ·), by omega, by omega⟩, by simp only [Table.rows.V, this]; rfl⟩
theorem member (lt : i < R.members.length) : let t := R.members[i]!; let y := R.labels.members[i]!.2
    t.Housable ∧ t.paged = some y ∧ t.A = R.toTable.A ∧ Table.rows.V t ≤ 256 ∧ 2 ∣ Table.rows.V t ∧ y.bounds.prod = t.J1 * t.J2 := by
  have lt' := h.members.length_eq ▸ lt; simpa [lt, lt'] using h.members.get lt lt'
theorem seats (lt : i < R.members.length) : R.labels.Seats i := ⟨h.dealt, h.members.length_eq ▸ lt⟩
theorem live (lt : i < R.members.length) (n) : R.members[i]!.liveAt n = ind (∃ p < R.labels.pages, R.labels.deal p = some (i, n)) := by
  rw [Table.V.liveAt, (member h lt).2.1]; exact (seats h lt).live
variable {p n : ℕ} (lt : p < R.labels.pages) (e : R.labels.deal p = some (i, n))
section
include lt e
theorem inside : i < R.members.length ∧ let t := R.members[i]!; n / t.J2 < t.J1 ∧ n % t.J2 < t.J2 := by
  obtain ⟨a, b⟩ := h.dealt.inside p lt _ e; rw [← h.members.length_eq] at a; rw [(member h a).2.2.2.2.2] at b
  exact ⟨a, Nat.div_lt_of_lt_mul (mul_comm R.members[i]!.J1 _ ▸ b), Nat.mod_lt _ (Nat.pos_of_mul_pos_left (n.zero_le.trans_lt b))⟩
theorem pick {M} [AddCommMonoid M] (f : ℕ → M) : ∑ q ∈ range R.labels.pages, (if R.labels.deal q = some (i, n) then f q else 0) = f p :=
  (sum_eq_single_of_mem p (mem_range.2 lt) fun q m ne => if_neg fun k =>
    ne (h.dealt.once q (mem_range.1 m) p lt (by simp [k]) (.inl (k.trans e.symm)))).trans (if_pos e)
end
theorem view_at {T card j1 a j2 row lane} : let t := R.members[i]!; card < c ∧ j1 < t.J1 ∧ a < t.A ∧ j2 < t.J2 ∧ row < Table.rows.V t ∧ lane < 32 →
    R.view T i [card, j1, a, Table.rows.V t * j2 + row, lane] =
      ∑ p ∈ range R.labels.pages, if R.labels.deal p = some (i, t.J2 * j1 + j2) then T [card, p, a, row, lane] else 0 := fun ⟨u, v, w, y, z, l⟩ => by
  rw [Region.V.view, clip_slab (by exact ⟨u, v, w, digits_lt y z, l⟩)]; simp only [List.getElem!_cons_succ, List.getElem!_cons_zero, two_digits z]
theorem gather_at {card a row lane} (box : card < c ∧ p < R.labels.pages ∧ a < R.toTable.A ∧ row < 256 ∧ lane < 32) :
    R.gather θ [card, p, a, row, lane] = (R.labels.deal p).elim 0 fun y => let t := R.members[y.1]!
      if row < Table.rows.V t then t.slab.entry θ card (y.2 / t.J2) a (y.2 % t.J2) row lane else 0 :=
  clip_slab (by simpa only [Table.V.slab, sizes h, (plain h).2, one_mul])
theorem gather_congr (e : ∀ i ∈ R.ids, θ' i = θ i) : R.gather θ' = R.gather θ := by
  refine clip_congr ?_; rintro _ (_ | ⟨_, _ | @⟨p, _, _, _, u, _⟩⟩)
  have : p < R.labels.pages := by have := h.pos; simp only [Table.V.slab, sizes h] at u; omega
  simp only [List.getElem!_cons_succ, List.getElem!_cons_zero]
  rcases k : R.labels.deal p with _ | ⟨i, n⟩; · rfl
  simp only [Option.elim, Slab.entry, Table.V.slab, e _ (List.mem_map_of_mem (member_mem (inside h this k).1))]
/-- A member's entries in a live chunk are those of its page. -/
theorem entry (v : R.Viewed θ) {p n} (lt : p < R.labels.pages) (e : R.labels.deal p = some (i, n)) : let t := R.members[i]!
    ∀ card < c, ∀ a < t.A, ∀ row < Table.rows.V t, ∀ lane < 32,
      t.slab.entry θ card (n / t.J2) a (n % t.J2) row lane = R.toTable.slab.entry θ card p a 0 row lane := fun _ u _ w _ y _ z => by
  obtain ⟨a, b, d⟩ := inside h lt e
  refine (congrFun (v i a) _).trans ((view_at h ⟨u, b, w, d, y, z⟩).trans ?_)
  rw [Nat.div_add_mod, pick h lt e]; simp [Slab.entry, Table.V.slab]
theorem dark (v : R.Viewed θ) : ∀ t ∈ R.members, t.Dark θ ∧ clip (t.slab.shape c) (θ t.id) = θ t.id := fun t m => by
  obtain ⟨i, lt, e⟩ := List.getElem_of_mem m; obtain rfl : R.members[i]! = t := by simp [lt, e]
  refine ⟨fun j1 a j2 b _ d _ f _ g dead _ k => (congrFun (v i lt) _).trans ((view_at h ⟨f, a, d, b, k, g⟩).trans
    (sum_eq_zero fun p m => if_neg fun e => dead ((live h lt _).trans (ind_pos ⟨p, mem_range.1 m, e⟩)))), ?_⟩
  rw [v i lt]; exact clip_clip ..
theorem viewed (e : θ R.id = R.gather θ) (dark : ∀ t ∈ R.members, t.Dark θ ∧ clip (t.slab.shape c) (θ t.id) = θ t.id) : R.Viewed θ := fun i lt => by
  obtain ⟨d, k⟩ := dark _ (member_mem lt); obtain ⟨ok, paged, A, le, -⟩ := member h lt
  refine k.symm.trans (.trans (slab_ext h.pos.2 (Nat.mul_pos (ok.live (paged ▸ rfl)).2.1 (h.wide _ (member_mem lt))) fun card a j1 b _ f j2 g row m lane n => ?_) (clip_clip ..))
  refine .trans ?_ (view_at h ⟨a, b, f, g, m, n⟩).symm
  by_cases l : ∃ p < R.labels.pages, R.labels.deal p = some (i, R.members[i]!.J2 * j1 + j2)
  · obtain ⟨p, u, v⟩ := l; change _ < R.members[i]!.J2 at g
    rw [pick h u v, e, gather_at h ⟨a, u, A ▸ f, m.trans_le le, n⟩, v]
    simp only [Option.elim, two_digits g]; exact (if_pos m).symm
  · exact (d _ b _ g _ f _ a _ n (by simp [live h lt, ind_neg l, -List.getElem!_eq_getElem?_getD]) _ m).trans
      (sum_eq_zero fun p m => if_neg fun v => l ⟨p, mem_range.1 m, v⟩).symm
theorem gather_bits (e : θ R.id = R.gather θ) (k : ∀ t ∈ R.members, t.Columns θ fun x => ∀ row < Table.rows.V t, Bit (x row)) :
    R.toTable.Columns θ fun x => ∀ row < 256, Bit (x row) := fun p a j b _ d _ f _ g row m => by
  have s := sizes h; obtain rfl : j = 0 := by omega
  rw [s.1] at a; show Bit (θ R.id _); rw [e, mul_zero, zero_add, gather_at h ⟨f, a, d, m, g⟩]
  rcases u : R.labels.deal p with _ | ⟨i, n⟩; · exact .inl rfl
  obtain ⟨lt, v, w⟩ := inside h a u
  dsimp only [Option.elim]; split; exacts [k _ (member_mem lt) _ v _ w _ ((member h lt).2.2.1 ▸ d) _ f _ g _ ‹_›, .inl rfl]
theorem clean (k : R.Clean θ) : R.toTable.Clean θ ∧ clip (R.toTable.slab.shape c) (θ R.id) = θ R.id := by
  have s := sizes h
  refine ⟨fun p a j b _ d _ f _ g => ?_, by rw [k.1]; exact clip_clip ..⟩
  rw [(plain h).2, h.table.2.1]
  exact ⟨gather_bits h k.1 (fun t m _ a _ b _ d _ f _ g => ((k.2 t m).2 _ a _ b _ d _ f _ g).1) p a j b _ d _ f _ g,
    by simp only [s]; omega, by omega, by simp⟩
theorem refers (free : R.toTable.hashed = false) (e : θ R.id = R.gather θ) (k : ∀ t ∈ R.members, t.hashed = false ∧ t.Refers Ω θ) :
    R.toTable.Refers Ω θ := by
  rw [Table.V.Refers, free, if_neg nofun, (plain h).2]
  refine ⟨by rw [e]; exact clip_clip .., fun p a j b _ d _ f _ g row m => ⟨gather_bits h e (fun t m _ a _ b _ d _ f _ g _ l => ?_) p a j b _ d _ f _ g _ m,
    by simp only [sizes h]; omega⟩⟩
  exact (((if_neg (by simp [k t m])).mp (k t m).2).2 _ a _ b _ d _ f _ g _ l).1
theorem bits (home : regionOf Rs R.members[i]!.id = some (R, i)) (lt : i < R.members.length) :
    (virtual Rs Ω).bits (Table.asHashed.V R.members[i]!) = R.view (Ω.bits (Table.asHashed.V R.toTable)) i := by
  obtain ⟨ok, paged, A, le, ⟨k, even⟩, -⟩ := member h lt
  rw [Hashes.bits, virtual, show (Table.asHashed.V _).id = R.members[i]!.id from rfl, home, hashed_rows (ok.bare (paged ▸ rfl))]
  refine .trans (slab_ext (s := R.members[i]!.slab) h.pos.2 (Nat.mul_pos (ok.live (paged ▸ rfl)).2.1 (h.wide _ (member_mem lt))) fun card a j1 b _ f j2 g row m lane n => ?_) (clip_clip ..)
  refine .trans ?_ (view_at h ⟨a, b, f, g, m, n⟩).symm
  dsimp only [Table.V.slab] at m f ⊢
  have two : 2 * (row / 2) < Table.rows.V R.members[i]! := by omega
  simp only [List.getD_cons_succ, List.getD_cons_zero, Option.elim]
  rw [show 2 * ((_ + row) / 2) = Table.rows.V R.members[i]! * j2 + 2 * (row / 2) by rw [even, mul_assoc]; omega, (two_digits two).1,
    (two_digits two).2, show (_ + row) % 2 = row % 2 by rw [even, mul_assoc]; omega, Nat.mul_div_cancel_left _ two_pos]
  by_cases l : ∃ p < R.labels.pages, R.labels.deal p = some (i, R.members[i]!.J2 * j1 + j2)
  · obtain ⟨p, u, v⟩ := l
    refine (congrArg (bitsOfE · _) (pick h u v _)).trans (.symm ((pick h u v _).trans ?_))
    rw [Hashes.bits, hashed_rows h.table.2.2.1]
    exact clip_slab (s := R.toTable.slab) (by simp only [Table.V.slab, sizes h, (plain h).2]; omega)
  · have this p (m : p ∈ range _) v := l ⟨p, mem_range.1 m, v⟩
    refine (congrArg (bitsOfE · _) (sum_eq_zero fun p m => if_neg (this p m))).trans (.trans ?_ (sum_eq_zero fun p m => if_neg (this p m)).symm)
    simp [bitsOfE, Ef.co_zero, show (0 : HashCore.Bf).toNat = 0 from rfl]
end Fine
end Readable.Direct
