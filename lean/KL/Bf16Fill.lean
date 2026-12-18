-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/Bf16Fill.lean: sites whose sums are in range, and words, can always be filled. -/
import KL.MixFit
import KL.Bf16Words
import KL.Bf16Sizes
import KL.SpecLateTotal
namespace KL.Bf16
open Finset Function Spec
variable {E E' : Entry} {L : World} {e : Env} {i : ℕ} {s : Site} {table kind kind' : String} {ixs : List Ix}

/-- The sum is in the entry's range. M says that a score is masked. -/
def Entry.Fits (E : Entry) (S : ℚ) (M : Bool := false) : Prop := |S| ≤ 2 ^ (8 - E.first) ∧ (E.shape = .sign ∨ E.shape = .decay → M ∧ E.shape = .decay ∨ 0 ≤ S)
/-- A sign, a count and a square take more. -/
def Entry.Takes (E : Entry) (S : ℚ) (M : Bool := false) : Prop := E.Fits S M ∨ E.shape = .either ∧ Within S (9 - E.first) ∨ E.shape = .whole ∧ Within S 14 ∨ E.shape = .square ∧ Within S (9 - E.first)
def AllBits (b : ℕ → ℤ) : Prop := ∀ n, Bits b n
theorem Entry.Laid.all {b t} (h : E.Laid b) (q : (fun k => b (E.width + k)) = t) (ht : AllBits t) : AllBits b := fun _ k _ =>
  if c : k < E.width then h.1 k c else by subst q; simpa [not_lt.1 c] using ht _ (k - E.width) (Nat.lt_succ_self _)
/-- An entry and its second one. -/
def Entry.Set (E : Entry) (S : ℚ) (M : Bool) (b z : ℕ → ℤ) : Prop := E.Strict b S ∧ (E.shape = .decay → E.cell.masked.val b = if M then 1 else 0) ∧ E.second.Strict z (E.phi b S) ∧ spell z 0 2 = E.short.val b
theorem Entry.Loose.grids {b S} (h : E.Loose b S) : Grid E.shift (E.B1.val b * 2 ^ E.first) ∧ Grid E.shift (E.B1.val b * 2 ^ E.first * E.B2.val b) ∧ Grid (E.point + E.shift) (E.phi b S) :=
  have p := ((Grid.int (E.B1.val b)).mul (.two E.first)).mono (zero_add _).le; have q := p.mul (.int (E.B2.val b))
  ⟨p, q, .sub (Grid.mul h.grid (by rwa [mul_comm (2 ^ _ : ℚ)])) (.mono (.int _))⟩
/-- **Each sum in range has a strict setting**, ahead of any further planes. -/
theorem exists_set' (m : E ∈ entries) (S M) {t t'} (ht : AllBits t) (ht' : AllBits t') : ∃ b z, (AllBits b ∧ AllBits z) ∧
    (E.Takes S M → Grid E.point S → E.Set S M b z ∧ (fun k => b (E.width + k)) = t ∧ (fun k => z (E.second.width + k)) = t') := by
  by_cases h : E.Takes S M ∧ Grid E.point S; swap; · exact ⟨t, t', ⟨ht, ht'⟩, fun a b => absurd ⟨a, b⟩ h⟩
  obtain ⟨h, g⟩ := h; have ok := entries_fine E m; have k := (show ∀ E ∈ entries, E.shape ≠ .fraction ∧ (E.shape = .gate → 66 ≤ E.high) ∧ (E.shape = .whole → E.first = 11) by decide +kernel) E m
  obtain ⟨c, n, q⟩ : ∃ c, E.Named c S ∧ (E.shape = .decay → E.cell.masked.val c = if M then 1 else 0) := by
    obtain ⟨w, p⟩ | ⟨s, w⟩ | ⟨s, w⟩ | ⟨s, w⟩ := h; rotate_left
    · exact ⟨_, E.either_named s w, by simp [s]⟩
    · exact (E.whole_named s w).imp fun _ h => ⟨h, by simp [s]⟩
    · exact (E.square_named s (entries_ok E m).1 w).imp fun _ h => ⟨h, by simp [s]⟩
    cases s : E.shape
    exacts [⟨0, E.sign_named s (by simpa [s] using p) (.of_abs w le_rfl (by omega)), nofun⟩, absurd s k.1, (E.store_named s (entries_ok E m).1 w).imp fun _ h => ⟨h, nofun⟩,
      (E.decay_named s w M (by simpa [s] using p)).imp fun _ h => ⟨h.1, fun _ => h.2⟩, (E.gate_named s (k.2.1 s) w).imp fun _ h => ⟨h, nofun⟩,
      (E.square_named s (entries_ok E m).1 (.of_abs w le_rfl (by omega))).imp fun _ h => ⟨h, nofun⟩, (E.logistic_named s w).imp fun _ h => ⟨h, nofun⟩, ⟨_, E.either_named s (.of_abs w le_rfl (by omega)), nofun⟩,
      (E.whole_named s (.of_abs w le_rfl (by have := k.2.2 s; omega))).imp fun _ h => ⟨h, nofun⟩, (E.floor_named s (entries_ok E m).1 w).imp fun _ h => ⟨h, nofun⟩]
  obtain ⟨b, a, u, v⟩ := n.strict ok.1 g t
  obtain ⟨z, a', u', v'⟩ := (E.second.fraction_named rfl v.phi (E.short.val b)).strict ok.2 v.grids.2.2 t'
  exact ⟨b, z, ⟨v.laid.all u ht, v'.laid.all u' ht'⟩, fun _ _ => ⟨⟨v, fun s => (n.congr a).2.2.trans (q s), v',
    (spell_congr fun k m => a' _ (show _ < 3 by omega)).trans (spell_pack_head.trans (by have := v.short; omega))⟩, u, u'⟩⟩
theorem exists_set (m : E ∈ entries) (S M) {t t'} (ht : AllBits t) (ht' : AllBits t') : ∃ b z, (AllBits b ∧ AllBits z) ∧
    (E.Fits S M → Grid E.point S → E.Set S M b z ∧ (fun k => b (E.width + k)) = t ∧ (fun k => z (E.second.width + k)) = t') := let ⟨b, z, a, h⟩ := exists_set' m S M ht ht'; ⟨b, z, a, (h <| .inl ·)⟩

/-- What the numbers of blocks need: phi (1 - phi) isn't negative. A stored value is finite. -/
def Site.tight (s : Site) : Both := { exact := { sized := (2 * s.psi, 1) :: if s.entry.shape = .store then [(s.value, 2 ^ 128)] else [] } }
def Site.tags (s : Site) : Tags := s.roles.map fun r => (.long, (s.name r).key)
/-- A part's point and value. -/
def Entry.part (E : Entry) (b : ℕ → ℤ) (S : ℚ) (role : String) : ℕ × ℚ := let c := E.cell
  (List.lookup role [("B1", E.shift, E.B1.val b * (2 : ℚ) ^ E.first), ("B", E.shift, E.B1.val b * (2 : ℚ) ^ E.first * E.B2.val b), ("distance", E.point, S - E.boundary b), ("psi", E.point + E.shift, E.phi b S - 1 / 2),
    ("E1", c.point, c.E1.val b / 2 ^ c.point), ("E", c.point, E.scale b), ("value", c.valuePoint, if E.shape = .square then E.squared b else E.value b),
    ("mantissa", 0, c.size.val b * (if E.shape = .square then c.size else c.rate).val b)]).getD
    (0, ((List.lookup role [("D", E.D), ("B2", E.B2), ("E2", c.E2), ("size", c.size), ("edge", c.edge), ("line", c.line), ("rate", c.rate), ("highest", c.highest), ("masked", c.masked), ("F2", c.F2)]).getD 0).val b)
theorem Entry.Loose.part {b S} (h : E.Loose b S) (p : 0 < E.point) (role) : Grid (E.part b S role).1 (E.part b S role).2 := by
  have sc : Grid E.cell.point (E.scale b) := Grid.mul ⟨_, rfl⟩ (.int _)
  simp only [Entry.part]; cases f : List.lookup role _; · exact .int _
  obtain ⟨l, _, q, -⟩ := List.lookup_eq_some_iff.1 f
  have := (congrArg (_ ∈ ·) q).mpr (List.mem_append_right l (.head _))
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at this
  rcases this with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩
  exacts [h.grids.1, h.grids.2.1, h.grid, h.grids.2.2.sub (.mono (p := 1) ⟨1, by norm_num⟩), ⟨_, rfl⟩, sc, by
    have v : Grid E.cell.point (E.value b) := sc.mul ((Grid.int _).mul (.int _))
    have v' : Grid 42 (E.squared b) := ⟨_ * (_ * _), by push_cast; rfl⟩
    split_ifs with c; · rwa [cell, c]
    simp only [value, scale, cell] at v ⊢
    generalize E.shape = s at *; cases s <;> try first | exact absurd rfl c | exact v
    all_goals exact ⟨Store.reading.E1.val b * Store.reading.E2.val b * ((Store.spell 2 11).val b + 510 * (Store.ended 5).val b + (Store.spell 13 4).val b), by simp [Shape.reading, Floor.reading, Store.reading, Store.whole]; ring⟩, (Grid.int _).mul (.int _)]
theorem Site.laid_of (h : s.entry.Laid (s.bits L e)) (bits : AllBits (s.table.bits L e)) : s.laid.At L e :=
  ⟨List.forall_mem_map.2 fun r m => by rw [Never.val_ex]; exact (h.2 r m).symm ▸ dvd_zero _, List.forall_mem_singleton.2 (bits _), nofun⟩
theorem Site.fill_of (s : Site) (ok : s.entry.shape = .store → s.entry.ok) (p : 0 < s.entry.point) (b : List ℕ → ℕ → ℤ) (X : List ℕ → ℚ) : FillAt s.table.table.layer s.tags fun L => ∀ e (S : Dy), let l := vals e s.table.ixs
    s.bits L e = b l → AllBits (s.table.bits L e) → S.val L e = X l → s.entry.Strict (b l) (X l) → (s.rules S).At L e ∧ s.tight.At L e ∧ s.psi.val L e = s.entry.phi (b l) (X l) - 1 / 2 := by
  refine (FillAt.longs _ (fun r l => ⌊(s.entry.part (b l) (X l) r).2 * 2 ^ (s.entry.part (b l) (X l) r).1⌋) s.roles).imp fun L a e S hb bits hS h => ?_
  have v (r) (m : r ∈ s.roles) : (s.part r (s.entry.part (b (vals e s.table.ixs)) (X (vals e s.table.ixs)) r).1).val L e = _ := (congrArg (fun x : ℤ => (x : ℚ) / _) (congrFun (a r m) _)).trans (h.part p r).floor
  have ψ : s.psi.val L e = _ - 1 / 2 := v "psi" (by simp [roles])
  have := h.phi
  refine ⟨⟨laid_of (hb ▸ h.laid) bits, ?_, List.forall_mem_singleton.2 (ψ ▸ h.near), nofun⟩, ⟨⟨nofun, nofun, nofun⟩, nofun, List.forall_mem_cons.2 ⟨?_, ?_⟩, nofun⟩, ψ⟩
  rotate_left; · simp only [Dy.val_mul, Dy.val_ofNat, ψ, abs_le]; push_cast; constructor <;> linarith
  · split_ifs with c; swap; · nofun
    rw [List.forall_mem_singleton, show s.value.val L e = _ from ((v "value" (by simp [roles, c])).trans (if_neg (by simp [c]))).trans (h.store c (ok c))]; exact_mod_cast (nearest_short _).2
  clear a h this ψ; revert v
  simp only [rules, roles, parts, scaled, psi, value, Entry.part, Entry.phi, Entry.boundary, Entry.value, Entry.squared, Entry.scale, Entry.cell]
  cases s.entry.shape <;> simp +contextual [List.lookup, is, hb, hS, Shape.reading, div_eq_mul_inv, mul_comm (2 ^ s.entry.first : ℚ), show Store.reading.line = 0 from rfl, show Store.reading.edgeUnit = 0 from rfl,
    show Store.reading.rate = 1 from rfl, show Decay.reading.edge = 0 from rfl, show Decay.reading.rate = 1 from rfl, show Square.reading.line = 0 from rfl, show Square.reading.edgeUnit = 0 from rfl, show Square.reading.E1 = 1 from rfl, show Square.reading.point = 20 from rfl, mul_comm (2 ^ 20 : ℚ)⁻¹, show Logistic.reading.edge = 0 from rfl, show Count.reading.edge = 0 from rfl, show Floor.reading.line = 0 from rfl, show Floor.reading.edgeUnit = 0 from rfl, show Floor.reading.rate = 1 from rfl]
theorem Site.fill (s : Site) (ok : s.entry.fine) (b : List ℕ → ℕ → ℤ) (X : List ℕ → ℚ) : FillAt s.table.table.layer s.tags fun L => ∀ e (S : Dy), let l := vals e s.table.ixs
    s.bits L e = b l → AllBits (s.table.bits L e) → S.val L e = X l → s.entry.Strict (b l) (X l) → (s.rules S).At L e ∧ s.tight.At L e ∧ s.psi.val L e = s.entry.phi (b l) (X l) - 1 / 2 :=
  s.fill_of (fun _ => (of_decide_eq_true ok).1) (of_decide_eq_true ok).2.2.2.2 b X
/-- A site's rules, those of its copy, and its mask. -/
def Site.Done (s : Site) (f w : ℕ) (S : Dy) (M : Bool) (L : World) (e : Env) : Prop :=
  (s.rules S).At L e ∧ (s.strict f w).At L e ∧ (s.tight.At L e ∧ (s.second f w).tight.At L e) ∧ (s.entry.shape = .decay → (s.part "masked").val L e = if M then 1 else 0)
theorem Site.fills (s : Site) (m : s.entry ∈ entries) (hw : s.first + s.entry.width ≤ s.width) (f w) (b z : List ℕ → ℕ → ℤ) (X : List ℕ → ℚ) : FillAt s.table.table.layer (s.tags ++ (s.second f w).tags) fun L => ∀ e (S : Dy) M, let l := vals e s.table.ixs
    s.bits L e = b l → (s.second f w).bits L e = z l → AllBits (s.table.bits L e) ∧ AllBits ((s.second f w).table.bits L e) → S.val L e = X l → s.entry.Set (X l) M (b l) (z l) → s.Done f w S M L e :=
  ((s.fill (entries_fine _ m).1 b X).and ((s.second f w).fill (entries_fine _ m).2 z fun l => s.entry.phi (b l) (X l))).imp fun L a e S M hb hz bits hS h => by
  have u := a.1 e S hb bits.1 hS h.1
  have v := a.2 e (s.psi + .two (-1)) hz bits.2 (by simp [u.2.2, second]) h.2.2.1
  exact ⟨u.1, .all (List.forall_mem_cons.2 ⟨v.1, List.forall_mem_singleton.2 ⟨⟨nofun, nofun, nofun⟩, by simp [hb, hz, h.2.2.2], nofun, nofun⟩⟩), ⟨u.2.1, v.2.1⟩,
    fun k => by rw [((Site.loose (entries_ok _ m).1 hw u.1).2.2.2 k).2, hb, h.2.1 k]; split <;> simp⟩
theorem AllBits.small {b : List ℕ → ℕ → ℤ} (h : ∀ l, AllBits (b l)) (l k) : |b l k| ≤ 2 ^ 126 := by have := h l _ k k.lt_succ_self; rw [abs_le]; omega
def siteTags (E : Entry) (table kind : String) : Tags := let s := site 0 E table kind []; s.tags ++ (s.second 0 0).tags
def plateTags (table : String) : Tags := [(.cell, table)] ++ [(.cell, table ++ "/second")]
theorem single_fill' (m : E ∈ entries) (X : List ℕ → ℚ) (M : List ℕ → Bool) : FillAt i (plateTags table ++ siteTags E table kind) fun L => ∀ e (S : Dy), let l := vals e ixs
    S.point ≤ E.point → S.val L e = X l → E.Takes (X l) (M l) → (site i E table kind ixs).Done 0 E.second.width S (M l) L e := by
  choose b z bits h using fun l => exists_set' m (X l) (M l) (t := 0) (t' := 0) (fun _ _ _ => .inl rfl) fun _ _ _ => .inl rfl
  exact (((FillAt.table _ (AllBits.small (bits · |>.1))).and (.table _ (AllBits.small (bits · |>.2)))).and ((site i E table kind ixs).fills m le_rfl _ _ b z X)).imp fun L ⟨⟨t, t'⟩, a⟩ e S p hS f =>
    a e S _ (funext fun k => (congrFun (t ..) _).trans (by simp [site])) (funext fun k => (congrFun (t' ..) _).trans (by simp [site, Site.second])) ⟨t ixs e ▸ (bits _).1, t' ixs e ▸ (bits _).2⟩ hS (h _ f (.mono ⟨_, hS.symm⟩ p)).1
theorem single_fill (m : E ∈ entries) (X : List ℕ → ℚ) (M : List ℕ → Bool) : FillAt i (plateTags table ++ siteTags E table kind) fun L => ∀ e (S : Dy), let l := vals e ixs
    S.point ≤ E.point → S.val L e = X l → E.Fits (X l) (M l) → (site i E table kind ixs).Done 0 E.second.width S (M l) L e :=
  (single_fill' m X M).imp fun _ h e S p v f => h e S p v (.inl f)
theorem double_fill' (m : E ∈ entries) (m' : E' ∈ entries) (X X' : List ℕ → ℚ) {n w} (hn : n = E.width ∧ w = n + E'.width := by decide) : FillAt i (plateTags table ++ (siteTags E table kind ++ siteTags E' table kind')) fun L =>
    ∀ e (S : Dy), let l := vals e ixs; let u := E.second.width; let v := u + E'.second.width; S.point ≤ E.point → S.val L e = X l → E.Takes (X l) → (site i E table kind ixs 0 w).Done 0 v S false L e ∧
      ∀ S' : Dy, S'.point ≤ E'.point → S'.val L e = X' l → E'.Takes (X' l) → (site i E' table kind' ixs n).Done u v S' false L e := by
  obtain ⟨rfl, rfl⟩ := hn
  choose b' z' bits' h' using fun l => exists_set' m' (X' l) false (t := 0) (t' := 0) (fun _ _ _ => .inl rfl) fun _ _ _ => .inl rfl
  choose b z bits h using fun l => exists_set' m (X l) false (bits' l).1 (bits' l).2
  refine (((FillAt.table _ (AllBits.small (bits · |>.1))).and (.table _ (AllBits.small (bits · |>.2)))).and (((site i E table kind ixs 0 (E.width + E'.width)).fills m (by simp [site]) 0 (E.second.width + E'.second.width) b z X).and
    ((site i E' table kind' ixs E.width).fills m' le_rfl E.second.width (E.second.width + E'.second.width) b' z' X'))).imp fun L ⟨⟨t, t'⟩, a, a'⟩ e S p hS f => ?_
  have h := h _ f (.mono ⟨_, hS.symm⟩ p)
  exact ⟨a e S _ (funext fun k => (congrFun (t ..) _).trans (by simp [site])) (funext fun k => (congrFun (t' ..) _).trans (by simp [site, Site.second])) ⟨t ixs e ▸ (bits _).1, t' ixs e ▸ (bits _).2⟩ hS h.1, fun S' p hS f =>
    a' e S' _ ((funext fun k => congrFun (t ..) _).trans h.2.1) ((funext fun k => congrFun (t' ..) _).trans h.2.2) ⟨t ixs e ▸ (bits _).1, t' ixs e ▸ (bits _).2⟩ hS (h' _ f (.mono ⟨_, hS.symm⟩ p)).1⟩
theorem double_fill (m : E ∈ entries) (m' : E' ∈ entries) (X X' : List ℕ → ℚ) {n w} (hn : n = E.width ∧ w = n + E'.width := by decide) : FillAt i (plateTags table ++ (siteTags E table kind ++ siteTags E' table kind')) fun L =>
    ∀ e (S : Dy), let l := vals e ixs; let u := E.second.width; let v := u + E'.second.width; S.point ≤ E.point → S.val L e = X l → E.Fits (X l) → (site i E table kind ixs 0 w).Done 0 v S false L e ∧
      ∀ S' : Dy, S'.point ≤ E'.point → S'.val L e = X' l → E'.Fits (X' l) → (site i E' table kind' ixs n).Done u v S' false L e :=
  (double_fill' m m' X X' hn).imp fun _ h e S p v f => (h e S p v (.inl f)).imp_right fun k S' p v f => k S' p v (.inl f)
def codedTags (E : Entry) (table kind : String) : Tags := ([(.cell, table)] ++ [(.cell, table ++ "/codes")]) ++ (site 0 E table kind []).tags
theorem coded_fill' (m : E ∈ entries) (X : List ℕ → ℚ) : FillAt i (codedTags E table kind) fun L => ∀ e (S : Dy), let l := vals e ixs; let s := site i E table kind ixs
    S.point ≤ E.point → S.val L e = X l → E.Takes (X l) → (s.rules S).At L e ∧ s.tight.At L e ∧ s.coded.own.At L e := by
  choose b z bits h using fun l => exists_set' m (X l) false (t := 0) (t' := 0) (fun _ _ _ => .inl rfl) fun _ _ _ => .inl rfl
  have small (l k) : |(E.hashed.getD k 0).val (b l)| ≤ 2 ^ 126 := by
    have := (show ∀ E ∈ entries, ∀ f ∈ 0 :: E.hashed, (∀ q ∈ f.ks, q.1 < 400) ∧ f.size ≤ 400 by decide +kernel) E m (E.hashed.getD k 0) (by rw [List.getD_eq_getElem?_getD]; cases g : E.hashed[k]?; exacts [.head _, .tail _ (List.mem_of_getElem? g)])
    exact (Lin.abs_val _ ((bits l).1 _) this.1).trans (by omega)
  refine (((FillAt.table _ (AllBits.small (bits · |>.1))).and (.table _ small)).and ((site i E table kind ixs).fill (entries_fine _ m).1 b X)).imp fun L ⟨⟨t, t'⟩, a⟩ e S p hS f => ?_
  have hb : (site i E table kind ixs).bits L e = b (vals e ixs) := funext fun k => (congrFun (t ..) _).trans (by simp [site])
  have u := a e S hb (t ixs e ▸ (bits _).1) hS (h _ f (.mono ⟨_, hS.symm⟩ p)).1.1
  refine ⟨u.1, u.2.1, List.forall_mem_append.2 ⟨u.1.plain.zero, fun x y => ?_⟩, List.forall_mem_append.2 ⟨u.1.plain.bits, nofun⟩, nofun⟩
  obtain ⟨k, q, rfl⟩ := List.mem_mapIdx.1 y
  rw [Ex.val_sub, Site.val_form, hb, Cell.val_plane, ← List.getD_eq_getElem _ 0 q]; exact (sub_eq_zero.2 (congrFun (t' ixs e) k).symm).symm ▸ dvd_zero _
theorem coded_fill (m : E ∈ entries) (X : List ℕ → ℚ) : FillAt i (codedTags E table kind) fun L => ∀ e (S : Dy), let l := vals e ixs; let s := site i E table kind ixs
    S.point ≤ E.point → S.val L e = X l → E.Fits (X l) → (s.rules S).At L e ∧ s.tight.At L e ∧ s.coded.own.At L e :=
  (coded_fill' m X).imp fun _ h e S p v f => h e S p v (.inl f)
end KL.Bf16
