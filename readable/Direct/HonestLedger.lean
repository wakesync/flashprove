-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- How ledgers grow, and what is settled in them. -/
import Direct.Hidden
import KL.ProverWords
import KL.ThirdKit
noncomputable section
open scoped Classical
namespace Readable.Direct.Ledger
open KL Function
variable {L L' L'' : Ledger} {α β γ : Type} {f : Hid → α} {g : Hid → β} {id : ℕ}

/-- A later ledger tells more states apart, and keeps oracles and sealed arrays. -/
structure Later (L L' : Ledger) : Prop where
  same : ∀ h h', L'.Same h h' → L.Same h h'
  good : ∀ h, L'.good h → L.good h
  words : ∀ id, ∀ w ∈ L.words id, w ∈ L'.words id
  sealed : ∀ id, ∀ q ∈ L.sealed id, q ∈ L'.sealed id
  barred : ∀ c, L.barred c → L'.barred c
instance : Preorder Ledger where
  le := Later
  le_refl _ := ⟨fun _ _ => _root_.id, fun _ => _root_.id, fun _ _ => _root_.id, fun _ _ => _root_.id, fun _ => _root_.id⟩
  le_trans _ _ _ a b := ⟨fun h h' x => a.1 h h' (b.1 h h' x), fun h x => a.2 h (b.2 h x), fun i w x => b.3 i w (a.3 i w x),
    fun i w x => b.4 i w (a.4 i w x), fun c x => b.5 c (a.5 c x)⟩
theorem Same.refl {h} (p : L.path h) : L.Same h h := ⟨p, p, rfl, fun _ _ _ _ _ => rfl, fun _ _ _ _ _ _ _ _ _ => rfl, fun _ _ => rfl⟩
theorem Later.path (le : L ≤ L') {h} (p : L'.path h) : L.path h := (le.same h h (.refl p)).left
theorem le_think (u) : L ≤ L.think u := ⟨fun _ _ x => { x with }, fun _ => _root_.id, fun _ _ => _root_.id, fun _ _ => _root_.id, fun _ => _root_.id⟩
theorem le_said (m x) : L ≤ L.said m x :=
  ⟨fun _ _ x => { x with left := x.left.1, right := x.right.1 }, fun _ x => ⟨x.1.1, x.2⟩, fun _ _ => _root_.id, fun _ _ => _root_.id, fun _ => _root_.id⟩
theorem le_bar (C) : L ≤ L.bar C :=
  ⟨fun _ _ x => { x with barred := fun b k i a => x.barred b k i (.inl a) }, fun _ => _root_.id, fun _ _ => _root_.id, fun _ _ => _root_.id, fun _ => .inl⟩
theorem mem_update {α} {u : ℕ → Option α} (new : u id = none) (a : α) (i) (x) (m : x ∈ u i) : x ∈ update u id a i := by
  rwa [update_of_ne]; rintro rfl; cases new ▸ m
theorem le_seal (new : L.new id) (m C) : L ≤ L.seal id m C :=
  ⟨fun _ _ x => { x with }, fun _ => _root_.id, fun _ _ => _root_.id, mem_update new.2.2.2.2 _, fun _ => _root_.id⟩
theorem le_keep {w : Rows} (new : L.new w.id) : L ≤ L.keep w := have up := mem_update new.2.2.1 w
  ⟨fun _ _ x => { x with randomness := fun i v m => x.randomness i v (up i v m) }, fun _ => _root_.id, up, fun _ _ => _root_.id, fun _ => _root_.id⟩
theorem masks_mask {shape cells c} (m : (L.mask id shape cells).masks c) : L.masks c ∨ ∃ l, In l (Readable.tops shape) ∧ cells l = c := by
  obtain ⟨i, q, hq, m⟩ := m
  by_cases e : i = id
  · subst e; cases (update_self ..).symm.trans hq; exact .inr m
  · exact .inl ⟨i, q, (update_of_ne e ..).symm.trans hq, m⟩
theorem le_mask {narrow shape cells} (free : L.Free narrow shape cells) : L ≤ L.mask id shape cells :=
  ⟨fun _ _ x => { x with barred := fun b k i a n => x.barred b k i (.inl a) fun m => (masks_mask m).elim n fun ⟨l, hl, e⟩ => (free.2 l hl).1 (e ▸ a) },
    fun _ => _root_.id, fun _ _ => _root_.id, fun _ _ => _root_.id, fun _ => .inl⟩
theorem long_ne (key w b k i) : longCell key w ≠ maskCell b k i := fun e => by have := congrArg (·.2.1) e; simp only [longCell, maskCell] at this; omega
theorem long_inj {k w k' w'} (e : longCell k w = longCell k' w') : k = k' ∧ w = w' := by simp only [longCell, Prod.mk.injEq] at e; omega
theorem le_maskLate {q n keys} : L ≤ L.maskLate id q n keys :=
  ⟨fun _ _ x => { x with barred := fun b k i a n => x.barred b k i (.inl a) fun m => (masks_mask (L := L) m).elim n fun ⟨_, _, e⟩ => long_ne _ _ _ _ _ e },
    fun _ x => ⟨x.1, x.2.1⟩, fun _ _ => _root_.id, fun _ _ => _root_.id, fun _ => .inl⟩
theorem le_spend (K) : L ≤ L.spend K := ⟨fun _ _ x => { x with }, fun _ => _root_.id, fun _ _ => _root_.id, fun _ _ => _root_.id, fun _ => _root_.id⟩
theorem of_update {α} {u : ℕ → Option α} {a x : α} {i} (m : x ∈ update u id a i) : x ∈ u i ∨ i = id ∧ x = a := by
  by_cases e : i = id
  · subst e; rw [update_self] at m; exact .inr ⟨rfl, (Option.some.inj m).symm⟩
  · exact .inl ((update_of_ne e ..).symm.trans m)
theorem masksLate_maskLate {q n keys c} (m : (L.maskLate id q n keys).masksLate c) : L.masksLate c ∨ ∃ i < n, ∃ w < 6, longCell (keys i) w = c := by
  obtain ⟨j, x, u, m⟩ := m; obtain u | ⟨-, rfl⟩ := of_update u; exacts [.inl ⟨j, x, u, m⟩, .inr m]
namespace Near
variable {h h' : Hid}
theorem mono (s : L'.Near h h') (le : L ≤ L') (own : L'.own = L.own := by rfl) : L.Near h h' :=
  ⟨le.path s.left, le.path s.right, s.leaves, by simpa only [masksLate, late, own] using s.idle, by simpa only [late, own] using s.rest, s.second⟩
theorem spend {K} (s : (L.spend K).Near h h') : L.Near h h' := { s with idle k w a := s.idle k w (.inl a) }
theorem maskLate {q n keys} (s : (L.maskLate id q n keys).Near h h') (free : L.Unspent n keys) (new : L.late id = none) : L.Near h h' :=
  { s with rest i y m := s.rest i y (mem_update new _ i y m)
           idle k w a u := s.idle k w (.inl a) fun m => (masksLate_maskLate m).elim u fun ⟨i, lt, _, _, e⟩ => (free.2 i lt).1 ((long_inj e).1 ▸ a) }
end Near
/-- Masks with the same residue are the same. -/
theorem Near.long {h h' x i} (s : L.Near h h') (m : x ∈ L.late id) (lt : i < x.2.1)
    (e : (h.long (x.2.2 [i, ·]) : ZMod x.1) = h'.long (x.2.2 [i, ·])) (thin : ∀ w, (x.2.2 [i, w]).1) : ∀ w < 6, h.tape (x.2.2 [i, w]) = h'.tape (x.2.2 [i, w]) := by
  obtain ⟨a, b⟩ := s.rest id x m i lt
  have low : h.long (x.2.2 [i, ·]) = h'.long (x.2.2 [i, ·]) := by
    rw [← Nat.div_add_mod (h.long _) x.1, b, (ZMod.natCast_eq_natCast_iff' ..).1 e, Nat.div_add_mod]
  have all : h.wide (x.2.2 [i, ·]) = h'.wide (x.2.2 [i, ·]) := by rw [← Nat.div_add_mod (h.wide _) (2 ^ 352), a, show _ % _ = _ from low]; exact Nat.div_add_mod ..
  have short (g : Hid) w : (g.tape (x.2.2 [i, w])).val < 2 ^ 64 := by have := thin w; revert this; rcases x.2.2 _ with ⟨_, _, _⟩; rintro ⟨⟩; exact g.short ..
  rw [Hid.wide, Hid.wide, KL.long, KL.long] at all
  have := places_inj _ (fun _ _ => Nat.mod_lt _ (by norm_num)) (fun _ _ => Nat.mod_lt _ (by norm_num)) all
  exact fun w u => ZMod.val_injective _ (by simpa only [List.headD_cons, Nat.mod_eq_of_lt (short _ _)] using this w u)
theorem _root_.Readable.Direct.Hid.residue_lt (h : Hid) {q} (pos : 0 < q) (c) (v : ZMod q) : h.residue c v < q := by
  have : NeZero q := ⟨pos.ne'⟩
  unfold Hid.residue; split; exacts [v.val_lt, Nat.mod_lt _ pos]
theorem _root_.Readable.Direct.odd_small (q : ZMod prime) : 0 < oddPart q ∧ oddPart q < 2 ^ 126 := by unfold oddPart; omega
theorem _root_.Readable.Direct.val_residue {q : ZMod prime} {a} (lt : a < oddPart q) : (a : ZMod prime).val = a :=
  ZMod.val_cast_of_lt (lt.trans ((odd_small q).2.trans (by decide)))
/-- **What a late message tells** of two states: their masks agree, or q is prime and their values do. -/
theorem Near.residues {h h' q n keys x i} {m : Mind} (s : ((L.maskLate id (oddPart q) n keys).said (m.residues (oddPart (p := prime) q) n keys) x).Near h h') (lt : i < n) :
    (h.long (longCell (keys i)) : ZMod (oddPart q)) = h'.long (longCell (keys i)) ∨
      largePrime (oddPart q) ∧ (m.late (oddPart q)).get "next" 0 h [i] = (m.late (oddPart q)).get "next" 0 h' [i] := by
  by_cases two : h.second ∨ h'.second; · exact .inl (by rw [Hid.long, Hid.wide, s.second two]; rfl)
  have pos := (odd_small q).1; have : NeZero (oddPart q) := ⟨pos.ne'⟩
  have e := congrArg (ZMod.val <| · [i]) (s.left.2.trans s.right.2.symm)
  simp only [Mind.residues, clip_in _ (In.single (Nat.le_sub_one_of_lt lt)), val_residue (Hid.residue_lt _ pos ..), List.headD_cons] at e
  have k : h.long (longCell (keys i)) / _ = h'.long (longCell (keys i)) / _ := (s.rest id _ (update_self ..) i lt).2
  have fair : h.Fair (oddPart q) (longCell (keys i)) ↔ h'.Fair (oddPart q) (longCell (keys i)) := by
    simp only [Hid.Fair, (not_or.1 two).1, (not_or.1 two).2, mul_comm (oddPart q), ← Nat.div_lt_iff_lt_mul pos, k]
  rw [Hid.residue, Hid.residue, ← fair] at e; split at e
  exacts [.inr ⟨(‹Hid.Fair ..›.resolve_left (not_or.1 two).1).1.resolve_right (by have := (odd_small q).2; omega), ZMod.val_injective _ e⟩, .inl ((ZMod.natCast_eq_natCast_iff' ..).2 e)]
theorem good_residues {h q n keys x i} {m : Mind} (g : ((L.maskLate id q n keys).said (m.residues q n keys) x).good h) (lt : i < n) :
    x [i] = ((m.late q).get "next" 0 h [i]).val :=
  g.1.2 ▸ (clip_in _ (In.single (Nat.le_sub_one_of_lt lt))).trans (congrArg Nat.cast (if_pos (g.2.2 i lt)))
theorem said_pairs {h n x i} {m : Mind} (p : (L.said (m.pairs n) x).path h) (lt : i < n) : pairOf x [i] = m.third.get "next" 0 h [i] :=
  p.2 ▸ RulesKit.pair_store (shape := [n - 1]) (In.single (Nat.le_sub_one_of_lt lt)) _
theorem _root_.Readable.Direct.Hid.pair_eq {h h' : Hid} {k} (e : h.pair k = h'.pair k) : (h.long (longCell k) : ZMod (2 ^ 127)) = h'.long (longCell k) :=
  (ZMod.natCast_eq_natCast_iff' ..).2 (by simpa only [Hid.pair, Gf.toNat_ofNat] using congrArg Gf.toNat e)
theorem _root_.Readable.Direct.Hid.fair_pair (h : Hid) (c) : h.Fair (2 ^ 127) c := .inr ⟨.inr rfl, by unfold Hid.long; omega⟩

namespace Settled
theorem mono (a : L.Settled f) (le : L ≤ L') : L'.Settled f := fun h h' x => a h h' (le.same h h' x)
theorem const (x : α) : L.Settled fun _ => x := fun _ _ _ => rfl
theorem leaves (u : Leaves (ZMod prime) → α) : L.Settled fun h => u h.leaves := fun _ _ x => congrArg u x.leaves
theorem map (u : α → β) (a : L.Settled f) : L.Settled fun h => u (f h) := fun h h' x => congrArg u (a h h' x)
theorem map₂ (u : α → β → γ) (a : L.Settled f) (b : L.Settled g) : L.Settled fun h => u (f h) (g h) := fun h h' x => congrArg₂ u (a h h' x) (b h h' x)
theorem pi {f : Hid → α → β} (a : ∀ i, L.Settled (f · i)) : L.Settled f := fun h h' x => funext fun i => a i h h' x
theorem said (m x) : (L.said m x).Settled m := fun _ _ s => s.left.2.trans s.right.2.symm
end Settled
/-- Settled, but for masks under these keys. -/
def SettledBut (L : Ledger) (keys : ℕ → Prop) (f : Hid → α) : Prop :=
  ∀ h h', L.Same h h' → (∀ b key i, keys key → h.tape (maskCell b key i) = h'.tape (maskCell b key i)) → f h = f h'
theorem SettledBut.mono {K K'} (a : L.SettledBut K f) (le : L ≤ L') (sub : ∀ k, K k → K' k) : L'.SettledBut K' f :=
  fun h h' x y => a h h' (le.same h h' x) fun b k i m => y b k i (sub k m)
theorem Settled.but {K} (a : L.Settled f) : L.SettledBut K f := fun h h' x _ => a h h' x
/-- The value reads only the witness and long masks that follow from the view and the spent ones. -/
def Plainly (L : Ledger) (f : Hid → α) : Prop := ∀ h h', L.Near h h' → f h = f h'
def Solved (L : Ledger) : Prop := ∀ c, L.masksLate c → L.Plainly (·.tape c)
theorem Solved.mono (a : L.Solved) (le : L ≤ L') (own : L'.own = L.own := by rfl) : L'.Solved :=
  fun c m h h' s => a c (by simpa only [masksLate, late, own] using m) h h' (s.mono le own)
theorem Solved.spent (a : L.Solved) {key} (m : L.own.spent key) (w) : L.Plainly (·.tape (longCell key w)) :=
  fun h h' s => (em _).elim (a _ · h h' s) (s.idle key w m)
theorem Settled.long (key) : L.Settled fun h w => h.tape (longCell key w) := fun _ _ s => funext (s.longs key)
/-- **Between gadgets**: messages may follow, all used masks are settled, and oracles read no random coefficients that aren't. -/
structure Calm (L : Ledger) : Prop where
  going : ¬L.ended
  masks : ∀ c, L.masks c → L.Settled (·.tape c)
  loads : ∀ id, ∀ w ∈ L.words id, L.SettledBut (fun _ => True) w.load
  late : L.Solved
/-- All masks under these keys. -/
def under (keys : ℕ → Prop) (c : Cell) : Prop := ∃ b key i, keys key ∧ c = maskCell b key i
theorem Calm.think (a : L.Calm) (u) : (L.think u).Calm := ⟨a.1, fun c m => (a.2 c m).mono (le_think u), fun i w m => (a.3 i w m).mono (le_think u) fun _ => _root_.id, a.4.mono (le_think u)⟩
theorem Calm.said (a : L.Calm) (m x) : (L.said m x).Calm := ⟨a.1, fun c u => (a.2 c u).mono (le_said ..), fun i w u => (a.3 i w u).mono (le_said ..) fun _ => _root_.id, a.4.mono (le_said ..)⟩
theorem Calm.bar (a : L.Calm) (C) : (L.bar C).Calm := ⟨a.1, fun c u => (a.2 c u).mono (le_bar _), fun i w u => (a.3 i w u).mono (le_bar _) fun _ => _root_.id, a.4.mono (le_bar _)⟩
theorem Calm.seal (a : L.Calm) (new : L.new id) (m C) : (L.seal id m C).Calm :=
  ⟨a.1, fun c u => (a.2 c u).mono (le_seal new ..), fun i w u => (a.3 i w u).mono (le_seal new ..) fun _ => _root_.id, a.4.mono (le_seal new ..)⟩
theorem Calm.keep (a : L.Calm) {w : Rows} (new : L.new w.id) (load : L.SettledBut (fun _ => True) w.load) : (L.keep w).Calm :=
  ⟨a.1, fun c u => (a.2 c u).mono (le_keep new), fun i v u => by
    by_cases e : i = w.id
    · subst e; cases (update_self ..).symm.trans u; exact load.mono (le_keep new) fun _ => _root_.id
    · exact (a.3 i v ((update_of_ne e ..).symm.trans u)).mono (le_keep new) fun _ => _root_.id, a.4.mono (le_keep new)⟩
theorem Calm.barred (a : L.Calm) {b key i} (m : L.barred (maskCell b key i)) : L.Settled (·.tape (maskCell b key i)) :=
  fun h h' x => (em _).elim (a.masks _ · h h' x) (x.barred b key i m)
/-- Once its masks are barred, a value is settled. -/
theorem Calm.settle (a : L.Calm) {K} (b : L.SettledBut K f) : (L.bar (under K)).Settled f := fun h h' x =>
  b h h' ((le_bar _).same h h' x) fun u k i m => (a.bar _).barred (.inr ⟨u, k, i, m, rfl⟩) h h' x
/-- With its load, an oracle's rows are settled. -/
theorem Settled.rows {w : Rows} (m : w ∈ L.words id) (load : L.Settled w.load) (pos : 0 < w.rows) : L.Settled w.value := fun h h' x =>
  clip_congr fun l hl => by
    obtain ⟨c, -, r, hr, rfl⟩ := hl.two
    rw [load h h' x]; split; swap; · rfl
    exact x.randomness id w m r (by omega) ‹_ ∧ _›.2 (fun _ _ _ _ _ => by rw [load h h' x]) c ‹_ ∧ _›.1
section
variable {w : Rows} (thin : w.narrow) (rows : w.rows = 16) {h : Hid}
/-- The message of a folded tree. -/
def _root_.Readable.Direct.Rows.message (w : Rows) (h : Hid) (c : ℕ) : HashCore.Bf := .ofNat (w.value h [c / 16, c % 16]).val
theorem _root_.Readable.Direct.Rows.paired_eq : (fun c => .ofNat (w.paired h [c / 2, c % 2]).val) = w.message h :=
  funext fun c => by simp only [Rows.paired, Rows.message, List.headD_cons, List.getD_cons_succ, List.getD_cons_zero, Nat.div_add_mod]
include thin rows
theorem _root_.Readable.Direct.Rows.word_folded (G) : w.word h G =
    lowOf [w.n - 1, 15] fun l => Fold.evK (16 * w.length) (w.message h) (.ofB (Fold.pt (l.headD 0) (l.getD 1 0))) := by
  simp only [Rows.word, thin, rows, if_true, foldE, Rows.paired_eq]
theorem _root_.Readable.Direct.Rows.answers_folded (z) : w.shape = [7, 2] ∧ w.answers h z =
    Bin.store [6, 1] fun l => Fold.evK (16 * w.length) (Fold.past (16 * w.skip) (w.message h)) (Bin.ext z [l.headD 0]) := by
  simp only [Rows.answers, Rows.shape, thin, rows, if_true, foldFrom, Rows.paired_eq, extTop, and_self]
end
/-- A message that is its masks times units, plus what is settled. -/
theorem Calm.mask (a : L.Calm) {narrow shape cells m x} (free : L.Free narrow shape cells) (solve : ∀ h h', L.Same h h' → m h = m h' →
    ∀ l, In l (Readable.tops shape) → h.tape (cells l) = h'.tape (cells l)) : ((L.mask id shape cells).said m x).Calm :=
  have le : L ≤ (L.mask id shape cells).said m x := (le_mask free).trans (le_said ..)
  ⟨a.1, fun c u => (masks_mask u).elim (fun u => (a.2 c u).mono le) fun ⟨l, hl, e⟩ h h' s => e ▸ solve h h' (le.same h h' s) (Settled.said m x h h' s) l hl,
    fun i w u => (a.3 i w u).mono le fun _ => _root_.id, a.4.mono le⟩
/-- Behind late messages: only long masks are new, and they are solved. -/
theorem Calm.lately (a : L.Calm) (le : L ≤ L') (going : ¬L'.ended) (words : L'.words = L.words)
    (masks : ∀ c, L'.masks c → L.masks c ∨ ∃ key w, longCell key w = c) (late : L'.Solved) : L'.Calm :=
  ⟨going, fun c u => (masks c u).elim (fun u => (a.2 c u).mono le) fun ⟨k, w, e⟩ _ _ s => e ▸ s.longs k w,
    fun i w u => (a.3 i w (words ▸ u)).mono le fun _ => _root_.id, late⟩
theorem Solved.maskLate (a : L.Solved) {q n keys x} {m : Mind} (free : L.Unspent n keys) (new : L.late id = none)
    (solve : ∀ h h', L.Near h h' → largePrime (oddPart (p := prime) q) → ∀ i < n, (m.late (oddPart q)).get "next" 0 h [i] = (m.late (oddPart q)).get "next" 0 h' [i] →
      (h.long (longCell (keys i)) : ZMod (oddPart q)) = h'.long (longCell (keys i))) :
    ((L.maskLate id (oddPart q) n keys).said (m.residues (oddPart q) n keys) x).Solved := fun c u h h' s =>
  have s₀ := (s.mono (le_said ..)).maskLate free new
  (masksLate_maskLate (L := L) u).elim (a c · h h' s₀) fun ⟨i, lt, w, hw, e⟩ =>
    e ▸ s.long (update_self ..) lt ((s.residues lt).elim _root_.id fun k => solve h h' s₀ k.1 i lt k.2) (fun _ => rfl) w hw
theorem maskCell_ne (w : Rows) (a r b key i) : w.cell a r ≠ maskCell b key i := fun e => by
  have := congrArg (·.2.1) e; simp only [Rows.cell, maskCell, tailSlot] at this; split_ifs at this <;> omega
theorem Calm.closed (a : L.Calm) : L.Closed := fun h h' near s idle => by
  replace s := s fun k w => (em _).elim (a.late _ · h h' { near with idle k w _ := near.idle k w trivial }) (near.idle k w trivial)
  have s : L.Same h h' := { s with barred := fun b k i _ n => idle _ fun o => o.elim n fun ⟨_, w, _, _, _, _, _, _, e⟩ => maskCell_ne w _ _ _ _ _ e }
  have masks b k i : h.tape (maskCell b k i) = h'.tape (maskCell b k i) := (em _).elim (a.masks _ · h h' s) fun n =>
    idle _ fun o => o.elim n fun ⟨_, w, _, _, _, _, _, _, e⟩ => maskCell_ne w _ _ _ _ _ e
  refine funext fun c => (em (L.owns c)).elim (fun o => ?_) (idle c)
  obtain m | ⟨i, w, m, c, hc, r, hr, cov, rfl⟩ := o; · exact a.masks c m h h' s
  exact s.randomness i w m r hr cov (fun _ _ _ _ _ => by rw [a.loads i w m h h' s fun b k i _ => masks b k i]) c hc
end Readable.Direct.Ledger
