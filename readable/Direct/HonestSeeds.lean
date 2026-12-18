-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- From closed ledgers to the simulator's seeds. -/
import Direct.HonestLedger
import Direct.HonestSeedsCount
import Direct.HonestSeedsRows
noncomputable section
open scoped Classical
namespace Readable.Direct
open KL Function Finset
local notation "F" => ZMod prime

/-- The prover's state on a tape: slots under 2 ^ 44 are its cells. -/
def hidOf {slots : ℕ} (leaves : Leaves F) (t : Tape prime slots (2 ^ 64)) : Hid where
  leaves := leaves
  tape c := if h : c.ok ∧ c.2.1 < slots then read t (c.1, ⟨_, h.2⟩, ⟨_, h.1.2⟩) else 0
  short s i := by split; exacts [(val_word _).trans_lt (HashCore.Bf.v_lt _), by simp]
/-- No cell masks twice, and all lie on the tape. -/
structure Ledger.Tidy (L : Ledger) : Prop where
  masks : ∀ id, ∀ q ∈ L.masked id, ∀ l, In l (Readable.tops q.1) → (q.2 l).ok ∧ ((∃ key i, q.2 l = maskCell (width id ≠ 16) key i) ∨
    width id ≠ 16 ∧ L.masksLate (q.2 l) ∧ ∃ key w, q.2 l = longCell key w)
  apart : ∀ id id', ∀ q ∈ L.masked id, ∀ q' ∈ L.masked id', ∀ l l', In l (Readable.tops q.1) → In l' (Readable.tops q'.1) →
    q.2 l = q'.2 l' → id = id' ∧ l = l'
  words : ∀ id, ∀ w ∈ L.words id, w.id = id ∧ id < 2 ^ 34 ∧ w.ok ∧ w.tails * w.rows ≤ 2 ^ 64
  late : ∀ id, ∀ x ∈ L.late id, L.masked (2 ^ 34 + id) = some ([x.2.1, 6], x.2.2)
/-- The residue a may stand in the place of the mask's. -/
def Hid.Lands (h : Hid) (q : ℕ) (c : ℕ → Cell) (a : ℕ) : Prop := a < q ∧ q * (h.long c / q) + a < 2 ^ 352
theorem Hid.lands (h : Hid) (first : ¬h.second) {q} (pos : 0 < q) (c) (v : ZMod q) : h.Lands q c (h.residue c v) := by
  refine ⟨h.residue_lt pos c v, ?_⟩
  by_cases f : h.Fair q c; swap; · rw [residue, if_neg f, Nat.div_add_mod]; exact Nat.mod_lt _ (by positivity)
  have := Nat.mul_le_mul_left q (Nat.div_lt_of_lt_mul (f.resolve_left first).2); have := Nat.mul_div_le (2 ^ 352) q; have := h.residue_lt pos c v
  rw [Nat.mul_succ] at *; omega
/-- The ledger has the late message x modulo the number in q. -/
def Ledger.Lates (L : Ledger) (id : ℕ) (shape : List ℕ) (q x : List ℕ → F) (h : Hid) : Prop := ∃ m cells,
  L.late id = some (lateMod (width id ≠ 16) q, m, cells) ∧ 0 < m ∧ if width id ≠ 16 then shape = [m - 1, 1] ∧ ∃ a, x = storeG shape a else
    shape = [m - 1] ∧ (¬h.second → ∀ i < m, h.Lands (oddPart (q [0])) (cells [i, ·]) (x [i]).val)
/-- The attempt is the second, or all moduli are primes and all long masks are fair. -/
def Hid.Lucky (h : Hid) (covers : List (ℕ × Covered)) (τ : Leaves F) : Prop := h.second ∨ ∀ id q, (id, .late q) ∈ covers → width id = 16 →
  largePrime (oddPart (τ q [0])) ∧ ∀ s < 2 ^ 44, h.long (true, s, ·) + 2 ^ 126 ≤ 2 ^ 352
variable (G : Ground prime) (z : KL.State) (pub : Leaves F) (view : View) (ms : List Move) (k : ℕ)
/-- Word, answers and columns are those of the rows. -/
structure Rows.Shows (w : Rows) (f : ℕ) (h : Hid) (σ : Leaves F) : Prop where
  word : σ f = w.word h G ∧ ∀ a b, (f, [a, b]) ∈ z.fixed → a < w.n
  answers : ∀ q ∈ view.answers, q.2.1 = f → σ q.1 = w.answers h (pub q.2.2) ∧
    w.skip = (if f ∈ [KL.given, KL.copy] then k else view.skip f) ∧ w.points = view.extra f + if w.narrow then 1 else 2
  columns : ∀ id M s i r, .query id f M s i r ∈ ms → i.top < w.n ∧ r.top + 1 = w.rows ∧
    σ id = clip [s.top, r.top] fun l => σ f (placeOf (pub M) (i.top + 1) (l.headD 0) :: l.tail)
/-- An item's first row. Among trees of words, lo = 1 marks the folded ones. -/
def lowRow (f lo : ℕ) : ℕ := if width f = 16 then lo else 0
/-- The ledger has what covers the item. -/
def Ledger.Backs (L : Ledger) (h : Hid) (σ : Leaves F) : Item → Prop
  | .value id => width id = 16 ∧ ∃ q ∈ L.masked id, z.fixed.lookup id = some (Readable.tops q.1) ∧
      volume (Readable.tops q.1) ≤ 2 ^ 64 ∧ clip (Readable.tops q.1) (σ id) = σ id
  | .entry id n => width id ≠ 16 ∧ ∃ m cells, L.masked id = some ([m, 2], cells) ∧ n < m ∧ clip [m - 1, 1] (σ id) = σ id ∧
      ∀ l, (σ id l).val < 2 ^ 64
  | .rows f lo cnt T => ∃ w ∈ L.words f, w.Shows G z pub view ms k f h σ ∧ 0 < cnt ∧ lowRow f lo + cnt ≤ w.rows ∧ (∀ r < cnt, w.covers (lowRow f lo + r)) ∧
      (f ∈ [KL.given, KL.copy] → cnt = w.rows) ∧ if width f = 16 then w.narrow = false ∧ w.tails = T ∧ 0 < T else
      w.narrow = true ∧ cnt = w.rows ∧ if lo = 1 then cnt = 16 ∧ w.tails = T ∧ 0 < T else
        (lo = 0 ∧ cnt ≠ 16) ∧ w.tails = T + 2 ∧ w.length ≤ 2 ^ 32 ∧ view.skip f = 0 ∧ (view.answers.filter (·.2.1 = f)).length ≤ 1
  | .residue id i q n => n = 352 ∧ ∃ m cells, L.late id = some (oddPart (σ q [0]), m, cells) ∧ i < m ∧ clip [m - 1] (σ id) = σ id ∧
      h.Lands (oddPart (σ q [0])) (cells [i, ·]) (σ id [i]).val
  | .pair id i => ∃ m cells a, L.late id = some (2 ^ 127, m, cells) ∧ i < m ∧ σ id = storeG [m - 1, 1] a
  | _ => False
def lateSeen : Item → Option (ℕ × ℕ) | .residue id i .. | .pair id i => (id, i) | _ => none
def itemsApart : Item → Item → Prop
  | .rows f lo cnt _, .rows f' lo' cnt' _ => f = f' → lowRow f lo + cnt ≤ lowRow f lo' ∨ lowRow f lo' + cnt' ≤ lowRow f lo
  | a, b => a ≠ b ∧ ∀ x ∈ lateSeen a, x ∉ lateSeen b
/-- The runs on all tapes, at fixed coins and witness. -/
structure Family {slots : ℕ} (leaves : Leaves F) (σ : Tape prime slots (2 ^ 64) → Leaves F) (L : Tape prime slots (2 ^ 64) → Ledger) : Prop where
  room : 2 ^ 44 + view.items.length ≤ slots
  apart : view.items.Pairwise itemsApart
  (tidy : ∀ t, (L t).Tidy) (closed : ∀ t, (L t).Closed) (path : ∀ t, (L t).path (hidOf leaves t))
  backs : ∀ t, ∀ item ∈ view.items, (L t).Backs G z pub view ms k (hidOf leaves t) (σ t) item
  /-- Runs that fit the same seeds have one ledger (KL.parts_agree says on what they agree). -/
  one : ∀ t t' (seed : ℕ → List ℕ → List ℕ → F), (∀ (j : ℕ) item, view.items[j]? = some item → item.Fits z (showings G pub view ms k) (σ t) (seed j)) →
    (∀ (j : ℕ) item, view.items[j]? = some item → item.Fits z (showings G pub view ms k) (σ t') (seed j)) → L t = L t'
  kept : ∀ f ∈ [KL.given, KL.copy], ∀ lo cnt T, .rows f lo cnt T ∈ view.items → ∀ t t', ∀ w ∈ (L t).words f, ∀ w' ∈ (L t').words f,
    w.length = w'.length ∧ w.load (hidOf leaves t) = w'.load (hidOf leaves t')
/-- Item j has the rows of a kept word, whose random coefficients lie in slot s. -/
def KeptAt {slots : ℕ} (j : Fin view.items.length) (s : Fin slots) : Prop :=
  ∃ f ∈ [KL.given, KL.copy], s.1 = tailSlot f ∧ ∃ lo cnt T, view.items[j] = .rows f lo cnt T

def kindOf : Item → Bool | .entry .. | .residue .. | .pair .. => true | .rows f .. => width f ≠ 16 | _ => false
def shapeOf : Item → List ℕ
  | .value id => (z.fixed.lookup id).getD [] | .rows f lo cnt T => [if width f = 16 ∨ lo = 1 then T - 1 else T + 1, cnt - 1]
  | .residue .. | .pair .. => [5] | _ => [1]
def Ledger.cellOf (L : Ledger) : Item → List ℕ → Cell
  | .value id, l => (L.masked id).elim default (·.2 l) | .entry id n, l => (L.masked id).elim default (·.2 (n :: l))
  | .residue id i .., l | .pair id i, l => (L.masked (2 ^ 34 + id)).elim default (·.2 (i :: l))
  | .rows f lo .., l => (L.words f).elim default (·.cell (l.headD 0) (lowRow f lo + l.getD 1 0)) | _, _ => default
variable {G z pub view ms k}
theorem late_item {a x} (h : lateSeen a = some x) : kindOf a = true ∧ shapeOf z a = [5] ∧ ∀ b, lateSeen b = some x → ¬itemsApart a b := by
  cases a <;> cases h <;> exact ⟨rfl, rfl, fun _ e k => k.2 _ rfl e⟩
/-- Words go by their place, in any shape. -/
def Flat (seed : List ℕ → List ℕ → F) : Prop := ∀ s l, (¬In l s → wordsOf seed s l = 0) ∧ ∀ s' l', In l s → In l' s' →
  volume s ≤ 2 ^ 64 → volume s' ≤ 2 ^ 64 → flat s l = flat s' l' → wordsOf seed s l = wordsOf seed s' l'
theorem flat_tape {n} (t : Tape prime n (2 ^ 64)) {j} (lt : j < n) : Flat (tapeLeaf t j) := fun _ _ =>
  ⟨words_out t, fun _ _ a b c d e => by rw [words_at t lt c le_rfl a, words_at t lt d le_rfl b]; simp only [e]⟩
theorem Ledger.Backs.spot {L : Ledger} {h σ item} (a : L.Backs G z pub view ms k h σ item) (tidy : L.Tidy) {l} (hl : In l (shapeOf z item)) :
    (∃ id, ∃ q ∈ L.masked id, ∃ l', In l' (Readable.tops q.1) ∧ L.cellOf item l = q.2 l' ∧ kindOf item = decide (width id ≠ 16) ∧
      (item = .value id ∧ l' = l ∨ ∃ n, l' = n :: l ∧ (item = .entry id n ∧ q.1.tail = [2] ∨
        ∃ i, lateSeen item = some (i, n) ∧ id = 2 ^ 34 + i ∧ q.1.tail = [6]))) ∨
    ∃ f lo cnt T, ∃ w ∈ L.words f, ∃ c < w.tails, ∃ r < cnt, item = .rows f lo cnt T ∧ l = [c, r] ∧ L.cellOf item l = w.cell c (lowRow f lo + r) ∧
      lowRow f lo + cnt ≤ w.rows ∧ w.covers (lowRow f lo + r) ∧ w.narrow = kindOf item ∧ (f ∈ [KL.given, KL.copy] → cnt = w.rows) := by
  cases item <;> try exact a.elim
  case value id =>
    obtain ⟨wide, q, hq, e, -⟩ := a
    exact .inl ⟨id, q, hq, l, by simpa [shapeOf, e] using hl, by simp [cellOf, Option.mem_def.1 hq], by simp [kindOf, wide], .inl ⟨rfl, rfl⟩⟩
  case entry id n =>
    obtain ⟨wide, m, cells, e, lt, -⟩ := a
    exact .inl ⟨id, _, e, n :: l, .cons (show n ≤ m - 1 by omega) hl, by simp [cellOf, e], by simp [kindOf, wide], .inr ⟨n, rfl, .inl ⟨rfl, rfl⟩⟩⟩
  case' residue => obtain ⟨-, m, cells, e, lt, -⟩ := a
  case' pair => obtain ⟨m, cells, _, e, lt, -⟩ := a
  case residue | pair =>
    replace e := tidy.late _ _ e
    exact .inl ⟨_, _, e, _ :: l, .cons (Nat.le_sub_one_of_lt lt) hl, by simp only [cellOf, e]; rfl, (decide_eq_true (by rw [width, if_neg (by omega)]; decide)).symm, .inr ⟨_, rfl, .inr ⟨_, rfl, rfl, rfl⟩⟩⟩
  case rows f lo cnt T =>
    obtain ⟨w, hw, -, pos, le, cov, kept, g⟩ := a
    obtain ⟨c, hc, r, hr, rfl⟩ := hl.two
    refine .inr ⟨f, lo, cnt, T, w, hw, c, ?_, r, by omega, rfl, rfl, by simp [cellOf, Option.mem_def.1 hw], le, cov r (by omega), ?_, kept⟩
    · split_ifs at hc g <;> omega
    · split_ifs at g with x <;> simp [kindOf, x, g.1]
theorem tailSlot_inj {a b} (e : tailSlot a = tailSlot b) : a = b := by unfold tailSlot at e; split_ifs at e <;> omega
theorem tailSlot_mask (a key) : tailSlot a ≠ 2 * key + 2 := by unfold tailSlot; split_ifs <;> omega
theorem Ledger.Tidy.kind {L : Ledger} (a : L.Tidy) {id q l} (m : q ∈ L.masked id) (h : In l (Readable.tops q.1)) :
    (q.2 l).1 = decide (width id ≠ 16) ∧ ∀ f < 2 ^ 34, (q.2 l).2.1 ≠ tailSlot f := by
  obtain ⟨_, _, e⟩ | ⟨w, -, _, _, e⟩ := (a.masks _ _ m _ h).2 <;> rw [e]
  exacts [⟨rfl, fun _ _ => (tailSlot_mask _ _).symm⟩, ⟨(decide_eq_true w).symm, fun f _ => by simp only [longCell, tailSlot]; split_ifs <;> omega⟩]
theorem place_inj {n c r c' r' : ℕ} (h : r < n) (h' : r' < n) (e : c * n + r = c' * n + r') : c = c' ∧ r = r' := by
  have := congrArg (· % n) e
  simp only [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt h, Nat.mod_eq_of_lt h'] at this
  exact ⟨Nat.eq_of_mul_eq_mul_right (by omega) (show c * n = c' * n by omega), this⟩
theorem Rows.value_at (w : Rows) (h) {c r} (hc : c < w.length) (hr : r < w.rows) :
    w.value h [c, r] = if c < w.tails ∧ w.covers r then h.tape (w.cell c r) else w.load h [c, r] := clip_in _ (In.pair (by omega) (by omega))
theorem cast_ofNat {a : F} (h : a.val < 2 ^ 64) : (((HashCore.Bf.ofNat a.val).toNat : ℕ) : F) = a := by
  have : (HashCore.Bf.ofNat a.val).toNat = a.val := by simp [HashCore.Bf.ofNat, HashCore.Bf.toNat]; omega
  rw [this, ZMod.natCast_zmod_val]

variable {slots leaves σ L} (a : Family G z pub view ms k (slots := slots) leaves σ L) {extra : Item → ℕ → Finset ℕ}
include a
theorem Family.piece {item} (m : item ∈ view.items)
    (few : ∀ f lo cnt T, item = .rows f lo cnt T → (pointsOf (showings G pub view ms k) f).length + #(extra item f) ≤ T)
    (pad : ∀ f lo cnt T, item = .rows f lo cnt T → Padded (showings G pub view ms k) f T #(extra item f)) :
    volume (shapeOf z item) ≤ 2 ^ 64 ∧ ∃ y : Tape prime slots (2 ^ 64) → List ℕ → F, (kindOf item → ∀ t l, (y t l).val < 2 ^ 64) ∧
      (∀ t seed, Flat seed → (if kindOf item then wordsOf seed else seed) (shapeOf z item) = clip (shapeOf z item) (y t) →
        item.Fits z (showings G pub view ms k) (σ t) seed ∧ item.Spare G z (extra item) (σ t) seed) ∧
      (∀ id i, lateSeen item = some (id, i) → ∀ t t', ∀ x ∈ (L t).late id, x ∈ (L t').late id → (∀ l, In l [5] → y t l = y t' l) →
        (hidOf leaves t).wide (x.2.2 [i, ·]) / 2 ^ 352 = (hidOf leaves t').wide (x.2.2 [i, ·]) / 2 ^ 352 ∧
        (hidOf leaves t).long (x.2.2 [i, ·]) / x.1 = (hidOf leaves t').long (x.2.2 [i, ·]) / x.1) ∧
      ∀ f lo cnt T, item = .rows f lo cnt T → ∀ t t', ∀ w ∈ (L t).words f, ∀ w' ∈ (L t').words f, w.length = w'.length → ∀ r < cnt,
        (width f = 16 → (∀ c, w.value (hidOf leaves t) [c, lowRow f lo + r] = w'.value (hidOf leaves t') [c, lowRow f lo + r]) → ∀ c, y t [c, r] = y t' [c, r]) ∧
        ((∀ c, w.tails ≤ c → c < w.length → ∀ r', r' = lowRow f lo + r ∨ w.narrow → w.value (hidOf leaves t) [c, r'] = w'.value (hidOf leaves t') [c, r']) →
          ∀ c, y t [c, r] = y t' [c, r] → w.value (hidOf leaves t) [c, lowRow f lo + r] = w'.value (hidOf leaves t') [c, lowRow f lo + r]) := by
  have b t := a.backs t item m
  cases item <;> try exact (b 0).elim
  case value id =>
    refine ⟨?_, (σ · id), nofun, fun t seed _ e => ⟨?_, trivial⟩, nofun, nofun⟩
    · obtain ⟨-, q, -, e, v, -⟩ := b 0; simpa [shapeOf, e] using v
    · obtain ⟨-, q, -, e', -, v⟩ := b t
      simp only [shapeOf, e', Option.getD_some, v] at e
      simp only [Item.Fits, e', Option.getD_some]; exact e.symm
  case entry id n =>
    refine ⟨by simp [shapeOf, volume], fun t l => σ t id (n :: l), fun _ t l => ?_, fun t seed _ e => ⟨fun l => ?_, trivial⟩, nofun, nofun⟩
    · obtain ⟨-, _, _, -, -, -, v⟩ := b t; exact v _
    · obtain ⟨wide, m, _, -, lt, v, -⟩ := b t
      rw [if_neg wide, show wordsOf seed [extTop] = _ from e]
      by_cases x : In l [1]
      · exact (clip_in (fun l => σ t id (n :: l)) x).symm
      · rw [← v]; exact (if_neg fun y => x (List.forall₂_cons.1 y).2).trans (if_neg x).symm
  case residue id i q n =>
    choose e m cells late lt cut lands using b
    obtain rfl := e 0
    let f t := 2 ^ 352 * ((hidOf leaves t).wide (cells t [i, ·]) / 2 ^ 352) +
      (oddPart (σ t q [0]) * ((hidOf leaves t).long (cells t [i, ·]) / oddPart (σ t q [0])) + (σ t id [i]).val)
    have back t := long_words (p := prime) (n := 352 / 64) (x := f t) (join_lt (long_lt ..) (lands t).2)
    refine ⟨by simp [shapeOf, volume], fun t l => ((HashCore.Bf.ofNat (f t / (2 ^ 64) ^ l.headD 0)).toNat : ℕ),
      fun _ _ _ => (val_word _).trans_lt (HashCore.Bf.v_lt _), fun t seed _ e => ⟨fun l => ?_, trivial⟩, ?_, nofun⟩
    · rw [longOf, show long _ (wordsOf seed [352 / 64]) = f t from (congrArg _ e).trans (back t), Nat.mul_add_mod, Nat.mod_eq_of_lt (lands t).2, Nat.mul_add_mod,
        Nat.mod_eq_of_lt (lands t).1, ZMod.natCast_zmod_val]
      cases l; · rfl
      rw [← cut t]; exact (if_neg fun x => by simpa using x.length_eq).trans (if_neg nofun).symm
    · rintro _ _ ⟨⟩ t t' x u u' e
      have : f t = f t' := by rw [← back t, ← back t']; exact congrArg _ (clip_congr e)
      have a := lands t; have a' := lands t'
      cases (late t).symm.trans u
      simp only [f, (Prod.mk.inj (Option.some.inj ((late t').symm.trans u'))).1, (Prod.mk.inj (Prod.mk.inj (Option.some.inj ((late t').symm.trans u'))).2).2] at this a'
      rw [digit_eq a.2 a'.2, digit_eq a.1 a'.1] at this
      exact this.imp_right And.left
  case pair id i =>
    choose m cells v late lt is using b
    let f t := 2 ^ 127 * ((hidOf leaves t).wide (cells t [i, ·]) / 2 ^ 127) + (v t [i]).toNat
    have low t := (v t [i]).toNat_lt
    have back t := long_words (p := prime) (n := 5) (x := f t) (by
      have : (hidOf leaves t).wide (cells t [i, ·]) < _ := long_lt ..
      have := low t; dsimp only [f]; omega)
    refine ⟨by simp [shapeOf, volume], fun t l => ((HashCore.Bf.ofNat (f t / (2 ^ 64) ^ l.headD 0)).toNat : ℕ),
      fun _ _ _ => (val_word _).trans_lt (HashCore.Bf.v_lt _), fun t seed flat e => ⟨fun l => ?_, trivial⟩, ?_, nofun⟩
    · have word j (le : j ≤ 1) : (wordsOf seed [1] [j]).val = f t / (2 ^ 64) ^ j % 2 ^ 64 := by
        have six : In [j] [5] := In.single (by omega)
        rw [(flat _ _).2 _ _ (In.single le) six (by decide) (by decide) rfl, show wordsOf seed [5] = _ from e, shapeOf, clip_in _ six, val_word]
        simp [HashCore.Bf.ofNat, HashCore.Bf.toNat]
      have : maskG seed = v t [i] := Gf.ext_toNat (by
        have := low t
        simp only [maskG, pairOf, List.nil_append, word 0 zero_le_one, word 1 le_rfl, Gf.ofWords, Gf.toNat_ofNat, f]; omega)
      rw [this, is t]
      by_cases x : In l [1]
      · obtain _ | ⟨b, ⟨⟩⟩ := x
        simp only [storeG, clip_in _ (In.single b), clip_in _ (In.pair (Nat.le_sub_one_of_lt (lt t)) b)]; rfl
      · exact (if_neg fun y => x (List.forall₂_cons.1 y).2).trans (if_neg x).symm
    · rintro _ _ ⟨⟩ t t' x u u' e
      have : f t = f t' := by rw [← back t, ← back t']; exact congrArg _ (clip_congr e)
      have := low t; have := low t'
      cases (late t).symm.trans u
      simp only [f, (Prod.mk.inj (Prod.mk.inj (Option.some.inj ((late t').symm.trans u'))).2).2, Hid.long] at *; omega
  case rows f lo cnt T =>
    choose w hw shows pos le cov kept g using b
    have ok t := (a.tidy t).words f _ (hw t)
    have uniq {t v} (h : v ∈ (L t).words f) : v = w t := Option.mem_unique h (hw t)
    have vol : volume (shapeOf z (.rows f lo cnt T)) ≤ 2 ^ 64 := by
      refine le_trans ?_ (ok 0).2.2.2
      have := g 0; have := pos 0; have := le 0
      simp only [shapeOf, volume, List.map, List.prod_cons, List.prod_nil, mul_one]
      exact Nat.mul_le_mul (by split_ifs at * <;> omega) (by omega)
    refine ⟨vol, ?_⟩
    by_cases plain : width f = 16
    · simp only [if_pos plain, lowRow] at g le
      obtain ⟨shift, inj, fits⟩ := shift_wide (G := G) (z := z) (few _ _ _ _ rfl) (pad _ _ _ _ rfl) plain
      refine ⟨fun t l => shift (w t).length (fun c => (w t).value (hidOf leaves t) [c, lo + l.getD 1 0]) (l.headD 0), by simp [kindOf, plain],
        fun t seed _ e => ?_, nofun, ?_⟩
      · have word : σ t f = encoded _ _ _ _ _ := (shows t).word.1.trans (if_neg (by simp [(g t).1]))
        refine fits _ _ _ _ _ _ _ _ ((g t).2.1 ▸ (ok t).2.2.1.1) (le t) (fun u hu x => ?_) word (shows t).word.2 (by simpa [kindOf, shapeOf, plain] using e)
        rcases List.mem_append.1 hu with hu | hu
        · obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hu
          replace x : v.2.1 = f := x
          obtain ⟨h1, h2, h3⟩ := (shows t).answers v hv x
          simp only [h1, x, Rows.answers, (g t).1, h2, h3, View.weight, if_pos plain, one_mul]; rfl
        · obtain ⟨m, hm, e⟩ := List.mem_filterMap.1 hu
          cases m <;> cases e
          cases x
          obtain ⟨h1, h2, h3⟩ := (shows t).columns _ _ _ _ _ hm
          dsimp only
          rw [beyond_zero, h3, word, ← h2]
          refine clip_congr fun l hl => ?_
          obtain ⟨x, -, y, hy, rfl⟩ := hl.two
          exact clip_in _ (In.pair (Nat.le_sub_one_of_lt ((placeOf_lt (Nat.succ_pos _) _).trans_le h1)) hy)
      · rintro _ _ _ _ ⟨⟩ t t' _ h _ h' len r -; cases uniq h; cases uniq h'; rw [lowRow, if_pos plain]
        exact ⟨fun _ e c => congrArg₂ (shift · · c) len (funext e), fun e c x => inj (w t).length (fun c => (w t).value _ [c, lo + r]) (fun c => (w t').value _ [c, lo + r]) (fun c a b => e c ((g t).2.1 ▸ a) b _ (.inl rfl)) c (x.trans (by rw [len]; rfl))⟩
    simp only [if_neg plain] at g
    have short t l : ((w t).value (hidOf leaves t) l).val < 2 ^ 64 := by
      unfold Rows.value clip; dsimp only; split_ifs
      exacts [by rw [Rows.cell, (g t).1]; exact Hid.short .., (ok t).2.2.1.2.2 _ _ (g t).1, by simp]
    by_cases one : lo = 1
    · subst one; simp only [if_true] at g
      obtain rfl := (g 0).2.2.1
      obtain ⟨shift, inj, fits⟩ := shift_tree (G := G) (z := z) (few _ _ _ _ rfl) (pad _ _ _ _ rfl) plain
      refine ⟨fun t l => (shift (16 * (w t).length) ((w t).message (hidOf leaves t)) (16 * l.headD 0 + l.getD 1 0)).toNat,
        fun _ _ _ => (val_word _).trans_lt (HashCore.Bf.v_lt _), fun t seed flat e => ?_, nofun, ?_⟩
      · have rows := (g t).2.1.symm; have := (ok t).2.2.1.1; have := (g t).2.2
        have word := (shows t).word.1; simp only [Rows.word, (g t).1, rows, if_true] at word
        refine fits _ _ _ _ _ (by omega) (fun u hu x => ?_) word (shows t).word.2 fun c lt => ?_
        · rcases List.mem_append.1 hu with hu | hu
          · obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hu
            replace x : v.2.1 = f := x
            obtain ⟨h1, h2, -⟩ := (shows t).answers v hv x
            simp only [h1, x, Rows.answers, (g t).1, h2, rows, Showing.folds, if_true]; rfl
          obtain ⟨m, hm, e⟩ := List.mem_filterMap.1 hu
          cases m <;> cases e
          cases x
          obtain ⟨h1, h2, h3⟩ := (shows t).columns _ _ _ _ _ hm
          simp only [Showing.folds, Bool.false_eq_true, if_false]
          rw [h3, word, Nat.succ.inj (h2.trans rows)]
          refine clip_congr fun l hl => ?_
          obtain ⟨x, -, y, hy, rfl⟩ := hl.two
          exact clip_in _ (In.pair (Nat.le_sub_one_of_lt ((placeOf_lt (Nat.succ_pos _) _).trans_le h1)) hy)
        have inside : In [c / 16, c % 16] [T - 1, 15] := In.pair (by omega) (by omega)
        simp only [kindOf, shapeOf, plain, ne_eq, not_false_iff, decide_true, or_true, if_true] at e vol
        rw [(flat _ _).2 _ _ (In.pair (by omega) (by omega)) inside (by simp [volume] at vol ⊢; omega) vol (by simp [KL.flat, volume]; omega), e, clip_in _ inside,
          Rows.paired_eq]
        simp only [List.headD_cons, List.getD_cons_succ, List.getD_cons_zero, Nat.div_add_mod]
      · rintro _ _ _ _ ⟨⟩ t t' _ h _ h' len r lt; cases uniq h; cases uniq h'
        refine ⟨(absurd · plain), fun e c x => ?_⟩
        have := inj (16 * (w t).length) ((w t).message (hidOf leaves t)) ((w t').message (hidOf leaves t')) (fun c a b => by
          rw [Rows.message, e _ (by have := (g t).2.2.2.1; omega) (by omega) _ (.inr (g t).1)]; rfl) (16 * c + r) ((word_inj x).trans (by rw [len]; rfl))
        rw [Rows.message, Rows.message, show (16 * c + r) / 16 = c by omega, show (16 * c + r) % 16 = r by omega] at this
        rw [lowRow, if_neg plain, zero_add, ← cast_ofNat (short t _), ← cast_ofNat (short t' _), this]
    · simp only [if_neg one] at g
      obtain ⟨rfl, other⟩ := (g 0).2.2.1
      replace g t := And.intro (g t).1 (And.intro (g t).2.2.2.1 (And.intro (g t).2.1 (g t).2.2.2.2))
      obtain ⟨shift, inj, fits⟩ := shift_root (G := G) (z := z) (few _ _ _ _ rfl) plain (pointsE_cost _ _ plain fun _ _ _ => (g 0).2.2.2.2.2)
        (fun u hu x => by rw [(showings_skip hu).1, x, if_neg (thin_own plain), (g 0).2.2.2.2.1, ite_self])
        (((g 0).2.1 ▸ (ok 0).2.2.1.1).trans (g 0).2.2.2.1)
      refine ⟨fun t l => (shift (w t).length (fun c => (w t).value (hidOf leaves t) [c, l.getD 1 0]) (l.headD 0)).toNat,
        fun _ _ _ => (val_word _).trans_lt (HashCore.Bf.v_lt _), fun t seed _ e => ?_, nofun, ?_⟩
      · have rows := (g t).2.2.1
        have word := (shows t).word.1; simp only [Rows.word, (g t).1, if_true, if_neg (rows ▸ other :)] at word
        refine fits _ _ _ _ _ _ ((g t).2.1 ▸ (ok t).2.2.1.1) (pos t) (fun u hu x => ?_) (rows ▸ word) (shows t).word.2 (by simpa [kindOf, shapeOf, plain] using e)
        rcases List.mem_append.1 hu with hu | hu
        · obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hu
          replace x : v.2.1 = f := x
          obtain ⟨h1, h2, h3⟩ := (shows t).answers v hv x
          simp only [h1, x, Rows.answers, (g t).1, h2, h3, Showing.words, if_true, ← rows, if_neg other]
          refine clip_congr fun l hl => ?_
          obtain ⟨i, hi, y, -, rfl⟩ := hl.two
          have := pos t
          have low : i / cnt < view.extra f + 1 := Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact Nat.lt_of_le_sub_one (by positivity) hi)
          have : view.extra f ≤ view.weight f - 1 := by rw [View.weight, if_neg plain, Nat.succ_mul]; omega
          simp only [List.dropLast, List.headD_cons]
          rw [min_eq_left (a := i / cnt) (by omega), min_eq_left (by omega)]
        · obtain ⟨m, hm, e⟩ := List.mem_filterMap.1 hu
          cases m <;> cases e
          cases x
          obtain ⟨h1, h2, h3⟩ := (shows t).columns _ _ _ _ _ hm
          simp only [Showing.words, Bool.false_eq_true, if_false]
          rw [h3, word, rows, ← h2]
          refine clip_congr fun l hl => ?_
          obtain ⟨x, -, y, hy, rfl⟩ := hl.two
          exact clip_in _ (In.pair (Nat.le_sub_one_of_lt ((placeOf_lt (Nat.succ_pos _) _).trans_le h1)) hy)
      · rintro _ _ _ _ ⟨⟩ t t' _ h _ h' len r -; cases uniq h; cases uniq h'
        rw [lowRow, if_neg plain, zero_add]
        refine ⟨(absurd · plain), fun e c x => ?_⟩
        rw [← cast_ofNat (short t _), ← cast_ofNat (short t' _), inj (w t).length (fun c => (w t).value _ [c, r]) _ (fun c a b => e c ((g t).2.1 ▸ a) b _ (.inl rfl)) c ((word_inj x).trans (by rw [len]; rfl))]
omit a
theorem Family.seeds {slots leaves σ L} (a : Family G z pub view ms k (slots := slots) leaves σ L) {extra : Item → ℕ → Finset ℕ}
    (few : ∀ f lo cnt T, .rows f lo cnt T ∈ view.items → (pointsOf (showings G pub view ms k) f).length + #(extra (.rows f lo cnt T) f) ≤ T)
    (pad : ∀ f lo cnt T, .rows f lo cnt T ∈ view.items → Padded (showings G pub view ms k) f T #(extra (.rows f lo cnt T) f)) :
    ∃ seeds : Tape prime slots (2 ^ 64) → Tape prime view.items.length (2 ^ 64),
      (PMF.uniformOfFintype _).map seeds = PMF.uniformOfFintype _ ∧ (∀ j s, KeptAt view j s → SeedsApart seeds j s) ∧
      (∀ j s j' s', KeptAt view j s → KeptAt view j' s' → j ≠ j' → ∀ x y, (PMF.uniformOfFintype _).map
        (fun t => update (update (seeds (update (update t s x) s' y)) j (t s)) j' (t s')) = PMF.uniformOfFintype _) ∧
      ∀ t (j : ℕ) (item : Item), view.items[j]? = some item → item.Fits z (showings G pub view ms k) (σ t) (tapeLeaf (seeds t) j) ∧
        item.Spare G z (extra item) (σ t) (tapeLeaf (seeds t) j) := by
  choose vol y short fits rests tails using fun j : Fin view.items.length => a.piece (extra := extra) (List.getElem_mem j.2)
    (fun f lo cnt T e => e ▸ few f lo cnt T (e ▸ List.getElem_mem _)) fun f lo cnt T e => e ▸ pad f lo cnt T (e ▸ List.getElem_mem _)
  have spot t (j : Fin view.items.length) {l} := (a.backs t _ (List.getElem_mem j.2)).spot (a.tidy t) (l := l)
  have room := a.room
  have same {i j : Fin view.items.length} (h : ¬itemsApart view.items[i.1] view.items[j.1]) (h' : ¬itemsApart view.items[j.1] view.items[i.1]) : i = j := by
    rcases lt_trichotomy i j with x | x | x
    exacts [absurd (List.pairwise_iff_getElem.1 a.apart _ _ _ _ x) h, x, absurd (List.pairwise_iff_getElem.1 a.apart _ _ _ _ x) h']
  have good t (j : Fin view.items.length) {l} (hl : In l (shapeOf z view.items[j.1])) : let c := (L t).cellOf view.items[j.1] l
      c.ok ∧ c.1 = kindOf view.items[j.1] ∧ (L t).owns c := by
    rcases spot t j hl with ⟨id, q, hq, l', h, e, kind, -⟩ | ⟨f, lo, cnt, T, w, hw, c, hc, r, hr, -, -, e, le, cov, kind, -⟩ <;> rw [e]
    · exact ⟨((a.tidy t).masks _ _ hq _ h).1, kind ▸ ((a.tidy t).kind hq h).1, .inl ⟨id, q, hq, l', h, rfl⟩⟩
    · obtain ⟨x, lt, -, vol⟩ := (a.tidy t).words _ _ hw
      refine ⟨⟨?_, ?_⟩, kind, .inr ⟨f, w, hw, c, hc, _, by omega, cov, rfl⟩⟩
      · change tailSlot _ < _; unfold tailSlot; split_ifs <;> omega
      · have := Nat.mul_le_mul_right w.rows (Nat.succ_le_of_lt hc); rw [Nat.succ_mul] at this; change _ * _ + _ < _; omega
  have tail t (j : Fin view.items.length) {l} (hl : In l (shapeOf z view.items[j.1])) {f} (low : f < 2 ^ 34) (e : ((L t).cellOf view.items[j.1] l).2.1 = tailSlot f) :
      ∃ lo cnt T, ∃ w ∈ (L t).words f, ∃ c < w.tails, ∃ r < cnt, view.items[j.1] = .rows f lo cnt T ∧ l = [c, r] ∧
        (L t).cellOf view.items[j.1] l = w.cell c (lowRow f lo + r) ∧ lowRow f lo + cnt ≤ w.rows ∧ w.covers (lowRow f lo + r) ∧ (f ∈ [KL.given, KL.copy] → cnt = w.rows) := by
    rcases spot t j hl with ⟨id, q, hq, l', h, x, -⟩ | ⟨f', lo, cnt, T, w, hw, c, hc, r, hr, u, v, x, le, cov, -, kept⟩
    · exact absurd (x ▸ e) (((a.tidy t).kind hq h).2 f low)
    · obtain rfl : f' = f := ((a.tidy t).words _ _ hw).1.symm.trans (tailSlot_inj (by rw [x] at e; exact e))
      exact ⟨lo, cnt, T, w, hw, c, hc, r, hr, u, v, x, le, cov, kept⟩
  have inj t {i j : Fin view.items.length} {l l'} (hl : In l (shapeOf z view.items[i.1])) (hl' : In l' (shapeOf z view.items[j.1]))
      (e : (L t).cellOf view.items[i.1] l = (L t).cellOf view.items[j.1] l') : i = j ∧ l = l' := by
    rcases spot t i hl with ⟨id, q, hq, m, h, x, kind, u⟩ | ⟨f, lo, cnt, T, w, hw, c, hc, r, hr, u, rfl, x, le, -⟩
    · rcases spot t j hl' with ⟨id', q', hq', m', h', x', kind', u'⟩ | ⟨f, lo, cnt, T, w, hw, c, hc, r, hr, -, -, x', -⟩
      · obtain ⟨rfl, rfl⟩ := (a.tidy t).apart _ _ _ hq _ hq' _ _ h h' (x.symm.trans (e.trans x'))
        have kind := kind.trans kind'.symm
        cases Option.mem_unique hq hq'
        rcases u with ⟨u, v⟩ | ⟨n, v, ⟨u, w⟩ | ⟨_, u, g, w⟩⟩ <;> rcases u' with ⟨u', v'⟩ | ⟨n', v', ⟨u', w'⟩ | ⟨_, u', g', w'⟩⟩ <;>
          (first | rw [u] at kind | rw [(late_item (z := z) u).1] at kind) <;> (first | rw [u'] at kind | rw [(late_item (z := z) u').1] at kind) <;> (try cases kind) <;> (try cases w.symm.trans w') <;> try cases Nat.add_left_cancel (g.symm.trans g')
        all_goals cases v.symm.trans v'
        iterate 2 exact ⟨same (by rw [u, u']; exact fun h => h.1 rfl) (by rw [u, u']; exact fun h => h.1 rfl), rfl⟩
        exact ⟨same ((late_item (z := z) u).2.2 _ u') ((late_item (z := z) u').2.2 _ u), rfl⟩
      · have := (a.tidy t).words _ _ hw
        rw [x, x'] at e; exact absurd (congrArg (·.2.1) e) (((a.tidy t).kind hq h).2 _ (this.1 ▸ this.2.1))
    · obtain ⟨lo', cnt', T', w', hw', c', -, r', hr', u', rfl, x', le', -⟩ := tail t j hl' ((a.tidy t).words _ _ hw).2.1 (by rw [← e, x, ← ((a.tidy t).words _ _ hw).1]; rfl)
      cases Option.mem_unique hw hw'
      obtain ⟨rfl, g⟩ := place_inj (by omega) (by omega) (congrArg (·.2.2) (x.symm.trans (e.trans x')))
      obtain rfl : i = j := same (by rw [u, u']; exact fun h => by have := h rfl; omega) (by rw [u, u']; exact fun h => by have := h rfl; omega)
      cases u.symm.trans u'
      exact ⟨rfl, by rw [Nat.add_left_cancel g]⟩
  -- Places of a seed that the item doesn't use are copied from a spare slot.
  let spare (j : Fin view.items.length) : Fin slots := if h : ∃ s, KeptAt view j s then h.choose else ⟨2 ^ 44 + j, by omega⟩
  have low {j} {s : Fin slots} (h : KeptAt view j s) : s.1 < 2 ∧ spare j = s := by
    obtain ⟨f', -, e', _, _, _, u'⟩ := (Exists.intro s h).choose_spec
    have e'' : (spare j).1 = tailSlot f' := by simp only [spare, dif_pos (Exists.intro s h)]; exact e'
    obtain ⟨f, m, e, _, _, _, u⟩ := h
    cases u.symm.trans u'
    exact ⟨by rw [e]; rcases List.mem_pair.1 m with rfl | rfl <;> decide, Fin.ext (e''.trans e.symm)⟩
  have spared j : KeptAt view j (spare j) ∨ (spare j).1 = 2 ^ 44 + j := by
    by_cases h : ∃ s : Fin slots, KeptAt view j s
    exacts [.inl ((low h.choose_spec).2 ▸ h.choose_spec), .inr (by simp only [spare, dif_neg h])]
  have full {j : Fin view.items.length} {f lo cnt T} (m : f ∈ [KL.given, KL.copy]) (u : view.items[j.1] = .rows f lo cnt T) : lowRow f lo = 0 ∧ 0 < cnt := by
    have := a.backs 0 _ (List.getElem_mem j.2); rw [u] at this
    obtain ⟨w, -, -, pos, le, -, kept, -⟩ := this; have := kept m; omega
  have once {i j : Fin view.items.length} {f lo cnt T lo' cnt' T'} (m : f ∈ [KL.given, KL.copy]) (u : view.items[i.1] = .rows f lo cnt T)
      (u' : view.items[j.1] = .rows f lo' cnt' T') : i = j := by
    have := full m u; have := full m u'
    exact same (by rw [u, u']; exact fun h => by have := h rfl; omega) (by rw [u, u']; exact fun h => by have := h rfl; omega)
  have once' {i j} {s : Fin slots} (h : KeptAt view i s) (h' : KeptAt view j s) : i = j := by
    obtain ⟨f, m, e, _, _, _, u⟩ := h; obtain ⟨f', -, e', _, _, _, u'⟩ := h'
    cases tailSlot_inj (e.symm.trans e'); exact once m u u'
  let used (c : SeedPlace view.items.length (2 ^ 64)) := ∃ l, In l (shapeOf z view.items[c.2.1.1]) ∧ c.1 = kindOf view.items[c.2.1.1] ∧
    c.2.2.1 = flat (shapeOf z view.items[c.2.1.1]) l
  have flatInj {s l l'} (h : In l s) (h' : In l' s) (e : flat s l = flat s l') : l = l' := Option.some.inj ((box_flat h).symm.trans (e ▸ box_flat h'))
  let place (c : Cell) : SeedPlace slots (2 ^ 64) := (c.1, ⟨c.2.1 % 2 ^ 44, by omega⟩, ⟨c.2.2 % 2 ^ 64, by omega⟩)
  have placed {c : Cell} (ok : c.ok) : (place c).2.1.1 = c.2.1 ∧ (place c).2.2.1 = c.2.2 := ⟨Nat.mod_eq_of_lt ok.1, Nat.mod_eq_of_lt ok.2⟩
  have placeInj {c c' : Cell} (ok : c.ok) (ok' : c'.ok) (e : place c = place c') : c = c' :=
    Prod.ext (congrArg (·.1) e) (Prod.ext (by rw [← (placed ok).1, e, (placed ok').1]) (by rw [← (placed ok).2, e, (placed ok').2]))
  have reads t {c : Cell} (ok : c.ok) : (hidOf leaves t).tape c = read t (place c) := by
    refine (dif_pos ⟨ok, by have := ok.1; omega⟩).trans (congrArg _ (Prod.ext rfl (Prod.ext (Fin.ext (placed ok).1.symm) (Fin.ext (placed ok).2.symm))))
  let own (M : Ledger) (c : SeedPlace view.items.length (2 ^ 64)) : SeedPlace slots (2 ^ 64) :=
    if h : used c then place (M.cellOf view.items[c.2.1.1] h.choose) else (c.1, spare c.2.1, c.2.2)
  let seeds (t : Tape prime slots (2 ^ 64)) : Tape prime view.items.length (2 ^ 64) := fun j i =>
    (if h : used (false, j, i) then y j t h.choose else (t (spare j) i).1, if h : used (true, j, i) then .ofNat (y j t h.choose).val else (t (spare j) i).2)
  have idle t c (h : ¬used c) : read (seeds t) c = read t (c.1, spare c.2.1, c.2.2) := by
    obtain ⟨_ | _, j, i⟩ := c <;> simp only [read, seeds, dif_neg h] <;> rfl
  have busy t (j : Fin view.items.length) {l} (hl : In l (shapeOf z view.items[j.1])) :
      read (seeds t) (kindOf view.items[j.1], j, ⟨_, (flat_lt hl).trans_le (vol j)⟩) = y j t l := by
    have h : used (kindOf view.items[j.1], j, ⟨_, (flat_lt hl).trans_le (vol j)⟩) := ⟨l, hl, rfl, rfl⟩
    have sh := short j
    generalize kindOf view.items[j.1] = b at h sh ⊢
    have e : h.choose = l := flatInj h.choose_spec.1 hl h.choose_spec.2.2.symm
    cases b <;> simp only [read, seeds, dif_pos h, e]
    exacts [rfl, cast_ofNat (sh rfl _ _)]
  have fit t (j : ℕ) (item : Item) (e : view.items[j]? = some item) : item.Fits z (showings G pub view ms k) (σ t) (tapeLeaf (seeds t) j) ∧
      item.Spare G z (extra item) (σ t) (tapeLeaf (seeds t) j) := by
    obtain ⟨lt, rfl⟩ := List.getElem?_eq_some_iff.1 e
    refine fits ⟨j, lt⟩ t _ (flat_tape _ lt) (funext fun l => ?_)
    by_cases hl : In l (shapeOf z view.items[j])
    · rw [clip_in _ hl, ← busy t ⟨j, lt⟩ hl]
      dsimp only; cases kindOf view.items[j]
      · change tapeLeaf _ _ _ l = _
        rw [tapeLeaf, clip_in _ hl, dif_pos (And.intro lt ((flat_lt hl).trans_le (vol ⟨j, lt⟩)))]; rfl
      · exact words_at _ lt (vol ⟨j, lt⟩) le_rfl hl
    · refine .trans ?_ (if_neg hl).symm
      dsimp only; cases kindOf view.items[j]
      exacts [if_neg hl, words_out _ hl]
  have counted : SeedsCounted seeds fun t => own (L t) := by
    have mixed t {c c'} (h : used c) (h' : ¬used c') (e : place ((L t).cellOf view.items[c.2.1.1] h.choose) = (c'.1, spare c'.2.1, c'.2.2)) : False := by
      obtain ⟨hl, kind, -⟩ := h.choose_spec
      obtain ⟨ok, kind', -⟩ := good t _ hl
      have s := (placed ok).1; have i := (placed ok).2; rw [e] at s i
      obtain ⟨f, m, x, _, _, _, u⟩ := (spared c'.2.1).resolve_right fun x => by have := ok.1; dsimp only at s; omega
      obtain ⟨lo, cnt, T, w, -, a, -, r, hr, u', v, g, -, -, kept⟩ := tail t _ hl (by rcases List.mem_pair.1 m with rfl | rfl <;> decide) (s.symm.trans x)
      have one : view.items[c'.2.1.1] = view.items[c.2.1.1] := by simp only [once m u' u]
      refine h' ⟨h.choose, by rw [one]; exact hl, by rw [one]; exact (congrArg (·.1) e).symm.trans kind', ?_⟩
      rw [one, show c'.2.2.1 = _ from i, g, v, u', (full m u').1]
      simp [shapeOf, flat, volume, Rows.cell, ← kept m, Nat.sub_add_cancel (full m u').2]
    refine ⟨fun t => ⟨fun c c' e => ?_, fun c => ?_⟩, fun t t' e => ?_⟩
    · by_cases h : used c <;> by_cases h' : used c' <;> simp only [own, h, h', dif_pos, dif_neg, not_false_eq_true] at e
      · obtain ⟨hl, kind, at'⟩ := h.choose_spec; obtain ⟨hl', kind', at''⟩ := h'.choose_spec
        obtain ⟨x, g⟩ := inj t hl hl' (placeInj (good t _ hl).1 (good t _ hl').1 e)
        exact Prod.ext (by rw [kind, kind']; simp only [x]) (Prod.ext x (Fin.ext (by rw [at', at'', ← g]; simp only [x])))
      · exact (mixed t h h' e).elim
      · exact (mixed t h' h e.symm).elim
      · simp only [Prod.mk.injEq] at e
        refine Prod.ext e.1 (Prod.ext ?_ e.2.2)
        have := congrArg Fin.val e.2.1
        rcases spared c.2.1 with x | x <;> rcases spared c'.2.1 with x' | x'
        exacts [once' x (e.2.1 ▸ x'), by have := (low x).1; omega, by have := (low x').1; omega, Fin.ext (by omega)]
    · simp only [own]; split
      · rename_i h; exact (good t _ h.choose_spec.1).2.1.trans h.choose_spec.2.1.symm
      · rfl
    have one : L t = L t' := a.one t t' (tapeLeaf (seeds t)) (fun j i h => (fit t j i h).1) fun j i h => e ▸ (fit t' j i h).1
    refine ⟨by simp only [one], fun rest => ?_⟩
    have cases c : read t c = read t' c ∨ ∃ j : Fin view.items.length, ∃ l, In l (shapeOf z view.items[j.1]) ∧ place ((L t).cellOf view.items[j.1] l) = c := by
      by_cases x : c ∈ Set.range (own (L t)); swap; · exact .inl (rest c x)
      obtain ⟨d, rfl⟩ := x
      by_cases h : used d
      · exact .inr ⟨_, _, h.choose_spec.1, by simp only [own, dif_pos h]⟩
      · simp only [own, dif_neg h]; exact .inl (by rw [← idle t d h, ← idle t' d h, e])
    have cells c : (hidOf leaves t).tape c = (hidOf leaves t').tape c ∨
        ∃ j : Fin view.items.length, ∃ l, In l (shapeOf z view.items[j.1]) ∧ (L t).cellOf view.items[j.1] l = c := by
      by_cases ok : c.ok; swap; · exact .inl (by simp only [hidOf, ok, false_and, dif_neg, not_false_eq_true])
      rw [reads t ok, reads t' ok]
      exact (cases _).imp_right fun ⟨j, l, hl, x⟩ => ⟨j, l, hl, placeInj (good t j hl).1 ok x⟩
    have near : Ledger.Near { L t with own.spent := fun _ => True } (hidOf leaves t) (hidOf leaves t') := ⟨a.path t, by have := a.path t'; rwa [← one] at this, rfl,
      fun key w _ n => (cells _).resolve_right fun ⟨j, l, hl, c⟩ => by
        rcases spot t j hl with ⟨id, q, hq, m, h, c', -⟩ | ⟨f, lo, cnt, T, w, hw, _, -, r, -, -, -, c', -⟩ <;> rw [c] at c'
        · exact ((a.tidy t).masks _ _ hq _ h).2.elim (fun ⟨_, _, g⟩ => Ledger.long_ne _ _ _ _ _ (c'.trans g)) fun g => n (c' ▸ g.2.1)
        · have := (a.tidy t).words _ _ hw; have := congrArg (·.2.1) c'; simp only [longCell, Rows.cell, tailSlot] at this; split_ifs at this <;> omega, fun id x hx i lt => by
      have hq := (a.tidy t).late id x hx
      by_cases all : ∀ w < 6, (hidOf leaves t).tape (x.2.2 [i, w]) = (hidOf leaves t').tape (x.2.2 [i, w])
      · have : (hidOf leaves t).wide (x.2.2 [i, ·]) = (hidOf leaves t').wide (x.2.2 [i, ·]) := by
          rw [Hid.wide, Hid.wide, long, long]; exact sum_congr rfl fun w u => by simp only [List.headD_cons, all w (mem_range.1 u)]
        simp only [Hid.long, this, and_self]
      obtain ⟨w, u, ne⟩ : ∃ w < 6, _ := by simpa only [not_forall, exists_prop] using all
      obtain ⟨j, l, hl, c⟩ := (cells _).resolve_left ne
      have inside : In [i, w] (Readable.tops [x.2.1, 6]) := In.pair (Nat.le_sub_one_of_lt lt) (Nat.le_sub_one_of_lt u)
      rcases spot t j hl with ⟨id', q, hq', m, h, c', kind, v⟩ | ⟨f, lo, cnt, T, w, hw, _, -, r, -, -, -, c', -⟩; swap
      · have := (a.tidy t).words _ _ hw
        exact absurd (congrArg (·.2.1) (c.symm.trans c')) (((a.tidy t).kind hq inside).2 _ (this.1 ▸ this.2.1))
      obtain ⟨rfl, rfl⟩ := (a.tidy t).apart _ _ _ hq _ hq' _ _ inside h (c.symm.trans c')
      cases Option.mem_unique hq hq'
      obtain ⟨v, -⟩ | ⟨_, ⟨⟩, ⟨-, ⟨⟩⟩ | ⟨_, v, g, -⟩⟩ := v
      · rw [v, width, if_neg (by omega)] at kind; cases kind
      cases Nat.add_left_cancel g
      exact rests j _ _ v t t' x hx (one ▸ hx) fun l hl => by rw [← (late_item (z := z) v).2.1] at hl; rw [← busy t j hl, ← busy t' j hl, e],
      by simp [Hid.second, hidOf, Cell.ok]⟩
    have tape := a.closed t (hidOf leaves t) (hidOf leaves t') near (⟨near.left, near.right, rfl, nofun, fun f w hw r hr cov load c hc => by
      refine (cells _).elim id fun ⟨j, l, hl, x⟩ => ?_
      obtain ⟨id, low, ok, -⟩ := (a.tidy t).words _ _ hw
      obtain ⟨lo, cnt, T, w', hw', c', -, r', hr', u, rfl, g, le, -⟩ := tail t j hl low (by rw [x, ← id]; rfl)
      cases Option.mem_unique hw hw'
      obtain ⟨rfl, rfl⟩ := place_inj hr (by omega) (congrArg (·.2.2) (x.symm.trans g))
      have := (tails j _ _ _ _ u t t' w hw w (one ▸ hw') rfl r' hr').2 (fun c h h' y m => by
        simp only [Rows.value, clip, List.headD_cons, h.not_gt, false_and, if_false, load c h h' y m]) c (by rw [← busy t j hl, ← busy t' j hl, e])
      rwa [w.value_at _ (hc.trans_le ok.1) hr, w.value_at _ (hc.trans_le ok.1) hr, if_pos ⟨hc, cov⟩, if_pos ⟨hc, cov⟩] at this, ·⟩)
      fun c h => (cells c).resolve_right fun ⟨j, l, hl, x⟩ => h (x ▸ (good t j hl).2.2)
    refine read_ext fun c => (cases c).elim id fun ⟨j, l, hl, x⟩ => ?_
    rw [← x, ← reads t (good t j hl).1, ← reads t' (good t j hl).1, tape]
  have only {j s} (h : KeptAt view j s) t t' (e : t s = t' s) : seeds t j = seeds t' j := by
    have ys l (hl : In l (shapeOf z view.items[j.1])) : y j t l = y j t' l := by
      obtain ⟨f, m, x, lo, cnt, T, u⟩ := h
      replace u : view.items[j.1] = _ := u
      have b t := a.backs t _ (List.getElem_mem j.2)
      rw [u] at b hl
      obtain ⟨c, -, r, hr, rfl⟩ := hl.two
      obtain ⟨w, hw, -, pos, le, cov, kept, g⟩ := b t; obtain ⟨w', hw', -, -, le', cov', kept', g'⟩ := b t'
      rw [if_pos (not_not.1 fun x => thin_own x m)] at g g'
      obtain ⟨len, load⟩ := a.kept f m _ _ _ (u ▸ List.getElem_mem j.2) t t' w hw w' hw'
      refine (tails j _ _ _ _ u t t' w hw w' hw' len r (by omega)).1 (not_not.1 fun x => thin_own x m) (fun c => ?_) c
      have cell : w.cell c (lowRow f lo + r) = w'.cell c (lowRow f lo + r) := by
        simp only [Rows.cell, g.1, g'.1, ← kept m, ← kept' m, ((a.tidy t).words _ _ hw).1, ((a.tidy t').words _ _ hw').1]
      simp only [Rows.value, clip, ← len, ← kept m, ← kept' m, load, g.2.1, g'.2.1, List.headD_cons, List.getD_cons_succ, List.getD_cons_zero,
        cov r (by omega), cov' r (by omega), ← cell]
      refine ite_congr rfl (fun _ => ite_congr rfl (fun _ => dite_congr rfl (fun ok => ?_) fun _ => rfl) fun _ => rfl) fun _ => rfl
      have : (⟨_, ok.2⟩ : Fin slots) = s := Fin.ext ((congrArg tailSlot ((a.tidy t).words _ _ hw).1).trans x.symm)
      simp only [read, this, e]
    funext i
    simp only [seeds, (low h).2, e]
    exact Prod.ext (dite_congr rfl (fun u => ys _ u.choose_spec.1) fun _ => rfl) (dite_congr rfl (fun u => by rw [ys _ u.choose_spec.1]) fun _ => rfl)
  exact ⟨seeds, counted.uniform, fun j s h x => (counted.apart (only h) x).uniform,
    fun j s j' s' h h' ne => counted.both (only h) (only h') ne fun e => ne (once' h (e ▸ h')), fit⟩
end Readable.Direct
