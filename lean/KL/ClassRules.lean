-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/ClassRules.lean: a classifier in the second half of the slots (spec/ENDS.md, section 10; functions/ends/behind.py). -/
import KL.SaysTold
import KL.ModelAlone
namespace KL.Behind
open Finset Function Spec Ends Model Bridge Says
/-- The prompt's length; of the branch, the plane of the answer, the sums under the verdict, and what a client would be told of a turn's noise. -/
structure Setting where
  (length answer : ℕ) (excess : Ex) (calm : ℕ → List Ex)
variable (S : Model) (K : Setting)
abbrev half : ℕ := S.slots / 2
abbrev word : Var := ⟨K.length - 1, 85⟩
abbrev flag : Var := ⟨S.flags, 86⟩
abbrev table : Nm := cell "safeguard/verdict"
def first (a : Ex) : Ex := .sum S.slot (.tie (var (halfSlot S)) (var S.slot) * a)
def second (a : Ex) : Ex := .sum S.slot (.tie (shift (half S) (halfSlot S)) (var S.slot) * a)
def prompt (g : Tensors) : List ℕ := (List.range K.length).map fun k => (S.number g (3 + S.question + k)).toNat
abbrev stride : Var := ⟨min (K.length % 32) 1, 87⟩
/-- On all cards, row q lies so many spans back, on the same card or the one before, and the places make up the rest. -/
def crossed (p q : ℕ) : Ex := S.onCard p 70 fun c u i => S.onCard q 73 fun c' u' i' => .sum (stride K) (.leaf (datum "behind/places") [.on [stride K], .on [i], .on [i']] *
  let back k := .leaf (datum "behind/span" k) [.on [u, stride K], .on [u']] * .leaf (datum "behind/there" k) [.on [u], .on [stride K]]
  (.tie (var c) (var c') * back 0 + .leaf (datum "behind/before") [.on [c], .on [c']] * back 1))
/-- Up to a span, row q lies so far back on the same card, or at the end of the card before. -/
def beside (p q : ℕ) : Ex := S.onCard p 70 fun c u i => S.onCard q 73 fun c' u' i' =>
  .tie (var c) (var c') * .leaf (datum "behind/back") [.on [u, i], .on [u', i']] * .leaf (datum "behind/inside") [.on [u, i]] +
    .leaf (datum "behind/before") [.on [c], .on [c']] * is u 0 * is u' u'.top * .leaf (datum "behind/across") [.on [i], .on [i']]
def lagged (p q : ℕ) : Ex := if S.spread then (if K.length ≤ 32 then beside S p q else crossed S K p q) else .leaf (datum "ends/back" K.length) [.on [S.row p], .on [S.row q]] * .leaf (datum "ends/inside" K.length) [.on [S.row p]]
def ahead : Ex := .sum (word K) (.tie (var (word K)) (var (S.row 42)) * .sum (limb 5) (.total ((List.range 5).map fun i => is (limb 5) i * power (16 * i)) *
  .sum S.channel (words (.num (S.body.probes + S.spare)) (.on [S.channel]) * .leaf (datum "ends/prompt") [.on [word K, limb 5], .on [S.channel]])))
def last : Ex := .leaf (datum "behind/last") [.on [word K], .on [S.row]]
/-- The second slot has the prompt, then the tokens of the first, and its last mark so many rows later. -/
def copies : List Ex := (S.start.toList.map fun x => S.numberEx (3 + S.question) - .num x) ++
  [.sum S.row (.tie (var S.row) (var (S.row 42)) * second S S.token - lagged S K 42 40 * first S S.token) - ahead S K,
   second S S.closing - first S (.sum (S.row 41) (lagged S K 40 41 * S.closing 41)), first S (.sum S.row (last S K * S.closing))]
def cleared : Ex := .sum (halfSlot S) (.tie (var (halfSlot S)) (var S.slot) * second S (S.overRows fun p => S.closing p * (1 - S.beaten p K.answer)))
def excess : Ex := .sum S.flag ((.tie (var (flag S)) (var S.flag) * (1 - is S.flag (S.flags - 1)) + is (flag S) S.flags * is S.flag (S.flags - 1)) * K.excess) - is (flag S) (S.flags - 1) * cleared S K
def verdict (v : Var) (x : Ex) : Rules := lay (S.rowCell "safeguard/verdict" 40 [.on [v]]) (S.verdictBits + 1) (x + power S.verdictBits)
def said (r : Ix) : Ex := early S * .total ((List.range (S.flags + 1)).map fun b => power b * flagAt S b r)
def late : List ℕ := (List.range S.turns).filter (half S ≤ S.first ·)
/-- The term is 0 wherever p is. -/
def muted (p : Ex) : Ex → Bool | .mul a b => a = p || muted p a || muted p b | .sum _ a => muted p a | .add a b => muted p a && muted p b | _ => false
def reads (v : Var) : Ex → Bool
  | .num _ => false | .leaf _ l => l.any (fun | .on vs => v ∈ vs | _ => false) | .tie a b => v ∈ a.vars ++ b.vars | .add a b | .mul a b => reads v a || reads v b | .sum u a => u = v || reads v a
def numbered (j : ℕ) : Ex := S.picked j (own "number" [.on [S.slot, S.card]])
def spanned (k : ℕ) : Data := let m := S.spans / S.owners; let n := (stride K).top + 1; let a := K.length / 32
  [(datum "behind/span" k, [m * n - 1, m - 1], fun l => if l.getD 1 0 = min (k * m + l.headD 0 / n - (a + l.headD 0 % n)) (m - 1) then 1 else 0),
    (datum "behind/there" k, [m - 1, n - 1], fun l => if a + l.getD 1 0 ≤ k * m + l.headD 0 ∧ k * m + l.headD 0 < a + l.getD 1 0 + m then 1 else 0)]
def across : Data := (datum "behind/places", [(stride K).top, 31, 31], fun l => if 32 * (K.length / 32 + l.headD 0) + l.getD 1 0 = l.getD 2 0 + K.length then 1 else 0) ::
  (datum "behind/before", [S.owners - 1, S.owners - 1], fun l => if l.headD 0 = l.getD 1 0 + 1 then 1 else 0) :: (spanned S K 0 ++ spanned S K 1)
def nearby : Data := [(datum "behind/back", [S.held - 1, S.held - 1], fun l => if l.getD 1 0 = l.headD 0 - K.length then 1 else 0), (datum "behind/inside", [S.held - 1], fun l => if K.length ≤ l.headD 0 then 1 else 0),
  (datum "behind/before", [S.owners - 1, S.owners - 1], fun l => if l.headD 0 = l.getD 1 0 + 1 then 1 else 0), (datum "behind/across", [31, 31], fun l => if 32 + l.headD 0 = l.getD 1 0 + K.length then 1 else 0)]
def data : Data := (datum "ends/prompt", [5 * K.length - 1, S.channels - 1], fun l => if l.getD 1 0 = 5 * (3 * S.many + S.question) + l.headD 0 then 1 else 0) ::
  (datum "behind/last", [K.length - 1, S.rows - 1], fun l => if l.getD 1 0 = S.rows - K.length + l.headD 0 then 1 else 0) :: if S.spread then (if K.length ≤ 32 then nearby S K else across S K) else
  [(datum "ends/back" K.length, [S.rows - 1, S.rows - 1], fun l => if l.getD 1 0 = l.headD 0 - K.length then 1 else 0), (datum "ends/inside" K.length, [S.rows - 1], fun l => if K.length ≤ l.headD 0 then 1 else 0)]
def quiet : List Ex := (late S).flatMap fun j => (K.calm j).map (S.picked j S.closing * ·)
/-- The branch's rules but those on the verdict and on clients in the second half. -/
def kept (R : Rules) : Rules := { R with zero := R.zero.filter fun a => table ∉ a.names ∧ ¬(late S).any (fun j => muted (numbered S j) a), bits := R.bits.filter (·.1.table ≠ table) }
def rules (R : Rules) : Rules := .all [kept S R, verdict S (flag S) (excess S K), { zero := unveilBy S (gated S (allBits S)) :: copies S K ++ quiet S K }]
/-- The eight bits, with one more under the highest. -/
def widen (F all : ℕ) (bit : Bool) : ℕ := all % 2 ^ (F - 1) + 2 ^ (F - 1) * bit.toNat + 2 ^ F * (all / 2 ^ (F - 1))
/-- The words of a request whose tokens stand behind these. -/
def joined (ahead p : List ℕ) : List ℕ := p.take 10 ++ ahead ++ p.drop 10
/-- A classifier with a word of its own asks under a temperature that no valid request has (Model.hearing). -/
def marked (p : List ℕ) : List ℕ := if S.differs = 0 then p else p.set 9 321
/-- **What a verdict says**: the further bit is the answer's, of the verdict on the text behind the committed prompt. -/
def ninth (n : ℕ) (b : Branch) : Branch :=
  { b with IsRight w g p r v := ∃ all < 2 ^ S.flags, ∃ more, b.IsRight w g p r all ∧ b.IsRight w g (marked S (joined ((List.range n).map fun k => (S.number g (3 + S.question + k)).toNat) p)) r more ∧ v = widen S.flags all (more.testBit S.many) }
/-- **The branch with a classifier.** -/
def onto (b : Branch) : Branch := { ninth S K.length b with data := b.data ++ data S K, rules := rules S K b.rules }
def ok (b : Branch) : Prop := (S.ok ∧ S.question ≠ 0 ∧ (S.spread → K.length ≤ S.held)) ∧ (S.prompted = some K.length ∧ promptRows S.rows = S.rows) ∧ (S.slots = 2 * half S ∧ (∃ j < S.turns, S.first j = half S) ∧ 0 < K.length ∧ K.length < S.rows ∧ 5 * (3 * S.many + S.question + K.length) ≤ S.channels) ∧
  ((∀ a ∈ b.rules.zero, table ∈ a.names ∨ heard ∈ a.names → [a] = (verdict S S.flag K.excess).zero ∨ [a] = S.unveilRule.zero) ∧ (∀ q ∈ b.rules.bits, q.1.table = table → [q] = (verdict S S.flag K.excess).bits) ∧
    (∀ n ∈ [table, heard], n ∉ K.excess.names ++ b.rules.within.map (·.1) ++ b.data.map (·.1)) ∧ heard ∉ b.rules.bits.map (·.1.table)) ∧
  (0 < S.first 1 ∧ S.first 1 ≤ S.slots ∧ S.told 0 "G" [] (S.near 0 + S.pad 0) (.sum S.row) ∈ (kept S b.rules).zero ∧ ∃ q ∈ (kept S b.rules).bits, q.1 = S.score 0 ∧ 36 + S.high ≤ q.2) ∧
  S.markRules.zero ⊆ b.rules.zero ∧ S.markRules.bits ⊆ b.rules.bits ∧ ¬reads (flag S) K.excess ∧ ∀ a ∈ cleared S K :: copies S K ++ quiet S K, table ∉ a.names
instance {b} : Decidable (ok S K b) := by unfold ok; infer_instance
/-- The answer to these tokens isn't the all-clear word: bit 1 of a verdict. -/
def Beats (S : Model) (logits : List ℕ → FlashProve.Row) (l : List ℕ) : Prop := ∃ v < S.vocabulary, logits l S.clear < S.rank (logits l) v
/-- The terms without the room that the prompt takes. -/
abbrev loose : Terms := { S.toTerms with prompted := some 0 }
/-- **What the function owes**: a client's rows have its text and question, and where a slot's noise is 0 at its last mark, the answer's plane has the bit of the slot's tokens. -/
structure Hears (J : Tensors → List ℕ → Prop) (Q : World → Prop) (b : Branch) (Given : World → Prop) : Prop where
  still : ∀ W f, Q W → Q (update W table f)
  named : ∀ w g p r, 10 ≤ p.length → (∃ more, b.IsRight w g (marked S p) r more) ∧ ∀ more, b.IsRight w g (marked S p) r more → (more.testBit S.many ↔ J w (S.withQuestion g (request p r).text))
  own : S.differs ≠ 0 → J = fun w => Beats (S.facing S.expects) (S.logits w)
  client : ∀ W c s (r : Request), c < S.cards → s < S.slots → r.Valid (loose S) → Owns S.toTerms W (r.own S.toTerms (S.cards * s + c)) → Given W → b.Format W.weights → b.rules.Hold W → Q W →
    ∀ t e, Here S c s t e → (S.token.val W e = (S.withQuestion W.guard r.text).getD t 0 ∧ |S.token.val W e| ≤ 2 ^ 20) ∧ S.closing.val W e = if t = r.length + S.question - 1 then 1 else 0
  answer : ∀ W c s (l : List ℕ), c < S.cards → half S ≤ s ∧ s < S.slots → 0 < l.length → l.length ≤ S.rows → Given W → b.Format W.weights → b.rules.Hold W → Q W →
    (∀ t < l.length, ∀ e, Here S c s t e → ∃ x : ℤ, |x| ≤ 2 ^ 100 ∧ prime ∣ S.token.val W e - x ∧ x.toNat = l.getD t 0) → (∀ e, Here S c s (l.length - 1) e → S.closing.val W e = 1 ∧ ∀ j < S.turns, S.first j + e (S.its j) = s → ∀ a ∈ K.calm j, prime ∣ a.val W e) →
    let x := planes W (cell "safeguard/answer") [c, s, l.length - 1] K.answer; (x = 1 ∧ J W.weights l) ∨ x = 0 ∧ ¬J W.weights l
/-- A client's numbers: from number n on there are none, and G is -1 at number 0. -/
def ownUnder (r : Request) (Z : Terms) (n i : ℕ) (key : String) (l : List ℕ) : ℤ := if n ≤ i then (if key = "G" then -1 else r.own Z 0 key l) else r.own Z i key l
variable {S K} {W : World} {e : Env} {c s t : ℕ}
theorem late_iff {j} (so : S.ok) (mid : ∃ j < S.turns, S.first j = half S) (hj : j < S.turns) (j1 : S.first j ≤ s) (j2 : s < S.first (j + 1)) : half S ≤ s ↔ half S ≤ S.first j := by
  obtain ⟨j0, jt, jh⟩ := mid
  have up (a b) (h : a ≤ b) (k : b < S.turns) : S.first a ≤ S.first b := by
    induction h with | refl => rfl | step _ ih => exact (ih (by omega)).trans (first_lt so.1.2.2.1 so.2.2.2.1.2.2 (by omega)).le
  rcases Nat.lt_or_ge j j0 with x | x
  · have := up (j + 1) j0 x jt; omega
  · have := up j0 j x hj; omega
theorem loosen {r : Request} {n} (h : S.prompted = some n) (v : r.Valid S.toTerms) : r.Valid (loose S) :=
  ⟨v.1, v.2.1, v.2.2.1, v.2.2.2.1, ⟨v.2.2.2.2.1.1, fun _ k => by cases k; exact le_trans (by show 0 + _ + S.question ≤ _; omega) (v.2.2.2.2.1.2 _ h)⟩, v.2.2.2.2.2.1, fun z => le_trans (Nat.add_le_add_left (Nat.add_le_add_left (Nat.zero_le _) _) _) (v.2.2.2.2.2.2 z)⟩
theorem muted_val {p} (h : ∀ e, Ok e → p.val W e = 0) : ∀ a, muted p a → ∀ e, Ok e → a.val W e = 0
  | .mul a b, m, e, o => by
    simp only [muted, Bool.or_eq_true, decide_eq_true_eq] at m
    rcases m with (rfl | m) | m; exacts [mul_eq_zero_of_left (h e o) _, mul_eq_zero_of_left (muted_val h a m e o) _, mul_eq_zero_of_right _ (muted_val h b m e o)]
  | .sum v a, m, e, o => sum_eq_zero fun i z => muted_val h a m _ (o.update (Nat.le_of_lt_succ (mem_range.1 z)))
  | .add a b, m, e, o => by simp only [muted, Bool.and_eq_true] at m; exact (congrArg₂ (· + ·) (muted_val h a m.1 e o) (muted_val h b m.2 e o)).trans (add_zero 0)
theorem unread {v i} : ∀ a e, ¬reads v a → a.val W (update e v i) = a.val W e
  | .num _, _, _ => rfl
  | .leaf n l, e, h => congrArg (W n) (List.map_congr_left fun x m => by
    cases x; swap; rfl
    rename_i vs; refine Aff.congr _ fun u k => update_of_ne (fun z => h (List.any_eq_true.2 ⟨_, m, ?_⟩)) ..
    simpa [← z] using k)
  | .tie a b, e, h => by
    simp only [reads, List.mem_append, decide_eq_true_eq, not_or] at h
    simp only [Ex.val, a.congr (e := update e v i) (e' := e) fun u k => update_of_ne (ne_of_mem_of_not_mem k h.1) .., b.congr (e := update e v i) (e' := e) fun u k => update_of_ne (ne_of_mem_of_not_mem k h.2) ..]
  | .add a b, e, h => congrArg₂ (· + ·) (unread a e fun z => h (by simp [reads, z])) (unread b e fun z => h (by simp [reads, z]))
  | .mul a b, e, h => congrArg₂ (· * ·) (unread a e fun z => h (by simp [reads, z])) (unread b e fun z => h (by simp [reads, z]))
  | .sum u a, e, h => sum_congr rfl fun k _ => by rw [update_comm fun z => h (by simp [reads, z]), unread a _ fun z => h (by simp [reads, z])]
/-- The world with eight bits. -/
def narrow (S : Model) (W : World) : World := update W table fun l => W table (l.take 4 ++ [if l.getD 4 0 = S.flags - 1 then S.flags else l.getD 4 0])
theorem halves {a} (p : e (halfSlot S) = s) (h : s < half S) (k : S.slots = 2 * half S) : (first S a).val W e = a.val W (update e S.slot s) ∧ (second S a).val W e = a.val W (update e S.slot (half S + s)) :=
  p ▸ ⟨sum_one (v := S.slot) (g := fun i => a.val W (update e S.slot i)) (by simp only; omega) fun i _ => by simp [eq_comm], sum_one (v := S.slot) (g := fun i => a.val W (update e S.slot i)) (by simp only; omega) fun i _ => by simp [eq_comm]⟩
theorem apart {m x y u v i k L : ℕ} (hu : u < m) (hv : v < m) (hi : i < 32) (hk : k < 32) (near : L ≤ m * 32) : (L ≤ 32 * (m * x + u) + i ∧ 32 * (m * y + v) + k = 32 * (m * x + u) + i - L) ↔
    x = y ∧ 32 * v + k + L = 32 * u + i ∨ x = y + 1 ∧ 32 * v + k + L = 32 * (m + u) + i := by
  rcases Nat.lt_trichotomy x y with h | rfl | h
  · have := Nat.mul_le_mul_left m (show x + 1 ≤ y from h); rw [mul_add_one] at this; omega
  · omega
  obtain rfl | h := (show y + 1 ≤ x from h).eq_or_lt; · rw [mul_add_one]; omega
  have := Nat.mul_le_mul_left m (show y + 1 + 1 ≤ x from h); rw [mul_add_one, mul_add_one] at this; omega
theorem crossed_val (D : Based (across S K) W) (so : S.ok) (sp : S.spread) (near : K.length ≤ S.held) {p q} (hp : p < 70) (hq : q < 70) (h : e (S.row p) < S.rows) (h' : e (S.row q) < S.rows) :
    (crossed S K p q).val W e = if K.length ≤ e (S.row p) ∧ e (S.row q) = e (S.row p) - K.length then 1 else 0 := by
  obtain ⟨⟨c, m0, r⟩, g⟩ := onCard_val (W := W) (n := 70) so sp hp h
  rw [crossed, g]
  have off (n) (a : 70 ≤ n) (t) : S.row q ≠ ⟨t, n⟩ := fun z => by have := congrArg Var.name z; simp only at this; omega
  obtain ⟨⟨c', -⟩, g'⟩ := onCard_val (W := W) (n := 73) (p := q) (e := update (update (update e (S.ownerAt 70) (e (S.row p) / 32 / (S.spans / S.owners))) (S.heldAt 71) (e (S.row p) / 32 % (S.spans / S.owners))) (placeAt 72) (e (S.row p) % 32)) so sp (by omega)
    (by rwa [update_of_ne (off _ (by omega) _), update_of_ne (off _ (by omega) _), update_of_ne (off _ (by omega) _)])
  rw [g']; clear g g'
  rw [update_of_ne (off _ (by omega) _), update_of_ne (off _ (by omega) _), update_of_ne (off _ (by omega) _)] at c' ⊢
  rw [held, if_pos sp] at near; simp only [across, spanned, List.cons_append, List.nil_append] at D
  generalize hm : S.spans / S.owners = m at *; generalize e (S.row p) = t at *; generalize e (S.row q) = s at *
  have a := Nat.mod_lt (t / 32) m0; have a' := Nat.mod_lt (s / 32) m0
  have key := apart (x := t / 32 / m) (y := s / 32 / m) a a' (Nat.mod_lt t (by omega)) (Nat.mod_lt s (by omega)) near
  rw [Nat.div_add_mod, Nat.div_add_mod, Nat.div_add_mod, Nat.div_add_mod] at key
  rw [if_congr key rfl rfl, Ex.val_sum]
  have i0 := Nat.mod_lt t (show 0 < 32 by omega); have k0 := Nat.mod_lt s (show 0 < 32 by omega)
  generalize t / 32 / m = x at *; generalize s / 32 / m = y at *; generalize t / 32 % m = u at *; generalize s / 32 % m = v at *; generalize t % 32 = i at *; generalize s % 32 = k at *
  obtain ⟨n, hn⟩ : ∃ n, min (K.length % 32) 1 = n := ⟨_, rfl⟩; have n1 := hn.symm; simp only [stride, hn] at D ⊢
  have each (j) (hj : j ≤ n) := And.intro (D.data _ (.head _) [j, i, k] (by simp; omega)) <| And.intro (D.data _ (.tail _ (.head _)) [x, y] (by simp; omega)) <|
    And.intro (And.intro (D.data _ (List.mem_of_getElem? (i := 2) rfl) [(n + 1) * u + j, v] (by simp; constructor; (have := Nat.mul_le_mul_left (n + 1) (show u + 1 ≤ m from a); rw [mul_add_one, mul_comm _ m] at this; omega); omega)) (D.data _ (List.mem_of_getElem? (i := 3) rfl) [u, j] (by simp; omega)))
      (And.intro (D.data _ (List.mem_of_getElem? (i := 4) rfl) [(n + 1) * u + j, v] (by simp; constructor; (have := Nat.mul_le_mul_left (n + 1) (show u + 1 ≤ m from a); rw [mul_add_one, mul_comm _ m] at this; omega); omega)) (D.data _ (List.mem_of_getElem? (i := 5) rfl) [u, j] (by simp; omega)))
  rw [sum_congr rfl (g := fun j => if 32 * (K.length / 32 + j) + i = k + K.length ∧ (x = y ∧ v + K.length / 32 + j = u ∨ x = y + 1 ∧ v + K.length / 32 + j = m + u) then 1 else 0) fun j hj => by
    have hj := Nat.le_of_lt_succ (mem_range.1 hj); obtain ⟨e1, e2, ⟨e3, e4⟩, e5, e6⟩ := each j hj
    have d1 : ((n + 1) * u + j) / (n + 1) = u := by rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega)]; rfl
    have d2 : ((n + 1) * u + j) % (n + 1) = j := by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    simp only [List.headD_cons, List.getD_cons_succ, List.getD_cons_zero, d1, d2] at e1 e2 e3 e4 e5 e6
    simp [Ix.val_on, hm, hn, e1, e2, e3, e4, e5, e6]; split_ifs <;> omega]
  rcases (show n = 0 ∨ n = 1 by omega) with rfl | rfl <;> simp only [sum_range_succ, range_zero, sum_empty, zero_add] <;> split_ifs <;> omega
theorem beside_val (D : Based (nearby S K) W) (so : S.ok) (sp : S.spread) (near : K.length ≤ 32) {p q} (hp : p < 70) (hq : q < 70) (h : e (S.row p) < S.rows) (h' : e (S.row q) < S.rows) :
    (beside S p q).val W e = if K.length ≤ e (S.row p) ∧ e (S.row q) = e (S.row p) - K.length then 1 else 0 := by
  obtain ⟨⟨c, m0, r⟩, g⟩ := onCard_val (W := W) (n := 70) so sp hp h
  rw [beside, g]
  have off (n) (a : 70 ≤ n) (t) : S.row q ≠ ⟨t, n⟩ := fun z => by have := congrArg Var.name z; simp only at this; omega
  obtain ⟨⟨c', -⟩, g'⟩ := onCard_val (W := W) (n := 73) (p := q) (e := update (update (update e (S.ownerAt 70) (e (S.row p) / 32 / (S.spans / S.owners))) (S.heldAt 71) (e (S.row p) / 32 % (S.spans / S.owners))) (placeAt 72) (e (S.row p) % 32)) so sp (by omega)
    (by rwa [update_of_ne (off _ (by omega) _), update_of_ne (off _ (by omega) _), update_of_ne (off _ (by omega) _)])
  rw [g']; clear g g'
  rw [update_of_ne (off _ (by omega) _), update_of_ne (off _ (by omega) _), update_of_ne (off _ (by omega) _)] at c' ⊢
  simp only [nearby, held, if_pos sp] at D
  generalize hm : S.spans / S.owners = m at *; generalize e (S.row p) = t at *; generalize e (S.row q) = s at *
  have a := Nat.mod_lt (t / 32) m0; have a' := Nat.mod_lt (s / 32) m0; have i0 := Nat.mod_lt t (show 0 < 32 by omega); have k0 := Nat.mod_lt s (show 0 < 32 by omega)
  have key := apart (x := t / 32 / m) (y := s / 32 / m) (L := K.length) a a' i0 k0 (by omega)
  rw [Nat.div_add_mod, Nat.div_add_mod, Nat.div_add_mod, Nat.div_add_mod] at key
  rw [if_congr key rfl rfl]
  generalize t / 32 / m = x at *; generalize s / 32 / m = y at *; generalize t / 32 % m = u at *; generalize s / 32 % m = v at *; generalize t % 32 = i at *; generalize s % 32 = k at *
  have m1 := D.data _ (.head _) [32 * u + i, 32 * v + k] (by simp; omega); have m2 := D.data _ (.tail _ (.head _)) [32 * u + i] (by simp; omega)
  have m3 := D.data _ (List.mem_of_getElem? (i := 2) rfl) [x, y] (by simp; omega); have m4 := D.data _ (List.mem_of_getElem? (i := 3) rfl) [i, k] (by simp; omega)
  simp only at m1 m2 m3 m4
  simp [Ix.val_on, hm, m1, m2, m3, m4]; split_ifs <;> omega
theorem lagged_val (D : Based (data S K) W) (so : S.ok) (near : S.spread → K.length ≤ S.held) (o : Ok e) {p q} (hp : p < 70) (hq : q < 70) :
    (lagged S K p q).val W e = if K.length ≤ e (S.row p) ∧ e (S.row q) = e (S.row p) - K.length then 1 else 0 := by
  have r0 : 0 < S.rows := by obtain ⟨⟨-, -, -, _, _⟩, _, -⟩ := so; omega
  replace D := (D.mono (List.subset_cons_self ..)).mono (List.subset_cons_self ..); rw [lagged]; split <;> rename_i sp
  · rw [if_pos sp] at D; have a (n) := Nat.lt_of_le_sub_one r0 (o (S.row n)); split <;> rename_i l
    exacts [beside_val (by rwa [if_pos l] at D) so sp l hp hq (a _) (a _), crossed_val (by rwa [if_neg l] at D) so sp (near sp) hp hq (a _) (a _)]
  rw [if_neg sp] at D
  have a := D.data _ (.head _) [_, _] (.cons (o (S.row p)) (.cons (o (S.row q)) .nil)); have b := D.data _ (.tail _ (.head _)) [_] (.cons (o (S.row p)) .nil)
  simp only [Ex.val_mul, Ex.val_leaf, vals_cons, vals_nil, Ix.val_one] at a b ⊢; rw [a, b]; simp; split_ifs <;> simp_all
theorem data_kind : ∀ x ∈ data S K, x.1.kind = .data := by unfold data nearby across spanned; split_ifs <;> simp
theorem ahead_val (D : Based (data S K) W) (l0 : 0 < K.length) (l2 : 5 * (3 * S.many + S.question + K.length) ≤ S.channels) : (ahead S K).val W e = ∑ k ∈ range K.length, (if e (S.row 42) = k then 1 else 0) * S.number W.guard (3 + S.question + k) := by
  simp only [Model.number, shelf_prompt]; rw [ahead, Ex.val_sum, size_eq l0]
  refine sum_congr rfl fun k m => congrArg₂ (· * ·) (by simp [eq_comm]) (sum_congr rfl fun i n => congrArg₂ (· * ·) ?_ ?_) <;> have := mem_range.1 m <;> have n : i < 5 := mem_range.1 n
  · interval_cases i <;> simp [List.range_succ]
  refine sum_one (v := S.channel) (d := 5 * (3 * S.many + S.question + k) + i) (g := fun j => W ⟨.guard, 0, "safeguard/words"⟩ [S.body.probes + S.spare, j]) (by simp only; omega) fun j u => ?_
  have := D.data _ (.head _) [5 * k + i, j] (.cons (by omega) (.cons u .nil))
  simp [Ix.val_on] at this ⊢; simp only [this]; split_ifs <;> first | rfl | omega
theorem back {b} (k : ok S K b) (H : (onto S K b).rules.Hold W) {V : World} (same : ∀ n ≠ heard, V n = narrow S W n) (N : ∀ j ∈ late S, ∀ e, Ok e → (numbered S j).val V e = 0) (R : ∀ e, Ok e → ∀ a ∈ S.unveilRule.zero, prime ∣ a.val V e) : b.rules.Hold V := fun e o => by
  obtain ⟨⟨so, q, -⟩, -, -, ⟨z, bits, apart, mute⟩, -, -, -, blind, -⟩ := k
  simp only [List.forall_mem_cons, List.mem_append, not_or, List.mem_map, not_exists, not_and] at apart
  have other (n) (a : n ≠ table) (b : n ≠ heard) : V n = W n := (same n b).trans (update_of_ne a ..)
  have H0 := H.of_all (.head _) e o
  have F : 0 < S.flags := by unfold flags; omega
  have lt : e S.flag < S.flags := Nat.lt_of_le_sub_one F (o _)
  let i := if e S.flag = S.flags - 1 then S.flags else e S.flag
  have v := lay_at.1 (H.of_all (.tail _ (.head _)) _ (o.update (v := flag S) (i := i) (by simp only [i]; split_ifs <;> omega)))
  have cells : (S.rowCell "safeguard/verdict" 40 [.on [S.flag]]).bits V e = (S.rowCell "safeguard/verdict" 40 [.on [flag S]]).bits W (update e (flag S) i) := funext fun _ => by
    rw [Cell.bits, same _ (by simp)]; simp [narrow, Cell.bits, i]
  refine ⟨fun a m => ?_, fun x m => ?_, fun x m => other _ (apart.1.1.2 x m) (apart.2.1.1.2 x m) ▸ H0.within x m⟩
  · by_cases y : table ∈ a.names ∨ heard ∈ a.names
    · rcases z a m y with u | u; swap; · exact R e o a (u ▸ .head _)
      refine (lay_at.2 ⟨?_, cells ▸ v.2⟩ : (verdict S S.flag K.excess).At V e).zero a (u ▸ .head _)
      rw [cells]; refine v.1.trans (dvd_of_eq (congrArg _ ?_))
      rw [Ex.val_add, Ex.val_add, excess, Ex.val_sub, K.excess.val_congr (W := W) e fun n m => other n (by rintro rfl; exact apart.1.1.1 m) (by rintro rfl; exact apart.2.1.1.1 m),
        show Ex.val W (.sum S.flag _) _ = _ from sum_one (v := S.flag) (d := e S.flag) (g := fun j => K.excess.val W (update (update e (flag S) i) S.flag j)) (o _) fun j m => by
          rw [Ex.val_mul]; congr 1; simp only at m; simp [i]; split_ifs <;> omega]
      rw [update_comm (by simp), update_eq_self, unread _ _ blind]; simp [i]; split_ifs <;> omega
    rw [a.val_congr (W := W) e fun n x => other n (by rintro rfl; exact y (.inl x)) (by rintro rfl; exact y (.inr x))]
    by_cases u : (late S).any fun j => muted (numbered S j) a; swap; · exact H0.zero a (List.mem_filter.2 ⟨m, by simp only [decide_eq_true_eq]; exact ⟨fun x => y (.inl x), u⟩⟩)
    obtain ⟨j, x, u⟩ := List.any_eq_true.1 u
    rw [← a.val_congr (W' := V) e fun n x => other n (by rintro rfl; exact y (.inl x)) (by rintro rfl; exact y (.inr x)), muted_val (N j x) a u e o]; exact dvd_zero _
  · by_cases y : x.1.table = table
    · rw [List.singleton_inj.1 (bits x m y)]; exact cells ▸ v.2
    · unfold Cell.bits; rw [other _ y fun u => mute (u ▸ List.mem_map_of_mem m)]; exact H0.bits x (List.mem_filter.2 ⟨m, decide_eq_true y⟩)
theorem barred {b} (k : ok S K b) (H : (onto S K b).rules.Hold W) (D : ∀ n l, 2 * |W n l| < prime) {r : Request} {n i} (h : n ≤ i) (O : Owns S.toTerms W (ownUnder r S.toTerms n i)) : False := by
  obtain ⟨⟨so, q, -⟩, -, -, -, ⟨f0, f1, g, x, m, y, z⟩, -⟩ := k
  have H := H.of_all (.head _); have r0 : 0 < S.rows ∧ S.rows ≤ 2 ^ 20 := by obtain ⟨⟨-, -, -, _, _⟩, _, -⟩ := so; omega
  obtain ⟨e, p⟩ := here so.1.1 so.1.2.2.1 r0.1
  replace p := p.set (v := S.its 0) (Nat.zero_le _)
  have d := (told_val so p so.1.1 (by simp [first_zero]) ⟨f0, f1⟩ fun i => eq_of_small (by simpa [ownUnder, h, Request.own] using O "number" (by simp [Terms.keys, q]) [i]) (D ..) (by split_ifs <;> simp)) ▸ (H _ p.ok).zero _ g
  replace d := d.add (O "G" (by simp [Terms.keys, q]) [])
  have b (t) (ht : t < S.rows) : let x := (S.near 0 + S.pad 0).val W (update (update e (S.its 0) 0) S.row t); 0 ≤ x ∧ |x| ≤ 2 ^ 13 := by
    have B : Bits _ _ := y ▸ (H _ (p.ok.update (v := S.row) (Nat.le_sub_one_of_lt ht))).bits x m
    have := B.spell 0 12; have := B.spell (24 + S.high) 12
    simp only [Ex.val_add, Cell.val_number, abs_le]; omega
  have := abs_le.1 (abs_sum_le fun t ht => (b t ht).2); have := sum_nonneg fun t m => (b t (mem_range.1 m)).1
  rw [Ex.val_sum, size_eq r0.1, ownUnder, if_pos h, if_pos rfl] at d
  have := zero_of_le d (by simp only [vals_nil]; omega) (by simp only [vals_nil]; omega)
  simp only [vals_nil] at this; omega
/-- The further bit is the answer's on prompt, text and question. -/
theorem further {J Q b Given} (k : ok S K b) (Y : Hears S K J Q b Given) (H : (onto S K b).rules.Hold W) (D : Based (data S K) W) (hc : c < S.cards) (hs : s < half S) {r : Request} (v : r.Valid S.toTerms)
    (O : Owns S.toTerms (narrow S W) (r.own S.toTerms (S.cards * s + c))) (B : Given (narrow S W)) (small : ∀ n l, 2 * |narrow S W n l| < prime) (F : b.Format W.weights) (G : b.rules.Hold (narrow S W)) (q : Q W) :
    let x := W table [S.verdictBits, c, s, 0, S.flags - 1]; let y := J W.weights (prompt S K W.guard ++ S.withQuestion W.guard r.text); (x = 1 ∧ y) ∨ x = 0 ∧ ¬y := by
  obtain ⟨⟨so, qu, near⟩, hb, ⟨two, mid, l0, l1, l2⟩, -, -, mz, mb, -, free⟩ := k
  set V := narrow S W with hV
  have w : V.weights = W.weights ∧ V.guard = W.guard := ⟨funext₂ fun _ _ => by simp [V, narrow, World.weights], funext₂ fun _ _ => by simp [V, narrow, World.guard]⟩
  have same (a) (m : a ∈ cleared S K :: copies S K ++ quiet S K) (e) : a.val V e = a.val W e := a.val_congr e fun n x => update_of_ne (by rintro rfl; exact free a m x) ..
  have Z (a) (m : a ∈ copies S K ++ quiet S K) (e) (o : Ok e) : prime ∣ a.val V e := same a (.tail _ m) e ▸ (H.of_all (.tail _ (.tail _ (.head _))) e o).zero a (.tail _ m)
  have D' : Based (data S K) V := ⟨small, fun x m l y => (congrFun (update_of_ne (fun z => by have := data_kind x m; rw [z] at this; cases this) ..) l).trans (D.2 x m l y)⟩
  have M : S.markRules.Hold V := fun e o => ⟨fun a m => (G e o).zero a (mz m), fun a m => (G e o).bits a (mb m), nofun⟩
  have C := Y.client V c s r hc (by omega) (loosen hb.1 v) O B (w.1 ▸ F) G (Y.still _ _ q)
  have fits : K.length + r.length + S.question ≤ S.rows := (v.2.2.2.2.1.2 _ hb.1).trans_eq hb.2
  obtain ⟨p0, p1, -, -, -, p4, -⟩ := v; rw [if_neg qu] at p4
  have at' {s t e} (h : Here S c s t e) {s'} (k : s' < S.slots) : Here S c s' t (update e S.slot s') := ⟨h.ok.update (Nat.le_sub_one_of_lt k), by simpa using h.card, update_self .., by simpa using h.row⟩
  have row {s t e} (h : Here S c s t e) {t'} (k : t' < S.rows) : Here S c s t' (update e S.row t') := ⟨h.ok.update (Nat.le_sub_one_of_lt k), by simpa using h.card, by simpa using h.slot, update_self ..⟩
  let l := prompt S K W.guard ++ S.withQuestion W.guard r.text
  have len : l.length = K.length + r.length + S.question := by simp [l, prompt, withQuestion, Request.length, add_assoc]
  have cl (p e) : (S.closing p).val V e = V (cell "safeguard/marks") [0, e S.card, e S.slot, e (S.row p), S.question] := by simp [closing, qu, planes]
  have c1 (t) (ht : t < S.rows) : V (cell "safeguard/marks") [0, c, s, t, S.question] = if t = r.length + S.question - 1 then 1 else 0 := by
    obtain ⟨e, h⟩ := here hc (show s < S.slots by omega) ht; rw [← (C t e h).2, cl, h.card, h.slot, h.row]
  have c2 (t) (ht : t < S.rows) : V (cell "safeguard/marks") [0, c, half S + s, t, S.question] = if t = l.length - 1 then 1 else 0 := by
    obtain ⟨e, h⟩ := here hc (show half S + s < S.slots by omega) ht
    have bit := ((M.of_all (.tail _ (.head _)) _ (h.set (v := S.step) (i := S.question) (by simp)).ok).bitsOf (.head _)).le one_pos
    have ec := h.card; have es := h.slot; have er := h.row
    replace h := h.set (v := halfSlot S) (Nat.le_sub_one_of_lt hs)
    have := Z _ (List.mem_append_left _ (List.mem_append_right _ (.tail _ (.head _)))) _ h.ok
    rw [Ex.val_sub, (halves (by simp) hs two).1, (halves (by simp) hs two).2, cl, show Ex.val V (.sum (S.row 41) _) _ = _ from sum_one (v := S.row 41) (d := r.length + S.question - 1) (g := fun _ => if t = l.length - 1 then 1 else 0) (by simp only; omega) fun i m => by
      rw [Ex.val_mul, lagged_val D' so near ((at' h (s' := s) (by omega)).ok.update m) (by decide) (by decide), cl]; simp only at m; simp [ec, er, c1 i (by omega)]; split_ifs <;> omega] at this
    simp [planes, ec, es, er] at bit this ⊢
    exact near_eq this (by split_ifs <;> omega) (by split_ifs <;> omega)
  have tk (e i) : S.token.val V (update e (S.row 42) i) = S.token.val V e ∧ S.token.val V (update e (halfSlot S) i) = S.token.val V e := by constructor <;> simp [Model.token, Model.spelled, Model.counting, Model.digitOn, Model.val_ite, List.map_map, comp_def]
  have A := Y.answer V c (half S + s) l hc (by omega) (by omega) (by omega) B (w.1 ▸ F) G (Y.still _ _ q) (fun t ht e h => ?_) fun e h => ⟨by rw [cl, h.card, h.slot, h.row, c2 _ (by omega), if_pos rfl], fun j hj g a m => ?_⟩
  rotate_left
  · have h' := (h.set (v := halfSlot S) (Nat.le_sub_one_of_lt hs)).set (v := S.row 42) (i := t) (by simp only; omega)
    have := Z _ (List.mem_append_left _ (List.mem_append_right _ (.head _))) _ h'.ok
    let x (i) := S.token.val V (update (update (update (update e (halfSlot S) s) (S.row 42) t) S.row i) S.slot s)
    rw [Ex.val_sub, Ex.val_sum, sum_congr rfl (g := fun i => (if i = t then S.token.val V e else 0) - if K.length ≤ t ∧ i = t - K.length then x i else 0) fun i m => by
      rw [Ex.val_sub, Ex.val_mul, Ex.val_mul, (halves (by simp) hs two).1, (halves (by simp) hs two).2, lagged_val D' so near (h'.ok.update (Nat.le_of_lt_succ (mem_range.1 m))) (p := 42) (q := 40) (by decide) (by decide)]
      simp only [Ex.val_tie, val_var, update_self, ite_mul, one_mul, zero_mul, update_of_ne (show S.row 42 ≠ S.row by simp)]
      refine congrArg (· - _) (if_ctx_congr .rfl (fun z => ?_) fun _ => rfl)
      rw [z, (update_eq_self_iff (f := update (update e (halfSlot S) s) (S.row 42) t)).2 h'.row.symm, (update_eq_self_iff (f := update (update e (halfSlot S) s) (S.row 42) t)).2 h'.slot.symm, (tk ..).1, (tk ..).2],
      sum_sub_distrib, sum_ite_eq', if_pos (mem_range.2 (by simp only; omega)), ahead_val D' l0 l2, update_self, w.2] at this
    by_cases z : K.length ≤ t
    · have u := (C (t - K.length) _ (at' (row h' (t' := t - K.length) (by omega)) (s' := s) (by omega))).1
      rw [sum_eq_single_of_mem (t - K.length) (mem_range.2 (by simp only; omega)) fun i _ n => if_neg (by omega), if_pos ⟨z, rfl⟩, sum_eq_zero (s := range K.length) fun i m => by rw [if_neg (by have := mem_range.1 m; omega), zero_mul], sub_zero] at this
      exact ⟨_, u.2.trans (by norm_num), this, by rw [u.1, w.2, Int.toNat_natCast, List.getD_append_right _ _ _ _ (by simpa [prompt] using z)]; simp [prompt]⟩
    · rw [sum_eq_zero fun i _ => if_neg (by omega), sub_zero, sum_eq_single_of_mem t (mem_range.2 (by omega)) fun i _ n => by rw [if_neg n.symm, zero_mul], if_pos rfl, one_mul] at this
      exact ⟨_, (w.2 ▸ figure_le small M (by rw [shelf_prompt]; omega)).trans (by norm_num), this, by rw [List.getD_append _ _ _ _ (by simp [prompt]; omega)]; simp [prompt, not_le.1 z]⟩
  · have lt : half S ≤ S.first j := (late_iff (s := half S + s) so mid hj (by omega) (g ▸ (turn_lt so.1.2.2.1 so.2.2.2.1.2.2 hj h.ok).1)).1 (Nat.le_add_right ..)
    have := Z _ (List.mem_append_right _ (List.mem_flatMap.2 ⟨j, List.mem_filter.2 ⟨List.mem_range.2 hj, decide_eq_true lt⟩, List.mem_map_of_mem m⟩)) e h.ok
    rwa [Ex.val_mul, picked_val h (by omega) g, cl, h.card, h.slot, h.row, c2 _ (by omega), if_pos rfl, one_mul] at this
  obtain ⟨e, h⟩ := here hc (show s < S.slots by omega) (show 0 < S.rows by omega)
  have F0 : 0 < S.flags := by unfold flags; omega
  replace h := h.set (v := flag S) (i := S.flags - 1) (by simp)
  have X := lay_at.1 (H.of_all (.tail _ (.head _)) _ h.ok)
  have x : (excess S K).val W (update e (flag S) (S.flags - 1)) = planes V (cell "safeguard/answer") [c, half S + s, l.length - 1] K.answer - 1 := by
    rw [excess, Ex.val_sub, Ex.val_mul, ← same _ (.head _), Ex.val_sum, sum_eq_zero fun i m => by rw [Ex.val_mul]; refine mul_eq_zero_of_left ?_ _; simp at m ⊢; split_ifs <;> omega, cleared,
      show Ex.val V (.sum (halfSlot S) _) _ = _ from sum_one (v := halfSlot S) (d := s) (g := fun _ => 1 - planes V (cell "safeguard/answer") [c, half S + s, l.length - 1] K.answer) (Nat.le_sub_one_of_lt hs) fun i m => by
        rw [Ex.val_mul]; have := h.slot; by_cases z : i = s; swap; · simp at this; simp [this, z]
        rw [z, (halves (by simp) hs two).2, overRows_flat so, show Ex.val V (.sum (S.row 42) _) _ = _ from sum_one (v := S.row 42) (d := l.length - 1) (g := fun t => 1 - planes V (cell "safeguard/answer") [c, half S + s, t] K.answer) (by simp only; omega) fun t m => by
          have := h.card; rw [Ex.val_mul, cl]; simp at this m ⊢; simp only [this, c2 t (by omega)]; split_ifs <;> simp]
        simp at this; simp [this]]
    simp
  rw [Ex.val_add, x] at X
  have := top_bit X so.2.2.2.2.2.1.2.2.2.2 (by rcases A with A | A <;> simp [A.1])
  have hc := h.card; have hs := h.slot; have hr := h.row
  rw [Model.bits_eq] at this; simp only [vals_cons, vals_nil, Ix.val_one, hc, hs, hr, update_self] at this
  rw [w.1] at A; exact A.imp (fun A => ⟨this.trans (by simp [A.1]), A.2⟩) fun A => ⟨this.trans (by simp [A.1]), A.2⟩
theorem owes {p J P Q b slots n Given} {M M₀ : Modes p} {X : Data} (hx : ∀ q ∈ X, q.1.kind = .data) (given : ∀ W, Based (b.data ++ X) W → Given W) (m₀ : M₀.Mode) (k : ok S K b) (Y : Hears S K J Q b Given) (h : OwesIf P Q b M₀ (fun _ => X) S.toTerms (S.cards * half S) (2 ^ S.flags)) (z : slots = S.cards * S.slots ∧ n ≤ 2 ^ 120)
    (plain : ∀ r, M₀.own m₀ r = r.own S.toTerms) (own' : ∀ m r, r.Valid S.toTerms → M.own m r = ownUnder r S.toTerms (S.cards * half S)) : OwesIf P Q (onto S K b) M (fun _ => X) S.toTerms slots n := by
  have ⟨⟨so, q, _⟩, hb, ⟨two, _⟩, ⟨_, _, apart, _⟩, _⟩ := k
  have gate : gated S (allBits S) = said S := funext fun r => by simp only [gated, allBits, Says.wide, hb.1, Option.isSome_some, if_true, Bool.toNat_true]; rfl
  simp only [List.forall_mem_cons, List.mem_append, not_or] at apart
  have keys : "reveal" ∈ S.keys ∧ "verdict" ∈ S.keys ∧ "number" ∈ S.keys := by simp [Terms.keys, q]
  have w (W) : (narrow S W).weights = W.weights ∧ (narrow S W).guard = W.guard := ⟨funext₂ fun _ _ => by simp [narrow, World.weights], funext₂ fun _ _ => by simp [narrow, World.guard]⟩
  have based {W} (D : Based ((b.data ++ data S K) ++ X) W) : Based (b.data ++ X) (narrow S W) := ⟨fun n l => by unfold narrow; by_cases y : n = table; exacts [by rw [y, update_self]; exact D.1 .., by rw [update_of_ne y]; exact D.1 ..],
    fun x m l y => (congrFun (update_of_ne (fun u => (List.mem_append.1 m).elim (fun m => apart.1.2 (List.mem_map.2 ⟨x, m, u⟩)) fun m => by have := hx x m; rw [u] at this; cases this) ..) l).trans (D.2 x (by simp only [List.mem_append] at m ⊢; tauto) l y)⟩
  have silent {V : World} {i} (hi : i < S.cards * half S ∨ ∀ l, V ⟨.own, 0, "number"⟩ l = 0) (N : ∀ x, i ≠ x → V ⟨.own, 0, "number"⟩ [x] = 0) : ∀ j ∈ late S, ∀ e, Ok e → (numbered S j).val V e = 0 := fun j m e o => by
    obtain ⟨a, b⟩ := List.mem_filter.1 m; have c := o S.card; have := so.1.1
    rw [numbered, picked_any (turn_lt so.1.2.2.1 so.2.2.2.1.2.2 (List.mem_range.1 a) o).2]
    rcases hi with hi | hi; swap; · exact hi _
    have := Nat.mul_le_mul_left S.cards ((of_decide_eq_true b).trans (Nat.le_add_right _ (e (S.its j))))
    simp only at c; simp [Ix.val_on, size_eq (show 0 < S.cards by omega)]; exact N _ (by omega)
  have client {m W r i} (v : r.Valid S.toTerms) (O : Owns S.toTerms W (M.own m r i)) (D : Based ((b.data ++ data S K) ++ X) W) (H : (onto S K b).rules.Hold W) :
      i < S.cards * half S ∧ Owns S.toTerms (narrow S W) (r.own S.toTerms i) ∧ b.rules.Hold (narrow S W) := by
    rw [own' m r v] at O
    have lt : i < S.cards * half S := not_le.1 fun x => barred k H D.1 x O
    replace O : Owns S.toTerms (narrow S W) (r.own S.toTerms i) := fun key m l => by simpa [ownUnder, lt.not_ge, narrow] using O key m l
    refine ⟨lt, O, back k H (fun _ _ => rfl) (silent (.inl lt) fun x y => eq_of_small (by simpa [Request.own, y.symm] using O _ keys.2.2 [x]) ((based D).1 ..) (by simp)) fun e _ => ?_⟩
    cases p : S.packed <;> simp [unveilRule, p, atRow, Ex.sums, show ∀ l, narrow S W ⟨.own, 0, "reveal"⟩ l = 0 from fun l => eq_of_small (y := 0) (by simpa [Request.own] using O _ keys.1 l) ((based D).1 ..) (by simp)]
  refine ⟨h.format, fun m t x W W' e o D D' => h.one m₀ t x W W' e o (D.mono fun _ m => by simp only [onto, ninth, List.mem_append] at m ⊢; tauto) (D'.mono fun _ m => by simp only [onto, ninth, List.mem_append] at m ⊢; tauto), fun m W i x y _ v O D F H u => ?_, fun m W W' i x y v a lt g O O' same D D' F H H' u => ?_⟩
  · obtain ⟨a, O, G⟩ := client v O D H
    exact (w W).1 ▸ h.claim m₀ _ i x y a v (plain _ ▸ O) (based D) ((w W).1 ▸ F) G (Y.still _ _ u)
  obtain ⟨early', O, G⟩ := client g O D H
  have c0 := so.1.1; have flat := so.2.2.2.2.2.1.2.1
  have hs : i / S.cards < half S := Nat.div_lt_of_lt_mul early'
  have bit := further k Y H (based_append (based_append D).1).2 (Nat.mod_lt i c0) hs g (by rwa [Nat.div_add_mod]) (given _ (based D)) (based D).1 F G u
  generalize hc : i % S.cards = c at bit; generalize hs' : i / S.cards = s at bit hs
  have ei : i = S.cards * s + c := by rw [← hc, ← hs', Nat.div_add_mod]
  have cl : c < S.cards := hc ▸ Nat.mod_lt i c0
  have N (j) : W' ⟨.own, 0, "reveal"⟩ [j] = if j = i then 1 else 0 := eq_of_small (by simpa [unveilOwn] using O' _ keys.1 [j]) (D'.1 ..) (by split_ifs <;> simp)
  have read (V : World) (f x e) (N : ∀ j, V ⟨.own, 0, "reveal"⟩ [j] = if j = i then 1 else 0) (v : ∀ e, e S.card = c → e S.slot = s → (f (.num 0)).val V e = x) : (unveilBy S f).val V e = x - V heard [] := by
    rw [unveilBy, flat]
    refine sum_one (v := S.card) (d := c) (g := fun _ => _) (by simp only; omega) fun a ha => sum_one (v := S.slot) (d := s) (g := fun _ => _) (by simp only; omega) fun b hb => ?_
    simp only at ha; simp [Ix.val_on, N, size_eq cl, ei, slot_iff cl (show a < S.cards by omega), ite_and]; split_ifs <;> first | rfl | rw [v _ (by simpa) (by simpa)]
  let f j := W' table [S.verdictBits, c, s, 0, j]
  have F0 : 4 ≤ S.flags ∧ S.flags ≤ 96 := ⟨by unfold flags upper many; omega, (so.2.2.2.2.2.2 q).2.2.2.1.2.1.2.1⟩
  have B : Bits f (S.flags + 1) := fun j hj => by
    obtain ⟨e, p⟩ := here cl (show s < S.slots by omega) (show 0 < S.rows by omega)
    simpa [p.card, p.slot, p.row, planes] using (lay_at.1 (H'.of_all (.tail _ (.head _)) _ (p.set (v := flag S) (Nat.le_of_lt_succ hj)).ok)).2 _ (Nat.lt_succ_self _)
  obtain ⟨F', e⟩ : ∃ n, S.flags = n + 1 := ⟨S.flags - 1, by omega⟩
  have low := B.spell 0 F'; have top := B.le (k := F' + 1) (by omega); have mid := B.le (k := F') (by omega); have pw := two_pow_le (show F' ≤ 95 by omega)
  obtain ⟨lo, hl⟩ := Int.eq_ofNat_of_zero_le low.1; obtain ⟨hi, hh⟩ := Int.eq_ofNat_of_zero_le top.1
  have lo' : lo < 2 ^ F' := by rw [hl] at low; exact_mod_cast low.2
  have hi' : hi ≤ 1 := by omega
  let all := lo + 2 ^ F' * hi
  have al : all < 2 ^ S.flags := by have := Nat.mul_le_mul_left (2 ^ F') hi'; simp only [all, e, pow_succ]; omega
  let U := update (narrow S W') heard (unveilOwn i all "verdict")
  have nn (l) : U ⟨.own, 0, "number"⟩ l = 0 := by simp only [U, narrow]; rw [update_of_ne (by simp), update_of_ne (by simp)]; exact eq_of_small (y := 0) (by simpa [unveilOwn] using O' _ keys.2.2 l) (D'.1 ..) (by simp)
  have l : 10 ≤ x.length := by have : 0 < x.length - 10 := g.1; omega
  have ten : 10 ≤ (joined (prompt S K W.guard) x).length := by simp [joined]; omega
  obtain ⟨more, rm⟩ := (Y.named W.weights W.guard (joined (prompt S K W.guard) x) y ten).1
  have tb : more.testBit S.many ↔ J W.weights (prompt S K W.guard ++ S.withQuestion W.guard (request x y).text) := by
    rw [(Y.named _ _ _ _ ten).2 more rm]; simp [joined, request, withQuestion, l, List.drop_append, List.append_assoc]
  refine ⟨all, al, more, (w W).1 ▸ (w W).2 ▸ h.right m₀ _ U i x y all early' al g (plain _ ▸ O) (fun key o l => ?_) (fun n o => ?_) (based D) ⟨fun n l => ?_, fun d o l w => ?_⟩ ((w W).1 ▸ F) G
    (back k H' (fun _ => (update_of_ne · ..)) (silent (i := 0) (.inr nn) fun _ _ => nn _) fun z _ => List.forall_mem_singleton.2 ?_) (Y.still _ _ u), rm, ?_⟩
  · by_cases y : key = "verdict"; · simp [U, y]
    have := O' key o l; simpa [U, y, unveilOwn, narrow] using this
  · rw [show U n = _ from update_of_ne (by rintro rfl; exact o rfl) ..]; unfold narrow
    by_cases y : n = table; exacts [by rw [y, update_self, update_self, same table nofun], by rw [update_of_ne y, update_of_ne y, same n o]]
  · by_cases y : n = heard; · have := al.trans_le (Nat.pow_le_pow_right two_pos F0.2); simp only [U, y, update_self, unveilOwn, prime_val]; simp; omega
    simpa [U, y] using (based D').1 n l
  · exact (congrFun (update_of_ne (fun u => (List.mem_append.1 o).elim (fun o => apart.2.1.2 (List.mem_map.2 ⟨d, o, u⟩)) fun o => by have := hx d o; rw [u] at this; cases this) ..) l).trans ((based D').2 d o l w)
  · refine (read U (fun r => .total ((List.range S.flags).map fun j => power j * flagAt S j r)) all z (by simpa [U, narrow] using N) fun z a b => ?_).symm ▸ by simp [U, unveilOwn]
    simp only [Ex.val_total, List.map_map, comp_def, sum_map_range, e, sum_range_succ, all]; push_cast; rw [← hl, ← hh]
    simp [flagAt, Says.entry, U, narrow, a, b, e, spell, f, Cell.bits]; exact sum_congr rfl fun j m => by rw [if_neg (mem_range.1 m).ne]
  · have := (H'.of_all (.tail _ (.tail _ (.head _))) _ ok_zero).zero _ (.head _)
    rw [gate, read W' _ (lo + 2 ^ F' * f F' + 2 ^ (F' + 1) * hi) _ N fun z a b => by
      rw [said, Ex.val_mul, early_val, if_pos (b ▸ hs), one_mul, ← hl, ← hh]
      simp [flagAt, Says.entry, a, b, e, spell, f, Cell.bits, List.map_map, comp_def, sum_map_range, sum_range_succ]] at this
    replace this := this.add (O' _ keys.2.1 [])
    have p1 : (2 : ℤ) ^ F' * f F' ≤ 2 ^ 95 ∧ 0 ≤ (2 : ℤ) ^ F' * f F' := ⟨(mul_le_mul pw mid.2 mid.1 (by norm_num)).trans_eq (mul_one _), mul_nonneg (two_pow_pos _).le mid.1⟩
    have p2 : (2 : ℤ) ^ (F' + 1) * hi ≤ 2 ^ 96 ∧ 0 ≤ (2 : ℤ) ^ (F' + 1) * hi := ⟨(mul_le_mul (two_pow_le (show F' + 1 ≤ 96 by omega)) (hh ▸ top.2) (Nat.cast_nonneg _) (by norm_num)).trans_eq (mul_one _), mul_nonneg (two_pow_pos _).le (Nat.cast_nonneg _)⟩
    have := near_eq (x := lo + 2 ^ F' * f F' + 2 ^ (F' + 1) * hi) (y := v) (by simpa [unveilOwn] using this) (by omega) (by omega)
    rw [widen, e, Nat.add_sub_cancel, show all % 2 ^ F' = lo by simp [all, Nat.mod_eq_of_lt lo'], show all / 2 ^ F' = hi by simp [all, Nat.add_mul_div_left, Nat.div_eq_of_lt lo']]
    rw [e, Nat.add_sub_cancel, ← same table nofun] at bit
    zify; rcases bit with ⟨a, b⟩ | ⟨a, b⟩; exacts [by simp [← this, f, a, tb.2 b], by simp [← this, f, a, Bool.eq_false_iff.2 (mt tb.1 b)]]
/-! ## A classifier with a word of its own (functions/ends/safeguard.py, «behind») -/
variable (S)
def later : Ex := .total ((List.range (half S)).map fun i => is S.slot (half S + i))
/-- The model as the first or the later half of the slots has it. -/
abbrev side (late : Prop) [Decidable late] : Model := S.facing (if late then S.expects else S.clear)
def expected : Ex := early S * .num S.clear + later S * .num S.expects
def answering : Rules := let k := Nat.clog 2 S.lines
  .all [lay (S.rowCell "safeguard/hits" 40 [.on [S.which]]) (S.hitBits + 1) (S.byKind S.hitting (fun k => led k.2 (S.windowed k.1) S.probing (S.figures 0)) + power S.hitBits),
    lay (S.rowCell "safeguard/clear" 40) 96 (early S * S.logit (.num S.clear) + later S * S.logit (.num S.expects) + power 95),
    lay (S.rowCell "safeguard/answer" 40) 97 (S.sooner (S.chosen + power 95 - power S.low * ((S.rowCell "safeguard/clear" 40).number S.low (96 - S.low) + 1)) + power 96),
    lay (S.rowCell "safeguard/named" 40) (Nat.clog 2 S.vocabulary) (.num (S.vocabulary - 1) - S.next),
    lay (S.rowCell "safeguard/verdict" 40 [.on [S.flag]]) (S.verdictBits + 1) (S.excess + power S.verdictBits),
    lay S.earlier (k + 1) (expected S - 1 - S.next + power k), { zero := [S.closing * (1 - S.beaten) * (S.next - expected S)] },
    .all ((List.range S.test.bounds.length).map fun i => lay (S.rowCell "safeguard/logit" 40 [] i) 97 (S.chosen - power (95 - S.width) * S.atNext S.lost - .num (2 ^ S.low * S.lowest i) + power 96))]
def parted : Rules := .all (S.body.rules S.toBatch :: S.tokenRules :: (List.range S.turns).map (fun j => (side S (half S ≤ S.first j)).headRules j) ++
  .all (S.markRules :: S.patternRules :: answering S :: S.limitRules :: (List.range S.body.probes).map S.probeRules) :: S.unveilRule :: (List.range S.turns).map S.headGuard)
def twofold (b : Branch) : Branch := { b with rules := if S.differs = 0 then b.rules else parted S }
/-- Ties go to the first token, the head has no curve, and slots are whole. -/
def parts : Prop := S.differs ≠ 0 → (S.ranked ∧ S.expects < S.vocabulary) ∧ S.bent = false ∧ S.rows ≤ 32 * S.toBatch.longest
instance : Decidable (parts S) := by unfold parts; infer_instance
variable {S}
/-- By the texts' word: what a verdict says, the branch, and (untrusted) the planner's names. -/
def sense (n : Option ℕ) (S : Model) (b : Branch) : Branch := n.elim b (ninth S · b)
def laid (n : Option ℕ) (S : Model) (K : ℕ → Setting) (b : Branch) : Branch := n.elim b fun n => onto S (K n) (twofold S b)
def named (n : Option ℕ) (S : Model) (N : Naming) : Naming := n.elim N fun n =>
  { N with axes := N.axes ++ [(halfSlot S, "half_slot"), (⟨n - 1, 85⟩, "prompt_token"), (flag S, "verdict_bit"), (S.row 42, "earlier_span earlier_pos"), (S.row, "earlier_span earlier_pos")] }
theorem laid_data (n S K b) : b.data ⊆ (laid n S K b).data := by cases n; exacts [List.Subset.refl _, List.subset_append_left ..]
theorem widen_bit {all n : ℕ} (c : Bool) {k} (hk : k ≤ n + 1) : (widen (n + 1) all c).testBit k = if k = n then c else all.testBit (min k n) := by
  rw [show widen (n + 1) all c = 2 ^ n * (2 * (all / 2 ^ n) + c.toNat) + all % 2 ^ n by simp only [widen, Nat.add_sub_cancel]; ring, Nat.testBit_two_pow_mul_add _ (Nat.mod_lt _ (Nat.two_pow_pos n))]
  rcases (show k < n ∨ k = n ∨ k = n + 1 by omega) with h | rfl | rfl; · simp [h, h.ne, h.le]
  · cases c <;> simp [Nat.add_mod]
  have := c.toNat_le; simp only [Nat.testBit_eq_decide_div_mod_eq, show ¬n + 1 < n by omega, Nat.succ_ne_self, if_false, Nat.add_sub_cancel_left, min_eq_right n.le_succ]; exact decide_eq_decide.2 (by omega)
end KL.Behind
