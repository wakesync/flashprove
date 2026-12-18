-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Lower/Draws.lean is sound. -/
import FV.Lower.Draws
import FV.Sound.Job
import KL.BinCells
namespace FV.Low
open HashCore.F128 (p128)
variable {ν : Values} {k : Known} {σ : KL.Leaves Z} {ρ : KL.Coins Z}

namespace Draws
open KL (byteOf digitAt)
open Op.Coin (made digits)

/-! ## The instructions read only their n strings -/

section
variable {s s' : ℕ → ℕ} {n : ℕ}

theorem digit_congr (h : ∀ j < n, s j = s' j) (packed : Bool) {b} (lt : b < if packed then 128 * (n / 3) else 32 * n) :
    digitAt packed (byteOf s) b = digitAt packed (byteOf s') b := by
  have same (b) (lt : b < 32 * n) : byteOf s b = byteOf s' b := by rw [byteOf, byteOf, h _ (by omega)]
  cases packed; exact same _ lt
  simp only [digitAt, if_true] at lt ⊢
  split
  · rw [same _ (by omega)]
  · rw [same _ (by omega), same _ (by omega), same _ (by omega)]

theorem cells_congr {a b} : ∀ q, (∀ j < q, s j = s' j) → KL.cellList a b s q = KL.cellList a b s' q
  | 0, _ => rfl
  | q + 1, h => by rw [KL.cellList, KL.cellList, h q (by omega), cells_congr q fun j _ => h j (by omega)]

theorem prime_congr (h : ∀ j < n, s j = s' j) : ∀ left i, i + 209 * left ≤ n → KL.primeFrom s left i = KL.primeFrom s' left i
  | 0, _, _ => rfl
  | left + 1, i, le => by
    have passes : KL.passesAt s i = KL.passesAt s' i := by
      simp only [KL.passesAt, h i (by omega)]
      refine congrArg _ (Bool.eq_iff_iff.2 ?_)
      simp only [List.all_eq_true, List.mem_range]
      exact forall₂_congr fun k _ => by rw [h (i + (k + 1)) (by omega)]
    rw [KL.primeFrom, KL.primeFrom, passes, h i (by omega), prime_congr h left _ (by omega)]

theorem made_congr (h : ∀ j < n, s j = s' j) (code a b) : made code s n a b = made code s' n a b := by
  have each {α : Type} {m} {f g : ℕ → α} (e : ∀ j < m, f j = g j) : (List.range m).map f = (List.range m).map g :=
    List.map_congr_left fun j hj => e j (List.mem_range.1 hj)
  unfold made; split
  · exact congrArg Val.prime (each fun j hj => by rw [h j hj])
  · exact congrArg Val.prime (each fun j hj => by rw [h j hj])
  · exact congrArg Val.binary (each fun j hj => by rw [h j hj])
  · exact congrArg Val.ofBytes (each fun j hj => by rw [digit_congr h false hj])
  · exact congrArg Val.ofBytes (each fun j hj => by rw [digit_congr h true hj])
  · exact congrArg Val.numbers (each fun j hj => by rw [h j hj])
  · exact congrArg Val.numbers (each fun j hj => by rw [KL.cellPlace, KL.cellPlace, h j hj, cells_congr (s' := s') _ fun i _ => h i (by omega)])
  · exact congrArg Val.prime (each fun j hj => by rw [h j hj])
  · rw [prime_congr h _ _ (by omega)]
  · exact congrArg Val.third (each fun j hj => by rw [h j hj])
  · exact congrArg Val.third (each fun j hj => by rw [h j hj])
  · rfl

/-- Past the register's end the strings are 0 too. -/
theorem byte_digits (zero : ∀ j, n ≤ j → s j = 0) {packed : Bool} (whole : packed → n % 3 = 0) :
    (digits packed s (if packed then 128 * (n / 3) else 32 * n)).byte = digitAt packed (byteOf s) := funext fun b => by
  have small (b) : byteOf s b < 256 := Nat.mod_lt _ (by decide)
  have none (b) (le : 32 * n ≤ b) : byteOf s b = 0 := by rw [byteOf, zero _ (by omega)]; simp
  by_cases lt : b < if packed then 128 * (n / 3) else 32 * n
  · have : digitAt packed (byteOf s) b < 256 := by
      simp only [digitAt]; generalize 96 * (b / 128) + b % 128 = o
      have := small b; have := small (o - 96); have := small (o - 64); have := small (o - 32)
      split_ifs <;> omega
    simpa [digits, Val.byte, lt] using this
  · refine Eq.trans (b := 0) (by simp [digits, Val.byte, lt]) (Eq.symm ?_)
    cases packed; exact none _ (Nat.le_of_not_lt lt)
    have := whole rfl
    simp only [digitAt, if_true] at lt ⊢
    split
    · rw [none _ (by omega)]
    · rw [none _ (by omega), none _ (by omega), none _ (by omega)]

theorem bit_eq {v : Val} (h : v.byte = digitAt false (byteOf s)) (i) : (v.bit i : Z) = if (s (i / 256)).testBit (i % 256) then 1 else 0 := by
  have : v.bit i = ((s (i / 256)).testBit (i % 256)).toNat := by
    rw [Val.bit, h, ← Nat.toNat_testBit]
    show (Nat.testBit (s (i / 8 / 32) / 2 ^ (8 * (i / 8 % 32)) % 2 ^ 8) _).toNat = _
    rw [Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, show i / 8 / 32 = i / 256 by omega, show i % 8 + 8 * (i / 8 % 32) = i % 256 by omega,
      decide_eq_true (Nat.mod_lt _ (by decide)), Bool.true_and]
  rw [this]; cases Nat.testBit _ _ <;> simp
end

/-! ## Labels -/

/-- The numbers of the label's strings. -/
def Label.raw (c : Label) (ν : Values) (i : ℕ) : ℕ := if i < c.count then Op.Coin.num (ν c.seed).bytes (c.first + i) else 0

theorem label_le : ∀ (counts : List ℕ) l, (counts.take l).sum + counts.getD l 0 ≤ counts.sum
  | [], _ => by simp
  | _ :: _, 0 => by simp
  | _ :: counts, l + 1 => by simpa [add_assoc] using label_le counts l

theorem raw_label (seed counts l) : rawAt (ν seed).bytes counts l = (label seed counts l).raw ν := funext fun i => by
  refine ite_congr rfl (fun lt => ?_) fun _ => rfl
  have := label_le counts l
  show KL.Hash.coin _ _ _ _ = KL.Hash.coin _ _ ((counts.take l).sum + i + 1) ((counts.take l).sum + i)
  rw [KL.Hash.coin, KL.Hash.coin, if_pos (by change i < counts.getD l 0 at lt; omega), if_pos (Nat.lt_succ_self _)]; rfl

variable {c : Label}

theorem make_ok {code n a b} : (c.make code n a b).Post ν fun r => 0 < n ∧ ν r = made code (c.raw ν) n a b := by
  mb need_ok => _ ⟨ne, ne', pos, le⟩
  refine emit_ok.mono fun r h => ⟨pos, h.trans ((if_neg ne).trans ((if_neg ne').trans ?_))⟩
  refine Eq.trans ?_ (made_congr (s := fun j => Op.Coin.num (ν c.seed).bytes (c.first + j)) (fun j hj => (if_pos (hj.trans_le le)).symm) ..)
  split_ifs with z
  · rw [z.1, z.2]; rfl
  · rfl

theorem digits_ok {packed} : (c.digits packed).Post ν fun r => (ν r).byte = digitAt packed (byteOf (c.raw ν)) := by
  mb need_ok => _ whole
  refine make_ok.mono fun r h => ?_
  rw [← byte_digits (s := c.raw ν) (fun j le => if_neg (Nat.not_lt.2 le)) whole, h.2]
  cases packed <;> rfl

theorem clip_one {n} {f g : List ℕ → Z} (pos : 0 < n) (h : ∀ i < n, f [i] = g [i]) : KL.clip [n - 1] f = KL.clip [n - 1] g :=
  KL.clip_congr fun l hl => by rcases hl with _ | ⟨le, _ | _⟩; exact h _ (by omega)
theorem clip_two {n m} {f g : List ℕ → Z} (pos : 0 < n) (h : ∀ i < n, ∀ j ≤ m, f [i, j] = g [i, j]) : KL.clip [n - 1, m] f = KL.clip [n - 1, m] g :=
  KL.clip_congr fun l hl => by rcases hl with _ | ⟨le, _ | ⟨le', _ | _⟩⟩; exact h _ (by omega) _ le'
theorem flat_one (n i) : KL.flat [n] [i] = i := by simp [KL.flat, KL.volume]

theorem table_is {r n} {g : ℕ → Z} (h : 0 < n ∧ ν r = .table .F n g) : (Leaf.table [n - 1] r).Is ν (KL.clip [n - 1] fun l => g (l.headD 0)) :=
  clip_one h.1 fun i hi => by rw [flat_one, h.2, Val.f_table _ hi]; rfl

theorem places_is {r t n} {g : ℕ → ℕ} (h : 0 < t ∧ ν r = .numbers ((List.range t).map g)) (lt : ∀ s < t, g s < n) :
    (Leaf.places t n r).Is ν (KL.clip [t - 1, n - 1] fun l => if l.getD 1 0 = g (l.headD 0) then 1 else 0) := by
  have nat (s) (hs : s < t) : (ν r).nat s = g s := by simp [h.2, Val.nat, hs]
  exact ⟨h.1, fun s hs => nat s hs ▸ lt s hs, clip_two h.1 fun i hi j _ => by rw [List.headD_cons, nat i hi]⟩

theorem third_is {r n} {g : ℕ → ℕ} (h : 0 < n ∧ ν r = .table .G n fun j => KL.Gf.ofNat (g j)) (lt : ∀ j, g j < 2 ^ 127) :
    (Leaf.third [n - 1] r).Is ν (KL.clip [n - 1, 1] fun l => ((g (l.headD 0) / 2 ^ (64 * l.getD 1 0) % 2 ^ 64 : ℕ) : Z)) := by
  refine clip_two h.1 fun i hi j _ => congrArg (fun a : ℕ => ((a / 2 ^ (64 * j) % 2 ^ 64 : ℕ) : Z)) (?_ : g i = KL.Gf.toNat ((ν r).tab .G (KL.flat [n - 1] [i])))
  rw [flat_one, h.2, Val.tab_table _ hi, KL.Gf.toNat_ofNat, Nat.mod_eq_of_lt (lt i)]

theorem leaf_ok (gen) {m : KL.Made} {x : Heard} (heard : x.Is ν (ν c.seed).bytes) : (c.leaf x m).Post ν (·.Is ν (m.val (p := p128) gen (c.raw ν))) := by
  cases m <;> unfold Label.leaf <;> dsimp only
  case points => exact .map (make_ok.mono fun r h => table_is (n := 2) h)
  case far => exact .map (make_ok.mono fun r h => table_is (n := 2) h)
  case many g m =>
    refine .ite (fun z => ?_) (fun z => ?_) <;> refine .map (make_ok.mono fun r h => ?_)
    · simpa only [KL.Made.val, KL.farPoint, KL.Made.shape, if_pos z] using table_is h
    · simpa only [KL.Made.val, KL.farPoint, KL.Made.shape, if_neg z] using table_is h
  case ext n =>
    refine .map (make_ok.mono fun r h => clip_two h.1 fun i hi j hj => ?_)
    have lt : KL.extWord (c.raw ν i) j < 2 ^ 64 := by unfold KL.extWord; split <;> omega
    refine congrArg (Nat.cast (R := Z)) (?_ : KL.extWord (c.raw ν i) j = (((ν r).e (KL.flat [n - 1] [i])).co j).toNat)
    rw [flat_one, h.2, show (made 3 (c.raw ν) n 0 0).e i = _ from Val.e_table (fun j => Op.Coin.binary (c.raw ν j)) hi, Op.Coin.binary, KL.Ef.co_of _ hj]
    exact (Nat.mod_eq_of_lt lt).symm
  case bits => exact .map (digits_ok.mono fun r h => KL.clip_congr fun l _ => (bit_eq h _).symm)
  case lanes => exact .map (digits_ok.mono fun r h => KL.clip_congr fun l _ => (bit_eq h _).symm)
  case bytes => exact .map (digits_ok.mono fun r h => KL.clip_congr fun l _ => by rw [h])
  case lot => exact .map (digits_ok.mono fun r h => KL.clip_congr fun l _ => by rw [h])
  case spots => mb need_ok => _ pos; exact .map (make_ok.mono fun r h => places_is h fun _ _ => Nat.mod_lt _ pos)
  case cells => mb need_ok => _ fits; exact .map (make_ok.mono fun r h => places_is h fun _ => KL.Bin.cellPlace_lt fits _)
  case late =>
    refine .ite (fun ⟨pos, le, known⟩ => .pure (clip_one pos fun i hi => ?_)) fun _ => .map (make_ok.mono fun r h => table_is (g := fun j => (KL.lateCoin (c.raw ν j) : Z)) h)
    rw [flat_one, add_assoc, heard.2 _ (by omega)]; exact congrArg (fun n => (KL.lateCoin n : Z)) (if_pos (hi.trans_le le))
  case prime =>
    refine .map (make_ok.mono fun r h => table_is (n := 1) (g := fun _ => (KL.primeOf (c.raw ν) : Z)) ⟨Nat.one_pos, ?_⟩)
    rw [h.2, made, Nat.mul_div_cancel_left _ (by decide), KL.primeOf]
  case third => exact .map (make_ok.mono fun r h => third_is (g := fun j => KL.coinG (c.raw ν j)) h fun _ => by unfold KL.coinG; split_ifs <;> omega)
  case expo => exact .map (make_ok.mono fun r h => third_is (g := fun j => KL.expoOf (c.raw ν j)) h fun _ => by unfold KL.expoOf; omega)
  case wires rows q =>
    mb need_ok => _ pos
    mb make_ok => shifts ⟨some, drawn⟩
    refine .map (emit_ok.mono fun r h => places_is (g := KL.wireOf q (c.raw ν)) ⟨Nat.mul_pos some (by omega), h.trans ?_⟩ fun _ _ => Nat.mod_lt _ (by omega))
    refine congrArg Val.numbers (List.map_congr_left fun s hs => ?_)
    have : s / (q - 1) < rows := Nat.div_lt_of_lt_mul (Nat.mul_comm .. ▸ List.mem_range.1 hs)
    simp [drawn, made, Val.nat, this, KL.wireOf]
  all_goals exact .throw

theorem leaves_ok (h : k.Holds ν σ ρ) (G : KL.Ground p128) {seed counts} {x : Heard} (heard : x.Is ν (ν seed).bytes) :
    ∀ made, (leaves seed counts x k made).Post ν (·.Holds ν (KL.make G (rawAt (ν seed).bytes counts) made σ) ρ)
  | [] => .pure h
  | (i, l, m) :: rest => by
    mb leaf_ok G.gen heard => leaf is
    refine .map ((leaves_ok h G heard rest).mono fun k' g => ?_)
    convert g.set i is using 1
    funext j
    by_cases same : j = i
    · simp [KL.make, same, raw_label]
    · simp [KL.make, same, List.lookup_cons, beq_false_of_ne same]

theorem run_ok (h : k.Holds ν σ ρ) {name : KL.Name} {q n around} (hq : k.draws[name.1]? = some q) :
    ((label q.1 q.2.1 name.2).coins q.2.2 n around).Post ν fun r => ∀ j < n, ρ name j = (ν r.1).f (r.2 + j) := by
  have coins : ∀ j, ρ name j = KL.coinOf p128 ((label q.1 q.2.1 name.2).raw ν j) := fun j => by rw [(h.draws hq).2 name.2, KL.coinsOf, raw_label]
  have heard : q.2.2.Is ν (ν (label q.1 q.2.1 name.2).seed).bytes := (h.draws hq).1
  generalize label q.1 q.2.1 name.2 = c at coins heard
  mb need_ok => _ ⟨le, early, long⟩
  refine .ite (fun known => .pure fun j hj => ?_) fun _ => .map (emit_ok.mono fun r e j hj => ?_)
  · rw [coins, add_assoc, heard.1 _ (by omega), Label.raw, if_pos (by omega)]
  have e : ν r = .table .F (around.1 + around.2) fun j => KL.coinOf p128 (Op.Coin.num (ν c.seed).bytes (c.first - around.1 + j)) := e
  dsimp only
  rw [coins, e, Val.f_table _ (by omega), Label.raw, if_pos (by omega), show c.first - around.1 + (around.1 + j) = c.first + j by omega]

theorem firstCoin_ok (h : k.Holds ν σ ρ) {name} : (firstCoin k name).Post ν fun r => ρ name 0 = (ν r.1).f r.2 :=
  found_ok.bind fun _ hq => (run_ok h hq).mono fun _ e => e 0 Nat.one_pos

theorem pow_inverse {p : ℕ} [big : KL.Big p] (a : ZMod p) : a ^ (p - 2) = a⁻¹ := by
  have := big.low
  by_cases z : a = 0
  · rw [z, zero_pow (by omega), inv_zero]
  · exact eq_inv_of_mul_eq_one_left (by rw [← pow_succ, show p - 2 + 1 = p - 1 by omega, ZMod.pow_card_sub_one_eq_one z])
end Draws

theorem draw_ok (h : k.Holds ν σ ρ) (G : KL.Ground p128) {seed now counts made} {x : Heard} (heard : x.Is ν (ν seed).bytes) : (draw k seed now counts made x).Post ν fun k' =>
    k'.Holds ν (KL.make G (rawAt (ν seed).bytes counts) made σ) (KL.drawAt ρ now (KL.coinsOf p128 (rawAt (ν seed).bytes counts))) := by
  refine Draws.leaves_ok (k := { k with draws := k.draws.insert now (seed, counts, x) }) ⟨h.leaves, fun {t q} e => ?_⟩ G heard made
  simp only [Std.TreeMap.getElem?_insert, compare_eq_iff_eq] at e
  split_ifs at e with same
  · cases e; exact ⟨heard, fun _ => if_pos same.symm⟩
  · exact (h.draws e).imp_right fun g l => (if_neg (Ne.symm same)).trans (g l)

theorem coins_ok (h : k.Holds ν σ ρ) {name} : (coins k name).Post ν fun q => ∀ j < q.2.2, ρ name j = (ν q.1).f (q.2.1 + j) :=
  found_ok.bind fun _ hq => .map (Draws.run_ok h hq)

theorem inverseCoin_ok (h : k.Holds ν σ ρ) {name} : (inverseCoin k name).Post ν fun q => ρ name 0 ^ (p128 - 2) = (ν q.1).f q.2 := by
  unfold inverseCoin
  generalize Draws.company k name = names
  mb need_ok => _ mem
  mb M.Post.mapM (fun _ _ => Draws.firstCoin_ok h) => all each
  refine .map (emit_ok.mono fun r e => ?_)
  have lt := List.idxOf_lt_length_of_mem mem
  have lt' := each.length_eq ▸ lt
  have own := each.get lt lt'
  simp only [List.get_eq_getElem, List.getElem_idxOf] at own
  dsimp only
  rw [e, OpGroup.eval, Op.Coin.eval, if_pos rfl, Val.f_table _ (by simpa using lt'), Draws.pow_inverse, own]
  simp [lt']
end FV.Low
