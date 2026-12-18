-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The function of long requests meets its rules. -/
import Chain.Declared
import Chain.Timetable
import Chain.Entire
noncomputable section
set_option linter.unusedSectionVars false
namespace Readable.Direct.Dy
open KL KL.Spec List Bfloat Readable.Bfloat Readable.Chain Chain Roll
open Readable.Model (layers embeddingLines)
open Bf16 (streamEx)
twinD Readable.Chain.function
attribute [local instance] books
variable [Setting] [M : Readable.Far]
theorem den_farFunction {ω} : den ω Readable.Chain.function Chain.function.V := by twinD
local notation "K" => Readable.Far.setting
local notation "Z" => Bfloat.frame
variable [S : Lengthy] {x y : Both} {numbers : List ℕ} {steps late : List Step.V} {i : ℕ} {θ : Tabs F} {W W' : Spec.World}
omit [Setting] S in
theorem Spelt.congr {R} [IntCast R] {f : ℕ → ℕ → R} (h : Spelt i f W) (s : ∀ n, ¬Vacant n → W' n = W n) : Spelt i f W' :=
    h.mono fun k a e o =>
  (a e o).trans (congrArg _ (Ex.val_congr _ e fun n m => .symm (s n fun v => v.2 (by
    rcases k with _ | _ | _ <;> rw [mem_singleton.1 m] <;> simp [sumKeys]))))
omit [Setting] S in
theorem Spelt.owning {R} [IntCast R] {f : ℕ → ℕ → R} {a} (h : Spelt i f W) : Spelt i f (owning W a) := h
omit [Setting] S in
theorem Spelt.unowning {R} [IntCast R] {f : ℕ → ℕ → R} {a} (h : Spelt i f (Direct.owning W a)) : Spelt i f W := h
theorem exists_before {w g} (a : ∀ i k l, 2 * |w i k l| < Spec.prime) (b : ∀ i k l, 2 * |g i k l| < Spec.prime) (f : far.Format w)
    (z : ∀ i < layers, ∃ v : Direct.Values, θ numbers[i]! = (.lift <| v ·)) : ∃ W, Footed W ∧ (W.weights = w ∧ W.guard = g) ∧
    (∀ i k, W ⟨.cell, i, k⟩ = 0) ∧ ∀ i < layers, Spelt i (wholeAt (θ numbers[i]!)) W := by
  choose! v z using z
  let y i k n := ∑ l ∈ Finset.range 4, 2 ^ (120 * l) * (v i [4 * k + l, n]).valMinAbs
  obtain ⟨W, D, u, c, s⟩ := exists_footed a b f fun i key l => y i (sumKeys.idxOf key) (entryOf (sumKeys.idxOf key) l)
  exact ⟨W, D, u, c, fun i lt => (spelt_of (y := y i) (i := i) fun k h => by interval_cases k <;> exact s i _ (by decide)).mono
      fun k h e o => by
    rw [← show y i k _ = Ex.val W _ e from h e o, z i lt]; simp [wholeAt, y, Dya.lift]⟩
theorem Filed.footed {filed r₀ r n w g} (h : Filed filed r₀ r n) (fit : Bfloat.Fit ∧ guardFits) (z : Stocks filed θ w g) (G :
    Footed W)
    (u : W.weights = Bfloat.weightsIn w ∧ W.guard = guardIn g) : HasWeights r θ W := fun a m => by
  have lines : far.near.ends.lines = Readable.volume embeddingLines := by
    show M.cards * whole.blocks * whole.entries * 32 = Readable.volume (Readable.Model.cutLines (2 ^ 18) M.cards 4)
    simp only [whole, S.cards]; decide +kernel
  have named := booked_named S.supported (by have := S.frame; simp only [Bf16.Frame.ok] at this; simp; omega)
  refine ⟨fun k gs b η i => ?_, ?_⟩
  · obtain ⟨c, d⟩ := (h.holding fit named z m i).2 b
    rw [d, ← u.2]; obtain ⟨_, _, _⟩ := k; cases c; rfl
  · rintro _ gs ⟨k, b, rfl⟩ η i
    have ⟨c, d⟩ := h.shaped fit named a m
    exact (((h.holding fit named z m i).1 b).trans (u.1 ▸ (G.toGrounded.booked rfl lines (named _ b) (fun A x =>
        volume_pos fun y p =>
      c.axes.2.2 y ((d _ _ (.inr ⟨k, b, rfl⟩)).symm ▸ mem_flatten.2 ⟨A, x, p⟩ :)) i).symm) :)
theorem slight_short {a : Atom.V} (h : ∀ η, InRange η → Slight ((a : Tensor.V).rat θ η)) : a.Short θ := fun η r => by
  obtain ⟨⟨n, e⟩, le⟩ := h η r; rw [e, abs_div, abs_of_pos (a := (2 : ℚ) ^ 133) (by positivity), div_le_iff₀ (by positivity),
      ← pow_add] at le
  exact ⟨n, by exact_mod_cast le, Dya.rat_inj (by rw [← val_atom, map_mul, ← Tensor.V.rat, e]; simp [map_ofNat])⟩
theorem held_iff : (heldRules K Z slotted i).Hold x.W ↔ (∀ z ∈ (heldRules K Z slotted i).zero, x.Zero z) ∧
    ∀ q ∈ (heldRules K Z slotted i).bits, x.Bits q := (x.hold_iff _).trans (and_congr_right' (and_iff_left nofun))
section
variable [Mannered] [Pieced]
theorem StatedFar.committed (h : StatedFar x) : Turns.Stated x ∧ Committed x.W := let ⟨⟨⟨o, p⟩, e⟩, b⟩ := h
  (ends_far o e (p · · |>.1.2)).imp_right fun c => c fun i lt => let ⟨a, u, v⟩ := p i lt
    ⟨a.1, held_iff.2 ⟨b i lt, u.1.1⟩, forall_mem_append.2 ⟨u.1.2, forall_mem_cons.2 ((forall_mem_cons.1 v.1).imp_left
        holds_single.2)⟩⟩
theorem stated_far (d : Ahead x.W) (small : ∀ n l, n.kind ≠ .long → 2 * |x.W n l| < Spec.prime) (some : 0 < ends.patterns)
    (r : far.rules.Hold x.W) (c : Committed x.W ∧ far.exact.Hold x.W ∧ far.more.Hold x.W) : StatedFar x := by
  obtain ⟨o, e, p⟩ := ends_of d small some r c.2.1 c.2.2
  refine ⟨⟨⟨o, fun i lt => ?_⟩, e⟩, fun i lt => (held_iff.1 (c.1.body i lt).2.1).1⟩
  obtain ⟨a, u, v⟩ := c.1.body i lt; rw [forall_mem_append, forall_mem_cons, Far.middlePlate, holds_single] at v
  obtain ⟨f, g⟩ := firm_long c.2.2 lt; have s := (second_iff (m := (Far.mixes Z slotted i).value) (z := streamEx Z batch i)).1
      v.2.2
  refine ⟨⟨a, p i lt⟩, ⟨⟨(held_iff.1 u).2, v.1⟩, fun _ q m => (?_ : Firmly _ q.1 q.2.1) _ (v.1 _ (mem_append_left _
      (mem_map_of_mem m)))⟩,
    forall_mem_cons.2 v.2, fun _ q m => g (q.1, q.2.1) ?_ _ ?_⟩ <;> revert q
  · simpa only [farSites, forall_mem_cons] using f
  · simp [blockSites, layerSites]
  · exact forall_mem_cons.2 ⟨v.2.1, s.2.2⟩
end
variable [Unclassed]
variable (f : Framed) (p : (pairing steps).map (·.2.1.number) = numbers ∧ ∀ q ∈ pairing steps, q.2.1.Laid ∧ q.2.1.Paired q.2.2)
  (count : numbers.length = layers)
include f p count
theorem Regions.layer (h : Regions x steps) (lt : i < layers) : let B := (((pairing steps).map (·.2.1.toP)).map (·.bits (tabsP
    x.θ)))[i]!
    B.In x.W i ∧ (Tame x.θ → (∀ q ∈ (heldRules K Z slotted i).bits, x.Bits q) ∧ ∃ q ∈ pairing steps, q.2.1.number = numbers[i]! ∧
      ((pairsAt steps x.θ).Summed x.W i ↔ Spelt i (wholeAt (Dya.lift <| q.2.1.sums q.2.2 x.θ ·)) x.W)) := by
  have u : i < (pairing steps).length := by simpa [← count, ← p.1] using lt
  obtain ⟨a, v⟩ := h i _ (getElem?_eq_getElem u); obtain ⟨b, c⟩ := p.2 _ (getElem_mem u)
  intro B; have e : B = (pairing steps)[i].2.1.toP.bits (tabsP x.θ) := by
    simp only [B, map_map, getElem!_pos, length_map, u, getElem_map]; rfl
  refine ⟨e ▸ a.in f b.1, fun t => ⟨a.bits t, _, getElem_mem u, by simp only [← p.1, getElem!_pos, length_map, u, getElem_map],
      ?_⟩⟩
  rw [summed_pairs lt (seen_eq f a c v), sums_eq (B := (_[·]!)) e]
  simp only [Spelt, whole_imp (sums_le f (seen_le c t)), Int.cast_inj]; rfl
theorem Regions.of (h : Regions x steps) : (∀ i < layers, (pairsAt steps x.θ).Of x.W i) ∧
    ((∀ i < layers, (heldRules K Z slotted i).Hold x.W) → (pairsAt steps x.θ).Even) :=
  ⟨fun _ lt => pairsOf_of f (h.layer f p count lt).1 lt, fun k => even_pairs f fun i lt => alike_of f (h.layer f p count lt).1
      (k i lt)⟩
omit count in
theorem Regions.sums (h : Regions x steps) (g : Regions y steps) (w : y.W = x.W) (e : ∀ i l, l.length = 5 → y.θ i l = x.θ i l) :
    ∀ q ∈ pairing steps, q.2.1.toP.bits (tabsP y.θ) = q.2.1.toP.bits (tabsP x.θ) ∧ q.2.1.sums q.2.2 y.θ = q.2.1.sums q.2.2 x.θ
        := fun q m => by
  obtain ⟨i, u, rfl⟩ := getElem_of_mem m; obtain ⟨a, v⟩ := h i _ (getElem?_eq_getElem u); obtain ⟨a', v'⟩ :=
      g i _ (getElem?_eq_getElem u)
  have same {D t} {z : Spec.World → _} (V : Dict.Valid D) (k : Is x D t (z x.W)) (k' : Is y D t (z y.W)) η (r : InRange η) :
      t.val y.θ η = t.val x.θ η :=
    let ⟨e, m⟩ := V.env r; (k'.2 η e m).trans (w ▸ (k.2 η e m).symm)
  have on := same (z := (Far.picked Z slotted i).val) (Dict.valid _) a.picked a'.picked
  have far := same (z := fun W e => Far.farAt W i (e batch.card)) (Dict.valid _) a.far a'.far
  have bits : (pairing steps)[i].2.1.toP.bits (tabsP y.θ) = (pairing steps)[i].2.1.toP.bits (tabsP x.θ) := by
    have k (t : Grid.V) η : t.toP.at (tabsP y.θ) η = t.toP.at (tabsP x.θ) η := funext fun _ => by
      rw [at_toP, at_toP]; exact congrArg _ (e _ _ rfl)
    simp only [Readable.Chain.Region.V.bits, Chain.Region.V.toP, tensorVal_toP _ a.picked.1,
      tensorVal_toP _ a.far.1, k, on _ spot_range, far _ spot_range]
  suffices Chain.Region.V.seen _ _ y.θ = Chain.Region.V.seen _ _ x.θ from ⟨bits, by rw [Chain.Region.V.sums,
      Chain.Region.V.sums, bits, this]⟩
  funext a b c; rw [seen_sum (p.2 _ m).2, seen_sum (p.2 _ m).2]; refine congrArg _ (Finset.sum_congr rfl fun s k => ?_)
  have r := (spot_range (l := [(Readable.Model.tokens, b), (Bfloat.heads, a), (coordinates, c)])).update (v :=
      Bfloat.source) (Finset.mem_range.1 k)
  simp only [v.2 _ r, v'.2 _ r, w]; rw [Tensor.V.rat, on _ r]; rfl
omit p count
attribute [local irreducible] pairsAt Chain.Region.V.sums Pairs.Of Pairs.Summed Pairs.Tabled Pairs.Even
set_option maxHeartbeats 800000 in
theorem evaluates (fit : Bfloat.Fit ∧ guardFits) (all : M.unshown = []) :
    Evaluates far.late.toBranch (far.exact.Met far.late.longData) (Roll.Beyond far.late far.more) Chain.function.V := by
  intro filed named r k n numbers F sub count nodup low le
  have names := booked_named S.supported (by have := S.frame; simp only [Bf16.Frame.ok] at this; simp; omega)
  have shaped := F.shaped fit names
  refine (makes_seating n).bind fun Q m le' P => (After.scheduleFar P all count _ r m (by exact nofun) shaped).mono ?_
  rintro ⟨⟨⟨marks, steps, late⟩, s⟩, r'⟩ n' - ⟨_, ⟨St, A, cached⟩, ⟨l, b, c, rfl, ⟨_, _, some⟩, none, p, L, bound, _, ⟨_, t, u,
      v⟩, L', sent⟩, left⟩
  dsimp only at *; replace St := St.earlier le'; have at' i (lt : i < layers) : numbers[i]! ∈ numbers := by simp [count, lt]
  have E : Entire Vacant r n _ (Before numbers) StatedFar [] := ⟨fun a k g h v => books_free a k g h v.1, ⟨_, _, St, left.2.2.1,
      left.2.2.2.1⟩,
    ⟨by rw [F.plain], by rw [F.plain], shaped, (F.later le).low⟩, ⟨_, t, u, (v · · |>.1)⟩, fun x y e a {z} =>
      ⟨a.1.congr e, fun i lt => z _ (low _ (at' i lt)).2 ▸ (a.2 i lt).congr e⟩⟩
  have os : outputs (plansOf (steps ++ late)) = outputs (plansOf steps) := by simp only [map_append, outputs, flatMap_append,
      none.2, append_nil]
  rw [← map_append] at L'; generalize e : l ++ (b ++ c) = l' at *
  obtain ⟨W, a₀, w₀⟩ : ∃ W, Before numbers ⟨0, W, false, ⊤⟩ ∧ HasWeights r 0 W := by
    obtain ⟨W, a, g, z⟩ := exists_blank
    refine ⟨W, ⟨a, fun i _ => (spelt_of (y := 0) (i := i) fun k lt => z _ _ (by interval_cases k <;> decide)).mono fun k h e o
        => by
      rw [← show 0 = Ex.val W _ e from h e o]; simp [wholeAt]⟩, fun a m => (F.blank (X := whole) (D := []) a m).imp (fun h k _ b
          η r => ?_) ?_⟩
    · simpa [floatWorld, baseWorld, show k.kind = _ from guard_kind _ b, g] using h k _ b η r
    · rintro h _ _ ⟨k, b, rfl⟩ η r; simpa [blank_limbs (booked_keys _ b), z _ _ (mem_append_left _ (booked_keys _ b))] using h _
        _ ⟨k, b, rfl⟩ η r
  have t₀ : Tame 0 := fun _ _ _ => .inl rfl
  have G := E.events a₀ w₀ fun u _ => t₀.whole u
  obtain ⟨sched, ⟨more, e₁, e₂⟩, flat⟩ := E.scheduled St A L' G cached left ⟨rfl, rfl, rfl, sub⟩
  refine ⟨sched, Turns.sizes_far, ⟨more, e₁, fun a i => (e₂ a i).imp_right fun ⟨_, k⟩ => by simp [k]⟩, flat,
    os ▸ (sent _ (E.whole a₀ w₀ fun u _ => t₀.whole u).1).2.1, ⟨p.1, none, (p.2 · · |>.2)⟩, fun w g Θ T stock ints format => ?_⟩
  have has θ (e : ∀ i < k, θ i = Θ i) W (D : Footed W) (u : W.weights = _ ∧ W.guard = _) : HasWeights r θ W :=
    F.footed fit (fun q m => e _ (F.ids.2 q m).2 ▸ stock q m) D u
  have base (θ : Tabs Dya) (e : ∀ i < n, θ i = Θ i) := exists_before (θ := θ) (g := guardIn g) (fun _ _ _ => valMinAbs_small _)
      (fun _ _ _ => valMinAbs_small _)
    format fun i lt => e _ (low _ (at' i lt)).2 ▸ ints _ (at' i lt)
  have own n (v : Vacant n) : n.kind ≠ .own := by rcases v.1 with f | ⟨f, -⟩ <;> simp [f]
  have of {x} (a : Known.after (Before numbers) l' x) := ((sent x a).1.of f p count).1
  have met := fun θ h => met_iff (θ := θ) (honest := h) L' A ⟨rfl, rfl, left.1⟩
  obtain ⟨W, D, u, z, sp⟩ := base Θ fun _ _ => rfl
  have after W (D : Footed W) u sp := (E.whole (x := ⟨Θ, W, false, ⊤⟩) ⟨D.ahead, sp⟩ (has Θ (fun _ _ => rfl) W D u) fun u _ =>
      T.whole u).1
  have a := after W D u sp; have D' : Footed (Both.filled ⟨Θ, W, false, ⊤⟩ l').W := D.congr fun _ => E.off
  refine ⟨fun θ t e y m => ?_, fun h => ?_, fun sites h tabled implied => ?_, fun U a₀ one v => ?_⟩
  · obtain ⟨W, D, u, -, sp⟩ := base θ e
    exact (E.whole (x := ⟨θ, W, false, ⊤⟩) ⟨D.ahead, sp⟩ (has θ (fun i lt => e i (lt.trans_le le)) W D u) fun u _ =>
        t.whole u).2 (.site y)
      (by simpa using (A.facts.2.1 y).1 m)
  · subst e; have j {v} (m : v ∈ b) : v ∈ l ++ (b ++ c) := mem_append_right _ (mem_append_left _ m)
    have k := (bound.2.all _ (sent _ a).1 fun v m => a.2.1 v (j m)).1 fun v m =>
      ⟨a.2.2 v (j m), E.behind L (by rwa [map_append] at L') bound.1 (fun v m => G v (mem_append_right _ m)) h v m⟩
    have held i lt := held_iff.2 ⟨k i lt, (((sent _ a).1.layer f p count lt).2 T).1⟩
    exact ⟨D'.tame (E.small T z) (of a) held, ((sent _ a).1.of f p count).2 held⟩
  · replace h := (met Θ false).2 sites h
    have := D'.serves (T := Said.All SaidAt (plansOf (steps ++ late)) Θ) (E.small T z) (of a) (E.sound G a h).committed.2 tabled
        (fun i lt => ?_)
      fun o true => ?_
    · convert this using 1
      exacts [u.1.symm.trans (funext₂ fun i key => (E.off (k := ⟨.weight, i, key⟩) (by simp [Vacant])).symm),
        u.2.symm.trans (funext₂ fun i key => (E.off (k := ⟨.guard, i, key⟩) (by simp [Vacant])).symm)]
    · obtain ⟨q, m, e, s⟩ := (((sent _ a).1.layer f p count lt).2 T).2; refine s.2 ?_
      have : Spelt i (wholeAt (Θ _)) _ := a.1.2 i lt; rwa [← e, implied q m] at this
    · have a := after _ (D.owning o) u fun i lt => (sp i lt).owning; have e := E.owning (θ := Θ) (W := W) own o
      refine e ▸ Turns.far_rules.2 ⟨(E.sound G a h).committed.1, (sent _ a).2.2.1 fun y m => ?_⟩
      rw [SaidBy, show Both.own _ = lifted o from funext₂ fun _ _ => by simp only [Both.own, Both.filled, ← e]; rfl]; exact true
          y (os ▸ m)
  clear a D' after sp z u D W
  obtain ⟨W, u, D, small, long, rules, pairs⟩ := of_serves_far Turns.far_facts.1 v format one
  let put (φ : ℕ → List ℕ → Dya) : Tabs Dya := fun j => if j ∈ numbers then φ (numbers.idxOf j) else Θ j
  have on φ i (lt : i < layers) : put φ numbers[i]! = φ i := (if_pos (at' i lt)).trans (by
    rw [getElem!_pos numbers i (count ▸ lt), nodup.idxOf_getElem])
  have holds θ a (m : U a) : StatedFar (Both.laid ⟨θ, owning W a, true, ⊤⟩ l') := stated_far (D.owning a).ahead
    (fun n l z => by simp only [Both.laid, owning]; split; exacts [valMinAbs_small _, small n l z]) some (rules a m) (long a)
  have done φ (sp : ∀ i < layers, Spelt i (wholeAt (φ i)) W) a m := E.complete (x := ⟨put φ, owning W a, true, ⊤⟩)
    ⟨(D.owning a).ahead, fun i lt => by dsimp only; rw [on φ i lt]; exact (sp i lt).owning⟩
    (has _ (fun i lt => if_neg fun m => lt.not_ge (low i m).1) _ (D.owning a) u) (holds _ a m)
  have tame φ (z : ∀ i l, l.length = 5 → φ i l = 0) sp : Tame (tablesOf l' (owning W a₀) (put φ)) := Tame.filled (θ := put φ)
    (fun i l five => by unfold put; split; exacts [.inl (z _ l five), T i l five]) (fun _ => E.tablesOf_off)
    fun y m => ⟨(E.good G).1 y m, E.fills y m, fun η r => ((done φ sp a₀ one).1 η r).1 y m⟩
  choose φ z sp using fun i => exists_spelt i W
  have a := (done φ (fun i _ => sp i) a₀ one).2; have t := tame φ z fun i _ => sp i
  have lay i (lt : i < layers) := (((sent _ a).1.layer f p count lt).2 t).2
  choose! q mem number sums using lay
  let ψ i l := Dya.lift ((q i).2.1.sums (q i).2.2 (tablesOf l' (owning W a₀) (put φ)) l)
  have z' i l (five : l.length = 5) : ψ i l = 0 := by simp [ψ, Chain.Region.V.sums, Readable.Chain.imp, five, Dya.lift]
  have sp' i lt : Spelt i (wholeAt (ψ i)) W := ((sums i lt).1 ((pairs a₀ _ (of a)).2 i lt)).unowning
  obtain ⟨h, a'⟩ := done ψ sp' a₀ one
  have same := (sent _ a).1.sums f p (sent _ a').1 rfl fun i l five => by
    have : put ψ i l = put φ i l := by unfold put; split; exacts [(z' _ l five).trans (z _ l five).symm, rfl]
    simp only [Both.laid, tablesOf]; rcases find? _ l' with _ | v; · exact this
    cases v <;> first | exact this | rfl
  refine ⟨_, tame ψ z' sp', fun i m => (E.tablesOf_off (L'.1 ▸ fun u => m (mem_append_right _ u))).trans (if_neg fun u =>
      m (mem_append_left _ u)),
    L'.1 ▸ E.fills, (met _ true).1 h, fun y m j => slight_short fun η r => ?_, ⟨fun y m => ?_, (pairs a₀ _ (of a')).1⟩,
        fun o m y u => ?_⟩
  · obtain ⟨_, e, k⟩ := A.facts.2.2.1; refine (h η r).2.2.2.2 y (k y ((mem_append.1 (e ▸ m)).resolve_right fun u => ?_)) rfl
    obtain ⟨_, -, _, _, -, s⟩ := F.each y (sub u); simp [s.plain] at j
  · obtain ⟨i, lt, e⟩ := getElem_of_mem (p.1 ▸ mem_map_of_mem m :); rw [← getElem!_pos] at e; rw [count] at lt
    obtain rfl : q i = y := inj_on_of_nodup_map (p.1 ▸ nodup) (mem i lt) m ((number i lt).trans e)
    rw [E.tablesOf_low (e ▸ (low _ (at' i lt)).2), ← e, on ψ i lt]; exact (congrArg (Dya.lift <| · ·) (same _ m).2).symm
  · have := (sent _ (done ψ sp' o m).2).2.2.2 (Turns.far_rules.1 (rules o m)).2 y (os ▸ u)
    exact E.tablesOf_congr (fun n f => (owning_off (a := o) (own n f)).trans (owning_off (a := a₀) (own n f)).symm) ▸ this
end Readable.Direct.Dy
