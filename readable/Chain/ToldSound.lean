-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Telling, for soundness. -/
import Chain.Told
import Floats.Astride
set_option linter.unusedSectionVars false
noncomputable section
namespace Readable.Chain
open KL hiding State Ghost Drew
open Direct Model Finset Function
attribute [local instance] strictWalk
variable [Setting] [Unclassed] [M : Far] {Q : Seating.V} {own : String → Own} {all : List Holder} {x : Told.V} {y : Output.V} {γ : Ghost} {w₁ w : All}
  {d₁ d : Descent.V} {A : Prop} {ρ : Direct.F} {outputs : List Output.V}
section
variable (h : Astride ρ γ w₁ d₁ A d w) {β : Type}
omit M
include h
theorem onP {m : Direct.V β} {P : β → Prop} (spec : wp m w.2.s fun b s => (∃ u o, s = w.2.s.at u o) ∧ P b) :
    Goes (StateT.lift (fromP m)) d w fun b d' w' => P b ∧ Astride ρ γ w₁ d₁ A d' w' :=
  .lift (wp_fromP (wp_mono spec fun _ _ ⟨⟨_, _, e⟩, q⟩ => ⟨q, { h with firm := h.firm.still (e ▸ (Gains.refl h.firm.state).to_at ..) }⟩))
theorem made {m : Direct.V β} {P} (k : Makes m P) : Goes (StateT.lift (fromP m)) d w fun b d' w' => P b ∧ Astride ρ γ w₁ d₁ A d' w' :=
  .lift (wp_fromP ((k _).wp fun _ _ le q => ⟨q, { h with firm := h.firm.still (h.firm.state.more le) }⟩))
theorem tells {z a u B} (fixed : w₁.2.s.Fixed z.key) (p : z.Picks) (good : a.Good) (b : Proper (u :: B)) :
    Goes (tell.V a (u :: B) z) d w fun y => Astride ρ γ w₁ d₁ (A ∧ SentAs a u B y γ.θ (z.at γ.μ)) :=
  (goes_tell (lucky := False) (fun _ => Ground.floor nofun) good (Ground.told b p.linear fixed) (fun _ => h.stands.2 _) h.stands.1).mono
    fun _ _ _ q => h.next q.1.near q.2
end
variable (fit : Tellers Q own) (few : all.length ≤ requests.V Q * (42 + verdicts))
include fit
theorem goes_totals {k z earlier} (G : Sayable y) (size : k.size = y.parts.length) (fix : w₁.2.s.Fixed z.key) (p : z.Picks)
    (plain : ∀ u ∈ earlier, Plain own u) (h : Astride ρ γ w₁ d₁ A d w) : Goes (tellTotals.V Q own y k z earlier) d w fun c =>
      Astride ρ γ w₁ d₁ (A ∧ IsTotal y ∧ ∀ h v, Passes (own "verdict") c h → (∑ r ∈ range clients, h (own y.holder).number [r]) * h 0 [] +
        (earlier.map (· h.read)).sum - shareOf (h (own y.holder).number) turns (z.at γ.μ) = lacking y γ.θ (h.arrays own) k v) := by
  unfold tellTotals.V
  refine .bind (.require fun e => have G := G.total (of_decide_eq_true e); (made h (G.makes fit)).then fun t d w ⟨q, h⟩ => ?_)
  have a := (G.proper fit).1; rw [fit.told, G.slots]
  exact (tells h fix p (q 0).1 (a.of_sub (a.1.sublist (by simp)) (by simp))).then fun sent d w h => (made h (makes_inSlot fit)).then
    fun _ _ _ ⟨u, h⟩ => .pure (h.mono fun ⟨a, b⟩ => ⟨a, G, fun _ _ => (G.passes fit size (q _) b u plain).1⟩)
include few
theorem goes_reveal (G : Sayable y) (bits : y.holder = "reveal") (h : Astride ρ γ w₁ d₁ A d w) : Goes (reveal.V Q own y) d w fun c d' w' =>
    ∃ γ' w₂, γ.Later w₁ γ' w₂ ∧ Astride ρ γ' w₂ d (A ∧ Told.V.Gives own all ⟨[], [], [c]⟩ 0 fun h => Said y γ.θ (h.arrays own)) d' w' := by
  unfold reveal.V
  refine (h.liftO fun _ => spec_seal).then ?_; rintro z _ w ⟨rfl, ⟨p, fix⟩, h⟩
  obtain ⟨γ', l, -, h⟩ := h.anew
  have n : Proper y.groups.flatten := by rw [(G.1.resolve_right (by simp [bits])).2.1]; exact ⟨.nil, nofun, nofun⟩
  refine (onP h (wp_drawn (catches few) n (fun h p => lack (h.arrays own y.holder) (h.arrays own p.1) (p.2.2.val γ'.θ) y.first
    y.groups.flatten p.2.1) fun h => (∑ r ∈ range clients, h.arrays own y.holder [r]) * h 0 [] + 0 - shareOf (h.arrays own y.holder) turns (z.at γ'.μ))).then fun k d w ⟨⟨size, v, _, luck⟩, h⟩ => ?_
  refine (goes_totals fit G size fix p (earlier := []) nofun h).mono fun c _ _ h => ⟨_, _, l, h.mono fun ⟨a, T, b⟩ => ⟨a, fun u m u' s t pass _ => ?_⟩⟩
  have := (luck u m (by rw [← s, ← t]; exact b u' v (pass _ (.head _)))).2
  exact l.same.1 ▸ T.said (w := 0) fun k => List.sum_eq_zero (List.forall_mem_map.2 fun p m => by rw [this _ (List.fst_mem_of_mem_zipIdx m), mul_zero])
theorem goes_piece {totals} (good : ∀ z ∈ y :: totals, Sayable z ∧ z.holder ≠ "reveal") (fixed : x.Fixed own w₁.2.s) (h : Astride ρ γ w₁ d₁ A d w) :
    Goes (Told.piece.V Q own x y totals) d w fun b d' w' => b.Fixed own w₁.2.s ∧ Astride ρ γ w₁ d₁
      (A ∧ ∀ T, x.Gives own all γ.μ T → b.Gives own all γ.μ fun h => T h ∧ ∀ z ∈ y :: totals, Said z γ.θ (h.arrays own)) d' w' := by
  unfold Told.piece.V
  refine .bind (.require fun e => ?_)
  obtain ⟨lt, some, count, first, slots, fits⟩ := of_decide_eq_true e; replace some : x.masks ≠ [] := by simpa using some
  have G := (good y (.head _)).1.piece (good y (.head _)).2 slots; have a := (proper_piece fit.toSizes).1
  let rest := x.rest own (x.masks[·]!.1.at γ.μ); have len := (if_neg some).mp fixed.1.count
  refine (onP h (wp_drawn (catches few) (y := y) (G.groups ▸ a.of_sub (List.nodup_cons.1 a.1).2 (List.subset_cons_self ..)) (fun h p =>
    lack (h.arrays own y.holder) (h.arrays own p.1) (p.2.2.val γ.θ) y.first y.groups.flatten p.2.1) rest)).then fun ⟨k, vs⟩ d w ⟨⟨_, v, drew, luck⟩, h⟩ => ?_
  obtain _ | ⟨_ | ⟨c, r⟩, vs⟩ := vs; · exact .fail
  · exact .fail
  refine (made h (G.makes fit drew)).then fun t d w ⟨has, h⟩ => (Goes.mapM_each (Astride ρ γ w₁ d₁ A) (fun z q => q.1 = z ∧ q.2.size = z.parts.length ∧
    ∀ h ∈ all, let gap j := lacking z γ.θ (h.arrays own) j 0 + -(rest h - lacking y γ.θ (h.arrays own) k v); gap q.2 = 0 → ∀ j, gap j = 0) h
    fun z _ d w h => (onP h (catches few _ _ (fun h _ j => lacking z γ.θ (h.arrays own) j 0 + -(rest h - lacking y γ.θ (h.arrays own) k v))
      fun _ _ => (Affine.list fun q m => (Affine.entry (by simpa using List.snd_lt_add_of_mem_zipIdx m)).mul _).add (.const _))).then fun _ _ _ ⟨q, h⟩ =>
        .pure ⟨⟨rfl, q.1, fun u m z => q.2 u m (fun _ => z) 0⟩, h⟩).then fun last d w ⟨drawn, h⟩ => ?_
  refine (h.liftO fun _ => spec_useMasks).then ?_; rintro _ _ w ⟨rfl, ⟨rfl, -⟩, h⟩
  obtain ⟨p, -, fix⟩ := fixed.2 _ (fixed.1.mem some (lt.trans (Nat.lt_succ_self _))); rw [fit.told, slots]
  refine (tells h fix p (has 0).1 (a.of_sub (List.nodup_reverse.1 (a.1.sublist (by simp))) (by simp))).then fun sent d w h =>
    (made h (makes_inSlot fit)).then fun at' d w ⟨u, h⟩ => ?_
  extract_lets shares
  have plain : ∀ u ∈ shares, Plain own u := List.forall_mem_cons.2 ⟨by
    rw [← first] at lt ⊢; exact G.plain fit lt u (f := fun card _ z => -sent [card, 0] + c card * z) (g := fun part i p o => k i *
      weighedBy.V (((y.groups.modifyHead List.tail).zip (r :: vs)).take p.2.1) fun is => o (is.modifyHead _)), fixed.1.shares⟩
  have next (said : SentAs t Model.card [Chain.few] sent γ.θ (x.masks[x.shares.length]!.1.at γ.μ)) h :
      Told.V.rest own { x with shares } (x.masks[·]!.1.at γ.μ) h =
      rest h - lacking y γ.θ (h.arrays own) k v := rest_cons lt (by have := G.share (h := h) fit drew (first.trans_lt lt) (has _) said u; rwa [first] at this)
  have told h (m : h ∈ all) (z : rest h - lacking y γ.θ (h.arrays own) k v = 0) := (luck h m (sub_eq_zero.1 z)).imp_right
    (G.said fit fun p m => sub_of_within (List.all_eq_true.1 fits p m))
  obtain _ | ⟨⟨rfl, size, luck⟩, _ | _⟩ := drawn
  · exact .pure ⟨⟨⟨plain, fixed.1.count⟩, fixed.2⟩, h.mono fun ⟨a, b⟩ => ⟨a, fun T g u m u' s t pass z =>
      (told u m ((next b u).symm.trans (z some))).imp (fun z => g u m u' s t pass fun _ => z) List.forall_mem_singleton.2⟩⟩
  swap; · exact absurd (count.trans_le (Nat.div_le_of_le_mul (n := 1) (by omega))) (by simp)
  have full : shares.length = turns := le_antisymm lt (by_contra fun n => by cases count.trans (Nat.div_eq_of_lt (not_le.1 n)))
  refine (h.liftO fun _ => spec_useMasks).then ?_; rintro _ _ w ⟨rfl, ⟨rfl, -⟩, h⟩
  obtain ⟨p, -, fix⟩ := fixed.2 _ (fixed.1.mem some (Nat.lt_succ_self _)); obtain ⟨Z, ne⟩ := good _ (.tail _ (.head _))
  refine (goes_totals fit Z size fix p plain h).then fun check d w h => (h.liftO fun _ => spec_dropMasks).then ?_
  rintro _ _ _ ⟨rfl, -, h⟩
  refine .pure ⟨⟨⟨nofun, by simp [len]⟩, nofun⟩, h.mono fun ⟨⟨a, b⟩, Z, c⟩ => ⟨a, fun T g u m u' s t pass _ => ?_⟩⟩
  have number := ((if_neg ne).mp Z.kind).1; have same k : u' (own k).number = u (own k).number := congrFun s k
  have c := c u' 0 (pass _ (by simp)); rw [number, same, s, t, List.map_congr_left fun z m => plain z m _ u.read fun k _ => same k] at c
  have all := luck u m (by dsimp only; rw [← next b, ← c, Told.V.rest, full, Nat.Ico_succ_singleton, sum_singleton, add_neg_cancel])
  have zero : rest u - lacking y γ.θ (u.arrays own) k v = 0 := neg_eq_zero.1 (by simpa [lacking] using all 0)
  exact (told u m zero).imp (fun z => g u m u' s t (fun c k => pass c (by simp [k])) fun _ => z)
    fun o => List.forall_mem_cons.2 ⟨o, List.forall_mem_singleton.2 (Z.said fun j => by simpa [zero] using all j)⟩
/-- **A step.** -/
theorem goes_step (good : ∀ y ∈ outputs, Sayable y) (fixed : x.Fixed own w₁.2.s) (h : Astride ρ γ w₁ d₁ A d w) :
    Goes (Told.step.V Q own x outputs) d w fun b d' w' => ∃ γ', γ.Later w₁ γ' w' ∧ d₁.Near d' ∧ b.Fixed own w'.2.s ∧
      Astride ρ γ' w' d' (A ∧ ∀ T, x.Gives own all γ.μ T → b.Gives own all γ'.μ fun h => T h ∧ ∀ y ∈ outputs, Said y γ.θ (h.arrays own)) d' w' := by
  let post (l : List Output.V) (b : Told.V) d' w' := ∃ γ', γ.Later w₁ γ' w' ∧ d₁.Near d' ∧ b.Fixed own w'.2.s ∧
    Astride ρ γ' w' d' (A ∧ ∀ T, x.Gives own all γ.μ T → b.Gives own all γ'.μ fun h => T h ∧ ∀ y ∈ l, Said y γ.θ (h.arrays own)) d' w'
  unfold Told.step.V; rw [List.partition_eq_filter_filter]
  have sub {y} (m : y ∈ outputs) := (List.filter_append_perm (·.holder = "reveal") outputs).symm.subset m
  have a y (m : y ∈ outputs.filter (·.holder = "reveal")) := (List.mem_filter.1 m).imp (good y) of_decide_eq_true
  have b y (m : y ∈ outputs.filter (not ∘ (·.holder = "reveal"))) : Sayable y ∧ y.holder ≠ "reveal" := (List.mem_filter.1 m).imp (good y) (by simp)
  refine (Goes.foldlM post (let ⟨_, l, _, k⟩ := h.anew; have f := fixed.later fun i _ => l.low.keeps i
    ⟨_, l, h.near, f.1, k.mono (⟨·, fun T g => (f.2 T g).mono fun _ => (⟨·, nofun⟩)⟩)⟩) ?_).then fun z d w ⟨γ', l, n, f, h⟩ => ?_
  · rintro done y _ z d w e ⟨γ', l, n, f, h⟩; obtain ⟨G, bits⟩ := a y ((List.Perm.of_eq e).symm.subset (by simp))
    refine .bind (.require fun e => (goes_reveal fit few G bits h).then fun c _ _ ⟨_, _, j, h⟩ => (h.liftO fun _ => spec_lasting).then ?_)
    rintro ms _ _ ⟨rfl, q, h⟩
    obtain ⟨_, k, -, h'⟩ := h.anew; replace e : z.masks = [] ∧ z.checks = [] ∧ y.first = 0 := by simpa using e
    exact .pure ⟨_, l.trans (j.trans k), n.trans h.near, ⟨⟨nofun, (if_neg (by rintro rfl; cases q.1)).mpr ⟨q.1, rfl⟩⟩, q.2⟩, h'.mono fun ⟨⟨a, b⟩, c⟩ =>
      ⟨a, fun T g u m u' s t pass _ => (b T g u m u' s t (by simp [e]) (by simp [e])).imp_right fun o => List.forall_mem_append.2
        ⟨o, List.forall_mem_singleton.2 (l.same.1 ▸ c u m u' s t pass nofun)⟩⟩⟩
  dsimp only at *; change ∀ {y}, _ → y ∈ _ ++ outputs.filter (not ∘ _) at sub
  generalize outputs.filter (not ∘ _) = rest at b sub; obtain _ | ⟨y, totals⟩ := rest
  · exact .pure ⟨_, l, n, f, h.mono (.imp_right fun b T g => (b T g).mono fun _ => .imp_right fun o y m => o y (by simpa using sub m))⟩
  refine (goes_piece fit few b f h).mono fun z _ _ ⟨f, h⟩ => ?_
  obtain ⟨_, k, -, h'⟩ := h.anew; replace f := f.later (all := all) fun i _ => k.low.keeps i
  exact ⟨_, l.trans k, n.trans h.near, f.1, h'.mono fun ⟨⟨a, b⟩, c⟩ => ⟨a, fun T g => (f.2 _ (c _ (b T g))).mono fun _ o =>
    ⟨o.1.1, fun y m => (List.mem_append.1 (sub m)).elim (o.1.2 y) (l.same.1 ▸ o.2 y)⟩⟩⟩
/-- The same from the state ahead of root A. -/
theorem goes_stepPast {γ₀ : Ghost} {w₀ : All} (good : ∀ y ∈ outputs, Sayable y) (fixed : x.Fixed own w₀.2.s) (p : w₀.2.Past γ₀.μ γ₀.Ω γ.μ γ.Ω w.2)
    (h : Astride ρ γ w d A d w) : Goes (Told.step.V Q own x outputs) d w fun b d' w' => ∃ γ', γ.Later w γ' w' ∧ d.Near d' ∧ b.Fixed own w'.2.s ∧
      Astride ρ γ' w' d' (A ∧ ∀ T, x.Gives own all γ₀.μ T → b.Gives own all γ'.μ fun h => T h ∧ ∀ y ∈ outputs, Said y γ.θ (h.arrays own)) d' w' :=
  let ⟨_, l, e⟩ := p; have f := fixed.later (all := all) fun i a b => (l.keeps i b).imp_right (e i a).trans
  (goes_step fit few good f.1 h).mono fun _ _ _ => .imp fun _ ⟨a, b, c, k⟩ => ⟨a, b, c, k.mono (.imp_right fun g T u => g T (f.2 T u))⟩
end Readable.Chain
