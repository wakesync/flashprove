-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Late claims with a lead. -/
import Floats.LateHonest
import Modular.Lead
noncomputable section
open scoped Classical
namespace Readable.Direct
open Finset
variable [Setting]
local notation "c" => cardCount
/-- As modulo q. -/
structure Duty where
  (gaps : List (Tabs Dya → Integers → Dya)) (more : ℕ) (Post : Rest → Prop) (Owed : Rest → Tabs Dya → (ℕ → ℕ → ℕ → ℤ) → Integers → Prop)
def Bitwise (held : List ℕ) (Θ : Tabs Dya) : Prop := ∀ i ∈ held, ∀ l, l.length = 5 → Θ i l = 0 ∨ Θ i l = 1
def Rest.at (x : Rest) (θ : Tabs F) (k i j : ℕ) : ℤ := (x.unseen θ [k, i, j, 0]).valMinAbs
structure _root_.Readable.Lead.V.Does (lead : Lead.V) (D : Duty) : Prop where
  runs : ∀ q : LeafV, q.Modulus → ∀ n, letI := lateAt q n; ∃ gaps Owed, Mod.Runs lead.returns ⟨gaps, D.more, D.Post, Owed⟩ lead.run lead.held ∧
    ∀ Θ old, Bitwise lead.held Θ → gaps.map (· (Mod.beside Θ old)) = D.gaps.map (Dya.into _ <| · Θ old) ∧ ∀ x u words w,
      (∀ y, ∀ i < c, ∀ j < 8, w y [i, j] = words y [i, j]) → D.Post x → D.Owed x Θ u words → Owed x (Mod.beside Θ old) (u · · ·) w
  size : lead.size < 2 ^ 16 → ∀ Θ old, (∀ i l, Dy.Modest 190 (Θ i l)) → (∀ y l, |old y l| < 2 ^ 127) → ∀ g ∈ D.gaps, Dy.Modest lead.size (g Θ old)
  reads : ∀ g ∈ D.gaps, ∀ Θ Θ' old old', (∀ i ∈ lead.held, Θ i = Θ' i) → (∀ y ∈ lead.returns, ∀ i < c, ∀ j < 8, old y [i, j] = old' y [i, j]) →
    g Θ old = g Θ' old'
  small : ∀ x, D.Post x → ∀ θ k, ∀ y ∈ x.cells[k]?, ∀ i < y.1.shape.prod, ∀ j < y.2.1.shape.prod, |x.at θ k i j| ≤ y.2.2
def Duty.none : Duty := ⟨[], 0, fun x => x.cells = [] ∧ x.unseen = 0, fun _ _ _ _ => True⟩
theorem does_plain (x : First) : x.lead.Does .none := ⟨fun q _ n => letI := lateAt q n; ⟨_, _, Mod.runs_plain x.leads, fun _ _ _ => ⟨rfl, fun _ _ _ _ _ _ => id⟩⟩,
  fun _ _ _ _ _ => nofun, nofun, fun _ p _ _ => by simp [p.1]⟩
variable {masks : Table.V} {rules : List Dy.Tensor.V} {named : List Dy.Atom.V} {returned : List Carried.V} {lead : Lead.V} {D : Duty}
/-- The claim x, on its new sheet. -/
def OpensLate (x : LateClaim.V) (named : List Dy.Atom.V) (returned : List Carried.V) (lead : Lead.V) (D : Duty) (o o' : Oracles.V) (s : State) : Prop :=
  D.Post x.rest ∧ ∃ y : SheetState.V, x.Made ⟨⟨x.q, x.q, ⟨o.sheets.size⟩, [], [], [], returned.map (·.number) ++ lead.returns, [], lead.held,
    0⟩, named, returned, ⟨⟨o.sheets.size⟩, y.all.key, 0⟩, []⟩ D.more ∧ o' = { o with sheets := o.sheets.push y } ∧
    y.size = 8 * x.next.place ∧ y.grain = 1 ∧ y.maskedWeights = 0 ∧ y.held = 0 ∧ y.dealt = [] ∧ y.oracle.rows = 0 ∧
    2 * s.count ≤ y.all.key ∧ y.all.key < 2 ^ 41
omit [Setting] in
theorem zero_iff {α β γ} [Zero γ] {l : List α} {m : List β} {f : α → γ} {g} (e : l.map f = m.map g) : (∀ a ∈ l, f a = 0) ↔ ∀ b ∈ m, g b = 0 := by
  rw [← List.forall_mem_map (P := (· = 0)), e, List.forall_mem_map]
theorem wp_ledClaim {d : QueryState.V} {i o s μ} (h : LateInputs masks rules named returned d.queries) (does : lead.Does D) (Θ old)
    (tame : (∀ i l, Dy.Modest 190 (Θ i l)) ∧ ∀ y l, |old y l| < 2 ^ 127) (bits : Bitwise lead.held Θ) (fine : o.Fine μ s) :
    wp (lateClaim.V masks rules named returned lead) (d, i, o, s) fun x w => ∃ n o' s', w = ({ d with terms := n }, i, o', s') ∧
      o.Later μ s μ o' s' ∧ o'.Fine μ s' ∧ (∀ r, o'.Holds μ s' r ↔ o.Holds μ s r) ∧
      (OpensLate x named returned lead D o o' s ∧ KL.largePrime x.modulus) ∧
      ∀ (z : Tabs ℤ) words, Limbs (weightsOf named) Θ (z · ·) → (∀ y ∈ x.returned, words y = old y) → x.Congruent z words →
        (∀ y ∈ x.carried, y.Right Θ words) → D.Owed x.rest Θ (z 0 [·, ·, ·, 0]) words →
        (∀ a ∈ rules, ∀ η, InRange η → a.val Θ η = 0) ∧ (∀ y ∈ returned, y.Right Θ old) ∧ ∀ g ∈ D.gaps, g Θ old = 0 := by
  unfold lateClaim.V
  refine wp_bind (wp_lift (wp_lift (exact_newSheet.use fine ?_)))
  rintro ⟨_⟩ _ s₁ f₁ ⟨rfl, y, rfl, size, grain, masked, new, held, dealt, rows, small, -⟩ step; obtain ⟨l₁, -, h₁⟩ := step μ fine
  let sizes := lead.size :: rules.map Dy.Tensor.size.V ++ returned.map (Dy.Atom.size.V 32 ·.x + 512)
  let X : {a // a ∈ rules} × {η // InRange η} ⊕ {y // y ∈ returned} × Fin cardCount ⊕ {g // g ∈ D.gaps} → Dya :=
    Sum.elim (fun j => j.1.1.val Θ j.2) (Sum.elim (fun j => j.1.1.sum Θ j.2 - numberOf (R := Dya) (old j.1.1.number ·) j.2) (·.1 Θ old))
  refine wp_bind (wp_lift (wp_lift (wp_lift (wp_drawPrime X (fun lt => ?_) fun _ q u v _ ⟨_, e⟩ large luck => ?_))))
  · rintro (⟨⟨a, m⟩, η, r⟩ | ⟨⟨y, m⟩, card⟩ | ⟨g, m⟩)
    · have := Dy.le_largest' (l := sizes) (List.mem_append_left _ (.tail _ (List.mem_map_of_mem m)))
      exact (Dy.modest_tensor tame.1 (h.rules a m).terms (this.trans_lt lt) r).mono this
    · have : _ + 512 ≤ _ := Dy.le_largest' (l := sizes) (List.mem_append_right _ (List.mem_map.2 ⟨y, m, rfl⟩))
      exact (modest_gap (h.returned y m) tame.1 (tame.2 _) card.2 ((le_self_add.trans this).trans_lt lt)).mono this
    · have := Dy.le_largest' (l := sizes) (.head _); exact (does.size (this.trans_lt lt) _ _ tame.1 tame.2 g m).mono this
  refine wp_bind (wp_lift (wp_lift (wp_state_of fun _ m _ => ?_))); cases (Array.getElem?_push_size.symm.trans m :)
  refine wp_bind (wp_get (wp_bind (wp_get (wp_bind (wp_lift (wp_lift (wp_lift (wp_modulo fun n => ?_))))))))
  let _ := lateAt q n; have : Mod.Large := ⟨large⟩; obtain ⟨gaps, Owed, runs, moved⟩ := does.runs q (modulus_of e) n
  refine wp_map (wp_mono (Mod.wp_ledSteps (q := q) (next := ⟨⟨o.sheets.size⟩, y.all.key, 0⟩) (s := s₁.at u v) runs h
    (Mod.beside Θ old) ⟨modulus_of e, rfl⟩ (pending_lt f₁ :)) fun x t k empty => ?_)
  obtain ⟨frame, ⟨made, post⟩, k⟩ := k empty
  have g := (f₁.state.1.back frame.1 frame.2).to_at t.unread t.opened
  obtain ⟨f₂, l₂⟩ := fine_gains f₁ g
  wp_step
  refine exact_add.use f₂ ?_
  rintro _ _ _ f₃ ⟨rfl, -, -, -, -, -, _, m, first, -, zero, rfl, rfl⟩ step; obtain ⟨l₃, -, h₃⟩ := step μ f₂
  cases (Array.getElem?_push_size.symm.trans m :); cases zero size
  wp_steps
  refine ⟨_, _, _, rfl, later_trans l₁ (later_trans l₂ l₃), f₃, fun r => ?_, ⟨⟨post, _, by exact { made with same := ⟨rfl, made.same.2⟩ }, modify_push, by simp [mul_comm],
    grain, masked, held, dealt, rows, new, small⟩, ?_⟩, ?_⟩
  · simpa using (h₃ r).trans (((holds_gains f₁ g).trans (by simp)).trans (h₁ r))
  · exact (congrArg (KL.largePrime <| KL.oddPart <| · [0]) made.same.1).mpr large
  intro z words limbs back holds right owed
  obtain ⟨w, u, a, b, e⟩ := Mod.congruent_iff (old := old) (z := z) (congrArg (·.entry) made.same.1) (fun y m _ _ _ _ => by rw [back y m]) right
  obtain ⟨a, b, k⟩ := k _ w ⟨(show x.1.named = named from made.named) ▸ Mod.limbs_beside limbs, a, b, (moved Θ old bits).2 _ _ _ _ u post owed⟩ (e.1 holds)
  replace k := (zero_iff (moved Θ old bits).1).1 k
  have := luck (Dya.into Mod.F) (Sum.rec (fun j => (Mod.rule_beside ..).symm.trans (a _ j.1.2 _ j.2.2))
    (Sum.rec (fun j => Mod.gap_beside.symm.trans (b _ j.1.2 _ j.2.2)) fun j => k _ j.2))
  exact ⟨fun a m η r => this (.inl (⟨a, m⟩, ⟨η, r⟩)), fun y m i lt => (sub_eq_zero.1 (this (.inr (.inl (⟨y, m⟩, ⟨i, lt⟩))))).symm,
    fun g m => this (.inr (.inr ⟨g, m⟩))⟩
attribute [-instance] Readable.Direct.decoded
/-- The numbers are written and short, and their words v meet P. -/
def Ledger.Noted (L : Ledger) (numbers : List Number) (P : Hid → Integers → Prop) : Prop := ∃ v : Hid → Integers, L.Leafy v ∧
  (∀ y ∈ numbers, L.Has (Number.words.V y c) (v · y ·)) ∧ ∀ h, L.path h → (∀ y l, -2 ^ 72 ≤ v h y l ∧ v h y l < 2 ^ 72) ∧ P h (v h)
/-- What the prover has of a lead, at tables θ that mean Θ. -/
structure Duty.Kept (D : Duty) (lead : Lead.V) (L : Ledger) (θ : Hid → Tabs F) (Θ : Hid → Tabs Dya) : Prop where
  (held : ∀ i ∈ lead.held, L.Leafy (θ · i)) (bits : ∀ h, L.path h → Bitwise lead.held (Θ h))
  gaps : L.Noted lead.returns fun h v => ∀ g ∈ D.gaps, g (Θ h) v = 0
  owed : ∀ x, D.Post x → L.Leafy (x.unseen <| θ ·) ∧ ∀ h, L.path h → let v y l := (x.unseen (θ h) [l[0]!, Number.place y, l[1]!]).valMinAbs
    (∀ y l, -2 ^ 72 ≤ v y l ∧ v y l < 2 ^ 72) ∧ ∀ words, (∀ y ∈ x.last D.more, ∀ i < c, ∀ j < 8, words y [i, j] = v y [i, j]) →
      D.Owed x (Θ h) (x.at (θ h)) words
theorem kept_none {L : Ledger} {θ Θ} (e : lead.returns = []) (held : ∀ i ∈ lead.held, L.Leafy (θ · i)) (bits : ∀ h, L.path h → Bitwise lead.held (Θ h)) :
    Duty.none.Kept lead L θ Θ := ⟨held, bits, ⟨0, fun _ _ _ _ _ => rfl, e ▸ nofun, fun _ _ => ⟨by simp, nofun⟩⟩,
  fun x p => ⟨fun _ _ _ _ _ => by simp [p.2], fun _ _ => ⟨by simp [p.2], fun _ _ => trivial⟩⟩⟩
theorem hp_ledClaim {A} {d : QueryState.V} {i o s L} (h : LateInputs masks rules named returned d.queries) (does : lead.Does D) (one : OneWay named)
    (sure : o.Sure s L) (room : masks.id < 2 ^ 24 ∧ c * masks.J1 ≤ 2048) (bits : ∀ g, L.tables g masks.id = g.maskBits masks)
    (spent : L.SpentUnder masks.id) (leafy : ∀ j ∈ rules.flatMap Dy.Tensor.reads.V ++ named.flatMap (·.reads), L.Leafy (L.tables · j)) :
    let Θ g := exactly named (L.tables g); D.Kept lead L L.tables Θ →
    (∀ g, L.good g → ∀ a ∈ rules, ∀ η, InRange η → a.val (Θ g) η = 0) → (∀ g, L.path g → ∀ a ∈ named, a.carried → a.Short (Θ g)) →
    (∀ y ∈ returned, L.Carrying Θ y) →
    hp A (lateClaim.V masks rules named returned lead) (d, i, o, s) L fun x w L' => ∃ n o' s', w = ({ d with terms := n }, i, o', s') ∧
      Went o s { L with own := L'.own } o' s' L' 0 0 ∧ OpensLate x named returned lead D o o' s ∧ L'.SpentUnder (masks.id + 1) ∧
      (∀ y ∈ x.carried, L'.Carrying Θ y) ∧ L'.Noted (x.rest.last D.more) (fun g => D.Owed x.rest (Θ g) (x.rest.at (L.tables g))) ∧
      ∀ g D μ, L'.Allows g D μ → L'.valid g → x.Congruent (fun i l => (x.read (L.tables g) i l).valMinAbs) (numbersOf μ) := by
  intro Θ kept zero short back; let _ := A.judge
  unfold lateClaim.V
  refine hp_bind (hp_lift (hp_lift (serves_newSheet.use sure ?_)))
  rintro ⟨_⟩ _ s₁ L w₁ ⟨rfl, -, rfl, y, rfl, size, held, grain, masked, fresh, new, dealt⟩
  obtain ⟨D₁, μ₁, f₁⟩ := w₁.sure.shape
  have sheet := w₁.sure.sheets _ y Array.getElem?_push_size; have all := (f₁.sheets.1 y Array.mem_push_self).all
  refine hp_bind (hp_lift (hp_lift (hp_lift (hp_wp (wp_drawPrime_all fun _ q u v _ _ _ e _ => ?_)))))
  refine hp_bind (hp_lift (hp_lift (hp_wp (wp_state_of fun _ m _ => ?_)))); cases (Array.getElem?_push_size.symm.trans m :)
  refine hp_bind (hp_get (hp_bind (hp_get (hp_bind (hp_lift (hp_lift (hp_lift (hp_modulo fun n => ?_))))))))
  let _ := lateAt q n; obtain ⟨gaps, Owed, runs, moved⟩ := does.runs q (modulus_of e) n
  obtain ⟨v₀, plain₀, has₀, right₀⟩ := kept.gaps
  have noted y (m : y ∈ lead.returns) g D μ (p : L.Allows g D μ) l (box : InBox l [c, 8]) : numbersOf μ y l = v₀ g y l := by
    rw [numbersOf, Number.at, has₀ y m g D μ p l box, least_word ((right₀ g p.path).1 ..)]
  have alike y (m : y ∈ returned.map (·.number) ++ lead.returns) g D μ g' D' μ' (p : L.Allows g D μ) (p' : L.Allows g' D' μ') (e : g.leaves = g'.leaves)
      l (box : InBox l [c, 8]) : numbersOf μ y l = numbersOf μ' y l := by
    obtain m | m := List.mem_append.1 m; swap; · rw [noted y m _ _ _ p l box, noted y m _ _ _ p' l box, plain₀ g g' p.path p'.path e]
    obtain ⟨y, u, rfl⟩ := List.mem_map.1 m; obtain ⟨_, a, b⟩ := (back y u).words
    rw [(b _ _ _ p).1 _ box, (b _ _ _ p').1 _ box, a g g' p.path p'.path e]
  refine hp_map (hp_mono (Mod.hp_ledSteps (q := q) (named := named) (next := ⟨⟨o.sheets.size⟩, y.all.key, 0⟩) (s := s₁.at u v)
    (k := 2 ^ 18 * masks.id) runs h ⟨modulus_of e, rfl⟩ (pending_lt f₁ :) w₁.sure.calm
    (show _ + c * _ * 4 ≤ _ by omega)
    (fun i lt => ⟨fun m => by have := spent _ m; omega, fun g => Mod.masksOn_bits h.masks (bits g) lt⟩) (fun j m => Ledger.Leafy.plainly ?_)
    fun g p => ⟨fun a m η r => by erw [Mod.rule_beside, zero g p a m η r, map_zero], fun y m i lt => ?_, ?_⟩) fun x t L₂ k empty => hp_some fun g₀ p₀ => ?_)
  · exact fun g g' p p' e => funext fun l => ite_congr rfl (fun _ => congrArg Int.cast (ite_congr rfl (fun ⟨u, box⟩ =>
      alike _ u _ _ _ _ _ _ (L.allows p) (L.allows p') e _ box) fun _ => rfl))
      fun _ => congrArg _ (congrFun (exactly_congr ((List.mem_append.1 m).elim (leafy j) (kept.held j) g g' p p' e)) l)
  · erw [Mod.gap_beside, ← ((back y m).words.choose_spec.2 _ _ _ (L.allows p.1)).2 i lt, sub_eq_zero.2 (sum_congr rfl fun j b => ?_), map_zero]
    beta_reduce; rw [if_pos (by exact ⟨List.mem_append_left _ (List.mem_map_of_mem m), .cons lt (.cons (mem_range.1 b) .nil)⟩)]
  · refine (zero_iff (moved _ _ (kept.bits g p.1)).1).2 fun δ m => ?_
    refine (congrArg _ ((does.reads δ m _ _ _ _ (fun _ _ => rfl) fun y u i a j b => ?_).trans ((right₀ g p.1).2 δ m))).trans (map_zero _)
    exact (if_pos ⟨List.mem_append_right _ u, .cons a (.cons b .nil)⟩).trans (noted y u _ _ _ (L.allows p.1) _ (.cons a (.cons b .nil)))
  obtain ⟨frame, ⟨made, post⟩, ⟨calm, follows⟩, k⟩ := k empty
  have next : x.1.out.next = ⟨⟨o.sheets.size⟩, y.all.key, 0 + (_ + D.more)⟩ := made.next.1
  obtain ⟨unseen, owed⟩ := kept.owed _ post
  have w₂ := follows.went w₁.sure calm ⟨g₀, p₀⟩
  have w₃ := went_gains w₂.sure ((f₁.state.1.back frame.1 frame.2).to_at t.unread t.opened)
  hp_step
  refine serves_add.use w₃.sure ?_
  rintro _ _ _ L₂ w₄ ⟨rfl, rfl, -, -, -, -, shape, _, m, first, -, zero, rfl, rfl, area, blank, -⟩
  cases (Array.getElem?_push_size.symm.trans m :); cases zero size
  have tables g : (L₂.mind.get "table" · g) = L.tables g := by rw [follows.get]; rfl
  have each y (m : y ∈ x.1.out.carried) : L₂.Leafy (y.words <| Θ ·) := .mono (fun g g' p p' e => by
    have := (Dy.Atom.V.good_iff.1 (made.carried y m).1.good).1.reads _ _ fun j u => exactly_congr (named := named)
      (leafy j (List.mem_append_right _ (List.mem_flatMap_of_mem (made.carried y m).2 u)) g g' p p' e)
    unfold Carried.V.words Carried.V.sum; rw [this]) follows.le
  obtain ⟨w₅, has⟩ := (w₃.trans w₄).fill (v := fun g l => newWords x.1.out (L₂.mind.get "table" · g) l) (at_modify m) (by rfl) area le_rfl blank
    (fun l box => Ledger.Settled.but fun g g' u => by
      simp only [newWords, tables, made.named]; cases e : x.1.out.carried[l[1]!]?
      · exact congrArg (fun f : Values => ((f l).valMinAbs : F)) ((unseen.mono follows.le).settled g g' u)
      exact congrArg (fun f : ℕ → ℕ → ℤ => (f l[0]! l[2]! : F)) ((each _ (List.mem_of_getElem? e)).settled g g' u))
    fun _ u => by cases m.symm.trans u; exact size.le
  generalize e₃ : L₂.think _ = L₃ at has
  have after := after_trans (after_own w₁.after L₂.own) w₂.after
  have wrote g D μ (p : L₃.Allows g D μ) {j} (lt : j < x.1.out.next.place) l (box : InBox l [c, 8]) :
      Number.at ⟨⟨o.sheets.size⟩, y.all.key, j⟩ μ l = newWords x.1.out (L.tables g) [l[0]!, j, l[1]!] := by
    obtain _ | ⟨a, _ | ⟨b, ⟨⟩⟩⟩ := box; rw [← tables]
    refine .trans ?_ (has g D μ p [_, j, _] (shape.symm ▸ show InBox _ [_, _, _] from .cons a (.cons lt (.cons b .nil))))
    simp [Number.at, Number.words.V, SecretV.at, Secret.part.V, Secret.view.V, all, Nat.div_two_mul_two_of_even all.2.2.1, digits.V]
  have last z (u : z ∈ x.1.out.rest.last D.more) : L₃.Has (Number.words.V z c) fun g l =>
      (x.1.out.unseen (L.tables g) [l[0]!, z.place, l[1]!]).valMinAbs := fun g D μ p l box => by
    obtain ⟨j, lt, rfl⟩ := List.mem_map.1 u; rw [List.mem_range] at lt
    have := wrote g D μ p (j := x.1.out.carried.length + j) (by simpa [next]) l box
    simpa [LateClaim.V.rest, next, Number.later, newWords] using! this
  have carrying z (u : z ∈ x.1.out.carried) : L₃.Carrying Θ z := by
    subst e₃
    refine ⟨fun g l => z.words (Θ g) l[0]! l[1]!, fun g g' p p' e => by simp only [each z u g g' p p' e], fun g D μ p => ?_, fun g p =>
      ⟨fun _ => wordAt_range .., right_words (made.carried z u).1 (short g (follows.le.path p) _ (made.carried z u).2 (made.carried z u).1.carried)⟩⟩
    obtain ⟨j, lt, rfl⟩ := List.getElem_of_mem u
    have : x.1.out.carried[j].number = .later ⟨⟨o.sheets.size⟩, y.all.key, 0⟩ j := by simpa [lt] using! congrArg (·[j]?) made.next.2
    exact fun l box => by simpa [newWords, lt, made.named, this, Number.later] using! wrote g D μ p (j := j) (by simp [next]; omega) l box
  hp_step; rw [show L₂.think _ = L₃ from (think_alike (by rfl)).trans e₃]; subst e₃
  refine ⟨_, _, _, rfl, ⟨w₅.sure, after_trans after w₅.after, frame_trans after w₅.after (frame_trans (after_own w₁.after _) w₂.after w₁.frame w₂.frame)
    w₅.frame, fun g D μ p u r e => ?_⟩, ⟨post, _, by exact { made with same := ⟨rfl, made.same.2⟩ }, modify_push, by simp [mul_comm], grain, masked, held, dealt,
      (sheet.2.pending (·.2 fresh)).1, new, sheet.2.key⟩,
    fun j u => ?_, carrying, ⟨_, fun g g' p p' e => congrArg (fun (f : Values) (z : Number) (l : List ℕ) => (f [l[0]!, z.place, l[1]!]).valMinAbs)
      (unseen.mono follows.le g g' p p' e),
      last, fun g p => (owed g (follows.le.path p)).imp_right (· _ fun _ _ _ _ _ _ => rfl)⟩, fun g D μ p u => ?_⟩
  · exact w₅.holds g D μ p u r (by simpa using w₁.holds g D μ { (after.allows g D μ (w₅.after.allows g D μ p).1).1 with } (follows.le.good g ⟨p.path, u⟩).2 r e)
  · exact (follows.spent j u).elim (fun m => by have := spent j m; omega) fun m => by have : _ < _ + c * _ * 4 := (mem_Ico.1 m).2; omega
  have p' : L.Allows g D μ := { (after.allows g D μ (w₅.after.allows g D μ p).1).1 with }
  refine (Mod.congruent_iff (Θ := Θ g) (returned := x.1.returned) (congrArg (·.entry) made.same.1) (fun z m i a j b => ?_)
    fun z m => ((carrying z m).words.choose_spec.2 g D μ p).2).elim fun w ⟨v, a, b, e⟩ => e.2 (k g ⟨p.path, u⟩ _ w
      ⟨(congrArg (fun n => Limbs (weightsOf n) _ _) made.named).mpr (Mod.limbs_beside ((limbs_exactly one).imp_left
        fun k i l e => (k i l e).trans (by simp [LateSum.V.read, e]; rfl))), a, b,
      (moved _ _ (kept.bits g p'.path)).2 _ _ _ _ v post ((owed g p'.path).2 _ fun z m i a j b => ?_)⟩)
  all_goals have box : InBox [i, j] [c, 8] := .cons a (.cons b .nil)
  · rw [show x.1.returned = _ from made.same.2.2.1] at m
    exact (alike z m _ _ _ _ _ _ p' (L.allows p'.path) rfl _ box).trans (if_pos ⟨m, box⟩).symm
  rw [numbersOf, Number.at, last z m g D μ p _ box]; exact least_word ((owed g p'.path).1 ..)
end Readable.Direct
