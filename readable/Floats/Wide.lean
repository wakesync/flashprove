-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- A stage with exact constraints and any lead, for soundness. -/
import Floats.Advised
import Floats.ExactTwins
import Floats.Lead
noncomputable section
namespace Readable.Direct
open Stand List
attribute [local instance] strictWalk
variable [Setting] {lo K : ℕ → Prop} {γ : Ghost} {s : Floats.V} {d : Descent.V} {w : All}
local notation "c" => cardCount
theorem wp_closing {x : LateSum.V} {lasting meanwhile r d₀ w₀ A B} (fine : x.Fine) (h : Astride r γ w₀ d₀ A d w)
    (step : ∀ w, Astride r γ w₀ d₀ A d w → Goes meanwhile d w fun _ d' w' => d'.shared = [] ∧ Astride r γ w₀ d₀ B d' w') :
    Goes (LateSum.close.V x lasting meanwhile) d w fun y d' w' => ∃ γ', γ.Later w₀ γ' w' ∧ γ'.Fine w' ∧ d₀.Near d' ∧ d'.Fine ∧ d'.shared = [] ∧
      (∀ z ∈ x.named, w'.2.s.Fixed (Number.words.V z c).key) ∧ (∀ p ∈ y.1, p.Made ∧ p.q = x.q) ∧ Ridden y.2.1 w'.2.s ∧
      (γ'.Holds w' (d'.owed γ.θ + r + riding y.2.1 γ.θ γ'.μ + x.pending y.2.2 γ.θ) → B ∧ x.Closed γ.θ γ'.μ) :=
  (wp_close fine h step).mono fun _ _ _ ⟨γ', _, a, b, e, f, g, k, l, _, m⟩ => ⟨γ', a, b, e, f, g, k, l.1, ⟨_, fun y u => ⟨_, l.2.2.1 y u⟩,
    forall_mem_map.2 fun z m => ⟨k z m, (words_picks z).2⟩⟩, fun u => m (by rwa [← add_assoc])⟩
/-- The riders are worth v in all later states. -/
def Lasting (l : List Ride) (v : F) (μ : Meanings) (s : State) : Prop :=
  Ridden l s ∧ ∀ θ ν, (∀ k, Even k → s.Fixed k → ν k = μ k) → riding l θ ν = v
theorem lasting_nil {μ s} : Lasting [] 0 μ s := ⟨⟨[], forall_mem_nil _, forall_mem_nil _⟩, fun _ _ _ => rfl⟩
section
variable {l l' : List Ride} {μ ν : Meanings} {u v : State} {named : List Dy.Atom.V} {θ : Tabs F} {y : Number}
theorem words_even : Even (Number.words.V y c).key := even_two.mul_left _
theorem at_eq (e : ν (Number.words.V y c).key = μ (Number.words.V y c).key) : y.at ν = y.at μ ∧ numbersOf ν y = numbersOf μ y := by
  unfold numbersOf; simp only [Number.at, SecretV.at, e, and_self]
theorem Ridden.later (h : Ridden l u) (k : ∀ i, Even i → u.Fixed i → v.Fixed i ∧ ν i = μ i) : Ridden l v ∧ riding l θ ν = riding l θ μ := by
  obtain ⟨_, a, b⟩ := h; replace k y m := k _ (b y m).2 (b y m).1
  refine ⟨⟨_, a, fun y m => ⟨(k y m).1, (b y m).2⟩⟩, congrArg List.sum (map_congr_left fun y m => ?_)⟩
  obtain ⟨_, f⟩ := a y m; rw [Ride.value, f.reads _ _ μ fun z m _ _ => by simp only [SecretV.at, (k z m).2]]; rfl
theorem Ridden.append (h : Ridden l u) (g : Ridden l' u) : Ridden (l ++ l') u := by
  obtain ⟨n, a, b⟩ := h; obtain ⟨n', a', b'⟩ := g
  have more {y : Ride} {m ids} (f : y.Fit m ids) (s : m ⊆ n ++ n') : y.Fit (n ++ n') ids := f.mono s (Subset.refl _)
  exact ⟨_, forall_mem_append.2 ⟨fun y m => (a y m).imp fun _ f => more f (by simp), fun y m => (a' y m).imp fun _ f => more f (by simp)⟩,
    forall_mem_append.2 ⟨b, b'⟩⟩
theorem Lasting.past {x γ'} {w' : All} (h : Lasting l x γ.μ w.2.s) (k : w.2.Past γ.μ γ.Ω ν γ' w'.2) : Lasting l x ν w'.2.s :=
  ⟨(h.1.later (θ := 0) fun _ e f => (k.keeps f).imp_right (· e)).1, fun _ _ a => h.2 _ _ fun i e f => (a i e (k.keeps f).1).trans ((k.keeps f).2 e)⟩
omit [Setting] in
theorem least_lt (x : F) : |x.valMinAbs| < 2 ^ 127 := by
  rw [Int.abs_eq_natAbs]; exact_mod_cast x.natAbs_valMinAbs_le.trans_lt (by decide)
theorem modest_up (i l) : Dy.Modest 190 (up named θ i l) := by
  unfold up exactly; split; swap; · exact .int ((least_lt _).le.trans (by norm_num))
  have := Dy.Modest.scaled (s := 190) (k := 133) (m := ∑ k ∈ .range 4, 2 ^ (64 * k) * (bitsOnly θ i (l ++ [k])).valMinAbs) (by
    have b k := abs_lt.1 (least_lt (bitsOnly θ i (l ++ [k]))); have := b 0; have := b 1; have := b 2; have := b 3
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, abs_le]; omega) (by omega)
  simpa [mul_comm, Dya.lift] using this
theorem bitwise_up {held} : Bitwise held (up named θ) := fun i _ l e => by
  simp only [up, exactly, e, bitsOnly, true_and, Nat.reduceEqDiff, false_and, if_false, Dya.lift]
  split; exacts [.inl (by simp), .inr (by simp [not_not.1 ‹_›])]
theorem lifts_ranged (h : y.Ranged μ) : ∀ card < c, ∀ k < 8, y.at μ [card, k] = numbersOf μ y [card, k] ∧ |numbersOf μ y [card, k]| ≤ 2 ^ 72 :=
  fun _ a _ b => let ⟨_, p, q, e⟩ := h _ a _ b; ⟨by simp [numbersOf], by rw [numbersOf, e, least_word ⟨p, q⟩, abs_le]; omega⟩
end
section
variable {x x₀ : LateClaim.V} {more : ℕ} (made : x.Made x₀ more)
include made
theorem made_numbers : x.numbers.map (·.2) = x.returned ++ (x.carried.map (·.number) ++ x.rest.last more) := by
  rw [made.numbers, made.next.2, range_add, map_append, map_map, Rest.last]
  congr 3; funext i; simp [LateClaim.V.rest, made.next.1, Number.later, ← add_assoc]
/-- Short integers for the closing. -/
theorem made_lifts {θ μ named} (sub : weightsOf x₀.named ⊆ weightsOf named) (limbed : Limbed named θ)
    (small : ∀ k, ∀ y ∈ x.cells[k]?, ∀ i < y.1.shape.prod, ∀ j < y.2.1.shape.prod, |x.rest.at θ k i j| ≤ y.2.2)
    (bits : ∀ t ∈ LateSum.claims.V x.toLateSum, ∀ l, Bit (θ t.1.id l)) (ranged : ∀ y ∈ x.numbers.map (·.2), y.Ranged μ) :
    let z i l := (bitsOnly (x.read θ) i l).valMinAbs
    x.Lifts θ μ z (numbersOf μ) ∧ Limbs (weightsOf x₀.named) (up named θ) (z · ·) ∧ (z 0 [·, ·, ·, 0]) = x.rest.at θ := by
  have bit i l (e : length l = 5) (b : Bit (θ i l)) : let n := (bitsOnly (x.read θ) i l).valMinAbs; θ i l = n ∧ |n| ≤ 1 := by
    obtain b | b := b <;> simp [bitsOnly, LateSum.V.read, e, b]
  refine ⟨⟨fun t m _ _ _ _ _ _ _ _ _ _ _ _ => bit _ _ rfl (bits t m _), fun y m n _ => ?_, fun y m => lifts_ranged (ranged _ (mem_map_of_mem m)),
    fun y m i u j t => ⟨(ZMod.coe_valMinAbs _).symm, small _ _ (mem_zipIdx_iff_getElem?.1 m) i u j t⟩⟩, ⟨fun i l e => ?_, fun w m n => ?_⟩, rfl⟩
  · have := limbed _ (sub (made.weights y m)) n; revert this
    split <;> simp +contextual [bitsOnly, LateSum.V.read]
  · simp [up, exactly, bitsOnly, LateSum.V.read, e, Dya.lift]
  · have := limbed _ (sub m) n; revert this
    split
    · exact fun _ => if_pos ⟨rfl, show (w.1, w.2.1, 0) ∈ _ from ‹w.2.2 = 0› ▸ sub m⟩
    · exact fun k => if_neg (k.1 ·.2)
end
theorem Astride.claim {r A w₀ masks rules named returned lead D} (h : Astride r γ w₀ d A d w) (does : Lead.V.Does lead D)
    (inputs : w.2.d.Ok → LateInputs masks rules named returned w.2.d.queries) (all μ) : let Θ := up all γ.θ
    wp (StateT.lift (StateT.lift (lateClaim.V masks rules named returned lead))) w fun x w' => Astride r γ w₀ d A d w' ∧
      KL.largePrime x.modulus ∧ D.Post x.rest ∧ ∃ x₀, x.Made x₀ D.more ∧ x₀.named = named ∧ x₀.returned = returned.map (·.number) ++ lead.returns ∧
      ∀ (z : Tabs ℤ) words, Limbs (weightsOf named) Θ (z · ·) → (∀ y ∈ x.returned, words y = numbersOf μ y) → x.Congruent z words →
        (∀ y ∈ x.carried, y.Right Θ words) → D.Owed x.rest Θ (z 0 [·, ·, ·, 0]) words → (∀ a ∈ rules, ∀ η, InRange η → a.val Θ η = 0) ∧
        (∀ y ∈ returned, y.Right Θ (numbersOf μ)) ∧ ∀ g ∈ D.gaps, g Θ (numbersOf μ) = 0 := by
  obtain ⟨γ', g⟩ := h.firm; have f := g.2.1.low
  refine wp_fromD (wp_mono (wp_ledClaim (inputs f.d.1) does (up all γ.θ) (numbersOf μ) ⟨modest_up, fun _ _ => least_lt _⟩ bitwise_up f.o) ?_)
  rintro x _ ⟨n, o, s, rfl, l, f', e, ⟨⟨post, _, made, -⟩, large⟩, k⟩
  obtain ⟨a, b, u⟩ := f.below (d' := { w.2.d with terms := n }) l l.keeps f' { f.d.1 with } rfl rfl
  exact ⟨{ h with firm := .next g (g.2.1.stepLow a rfl b (u _ _ True fun z => ⟨(e _).1 (by simpa [QueryState.V.waiting] using z), trivial⟩)) },
    large, post, _, made, rfl, rfl, k⟩
omit [Setting] in
theorem ite_apply' {m} [Monad m] {α β} {p} [Decidable p] {a b : m α} {f : α → m β} : (if p then a else b) >>= f = if p then a >>= f else b >>= f := by
  split <;> rfl
theorem ite_unit {β} {p} [Decidable p] {a : LV Unit} {b : LV β} : (if p then a >>= fun _ => b else b) = (if p then a else pure ()) >>= fun _ => b := by
  split <;> simp
theorem Goes.wp {β} {m : FV β} {P Q} (h : Goes m d w P) (g : ∀ b d' w', P b d' w' → Q b (s, d', w')) : wp (StateT.lift m : LV β) (s, d, w) Q :=
  wp_lift (wp_state.2 (wp_mono h fun _ _ => g _ _ _))
/-- A stage has led from γ to γ'. Ω has the bits behind its root A. -/
structure Crossed (lo : ℕ → Prop) (γ : Ghost) (w : All) (tables laid : List Table.V) (ref : Tabs F) (Ω : Hashes) (γ' : Ghost) (w' : All) : Prop where
  (past : w.2.Past γ.μ γ.Ω γ'.μ γ'.Ω w'.2) (roots : ∀ t ∈ w.2.b.hashed ++ laid.map Table.asHashed.V, t ∈ w'.2.b.hashed ∧ γ'.Ω.bits t = Ω.bits t)
  refs : ∀ i, lo i → γ'.ref i = ref i ∧ ((∀ t ∈ tables, t.id ≠ i) → γ'.θ i = ref i)
/-- What holds behind a stage. -/
structure Rested [Behind] (lo : ℕ → Prop) (γ : Ghost) (s : Floats.V) (d : Descent.V) (w : All) (x : Due.V) (ref : Tabs F) (Ω : Hashes) (D : Duty)
    (more : List ℕ) (y : List Copy.V × (Behind.β × Option (LateClaim.V × Cells)) × Sheet × List SecretV) (p : Floats.V × Descent.V × All)
    (γ' : Ghost) : Prop where
  (same : p.2.1.commitments = d.commitments) (rest : AtRest lo (fun i => x.stays i ∨ (d.commitments i).isSome) γ' p.1 p.2.1 p.2.2)
  (crossed : Crossed lo γ w x.closing (x.laid ++ x.held) ref Ω γ' p.2.2) (base : γ.base ⊆ γ'.base)
  (copies : y.1 = p.2.2.1.copies.filter (·.source.isSome)) (sources : ∀ k ∈ y.1, ∀ t ∈ k.source, t ∈ x.closing)
  carried : ∀ z ∈ p.1.carried, (z ∈ s.carried ∨ z.x ∈ x.named) ∧ ∀ t ∈ x.closing, t.id ∉ z.x.reads
  further : Further (more.map (·, ())) y.2.2.2
  late : ∀ z ∈ y.2.1.2, D.Post z.1.rest ∧ ∀ n ∈ z.1.rest.last D.more, p.2.2.2.s.Fixed (Number.words.V n c).key
variable [Behind] (h : AtRest lo K γ s d w) (far : Distant) {x : Due.V} {ref after named lead D more riders v r}
  (R : Refs K γ w x.closing x.laid ref) (fine : Due.V.Fine { x with held := [] } lo d w) (sub : weightsOf x.named ⊆ weightsOf named)
  (bits : ∀ Ω i, x.stays i → ∀ l, Bit (ref Ω i l)) (lasting : Lasting riders v γ.μ w.2.s)
  (returns : ∀ y ∈ Lead.V.returns lead, w.2.s.Fixed (Number.words.V y cardCount).key)
  (E : Behind.β → Meanings → State → Prop) (G : Behind.β → Tabs F → Meanings → Prop)
  (inner : ∀ γ₁ w₁ A, w.2.Past γ.μ γ.Ω γ₁.μ γ₁.Ω w₁.2 → Astride (v + r) γ₁ w₁ d A d w₁ → Goes after d w₁ fun b d' w' =>
    ∃ γ₂, γ₁.Later w₁ γ₂ w' ∧ d.Near d' ∧ E b γ₂.μ w'.2.s ∧ Astride (v + r) γ₂ w' d' (A ∧ G b γ₁.θ γ₂.μ) d' w')
include h far R fine sub bits lasting returns inner
/-- **A stage.** -/
theorem AtRest.wide [Unclassed] (does : lead.Does D) :
    wp (exactAny.V x after lead more) ({ s with riders }, d, w) fun y p => ∃ γ' Ω μ s₂, Rested lo γ s d w x (ref Ω) Ω D more y p γ' ∧
      E y.2.1.1 μ s₂ ∧ Keeps μ s₂ γ'.μ p.2.2.2.s ∧ let Θ := up named γ'.θ
      (γ'.Holds p.2.2 (p.2.1.owed γ'.θ + (r + y.2.1.2.elim 0 fun z => z.1.pending z.2 γ'.θ)) → Limbed named γ'.θ → p.1.Owes Θ γ'.μ →
        (∀ z ∈ y.2.1.2, (∀ n ∈ z.1.rest.last D.more, n.Ranged γ'.μ) ∧ D.Owed z.1.rest Θ (z.1.rest.at γ'.θ) (numbersOf γ'.μ)) →
        Back γ (d.owed γ.θ + (v + r)) w x.closing (ref Ω) γ'.θ ∧ (∀ a ∈ x.rules, a.Zero γ'.θ) ∧ (∀ a ∈ x.exact, ∀ η, InRange η → a.val Θ η = 0) ∧
        G y.2.1.1 γ'.θ μ ∧ s.Owes Θ γ.μ ∧ (y.2.1.2.isSome → (∀ n ∈ lead.returns, n.Ranged γ.μ) ∧ ∀ g ∈ D.gaps, g Θ (numbersOf γ.μ) = 0)) := by
  unfold exactAny.V
  refine wp_bind (wp_get ?_)
  simp only [partition_eq_filter_filter]; rw [← ite_apply' (m := LV)]
  generalize e : filter _ s.carried = returned; generalize e' : filter _ s.carried = carried
  have parts : returned ++ carried ~ s.carried := e ▸ e' ▸ filter_append_perm ..; clear e e'
  refine wp_then (P := fun masks p => ∃ n, p = ({ s with riders }, d, w.more w.2.d.links n) ∧ w.2.s.count ≤ n ∧ (masks = none → x.exact = [] ∧ returned = []) ∧
    ∀ m ∈ masks.toList, Masking m ∧ m.Plain ∧ m.hashed ∧ m.id ∈ Set.Ico w.2.s.count n) (wp_ite (fun u => wp_pure ⟨_, rfl, le_rfl, fun _ => by simpa using u.imp_right And.left,
      forall_mem_nil _⟩) fun _ => wp_map (wp_lift (wp_lift (wp_fromP ?_)))) ?_
  · refine wp_bind (wp_pure (wp_bind (wp_fresh fun i le => ?_))); wp_steps
    exact ⟨_, rfl, le.trans i.le_succ, nofun, forall_mem_singleton.2 ⟨⟨rfl, rfl, by simp [Table.rows.V, roundUp, ceilDiv]⟩, ⟨rfl, (· rfl |>.elim), four_pos, by simp⟩, rfl, le, i.lt_succ_self⟩⟩
  rintro masks _ ⟨n, rfl, le, none, masking⟩
  obtain ⟨h₀, l₀, k₀⟩ := h.more le h.fine.low.d.1 (Subset.refl _)
  let ref' Ω : Tabs F := fun i => if i < w.2.s.count then ref Ω i else masks.elim 0 (·.under Ω)
  have same Ω i (u : i ≺ γ.base) : ref' Ω i = ref Ω i := if_pos (u.trans_le h.fine.base)
  have apart m (u : m ∈ masks.toList) : ¬m.id ≺ γ.base := fun v => (v.trans_le h.fine.base).not_ge (masking m u).2.2.2.1
  refine wp_bind (wp_get (wp_bind (wp_lift (wp_lift (wp_pure (wp_then (wp_beginAdvised (ref := ref') (r := v + r) h₀ ⟨forall_mem_append.2
    ⟨fun t m => (R.plain t m).imp_right (.imp_left .inl), fun t m => let ⟨_, a, b, u⟩ := masking t m; ⟨a, .inr u, fun _ => b⟩⟩,
    forall_mem_append.2 ⟨R.laid, fun t m => (masking t m).2.1.paged⟩, fun Ω a => ⟨forall_mem_append.2 ⟨fun t m => ?_, fun t m => ?_⟩,
      fun i k => (same _ _ (h.low i (h.hard i k))).trans ((R.refs Ω a).2 i k)⟩⟩) ?_))))))
  · simpa only [Table.V.Refers, Table.V.Columns, Slab.entry, Table.V.slab, same _ _ (R.plain t m).2.1] using (R.refs Ω a).1 t m
  · refine (if_pos (masking t m).2.2.1).mpr ((if_neg (masking t m).2.2.2.1.not_gt).trans ?_); rw [Option.mem_toList.1 m]; rfl
  rintro ⟨stage, ripe⟩ ⟨_, d₁, w₁⟩ ⟨waiting, γ₁, rfl, rfl : d₁ = _, ⟨p₁, laid, refs⟩, f₁, begun, base, last, paged, -, kinds, back⟩
  replace p₁ := l₀.past.trans p₁
  replace refs i (u : lo i) : γ₁.ref i = ref γ₁.Ω i ∧ ((∀ t ∈ x.closing, t.id ≠ i) → γ₁.θ i = ref γ₁.Ω i) := same _ _ (h.low i u) ▸
    (refs i u).imp_right fun k a => k (forall_mem_append.2 ⟨a, fun t m e => apart t m (e ▸ h.low i u)⟩)
  have stay i (u) : γ₁.θ i = ref γ₁.Ω i := (refs i (fine.stays i u).1).2 (fine.stays i u).2
  refine wp_bind ((inner γ₁ w₁ _ p₁ ⟨.refl, h.terms, fun n q m => ?_, by rw [Descent.V.readings, h.alone]; exact .start f₁ back⟩).wp ?_)
  · have u := Option.isSome_of_mem m
    rw [stay n (.inr u), (R.refs _ fun t m => (p₁.hashed t m).2).2 n (h.weights n u)]; exact (h.served n q m).past p₁
  rintro b d₂ w₂ ⟨γ₂, l₂, near, told, I⟩
  have e₂ := l₂.same.1; have p₂ := p₁.trans l₂.low.past; let Θ := up named γ₁.θ
  set A := Back _ _ _ (_ ++ _) _ _
  let Mid (z : Option (LateClaim.V × Cells)) (p : Floats.V × Descent.V × All) := ∃ γ₃ now newest new,
    p.1 = { s with carried := now, newest, waiting, gathered := [], riders := riders ++ new } ∧ γ₂.Later w₂ γ₃ p.2.2 ∧ γ₃.Fine p.2.2 ∧
    d₂.Near p.2.1 ∧ p.2.1.Fine ∧ p.2.1.shared = [] ∧ (∀ x ∈ newest, x.Made ∧ KL.largePrime x.modulus) ∧ Ridden new p.2.2.2.s ∧
    (∀ y ∈ now, (y ∈ s.carried ∨ y.x ∈ x.named) ∧ y.Fine ∧ p.2.2.2.s.Fixed (Number.words.V y.number c).key) ∧
    (∀ y ∈ z, D.Post y.1.rest ∧ ∀ n ∈ y.1.rest.last D.more, p.2.2.2.s.Fixed (Number.words.V n c).key) ∧
    (γ₃.Holds p.2.2 (p.2.1.owed γ₁.θ + (v + r + riding new γ₁.θ γ₃.μ + z.elim 0 fun z => z.1.pending z.2 γ₁.θ)) →
      ((A ∧ G b γ₁.θ γ₂.μ) ∧ ∀ a ∈ x.rules, a.Zero γ₁.θ) ∧ ∀ μ t, Keeps γ₃.μ p.2.2.2.s μ t → Limbed named γ₁.θ → p.1.Owes Θ μ →
      (∀ y ∈ z, (∀ n ∈ y.1.rest.last D.more, n.Ranged μ) ∧ D.Owed y.1.rest Θ (y.1.rest.at γ₁.θ) (numbersOf μ)) →
      (∀ a ∈ x.exact, ∀ η, InRange η → a.val Θ η = 0) ∧ s.Owes Θ γ.μ ∧ (z.isSome → (∀ n ∈ lead.returns, n.Ranged γ.μ) ∧ ∀ g ∈ D.gaps, g Θ (numbersOf γ.μ) = 0))
  have old {γ₃ w₃ μ t y} (l : γ₂.Later w₂ γ₃ w₃) (k : Keeps γ₃.μ w₃.2.s μ t) (f : w.2.s.Fixed (Number.words.V y c).key) :=
    have u := (p₂.trans l.low.past).keeps f; And.intro u.1 (at_eq ((k _ u.1).2.trans (u.2 words_even)))
  have still {γ₃ w₃ μ t y} (l : γ₂.Later w₂ γ₃ w₃) (k : Keeps γ₃.μ w₃.2.s μ t) (m : y ∈ s.carried) (u : y.number.Ranged μ ∧ y.Right Θ (numbersOf μ)) :
      y.number.Ranged γ.μ ∧ y.Right Θ (numbersOf γ.μ) := by simpa only [Number.Ranged, Carried.V.Right, old l k (h.carried y m).2] using u
  simp only [ite_unit]
  refine wp_then (P := fun z p => if masks = .none then z = .none ∧ p = (_, d₂, w₂) else Mid z p) (wp_optionMapM (fun e => (if_pos e).mpr ⟨rfl, rfl⟩) ?_)
    fun z p k => wp_then (P := fun _ => Mid z) ?_ ?_
  · rintro m rfl
    have back y (u : y ∈ returned) := parts.subset (mem_append_left _ u)
    refine wp_bind (wp_lift (wp_lift (wp_mono (I.claim does (fun ok => fine.inputs _ _ _ (masking m (.head _)).1 (fun y u => (h.carried y (back y u)).1)
      ok.queries p₂.choose_spec.1.queries) named γ.μ) ?_)))
    rintro y w₃ ⟨I, large, post, x₀, made, its, ret, gives⟩
    refine wp_bind (wp_lift (wp_lift (wp_fromP (wp_require fun on => wp_bind ((wp_closing made.fine I fun _ J => J.descend fine.rules).wp ?_)))))
    rintro z d₄ w₄ ⟨γ₃, l₃, f₃, n₃, g₃, alone, fixed, pages, ridden, closed⟩
    have all := made_numbers made; rw [e₂] at closed gives; replace ret := made.same.2.2.1.trans ret
    replace fixed n (u : n ∈ y.carried.map (·.number) ++ y.rest.last D.more) := fixed n (mem_append_left _ (all ▸ mem_append_right _ u))
    refine wp_modifyGet ((if_neg nofun).mpr ⟨γ₃, _, _, _, rfl, l₃, f₃, n₃, g₃, alone, fun q u => (pages q u).imp_right fun e => by
      rwa [Page.V.modulus, e], ridden, forall_mem_append.2 ⟨fun q u => have u := parts.subset (mem_append_right _ u)
      ⟨.inl u, (h.carried q u).imp_right (old l₃ .refl · |>.1)⟩, fun q u => ⟨.inr (its ▸ (made.carried q u).2), (made.carried q u).1,
      fixed _ (mem_append_left _ (mem_map_of_mem u))⟩⟩, by rintro _ ⟨⟩; exact ⟨post, fun n u => fixed n (mem_append_right _ u)⟩, fun H => ?_⟩)
    obtain ⟨B, ranged, closed⟩ := closed (by simpa only [add_assoc, Option.elim] using H)
    refine ⟨B, fun μ t k limbed owes late => ?_⟩
    obtain ⟨kept, owes⟩ := forall_mem_append.1 owes; obtain ⟨short, owed⟩ := late _ rfl
    have was n (u : n ∈ y.returned) : w.2.s.Fixed (Number.words.V n c).key := (mem_append.1 (ret ▸ u)).elim
      (fun u => let ⟨q, u, e⟩ := mem_map.1 u; e ▸ (h.carried q (back q u)).2) (returns n)
    replace ranged n (u : n ∈ y.returned) : n.Ranged γ.μ ∧ n.Ranged μ := by simpa only [Number.Ranged, old l₃ .refl (was n u), old l₃ k (was n u), and_self] using ranged n u
    have bit q (u : q ∈ LateSum.claims.V y.toLateSum) : ∀ l, Bit (γ₁.θ q.1.id l) := by
      refine (of_decide_eq_true (all_eq_true.1 on q u)).elim (fun v => stay _ (.inl v) ▸ bits _ _ v) fun v => ?_
      obtain ⟨t, u, e⟩ : ∃ t ∈ x.closing ++ [m] ++ w.1.copies.map (·.pieces), t.id = q.1.id := by
        have := @fine.copies q.1.id; simp only [mem_append, mem_cons, mem_map] at this v ⊢; clear * - this v; grind
      exact e ▸ (B.1.1.clean t u).2
    obtain ⟨lifts, limbs, cells⟩ := made_lifts made (μ := μ) (its ▸ sub) limbed (does.small _ post _) bit
      (all ▸ forall_mem_append.2 ⟨fun n u => (ranged n u).2, forall_mem_append.2 ⟨forall_mem_map.2 fun q u => (owes q u).1, short⟩⟩)
    have fix q (u : q ∈ y.numbers) := (at_eq (k _ ((mem_append.1 (all ▸ mem_map_of_mem u)).elim (fun v => (old l₃ k (was _ v)).1) (fixed q.2))).2).1
    obtain ⟨a, right, gaps⟩ := gives _ _ (its ▸ limbs) (fun n u => (old l₃ k (was n u)).2.2)
      (closed _ _ { lifts with numbers q u := fix q u ▸ lifts.numbers q u }) (fun q u => (owes q u).2) (cells ▸ owed)
    exact ⟨a, fun q u => (mem_append.1 (parts.symm.subset u)).elim (fun v => ⟨(ranged _ (ret ▸ mem_append_left _ (mem_map_of_mem v))).1, right q v⟩)
      fun v => still l₃ k u (kept q v), fun _ => ⟨fun n u => (ranged n (ret ▸ mem_append_right _ u)).1, gaps⟩⟩
  · cases masks; swap; · exact wp_pure ((if_neg nofun).mp k)
    obtain ⟨rfl, rfl⟩ := (if_pos rfl).mp k; obtain ⟨a, rfl⟩ := none rfl
    refine (I.descend fine.rules).wp fun _ _ _ ⟨alone, n₃, g₃, _, γ₃, l₃, f₃, u, _⟩ => ⟨γ₃, _, _, [], by rw [append_nil], l₃, f₃, n₃, g₃, alone,
      forall_mem_nil _, lasting_nil (μ := 0).1, fun q u => ⟨.inl u, (h.carried q u).imp_right (old l₃ .refl · |>.1)⟩, nofun, fun H => ⟨e₂ ▸ u (by simpa [riding, e₂] using H),
      fun μ t k _ owes _ => ⟨a ▸ forall_mem_nil _, fun q u => still l₃ k u (owes q u), nofun⟩⟩⟩
  rintro _ ⟨_, d₃, w₃⟩ ⟨γ₃, now, newest, new, rfl, l₃, f₃, n₃, g₃, alone, pages, ridden, known, late, gives⟩
  have l := l₂.trans l₃; have com := (near_same (near.trans n₃)).1; dsimp only at *
  have serves : Provided γ₃ d₃ w₃ := fun n q m => l₃.same.1 ▸ (I.serving n q ((near_same n₃).1 ▸ m)).past l₃.low.past
  refine wp_bind (wp_lift (wp_get (wp_bind (wp_get (wp_bind (wp_lift (wp_lift (wp_fromP (wp_require fun ends => wp_then (wp_forM
    (fun _ p => ∃ w₄, p = (_, d₃, w₄) ∧ Astride _ γ₃ w₃ d₃ _ d₃ w₄) ⟨_, rfl, .refl, g₃, serves, by
      rw [Descent.V.readings, alone]; exact .start f₃ fun u => gives (by simpa only [l.same.1] using u)⟩ ?_) ?_)))))))))
  · rintro _ _ _ _ - ⟨_, rfl, J⟩; exact J.close.wp fun _ _ _ q => ⟨_, q.1 ▸ rfl, q.2⟩
  rintro _ _ ⟨w₄, rfl, -, -, -, γ₄, l₄, f₄, gives, -⟩
  obtain ⟨-, off, reads⟩ := of_decide_eq_true ends
  have l' := l.trans l₄; obtain ⟨e₄, r₄, b₄, -⟩ := l'.same; have lasts := lasting.past (p₁.trans l'.low.past)
  have low i (u : lo i) : i ≺ γ₄.base := b₄ ▸ base (.inl (h.low i u))
  replace ridden := ridden.later (θ := γ₁.θ) fun i _ => l₄.low.keeps i
  replace serves := serves.later l₄
  refine wp_then (wp_endAdvised (r := d₃.owed γ₁.θ + (r + z.elim 0 fun z => z.1.pending z.2 γ₁.θ)) far f₄ (begun.later f₁ l') last
    { paged.later l'.low e₄ b₄ with newest := pages } serves (fun i u => low i (fine.stays i (.inl u)).1) (lasts.1.append ridden.1)) ?_
  rintro y ⟨_, d₅, w₅⟩ ⟨_, _, _, γ₅, rfl, rfl : d₅ = _, l₅, ⟨e₅, r₅, b₅⟩, f₅, between, paged, rows, before, is, further, pays⟩
  have k := l₄.low.trans l₅; have L := l'.low.trans l₅; replace e₅ := e₅.trans e₄
  refine wp_pure ⟨γ₅, γ₁.Ω, _, _, ⟨com, ⟨f₅, between, paged, rfl, b₅ ▸ low, fun i u => (fine.stays i u).1, g₃, alone, fun n q m => ?_, fun _ u => .inr (com ▸ u),
    fun t a f b i u => ?_, fun i b z m => (rows i (b₅ ▸ b) z m).imp_left .inl, fun q u => (known q u).2.imp_right (k.keeps _ · |>.1)⟩, ?_,
    fun i u => b₅ ▸ b₄ ▸ base (.inl u), is, fun q u t its => ?_, fun q u => ⟨(known q u).1, fun t m a => ?_⟩, by simpa [Further] using further,
    fun q u => (late q u).imp_right fun a n m => (k.keeps _ (a n m)).1⟩, told, (l₃.low.trans k).keeps, ?_⟩
  · exact e₅ ▸ e₄ ▸ (serves n q m).past l₅.past
  · exact com ▸ (of_decide_eq_true (all_eq_true.1 (all_eq_true.1 (all_eq_true.1 reads t a) f b) i u)).2
  · refine ⟨p₁.trans L.past, fun t m => L.past.hashed t ?_, by rw [e₅, r₅, r₄]; exact refs⟩
    exact forall_mem_append.2 ⟨fun t m => (p₁.hashed t m).1, forall_mem_map.2 fun t m => laid t ((mem_append.1 m).elim (mem_append_left _ <| mem_append_left _ ·) (mem_append_right _))⟩ t m
  · obtain ⟨-, O, -, -, -, eq, -⟩ := between.copies q (mem_of_mem_filter (is ▸ u))
    obtain ⟨a, m, rfl⟩ := mem_map.1 (before ▸ O.source_mem its); have free := (O.own _ its).2.1
    exact (mem_append.1 ((kinds a m).resolve_right (by simp [free]))).resolve_right fun m => by simp [(masking _ m).2.2.1] at free
  · exact of_decide_eq_true (all_eq_true.1 (all_eq_true.1 off q u) _ (Dy.toP_reads ▸ a)) (by simp only [mem_append]; exact .inr (.inl (mem_map_of_mem m)))
  rw [e₅]; intro H limbed owes last
  obtain ⟨⟨⟨B, g⟩, zero⟩, rest⟩ := gives (by
    convert pays H using 1; rw [l.same.1, e₄, ← ridden.2, ← lasts.2 γ₁.θ _ fun _ _ _ => rfl]; simp only [riding, map_append, sum_append]; clear * -; abel)
  obtain ⟨a, rest⟩ := rest _ _ k.keeps limbed owes last
  exact ⟨⟨fun t m => B.clean t ((mem_append.1 m).elim (mem_append_left _ <| mem_append_left _ ·) (mem_append_right _)), fun t m u => (B.hashed t (mem_append_left _ m) u).trans (same _ _ (R.plain t m).2.1),
    fun u => k₀ _ (B.holds u)⟩, zero, a, g, rest⟩
end Readable.Direct
