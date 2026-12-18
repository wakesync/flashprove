-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The late claim, from its constraints down to the sum that the closing takes. -/
import Modular.Lead
set_option linter.unusedSectionVars false
noncomputable section
namespace Readable.Direct.Mod
open Finset
variable [Setting] [Walk] {J J' : List F → Order} {lucky : Prop} {d : Descent.V} {w : W} {masks : Table.V} {pool : SecretV}
local notation "c" => Setting.parameters.cards
/-- Steps that only a late claim has. -/
structure Ending (J : List F → Order) (Done : W → Rider → Prop) (masks : Table.V) (pool : SecretV) : Prop where
  work : ∀ {G K w r n}, J G K w r → go (fromP (V.newWork n)) w fun _ w' => J G K w' r
  draws : ∀ {G K w} {r : Rider}, J G K w r → go (fromD closeLateDraws.V) w fun _ w' => ∃ l : List F, J (l.foldl gained G) K w' fun θ => l.prod * r θ
  gather : ∀ {G K w r}, J G K w r → go (fromP V.gatherAges) w fun _ w' => J G K w' r
  since : ∀ G, Since (J G) G
  known : ∀ {G K w} {r : Rider}, J G K w r → go (fromP V.takeKnown) w fun y w' => Done w' fun θ => r θ + y []
  tables : ∀ {G w} {d : Descent.V} {r : Rider}, d.Fine → J G d.readings w r → go (claimsOnTables.V masks pool d.shared.reverse) w fun T w' =>
    OnTables T ∧ J G d.readings w' fun θ => r θ + onTables T θ
/-- A coin and a vector take δ into the claim. -/
def Batches (I I' : Order) (lucky : Prop) (δ : ℕ → Rider) : Prop := ∀ {N : Type} (a : N → ℕ → F) w r {K}, I K w r →
  go (fromP (V.coins 1 (degreeRisk 1))) w fun k w₁ => go (fromP (V.coins c (degreeRisk 1))) w₁ fun v w' =>
    I' K w' (fun θ => r θ + k.val 0 * ∑ i ∈ range c, v i * δ i θ) ∧ k.size = 1 ∧
    (lucky → (∀ j, ∑ i ∈ range c, v i * a j i = 0) → ∀ j, ∀ i < c, a j i = 0)
def gap (y : Readable.Carried.V) (card : ℕ) : Rider := fun θ => sumOf y θ card - numberOf (kept θ y.number) card
theorem goes_join {I I' : Order} {y : Readable.Carried.V} {T : Target} {r : Rider} {l'} (Φ : Floor I' l') (f : y.Fine) (B : Batches I I' lucky (gap y))
    (track : lucky → T.rule.Sound ∧ Tracks T d) (s : StandsOn I d w r) : Goes (Carried.join.V (.of y)) d w fun u d' w' =>
      d.Near d' ∧ (lucky → Tracks T d') ∧ StandsOn I' d' w' fun θ => r θ + ∑ i ∈ range c, u i * numberOf (kept θ y.number) i := by
  obtain ⟨keys, x, next⟩ := Tracks.step track
  have g := f.good.toM; have nd := f.good.fine.nodup
  have bare {A} (h : A ⊆ y.x.axes) : Unmasked A := fun v m => (f.good.fine.axes v (h m)).2
  obtain ⟨v₀, tl, ax⟩ := List.exists_cons_of_ne_nil f.card.1
  have sz : v₀.size = c := by simpa [ax] using f.card.2
  unfold Carried.join.V vectorOn.V newDraw.V; simp only [Carried.V.of, Dy.toM_axes, ax, List.take_succ_cons, List.take_zero, Prod.map, id]
  refine .bind (.lift (Walk.mono (B (fun j i => x j [i]) w _ s.2.2) fun k w q => .bind (.liftPure (.bind (.lift (Walk.mono q ?_))))))
  rintro v w ⟨i, one, luck⟩
  replace i : StandsOn I' d w _ := ⟨s.1, trivial, same_rider i fun _ => add_right_comm ..⟩
  refine .bind (Φ.make (makes_known (bare (by simp [ax]))) i fun a₁ w ⟨g₁, e₁, k₁, _, bald⟩ i => .bind (Φ.make (makes_known (A := []) nofun) i
    fun a₂ w ⟨g₂, e₂, k₂, _⟩ i => .bind (Φ.make (makes_known (bare f.a.1.subset)) i fun a₃ w ⟨g₃, e₃, k₃, _⟩ i =>
    .bind (Φ.make (makes_known (bare f.b.1.subset)) i fun a₄ w ⟨g₄, e₄, k₄, _⟩ i => ?_))))
  refine (adds_addTerms Φ (List.forall_mem_singleton.2 ?_) _ _ (fun θ => r θ + ∑ i ∈ range c, -(k.val 0 * v i) * numberOf (kept θ y.number) i)
    (i.congr fun θ => ?_)).then ?_
  · have all : ∀ a ∈ [y.x.toM, a₂, a₁, a₃, a₄], a.Good := by simp [*]
    exact ⟨⟨.one, List.forall_mem_map.2 fun a m => ⟨rfl, fun v k => ((all a m).fine.axes v k).2⟩⟩, List.forall_mem_map.2 all⟩
  · have sub := f.a.1.subset; have sub' := f.b.1.subset
    beta_reduce; rw [owed_cons, owed_nil, add_zero, val_eq_sumOn (A := v₀ :: tl) .zero (.filter _ (ax ▸ nd)) fun u _ => ?_, sumOn, sz, add_assoc, ← sum_add_distrib, mul_sum]
    · refine congrArg _ (sum_congr rfl fun i _ => ?_)
      rw [gap, sumOf, cardSum, ax, ← mul_assoc, mul_sub, ← sumOn_smul, sub_eq_neg_add, neg_mul]
      refine congrArg _ (sumOn_congr' fun ξ _ e => ?_)
      have := e v₀ (List.nodup_cons.1 (ax ▸ nd)).1
      simp [prodVal_eq, val_known k₁, val_known k₂, val_known k₃, val_known k₄, e₁, e₂, e₃, e₄, ax, this, flat.V, digits.V, sizes, LeafV.of, CoinV.entry, one]
      ring
    · rw [ax] at sub sub'; replace sub := @sub u; replace sub' := @sub' u
      simp only [mem_varsV, List.map_cons, List.map_nil, List.exists_mem_cons_iff, e₁, e₂, e₃, e₄, Dy.toM_axes, ax]; clear * - sub sub'; simp at *; tauto
  rintro _ _ w ⟨⟨_, _, _, _, rfl⟩, s⟩; goesM
  refine ⟨⟨_, _, _, _, rfl⟩, next (fun q => if q = (0, c, 0) then some v else none) _ ⟨[{ a₁ with origin := (d.sources, 0, 0) }], rfl, by simp, ?_⟩
    fun l => shows_one f.cards (luck l), { s.1 with vectors := fun z m => ?_ }, s.2⟩
  · simp only [List.mem_singleton, forall_eq, e₁, true_and, sizes, List.map_cons, List.map_nil, sz]
    rintro _ ⟨⟩; exact ⟨_, if_pos rfl, fun θ j _ => (congrFun (val_known (by exact k₁)) _).trans (by simp [flat.V, digits.V, sizes])⟩
  · obtain m | rfl := Array.mem_push.1 m; exacts [s.1.vectors z m, ⟨g₁.marked, _, k₁, (· bald |>.elim)⟩]
theorem makes_mapM {α β} {l : List α} {f : α → V β} {R} (h : ∀ a ∈ l, Makes (f a) (R a)) : Makes (l.mapM f) (List.Forall₂ R l) := by
  induction l with
  | nil => exact .pure .nil
  | cons a l ih => rw [List.mapM_cons]; exact (h a (.head _)).bind fun _ p => (ih fun x m => h x (.tail _ m)).bind fun _ q => .pure (.cons p q)
theorem since_gained {G l : List F} {n} (h : n ≤ G.length) : (l.foldl gained G)[n]?.getD 1 = l.prod * G[n]?.getD 1 := by
  induction l generalizing G with
  | nil => simp
  | cons a l ih =>
    rw [List.foldl_cons, ih (by simp [gained]; omega), List.prod_cons, mul_comm a, mul_assoc]
    obtain h | rfl := h.lt_or_eq <;> simp [gained, *]
variable {rules : List Dy.Tensor.V} {named : List Dy.Atom.V} {returned : List Readable.Carried.V} {q : Direct.LeafV} {next : Number} {n : ℕ} {θ : Tabs F}
/-- Why the state passes from J to J': a constraint fails, or a number is wrong. -/
structure Fall (R : List ℕ) (J J' : List F → Order) (lucky : Prop) (rules : List Tensor.V) (returned : List Readable.Carried.V) (gaps : List Rider)
    (n : ℕ) (θ : Tabs F) : Prop where
  (early : lucky ∨ J = J' → Turn R J J' lucky rules n θ) (late : Turn R J' J' False rules n θ) (floor : Floor (J []) lucky)
  back : ∀ y ∈ returned, Batches (J []) (J []) lucky (gap y) ∧ Batches (J' []) (J' []) False (gap y)
  led : ∀ δ ∈ gaps, Joins (J []) (J []) δ ∧ Joins (J' []) (J' []) δ
  why : (lucky ∨ J = J') ∨ (∃ y ∈ returned, Batches (J []) (J' []) False (gap y)) ∨ ∃ δ ∈ gaps, Joins (J []) (J' []) δ
/-- The returned numbers under their weights. -/
def onKept (l : List (Number × (ℕ → F))) : Rider := fun θ => (l.map fun y => ∑ i ∈ range c, y.2 i * numberOf (kept θ y.1) i).sum
variable {lead : FV Taking} {returns : List Number} {held : List ℕ} {D : Duty}
theorem Fall.descend {R rules} (h : Fall R J J' lucky rules returned D.gaps n θ) (runs : Runs returns D lead held) (reads : held ⊆ R)
    (S : ∀ G, Since (J G) G ∧ Since (J' G) G) (back : ∀ y ∈ returned, y.Fine) (blank : d.Aged R [] ∧ d.matrices = [] ∧ d.vectors = #[])
    (s : StandsOn (J []) d w 0) : Goes ((returned.map .of).mapM Carried.join.V) d w fun us d w => us.length = returned.length ∧
      Goes lead d w fun take d w => ∃ E, Takes returns D take E ∧
      Goes (followChosen.V rules [] pure) d w fun _ d' w' => Lately R (riding J' E) (onKept ((returned.map (·.number)).zip us)) d' w' := by
  let T : Target := ⟨rules[n]!, [2 ^ 40 + Setting.number, n], θ⟩
  rw [List.mapM_map]
  refine (Goes.mapM (fun done us d' w' => (us.length = done.length ∧ d.Near d') ∧ let r := onKept ((done.map (·.number)).zip us)
    StandsOn (J' []) d' w' r ∨ StandsOn (J []) d' w' r ∧ (lucky → Tracks T d') ∧ (lucky ∨ ∀ y ∈ done, ¬Batches (J []) (J' []) False (gap y)))
    ⟨⟨rfl, .refl⟩, .inr ⟨s, fun l => (h.early (.inl l)).start blank.2.2 l, .inr (by simp)⟩⟩ ?_).mono ?_
  · rintro done y rest us d₁ w e ⟨⟨len, near⟩, s⟩
    have m : y ∈ returned := by simp [e]
    have more {I u d w} (s : StandsOn I d w fun θ => onKept ((done.map (·.number)).zip us) θ + ∑ i ∈ range c, u i * numberOf (kept θ y.number) i) :
        StandsOn I d w (onKept (((done ++ [y]).map (·.number)).zip (us ++ [u]))) := s.congr fun _ => by simp [onKept, List.zip_append, len]
    obtain s | ⟨s, track, none⟩ := s
    · exact (goes_join (T := T) (h.late.Φ.floor _) (back y m) (h.back y m).2 nofun s).mono fun _ _ _ q => ⟨⟨by simp [len], near.trans q.1⟩, .inl (more q.2.2)⟩
    by_cases t : Batches (J []) (J' []) False (gap y)
    · exact (goes_join (T := T) (h.late.Φ.floor _) (back y m) t nofun s).mono fun _ _ _ q => ⟨⟨by simp [len], near.trans q.1⟩, .inl (more q.2.2)⟩
    · exact (goes_join h.floor (back y m) (h.back y m).1 (fun l => ⟨(h.early (.inl l)).sound l, track l⟩) s).mono fun _ _ _ q =>
        ⟨⟨by simp [len], near.trans q.1⟩, .inr ⟨more q.2.2, q.2.1, none.imp_right fun k => List.forall_mem_append.2 ⟨k, by simpa⟩⟩⟩
  rintro us d' w ⟨⟨len, near⟩, s⟩
  obtain ⟨_, _, _, _, near⟩ := near; have none : d'.matrices = [] := (congrArg (·.matrices) near).trans blank.2.1
  have led {I J₁ l l' r} (Φ : Floor I l) (t : Turn R J₁ J' l' rules n θ) (S) (p) (track : l' → Tracks T d') (s : StandsOn I d' w r) :=
    (runs R I J₁ l l' _ w r reads Φ t.Φ S p ⟨congrArg (·.gains) near ▸ blank.1.1, by simp [none], (congrArg (·.reads) near).trans blank.1.3⟩ none s).mono fun take d₁ _ ⟨e, G, E, le, old, s, k⟩ => Exists.intro
      (p := fun E => Takes returns D take E ∧ Goes _ _ _ fun _ d' w' => Lately R (riding J' E) r d' w') E ⟨k, t.riding.descend
      (by simpa only [Tracks, e] using track) ⟨G, old, s.1, trivial, le, same_rider s.2.2 fun _ => by simp; ring⟩⟩
  refine ⟨len, s.elim (led (h.late.Φ.floor _) h.late (S · |>.2) ⟨fun δ m => ⟨(h.led δ m).2, (h.led δ m).2⟩, .inl rfl⟩ nofun) fun ⟨s, track, no⟩ => ?_⟩
  by_cases e : lucky ∨ J = J'; · exact led h.floor (h.early e) (S · |>.1) ⟨fun δ m => ⟨(h.led δ m).1, (h.led δ m).1⟩, .inl rfl⟩ track s
  exact led h.floor h.late (S · |>.2) ⟨h.led, .inr ((h.why.resolve_left e).resolve_left fun ⟨y, m, k⟩ => e (.inl (no.resolve_right (· y m k))))⟩ nofun s
def OnNumber (g : F) (y : Number × (ℕ → F)) (a : LeafV × Number) : Prop := a.2 = y.1 ∧ a.1.Residue ∧ ∀ words : Values,
  ∑ i ∈ range c, ∑ k ∈ range 8, (a.1.held.res (8 * i + k) : F) * words [i, k] = ∑ i ∈ range c, g * y.2 i * numberOf words i
/-- The claim ahead of the matrices. -/
theorem from_start {g T N} {us : List _} (modulus : q.Modulus ∧ q.entry = Setting.modulus) (t : OnTables T) (len : us.length = returned.length)
    (on : List.Forall₂ (OnNumber g) ((returned.map (·.number)).zip us) N) : let x₀ := LateClaim.V.start q next named returned returns held
    let x : LateClaim.V := { x₀ with numbers := N, tables := T, carried := [] }; let back := returned.map (·.number)
    LateClaim.V.From { x with returned := back } { x₀.out with returned := back } ∧ ∀ θ z words, Limbs (weightsOf named) θ z →
      (∀ y ∈ returned, words y.number = kept θ y.number) → x.worth z words = onTables T θ + g * onKept ((returned.map (·.number)).zip us) θ := by
  have under {x : LeafV} (h : x.Residue) : x.held.Under (KL.oddPart (q [0])) := by rw [modulus.2]; exact h.under
  refine ⟨⟨⟨⟨modulus.1, ⟨under (residue_define _), rfl⟩, nofun, ?_, nofun, ?_⟩, ⟨rfl, rfl, rfl, rfl⟩, rfl, nofun, nofun, ?_, rfl, rfl⟩, modulus.2⟩,
    fun θ z words lim old => ?_⟩
  · simp only [LateSum.claims.V, LateClaim.V.out, LateSum.V.out, List.forall_mem_flatMap, List.forall_mem_map, Prod.map]
    exact fun g m y k => have := t g m y k; ⟨under this.2.1, under this.1, this.2.2.2, by simp [LeafV.held, this.2.2.1, mul_comm]⟩
  · exact List.forall_mem_map.2 fun a m => let ⟨_, _, k⟩ := forall₂_right_mem on m; under k.2.1
  · refine .trans ?_ ((List.map_fst_zip (l₁ := returned.map (·.number)) (l₂ := us) (by simp [len])).trans (List.append_nil _).symm)
    simp only [LateClaim.V.out, LateSum.V.out, List.map_map]
    rw [← List.forall₂_eq_eq_eq, List.forall₂_map_left_iff, List.forall₂_map_right_iff]; exact on.flip.imp fun _ _ => (·.1)
  have : ∀ y ∈ (returned.map (·.number)).zip us, words y.1 = kept θ y.1 := fun y m =>
    let ⟨_, k, e⟩ := List.mem_map.1 (List.of_mem_zip m).1; e ▸ old _ k
  rw [worth_tables t lim.1]
  simp only [LateClaim.V.worth, LateSum.V.terms, LateSum.V.onCells, List.zipIdx_nil, add_zero, LateSum.claims.V, LateClaim.V.out, LateSum.V.out, LateClaim.V.start, onKept, List.map_nil,
    List.flatMap_nil, List.sum_nil, zero_add, List.map_map, add_right_inj]
  generalize List.zip .. = l at on this
  induction on with
  | nil => simp
  | cons k _ ih => rw [List.forall_mem_cons] at this; simp only [List.map_cons, List.sum_cons, ih this.2]; simp [k.2.2, k.1, this.1, mul_add, mul_sum, mul_assoc]
theorem zip_returns {α} {us : List α} (len : us.length = returned.length) :
    (returned.map (·.number) ++ returns).zip us = (returned.map (·.number)).zip us := by
  rw [← us.append_nil, List.zip_append (by simp [len])]; simp
theorem aged_since {G l : List F} {E θ} (h : ∀ e ∈ E, e.1 ≤ G.length) : aged (l.foldl gained G) E θ = l.prod * aged G E θ := by
  rw [aged, aged, ← List.sum_map_mul_left, List.map_congr_left fun e m => by rw [since_gained (h e m), mul_assoc]]
/-- z and words have the tables, cells and numbers. -/
def LateClaim.V.Reads (x : LateClaim.V) (D : Duty) (θ z : Tabs F) (words : Number → Values) : Prop := Limbs (weightsOf x.named) θ z ∧
  (∀ y ∈ x.returned, words y = kept θ y) ∧ x.Carries θ words ∧ D.Owed x.out.rest θ (z 0 [·, ·, ·, 0]) words
theorem goes_descendLate {R Done Done'} (runs : Runs returns D lead held) (sub : held ⊆ R)
    (h : Fall R J J' lucky (rules.map (·.toM)) returned D.gaps n θ) (E : Ending J Done masks pool)
    (E' : Ending J' Done' masks pool)
    (good : ∀ a ∈ named, a.Good) (back : ∀ y ∈ returned, y.Fine) (modulus : q.Modulus ∧ q.entry = Setting.modulus)
    (blank : d.Fine ∧ Descent.empty.V d ∧ d.gains = [] ∧ d.shared = [] ∧ d.vectors = #[] ∧ d.reads = some R) (s : J [] [] w 0) :
    let x₀ := LateClaim.V.start q next named returned returns held
    Goes (descendLate.V masks pool rules x₀ lead) d w fun x d' w' => Descent.empty.V d' → (x.out.Made x₀.out D.more ∧ D.Post x.out.rest) ∧
      ∃ v, Done' w' v ∧ ∀ θ z words, x.Reads D θ z words → x.worth z words - x.out.phi.res 0 = v θ := by
  obtain ⟨fine, empty, gains, shared, vectors, reads⟩ := blank
  have none {d} (e : Descent.empty.V d) : (∀ θ, d.owed θ = 0) ∧ d.matrices = [] := by
    simp only [Descent.empty.V, decide_eq_true_eq, List.isEmpty_iff] at e; simp [Descent.V.owed, e]
  unfold descendLate.V; dsimp only [LateClaim.V.start]
  refine .bind (.liftPure (.bind (.lift (Walk.mono (E.work s) fun _ w s => (h.descend runs sub (fun G => ⟨E.since G, E'.since G⟩) back ⟨⟨gains ▸ .nil, by simp [none empty], reads⟩, (none empty).2, vectors⟩
    ⟨fine, trivial, by simpa [Descent.V.readings, shared, none empty] using show J [] [] w fun _ => 0 from s⟩).then fun us d w ⟨len, k⟩ => k.then fun take d w ⟨X, takes, k⟩ => k.then ?_))))
  rintro _ d w ⟨G, old, s⟩; rw [zip_returns len]
  refine .bind (.lift (Walk.mono (E'.draws s.2.2.2) fun _ w ⟨l, i⟩ => .bind (.lift (Walk.mono (E'.gather i) fun _ w i => .bind (.lift (Walk.mono (E'.since _ i) ?_))))))
  rintro _ w ⟨rfl, i⟩; have Φ := h.late.Φ.floor (l.foldl gained G)
  refine .bind (.lift (Walk.mono (Φ.quiet (makes_mapM (R := OnNumber _) fun y _ => makes_onNumber.bind fun a q => .pure ⟨rfl, q⟩) i) fun N w ⟨on, i⟩ =>
    .bind (.get (.bind (.lift (Walk.mono (E'.tables s.1 i) fun T w ⟨t, i⟩ => .bind (.modifyGet (.bind ?_))))))))
  obtain ⟨f₀, val₀⟩ := from_start (next := next) (named := named) (returns := returns) (held := held) modulus t len on
  refine (takes _ _ _ _ _ _ _ { d with matrices := [] } w (fun θ => _ - d.owed θ) Φ (E'.since _) good (old.matrices · · |>.1) f₀ ⟨rfl, rfl, rfl, rfl, rfl⟩
    ⟨{ s.1 with }, trivial, same_rider i fun _ => (sub_add_cancel ..).symm⟩).mono ?_
  rintro x _ w ⟨rfl, u, f, post, val⟩
  refine .bind (.lift (Walk.mono (E'.known u.2.2) fun y w done => .bind (.liftPure (.pure fun e => ⟨⟨{ f.1 with fine := { f.1.fine with phi := ⟨?_, rfl⟩ } }, post⟩,
    _, done, fun θ z words ⟨lim, o, k, owed⟩ => ?_⟩))))
  · exact fun l => ((residue_define _).under l).trans_eq (congrArg (fun u : Direct.Values => KL.oddPart (u [0])) f.2.symm)
  have z₀ : d.owed θ = 0 := (none e).1 θ
  dsimp only at lim o; rw [show x.named = named from f.1.named] at lim; rw [show x.returned = _ ++ _ from f.1.same.2.2.1, List.forall_mem_append, List.forall_mem_map] at o
  erw [val θ z words lim o.2 k owed, val₀ θ z words lim o.1, (residue_define ⟨[], _⟩).res (l := []) .nil, number_at, (none e).1 θ,
    aged_since (List.forall_mem_append.2 ⟨List.forall_mem_map.2 (old.matrices · · |>.2), s.2.2.1⟩)]
  simp [z₀, Descent.V.aged, aged, since_gained (Nat.zero_le _), Function.comp_def]; ring
end Readable.Direct.Mod
