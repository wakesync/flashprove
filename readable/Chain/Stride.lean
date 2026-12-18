-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The stages of long requests, for the honest prover. -/
import Chain.Late
import Chain.ToldHonest
import Chain.PrimeHonest
import Chain.RunHonest
import Floats.HonestRun
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical
attribute [-instance] Readable.Direct.decoded
namespace Readable.Direct
open List
variable [Setting] [Unclassed] [M : Readable.Far] {A : Aim} {a b : Spot'} {g : Aside} {lo : ℕ → Prop} {named : List Dy.Atom.V} {s : Floats.V} {d : Descent.V} {ρ : Hid → F}
theorem whole_lt {y} (h : a.Copied g y) : y.whole.id < a.s.count := by obtain ⟨_, _, e, _⟩ := h.of.pieces; simpa [e] using h.right.2.1
theorem Spot'.Right.far {t} (h : a.Right t) (k : a.Far b) : b.Right t := ⟨h.1, h.2.1.trans_le k.count, fun z p =>
  have e := k.tables _ h.2.1 z; (h.2.2 z (k.grown.le.path p)).imp (e ▸ id) (Dy.clean_congr · e)⟩
theorem _root_.Readable.Due.V.Kept.far {x : Due.V} {lo' : ℕ → Prop} (h : x.Kept lo named a) (k : a.Far b) (low : ∀ i, lo i → lo' i ∧ i < a.s.count) (none : x.rules = [])
    (good : (∀ t ∈ x.exact, t.Good) ∧ ∀ y : Dy.Atom.V, y ∈ x.named → y.Good) : x.Kept lo' named b := have p := @k.grown.le.path
  ⟨fun t m => (h.closing t m).imp (·.far k) (·.far k), fun t m => (h.laid t m).imp_right (·.trans_le k.count), fun i m => (h.copies i m).far k, h.weights,
    by simp [none], fun t m => let ⟨u, v⟩ := h.exact t m; ⟨fun i j => (u i j).far k, fun z q η r =>
      ((good.1 t m).val_reads fun i j => k.up (u i j).1 z).trans (v z (p q) η r)⟩, fun y m => let ⟨u, v⟩ := h.atoms y m; ⟨fun i j => (low i (u i j)).1,
      fun c z q => by simpa only [Dy.Atom.V.Short, (good.2 y m).fine.reads _ _ fun i j => k.up (low i (u i j)).2 z] using v c z (p q)⟩,
    fun w m => (low _ (h.sized.1 w m)).1, fun z q w m => by simpa only [k.tables _ (low _ (h.sized.1 w m)).2] using h.sized.2 z (p q) w m⟩
/-- **The prover finds a further table**, which joins the base. -/
theorem Poised.keyed (h : Poised A lo named s d a g ρ) {t : Table.V} {rule named' n} (new : t.Plain ∧ a.s.count ≤ t.id ∧ t.id < n) (good : rule.Good)
    (reads : ∀ i ∈ Dy.Tensor.reads.V rule, i ≠ t.id → a.Sheer i) (found : ∀ z, a.L.path z → ∃ T, Extends [t] [rule] named' (a.θ z) T) :
    let b := a.below a.o { a.s with count := n } (a.L.think (Mind.seconds [t] [rule] named'))
    a.Far b ∧ Poised A (fun i => lo i ∨ i = t.id) named s d b (g.grow {t.id}) ρ ∧ b.Right t ∧
      ∀ z, b.L.path z → ∀ η, InRange η → rule.val (up named' (b.θ z)) η = 0 := by
  intro b; let E (h : Hid) := Offer.pick h.leaves Offer.joined (Extends [t] [rule] named' (a.θ h))
  have is h i : b.θ h i = if i = t.id then E h i else a.θ h i := by simp [b, Ledger.tables, Ledger.think, Mind.seconds]; rfl
  have spec z p : Extends _ _ _ _ (E z) := Offer.pick_spec (found z p)
  obtain ⟨on, h'⟩ : a.On g b g ∧ _ := h.tables (new.2.1.trans new.2.2.le) (fun _ e => Function.update_of_ne e ..) (fun i lt => funext fun y =>
    (is y i).trans (if_neg (lt.trans_le new.2.1).ne)) fun y y' e => funext fun i =>
      (is y i).trans (.trans (by simp only [E, show a.θ y = a.θ y' from h.stands.1.tables y y' e, e.leaves]) (is y' i).symm)
  have e y := (is y _).trans (if_pos rfl); have neat y p := Dy.neat_congr ((spec y p).2.1 _ (.head _)) (e y)
  have sheer : b.Sheer t.id := ⟨new.2.2, fun y y' p p' l => by
    simp only [e, E]; rw [l, Dy.extends_congr (more := [t]) (forall_mem_singleton.2 fun i q o => (reads i q (mt mem_singleton.2 o)).2.1 y y' p p' l)], fun y p l _ => (neat y p).2.2 l⟩
  refine ⟨on.far, (h'.grow (N := {t.id}) (fun _ (m : _ = _) => m ▸ new.2.2) ⟨fun Y m => ((h.idle.syndromes Y m).1.2.1.trans_le new.2.1).ne, fun y m =>
    ((whole_lt (h.idle.copies y m)).trans_le new.2.1).ne⟩).widen (fun i => Or.rec (fun m => (h'.low i m).imp_left .inl) fun m => ⟨.inr m, (m ▸ sheer :)⟩) fun _ => .inl, ⟨new.1, new.2.2, fun y p => (neat y p).imp_right And.left⟩,
    fun y p η r => (good.val_reads fun i q => Dy.up_congr ((is y i).trans ?_)).trans ((spec y p).2.2 _ (.head _) η r)⟩
  split; exacts [rfl, ((spec y p).1 _ (.head _) i q (by simpa)).symm]
namespace Dy.Account
open Bfloat Readable.Chain Chain
variable (A) (X : Account) (Q : Readable.Seating.V) (own : String → Own) (τ : Hid → Tabs Direct.F) (L₀ : Ledger)
/-- The prover has the function's tables τ. -/
structure Stocked (steps : List Step.V) : Prop where
  (base : (X.given 0 []).Furnished τ L₀ (steps.map Step.bare.V)) (aim : Matched A own L₀)
  met : ∀ h, L₀.path h → Implied steps (up X.named (τ h)) ∧ ∀ x ∈ steps, x.toPlan.Met (up X.named (τ h)) true
  said : ∀ x ∈ steps, ∀ o ∈ x.toPlan.outputs, Chain.Serving A L₀ fun h mine => Chain.Said o.toP (τ h) (mine.arrays own)
def Noted (lo : ℕ → Prop) (a : Spot') (e : Entry) : Prop := (X.Entered e ∧ lo e.2.2.id ∧ ∀ i ∈ Region.reads.V e.1, i < X.lo) ∧ a.Right e.2.2 ∧
  a.L.Noted e.2.1.words fun z => e.2.1.Summed (e.1.pairs (up X.named (a.θ z))) 0 (e.1.keys.val (up X.named (a.θ z)))
def Ruled (a : Spot') (y : Tensor.V) : Prop := y.Good ∧ (∀ i ∈ Tensor.reads.V y, a.Sheer i) ∧ ∀ h, a.L.path h → ∀ η, InRange η → y.val (up X.named (a.θ h)) η = 0
/-- What lasts of the course. -/
structure Knows (first : List Table.V) (c : Course.V) (lo : ℕ → Prop) (a : Spot') : Prop where
  (since : (X.given 0 []).Since τ L₀ a) (told : c.told.Kept A Q own a.L) (entered : ∀ e ∈ c.carried, X.Noted lo a e) (rules : ∀ y ∈ c.rules, X.Ruled a y)
  first : ∀ t ∈ first, (X.lo ≤ t.id ∧ t.hashed) ∧ a.Right t ∧ ∀ h l, Direct.Bit (a.θ h t.id l)
  (low : ∀ i < X.lo, lo i) (newest : c.newest ⊆ c.carried.map (·.2.2)) (stays : c.stays ⊆ ids X.ys)
/-- **Between stages.** Numbers have been given since a. -/
def Stride (first : List Table.V) (u v : Hid → Direct.F) (c : Course.V) (s : Floats.V) (p : Whole) (L : Ledger) : Prop := ∃ a g n lo,
  (p.2.2.2 = a.w.more a.w.2.d.links n ∧ L = a.L ∧ a.s.count ≤ n) ∧ (p.2.1 = { s with riders := p.2.1.riders } ∧ a.L.Lasting p.2.1.riders u) ∧
  Poised A lo X.named s p.2.2.1 a g (u + v) ∧ (∀ i, (p.2.2.1.commitments i).isSome → i ∈ X.weights) ∧ X.Knows A Q own τ L₀ first c lo a ∧
  (X.given 0 []).Book p.1.1 p.1.2 p.2.2.2 ∧ (X.given 0 []).Pending a p.1.1 p.1.2
variable {A X Q own τ L₀} {steps : List Step.V} {first : List Table.V} {u v : Hid → Direct.F} {c : Course.V} {p : Whole} {L : Ledger} {rooted loose held : List ℕ}
theorem Knows.far (h : X.Knows A Q own τ L₀ first c lo a) (k : a.Far b) : X.Knows A Q own τ L₀ first c lo b := { h with
  since := h.since.far k, told := h.told.mono k.grown.le, first t m := (h.first t m).imp_right fun e => ⟨e.1.far k, fun z => by rw [k.tables _ e.1.2.1 z]; exact e.2 z⟩
  rules y m := let ⟨u, v, w⟩ := h.rules y m
    ⟨u, fun i j => (v i j).far k, fun z q η r => (u.val_reads fun i j => k.up (v i j).1 z).trans (w z (k.grown.le.path q) η r)⟩
  entered e m := let ⟨⟨u, l, v⟩, w, n⟩ := h.entered e m; ⟨⟨u, l, v⟩, w.far k, n.grown k.grown fun z _ _ o => by
    have low i j := k.up (named := X.named) ((v i j).trans_le h.since.count) z
    rwa [u.summed (fun i j => tabsP_congr (low i j)) (forall_mem_cons.2 ⟨k.up w.2.1 z, low⟩)]⟩ }
variable [S : Lengthy] (R : X.Ready) (f : Framed) (fit : Tellers Q own) (P : X.Stocked A own τ L₀ steps) (few : ∀ i ∈ held, i < X.lo)
include R f fit P few
theorem Stride.run (h : X.Stride A Q own τ L₀ first u v c s p L) {x : Step.V} (U : X.Staged x.own rooted loose x.toPlan) (F : X.Fit x) (m : x ∈ steps) :
    hp A (Step.run.V Q own held first c x) p L fun c' p' L' => L.Grown L' ∧ c'.carried.map (kin ·.1) = c.carried.map (kin ·.1) ++ (pairing [x]).map (kin ·.2.1) ∧
      X.Stride A Q own τ L₀ [] 0 v c' p'.2.1 p' L' := by
  let _ := A.judge; let _ := A.walk; let _ := Direct.telling; have Q₀ := R.ready 0 x.own
  obtain ⟨⟨S₀, r⟩, z, d, _⟩ := p; obtain ⟨a, g, n, lo, ⟨⟨⟩, rfl, le⟩, ⟨riders, lasting⟩, h, weights, K, book, j⟩ := h; unfold Step.run.V
  refine hp_bind (hp_get (hp_bind (hp_of (Bill.wp_completed (w := a.w.more _ n) Q₀ { book with } U.staged) ?_)))
  rintro ⟨y, _⟩ _ ⟨S₁, r₁, n', numbers, rfl, le', C, rfl, -, book₁, none, none', -⟩
  refine hp_bind (hp_get (hp_bind ?_)); iterate 8 refine hp_lift ?_
  refine hp_wp (wp_require fun e => hp_bind ?_); iterate 8 refine hp_lift ?_
  refine hp_ghost ?_; obtain ⟨read, apart, -⟩ := of_decide_eq_true e; clear e
  set named := S₁.named.filter fun y => y.carried → y.reads ⊆ x.toPlan.stays ++ x.toPlan.loose
  have known y (k : y ∈ named) := And.intro (book₁.named y (mem_filter.1 k).1) (of_decide_eq_true (mem_filter.1 k).2)
  have aux : ∀ t ∈ r.tables ++ numbers, t.hashed ∧ X.lo ≤ t.id := forall_mem_append.2 ⟨fun t k => ⟨(book.between.tables t k).2.1, book.seconds t k⟩,
    fun t k => ⟨(C.tables t k).1.2.1, book.count.trans (C.tables t k).2.2.1⟩⟩
  obtain ⟨due, sub⟩ := Q₀.due U.staged C (aux · · |>.2) (known · · |>.1) (fun i k => (j.last i k).1) fun i k => mem_append_left _ (weights i k)
  obtain ⟨on, h₁, kept⟩ := Bill.Pending.kept Q₀ { P.base with } h K.low { K.since with } { j with } U.staged (mem_map_of_mem m) F.roots ⟨le, le'⟩ book.between C known
    (sub.antisymm fun _ ⟨y, k, q⟩ => ⟨y, mem_filter.2 ⟨book₁.sub k, decide_eq_true fun c => let ⟨_, _, q, _⟩ := q
      absurd (by rw [q]) ((if_pos c).mp (P.base.kinds y k))⟩, q⟩) (fun y k => book₁.short y (mem_of_mem_filter k))
    (fun _ k => mem_append_left _ (mem_append.2 ((mem_append.1 k).symm.imp_left (mem_append_right _)))) read
  extract_lets rest; generalize e : a.below .. = b at on h₁ kept
  suffices ∀ b' g', b.Far b' → b'.w.1 = b.w.1 → Poised A lo X.named s d b' g' (u + v) → hp A (rest ()) ((S₁, r₁), z, d, b'.w) b'.L _ by
    have now := this b _ (Spot'.On.refl (g := g) h₁.stands.1.toBase).far rfl h₁; subst e
    refine hp_ite (fun _ => now) fun _ => hp_bind (hp_lift (hp_lift (hp_lift (hp_mono (h₁.hashTables fun t k => let ⟨y, i, o⟩ := (F.roots t (mem_append_left _ (mem_partition.1.1 k).1)).2
        K.low _ ((congrArg Hashed.id o).symm.trans_lt (Q₀.low.2.1 y i))) fun _ w L ⟨ν, _, k, o, h⟩ => this ⟨w, L, ν⟩ _ k.far o h))))
  intro b₂ g₂ far same h₂; obtain ⟨more, exact, perm, rfl⟩ := id C.same
  replace kept := kept.far far (fun i k => ⟨K.low i k, h₁.under (K.low i k)⟩) rfl ⟨C.good, fun y k => (Q₀.blind (known y k).1).1⟩
  replace book₁ := book₁.later (w' := b₂.w) (e ▸ far).count (e ▸ far).queries; replace far := on.far.trans far; replace K := K.far far
  replace apart t k := of_decide_eq_true (all_eq_true.1 apart t k)
  have D := dues (x := x.toPlan) (q := (·.id ∈ held)) (n := x.older + (S₀.copies.flatMap (·.exact)).length) (named := named) (opens := x.toPlan.opened)
    (copies := ids S₀.copies) (lasting := x.toPlan.lasting) (p := (·.id ∈ x.early)) (by exact ⟨rfl, fun _ k => mem_append_left _ (mem_append_right _ k)⟩)
    (fun _ => mem_map_of_mem) apart
  have keys l t (k : t ∈ Course.keys.V c l) : X.Late t ∧ lo t.id ∧ b₂.Right t :=
    let ⟨e, i, _, o⟩ := mem_keys.1 k; let ⟨u, v, _⟩ := K.entered e i; o ▸ ⟨u.1.late, u.2.1, v⟩
  have laid t (k : t ∈ _) := (mem_append.1 (D.laid k)).elim (kept.laid t) fun k =>
    let ⟨e, i, o⟩ := mem_map.1 (K.newest k); let u := (K.entered e i).2.1; o ▸ ⟨u.1.paged, u.2.1⟩
  have all l (k : ∀ i ∈ l, i < X.lo) : ∀ i ∈ Course.all.V c l, lo i := forall_mem_append.2 ⟨fun i j => K.low i (k i j), forall_mem_map.2 (keys l · · |>.2.1)⟩
  have left i (k : i ∈ x.toPlan.stays ++ x.toPlan.loose) : i < X.lo := let ⟨y, j, e⟩ := R.tabled U (.inr k); e ▸ Q₀.low.2.1 y j
  have number i (k : i ∈ x.own) := (R.low i (U.sub k)).1.trans_le Q₀.low.1
  refine hp_bind (hp_lift (hp_map ?_)); simp only [map_id']; rw [show z = _ from riders]
  refine hp_mono (h₂.wide ⟨rfl, forall_mem_map.2 fun y k => (U.due y k).1.toP.sound, by rw [same, ← e]; exact due.copies, fun _ _ _ a b c o => ⟨a, fun y k =>
      (mem_append.1 ((D.exact y).1 k)).elim (C.good y) (K.rules y · |>.1), fun y k => (Q₀.blind (known y k).1).1, b, c, fun y k l =>
      ((book₁.named y (mem_of_mem_filter k)).resolve_left fun u => (Q₀.named y u).2.2 l).later o⟩, fun i => Or.rec (fun k => have k := of_decide_eq_true k
      ⟨all _ (fun i j => left i (mem_append_left _ j)) i k, fun t l o => apart t l (o ▸ k)⟩) fun k => have u := due.stays i (.inr k); ⟨K.low i u.1, fun t l =>
      (mem_append.1 ((D.closing t).1 l)).elim (u.2 t) fun l => (u.1.trans_le ((mem_append.1 l).elim (K.first t · |>.1.1) (keys _ t · |>.1.2.2.2))).ne'⟩⟩
    { kept with
      closing := forall_mem_nil _, laid t k := laid t (mem_append_left _ k), rules := forall_mem_map.2 fun y k => ?_
      exact y k := (mem_append.1 ((D.exact y).1 k)).elim (kept.exact y) (K.rules y · |>.2) }
    (fun t k => (mem_append.1 ((D.closing t).1 k)).elim (kept.closing t · |>.imp_right .inl) fun k => (mem_append.1 k).elim (fun k => let ⟨a, b, c⟩ := K.first t k
      ⟨b, .inr ⟨a.2, fun z _ l _ => c z l⟩⟩) fun k => let ⟨_, a, b⟩ := keys _ t k; ⟨b, .inl (h₂.low _ a).2⟩) (fun t k => (laid t (mem_append_right _ k)).2)
    (lasting.grown far.grown) (G := fun y L => Told.V.Kept A Q own y L) (fun _ _ _ k => (·.mono k.le)) (fun b g k I => have K := K.far k
      (afoot_step I.2 fit (Q₀.cards.symm.trans f.cards) (Chain.Serving.mono P.aim K.since.le) K.told (forall_mem_map.2 fun o i => ⟨(F.said o i).toP, fun z p y t =>
        (P.said x m o i z (K.since.le.good z p) y t).congr (F.said o i).toP (forall_mem_map.2 fun q t l n => (K.since.tables l (Q₀.over U.staged
          (U.staged.due _ (mem_flatMap.2 ⟨o, i, mem_map_of_mem t⟩) (toP_tensorReads ▸ n))) z).symm)⟩)).mono fun _ _ _ q =>
        (Amidst.afoot I.1 q.1).imp fun _ t => ⟨t.1, t.2, (near_same q.1.near).1, q.2⟩) (does_carrying f) fun b k => kept_carrying f
      (of_decide_eq_true S.supported).2.2.2.2.2.2.2.2.2.1.le Q₀.cards.symm (fun i l => (h₂.low i ((mem_append.1 l).elim (all _ few i)
        (K.low i <| number i ·))).2.far k) fun i l => kept.weights ▸ R.unnamed (U.sub (Option.mem_toList.2 l))) ?_
  · have G := (U.due y k).1.toP; have o i (q : i ∈ Readable.Tensor.reads.V y.toP) := R.dueIn U k (toP_tensorReads ▸ q)
    refine ⟨G, fun i q => K.low i (R.under U (R.within U (o i q))), fun z p η e => (G.val_reads fun i q => ?_).trans
      ((tensorVal_toP _ (U.due y k).1 _).trans (((P.met z (K.since.le.path p)).2 x m).due y k η e))⟩
    have T := P.base.filled z (K.since.le.path p); rw [K.since.tables i (R.under U (R.within U (o i q)))]
    have t {y} (l : y ∈ X.ys) := (down_up (Q₀.off (R.plated.tables y l).2.1) (T.neat y (P.base.ys ▸ l)).2.2).symm
    obtain l | l := o i q; swap; · obtain ⟨_, n, rfl⟩ := R.tabled U (.inl (mem_append_right _ l)); exact t n
    exact (mem_append.1 l).elim (T.whole i · |>.symm) fun l => let ⟨_, l, _, e⟩ := Q₀.hashed U.staged l; e ▸ t l
  rintro ⟨ks, ⟨told, late⟩, _⟩ ⟨s₃, d₃, w₃⟩ L₃ ⟨ν, g₃, θ, ⟨k, -, old, com, ⟨is, sources⟩, -, post⟩, told', h₃, -⟩
  set b₃ : Spot' := ⟨w₃, L₃, ν⟩; dsimp only at *
  replace h₃ := h₃.congr (r' := 0 + v) fun _ _ => by cases late; exacts [by simp, by simp [LateSum.V.pending, (carried_fold (post _ rfl).1).1]]
  replace book₁ : (X.given 0 []).Book S₁ r₁ w₃ := { book₁.later k.count k.queries with }
  have K₃ : X.Knows A Q own τ L₀ [] ⟨told, x.toPlan.stays, c.carried, [], []⟩ lo b₃ := { K.far k with
    told := told', rules := forall_mem_nil _, first := forall_mem_nil _, newest := nil_subset _
    stays := List.Subset.trans U.staged.stays (map_subset _ (filter_subset_self _)) }
  suffices ∀ c' S₂ b₄ g₄ lo, b₃.Far b₄ → b₄.w.1 = w₃.1 → c'.carried.map (kin ·.1) = c.carried.map (kin ·.1) ++ (pairing [x]).map (kin ·.2.1) → S₂.copies = [] →
      (X.given 0 []).Book S₂ r₁ b₄.w → Poised A lo X.named s₃ d₃ b₄ g₄ (0 + v) → X.Knows A Q own τ L₀ [] c' lo b₄ →
      hp A (takeCopies.V _ ks >>= fun _ => pure c') ((S₂, r₁), s₃, d₃, b₄.w) b₄.L _ by
    refine hp_bind ?_; cases e : x.pairs with
    | none => exact hp_pure (this _ _ b₃ _ _ (Spot'.On.refl (g := g₃) h₃.stands.1.toBase).far rfl (by simp [e]) none' book₁ h₃ K₃)
    | some q => ?_
    dsimp only [Option.map_some, Option.elim_some]
    obtain ⟨paired, reads, -, reads', -⟩ := F.pairs q e; have mine : q.2.1.number ∈ x.own := by simp [e]
    refine hp_bind (hp_of (wp_fold R f book₁ paired fun y j => let ⟨z, j, o⟩ := Option.map_eq_some_iff.1 j; o ▸ (carried_fold (post z j).1).2.2.1 (by simp [e])) ?_)
    rintro ⟨_, rule⟩ _ ⟨_, j, keys, t, known, n, rfl, rfl, lt, keyed, entry, read, book⟩; obtain ⟨z, rfl, rfl⟩ := Option.map_eq_some_iff.1 j
    have off := kept.weights ▸ Q₀.off (Q₀.low.1.trans entry.late.2.2.2); have value i (l : i ∈ _) := left i (reads' l)
    have sheer i (l : i ∈ _) (o : i ≠ t.id) := (h₃.low i (K.low i (value i ((mem_cons.1 (read l)).resolve_left o)))).2
    obtain ⟨k₄, h₄, right, zero⟩ := h₃.keyed (named' := named) ⟨keyed.plain.1, lt⟩ keyed.good.1 sheer fun y _ => by
      obtain ⟨T, bits, o⟩ := keyed.honest (up named (b₃.θ y)) tame_up; let θ' := Function.update (b₃.θ y) t.id (tabsP (fun _ => T) t.id)
      have new : up named θ' t.id = T := (up_congr (Function.update_self ..)).trans (up_down (Θ := fun _ => T) off bits)
      obtain ⟨neat, zero⟩ := o (up named θ') tame_up new fun _ _ => paired.good.1.val_reads fun i l =>
        up_congr (Function.update_of_ne ((value i l).trans_le entry.late.2.2.2).ne ..)
      exact ⟨θ', fun _ _ i _ l => Function.update_of_ne (by simpa using l) .., forall_mem_singleton.2 (neat_congr neat
        ((Function.update_self ..).trans (by unfold tabsP; rw [new]))), forall_mem_singleton.2 zero⟩
    rw [show up named = up X.named from up_named kept.weights] at zero; have K₄ := K₃.far k₄; obtain ⟨-, last, -, owed⟩ := carried_fold (post z rfl).1; have noted := (post z rfl).2
    refine hp_bind ?_; iterate 8 refine hp_lift ?_
    refine hp_ghost (hp_pure (this _ _ _ _ _ k₄ rfl (by simp [e]; rfl) none' book h₄ { K₄ with
      low i l := .inl (K.low i l), newest := by simp, rules := forall_mem_singleton.2 ⟨keyed.good.1, fun i l => if o : i = t.id then (h₄.low i (.inr o)).2
        else (sheer i l o).far k₄, zero⟩, entered := forall_mem_append.2 ⟨fun y l => (K₄.entered y l).imp_left (.imp_right (.imp_left .inl)),
        forall_mem_singleton.2 ⟨⟨entry, .inr rfl, fun i l => left i (mem_append_left _ (reads l))⟩, right, ?_⟩⟩ }))
    rw [last, e] at noted; refine noted.grown k₄.grown fun y _ p o => .trans ((owed ..).1 (e ▸ o) q.2.1.number (by simp [e])) (.trans (congrArg _ ?_) (keyed.folds _ tame_up (zero y p)))
    have sheer := (h₂.low _ (K.low _ (number _ mine))).2; have now i l := up_congr (named := X.named) (K₄.since.tables i l y)
    rw [limbs_congr paired (fun i l => now i (left i (mem_append_left _ (reads l)))) fun _ _ => paired.good.1.val_reads fun i l => now i (value i l),
      ← (P.met y (K₄.since.le.path p)).1 q (mem_filterMap.2 ⟨x, m, e⟩), ← up_congr (K.since.tables _ (number _ mine) y), ← sheer.up (k.trans k₄) kept.weights p]
    unfold exactly; rw [old _ sheer.1, (k.trans k₄).tables _ sheer.1]; rfl
  intro c' S₂ b₄ g₄ lo k₄ same kins none' book h₄ K₄
  have mem q (c : q ∈ ks) : q ∈ b₄.w.1.copies := same ▸ mem_of_mem_filter (is ▸ c)
  refine hp_bind (hp_of (Bill.wp_takeCopies (P := fun q _ => b₄.Sheer q.whole.id) (R.ready 0 []) book h₄.stands.1.d.1 (fun q c => ?_)
    (fun _ => (X.given 0 []).Pending b₄) (.start ⟨none, none'⟩) fun _ q _ _ _ _ _ _ _ _ _ _ _ c o =>
      Bill.Pending.copy (R.ready 0 []) P.base h₄ K₄.low K₄.since (mem q c) o) ?_)
  · have I := h₄.idle.copies q (mem q c)
    refine ⟨I.some, I.last ▸ I.of, whole_lt I, fun y v i => ?_⟩
    obtain ⟨t, its, i⟩ := Option.map_eq_some_iff.1 i.symm
    obtain ⟨rfl, sheer⟩ := sources q c t its _ ((D.closing _).2 (mem_append_left _ (mem_map_of_mem v))) i.symm; have free := (I.of.own _ its).2.1
    replace v := (mem_append.1 v).resolve_right fun v => by simp [show _ = _ from (aux y (perm.subset v)).1] at free
    exact ⟨⟨U.staged.closes v, free, (U.staged.closing y v).1, its⟩, sheer.far k₄⟩
  rintro _ _ ⟨S₃, r₃, links, n₃, rfl, le₃, ok, sub, book₃, j⟩
  obtain ⟨k₅, h₅⟩ := h₄.links sub ok
  exact hp_pure ⟨(far.trans (k.trans k₄)).grown, kins, ⟨b₄.w.more links _, _, _⟩, g₄, n₃, lo, ⟨rfl, rfl, le₃⟩, ⟨rfl, h₄.riders ▸ Ledger.lasting_nil⟩, h₅,
    com ▸ weights, K₄.far k₅.far, book₃, { j with }⟩
end Readable.Direct.Dy.Account
