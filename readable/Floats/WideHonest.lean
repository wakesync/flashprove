-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- A stage with any lead, held tables and riders, for the honest prover. -/
import Floats.HonestAdvised
import Floats.Wide
set_option linter.unusedSectionVars false
noncomputable section
attribute [-instance] Readable.Direct.decoded
namespace Readable.Direct
open List
variable [Setting] {A : Aim} {a b : Spot'} {g : Aside} {lo : ℕ → Prop} {named : List Dy.Atom.V} {s : Floats.V} {d d' : Descent.V} {r v : Hid → F}
  {L L' : Ledger} {l : List Ride}
local notation "c" => cardCount
def Aside.plus (g : Aside) (r : Hid → F) : Aside := { g with onU := g.onU + r }
/-- Behind root A, with the rider r. -/
def Amidst (A : Aim) (b : Spot') (g : Aside) (r : Hid → F) (d : Descent.V) : Prop := b.Steady g ∧ Afoot A b (g.plus r) d d (b.w, b.L)
/-- Steps that leave stage and tables as they are. -/
def Spot'.Level (a : Spot') (g : Aside) (b : Spot') : Prop := a.On g b g ∧ a.Same b ∧ b.θ = a.θ
theorem Spot'.Level.trans {b'} (h : a.Level g b) (k : b.Level g b') : a.Level g b' := ⟨h.1.trans k.1, h.2.1.trans k.2.1, k.2.2.trans h.2.2⟩
theorem Amidst.afoot (h : b.Steady g) {w} (k : Afoot A b (g.plus r) d d' w) : ∃ ν, let b' : Spot' := ⟨w.1, w.2, ν⟩; b.Level g b' ∧ Amidst A b' g r d' := by
  let _ := A.walk; obtain ⟨ν, p, base, u, n⟩ := k.firm; obtain ⟨st, on, same, e⟩ := h.past p base
  exact ⟨ν, ⟨on, same, p.tables⟩, st, .refl, k.fine, k.supplied.past p, ν, .refl, base, by unfold Spot'.owing; rw [p.i, p.tables]; exact u, n⟩
theorem Amidst.stands (h : Amidst A b g r d) : b.Stands g fun x => d.owed (b.θ x) + r x := let ⟨_, p, _, u, _⟩ := h.2.firm
  ⟨h.1, fun x D μ m t => by convert u x D μ ⟨m.1, fun k o f => (m.2 k o f).trans (p.odd x k f).symm⟩ t using 2; simp [Spot'.owing, Aside.plus]; ring⟩
theorem Amidst.of (st : b.Stands g fun x => d.owed (b.θ x) + r x) (fine : d.Fine) (supplied : Supplied A b d)
    (n : ∀ q ∈ d.readings, ∃ id x, b.w.1.Has id x ∧ q = (x.z, x.read)) : Amidst A b g r d :=
  letI := A.walk; ⟨st.1, .refl, fine, supplied, b.ν, .refl, st.1.toBase, fun x D μ m t => by convert st.2 x D μ m t using 2; simp [Spot'.owing, Aside.plus]; ring, n⟩
theorem Ledger.Ridden.append {l'} (h : L.Ridden l) (k : L.Ridden l') : L.Ridden (l ++ l') := by
  have more {y : Ride} {n n' ids} (f : y.Fit n ids) (sub : n ⊆ n') : y.Fit n' ids := f.mono sub (Subset.refl _)
  obtain ⟨n, u, w⟩ := h; obtain ⟨n', u', w'⟩ := k
  exact ⟨n ++ n', forall_mem_append.2 ⟨fun y m => (u y m).imp fun _ => (more · (by simp)), fun y m => (u' y m).imp fun _ => (more · (by simp))⟩,
    forall_mem_append.2 ⟨w, w'⟩⟩
theorem Ledger.Ridden.grown (h : L.Ridden l) (k : L.Grown L') : L'.Ridden l := h.imp fun _ => .imp_right fun u y m => (u y m).imp fun _ a =>
  ⟨a.1.mono k.le, fun _ _ _ p => a.2 _ _ _ (k.allows p)⟩
/-- The riders are worth v. -/
def Ledger.Lasting (L : Ledger) (l : List Ride) (v : Hid → F) : Prop := L.Ridden l ∧ ∀ h D μ, L.Allows h D μ → ∀ θ, riding l θ μ = v h
theorem Ledger.lasting_nil : L.Lasting [] 0 := ⟨⟨[], nofun, nofun⟩, fun _ _ _ _ _ => rfl⟩
theorem Ledger.Lasting.grown (h : L.Lasting l v) (k : L.Grown L') : L'.Lasting l v := ⟨h.1.grown k, fun _ _ _ p => h.2 _ _ _ (k.allows p)⟩
theorem Ledger.Noted.grown {n P P'} (h : L.Noted n P) (k : L.Grown L') (e : ∀ x u, L'.path x → P x u → P' x u) : L'.Noted n P' :=
  h.imp fun _ ⟨u, w, z⟩ => ⟨u.mono k.le, fun y m _ _ _ p => w y m _ _ _ (k.allows p), fun x p => (z x (k.le.path p)).imp_right (e _ _ p)⟩
theorem Ledger.Noted.wrote {n P} (h : L.Noted n P) : ∀ y ∈ n, L.Wrote y := fun y m => let ⟨_, a, b, d⟩ := h
  ⟨_, a.settled.map fun u l => (u y l : F), b y m, fun h p _ _ _ _ => ⟨_, ((d h p).1 _ _).1, ((d h p).1 _ _).2, rfl⟩⟩
theorem Ledger.Wrote.ranged {y h D μ} (w : L.Wrote y) (p : L.Allows h D μ) : y.Ranged μ := fun _ u _ t =>
  let ⟨_, _, b, e⟩ := w; (e h p.path _ u _ t).imp fun _ q => ⟨q.1, q.2.1, (b h D μ p _ (.cons u (.cons t .nil))).trans q.2.2⟩
theorem Ledger.Carrying.congr {Θ Θ' y} (h : L.Carrying Θ y) (f : y.Fine) (k : L.Grown L') (e : ∀ x, L'.path x → ∀ i ∈ y.x.reads, Θ' x i = Θ x i) :
    L'.Carrying Θ' y := h.imp fun _ ⟨u, v, z⟩ => ⟨u.mono k.le, fun x D μ p => v x D μ (k.allows p), fun x p => (z x (k.le.path p)).imp_right fun r => by
  unfold Carried.V.Right Carried.V.sum at *; rwa [f.good.fine.reads _ _ (e x p)]⟩
theorem Spot'.Sheer.up {i named'} (h : a.Sheer i) (k : a.Far b) (e : weightsOf named' = weightsOf named) {x} (p : b.L.path x) :
    exactly named' (b.θ x) i = up named (a.θ x) i := by
  have : bitsOnly (a.θ x) i = a.θ x i := funext fun l => ite_eq_right_iff.2 fun u => ((h.2.2 x (k.grown.le.path p) l u.1).resolve_right u.2).symm
  unfold Direct.up exactly; rw [e, this, k.tables i h.1]
theorem Borne.closeAll {y w t} {l : List ℕ} (s : Floats.V) (h : Borne a y w t) (u : Supplied A a d) :
    hp A (l.forM fun i => (StateT.lift (closeRows.V i) : LV Unit)) (s, d, w.1) w.2 fun _ p L => ∃ w', p = (s, d, w') ∧ Borne a y (w', L) t := by
  let _ := A.walk; let _ := A.judge
  induction l generalizing w with | nil => exact hp_pure ⟨_, rfl, h⟩ | cons n l ih => ?_
  refine hp_bind (hp_lift (hp_bind (hp_get ?_)))
  rcases e : d.commitments[n]? with _ | q | q | q <;>
    first | exact fun _ _ => trivial | exact hp_lift (hp_mono ((u n _ e).closes h) fun _ _ _ => ih)
theorem hp_when {p} [Decidable p] {β} {m : LV Unit} {k : LV β} {s Q} (P) (h : p → hp A m s L fun _ => P) (h' : ¬p → P s L)
    (g : ∀ s L, P s L → hp A k s L Q) : hp A (if p then m >>= fun _ => k else k) s L Q :=
  letI := A.judge; hp_ite (fun e => hp_then (h e) fun _ => g) fun e => g _ _ (h' e)
theorem hp_walks {β} {m : FV β} {w P Q} (h : A.Goes m d (w, L) P) (g : ∀ b d w L, P b d (w, L) → Q b (d, w) L) : hp A m (d, w) L Q :=
  letI := A.judge; hp_state.2 (hp_mono h fun _ _ _ => g _ _ _ _)
/-- The table of masks. -/
structure Spot'.Masks (a : Spot') (t : Table.V) : Prop where
  (laid : Masking t) (room : t.id < 2 ^ 24 ∧ c * t.J1 ≤ 2048) (right : a.Right t) (bits : ∀ h, a.θ h t.id = h.maskBits t) (spent : a.L.SpentUnder t.id)
theorem Spot'.Masks.on {t g'} (h : a.Masks t) (k : a.On g b g') : b.Masks t :=
  { h with right := h.right.on k, bits x := (k.tables _ h.right.2.1 x).trans (h.bits x), spent := h.spent.mono k.own le_rfl }
theorem Poised.masks (h : Poised A lo named s d a g r) : hp A maskTable.V a.s a.L fun t u L => let b := a.below a.o u L
    a.On g b g ∧ Poised A lo named s d b g r ∧ b.Masks t := by
  let _ := A.judge
  unfold maskTable.V; hp_step; refine hp_wp (wp_fresh fun n le => ?_); hp_step; rename_i room
  generalize e : Table.V.mk .. = t; obtain rfl : n = t.id := by rw [← e]
  have is : ((a.L.mind.set "table" t.id (·.maskBits t)).get "table") = Function.update (a.L.mind.get "table") t.id (·.maskBits t) := Mind.get_set
  obtain ⟨k, u⟩ := h.tables (f := (·.set "table" t.id (·.maskBits t))) (le.trans t.id.le_succ) (fun _ => Mind.get_set_ne)
    (fun i lt => by rw [is, Function.update_of_ne (lt.trans_le le).ne]) (.pi fun j => by
      simp only [Mind.tabs, is, Function.update_apply]; split; exacts [maskBits_settled, h.stands.1.tables.map (· j)])
  have bits x : (a.L.think (·.set "table" t.id (·.maskBits t))).tables x t.id = x.maskBits t := congrFun ((congrFun is _).trans (Function.update_self ..)) x
  have rows : Table.rows.V t = 44 := by rw [← e]; simp [Table.rows.V, roundUp, ceilDiv]
  refine ⟨k, u, ⟨e ▸ rfl, e ▸ rfl, rows⟩, e ▸ of_decide_eq_true room, ⟨e ▸ ⟨rfl, nofun, four_pos, Nat.zero_le _, nofun⟩, t.id.lt_succ_self, fun x _ => ⟨?_, fun _ _ _ _ _ _ _ _ _ _ =>
    ⟨fun _ _ => (congrArg Bit (congrFun (bits x) _)).mpr (maskBits_bit _), ?_⟩⟩⟩, bits, h.spent.mono rfl le⟩
  · refine (congrArg _ (bits x)).trans (.trans (funext fun l => ?_) (bits x).symm); unfold Hid.maskBits KL.clip; split <;> simp [*]
  · rw [rows, ← e]; constructor <;> simp; omega
theorem hp_closing {x : LateSum.V} {lasting rules} (fine : x.Fine) (h : Amidst A a g r d) (wrote : ∀ z ∈ x.named, a.L.Wrote z) (meets : a.L.Meets x a.θ)
    (good : ∀ t ∈ rules, t.Sound ∧ ∀ x, a.L.path x → t.Zero (a.θ x)) : A.Goes (LateSum.close.V x lasting (descend.V rules [] #[] pure)) d (a.w, a.L) fun z d' w =>
      d.Near d' ∧ d'.Fine ∧ d'.shared = [] ∧ (∀ p ∈ z.1, p.Made) ∧ a.L.Ridden z.2.1 ∧
      Borne a (a.owing (g.plus r)) w fun θ μ => d'.owed θ + x.pending z.2.2 θ + riding z.2.1 θ μ := letI := A.walk
  (hp_close fine h.2 wrote meets fun _ _ p k => (k.descend (fun t m => (good t m).imp_right fun z y u => (congrArg (t.Zero <| · y) p.tables).mpr (z y (p.after.le.path u))) (by simp)).mono
    fun _ _ _ => .imp_right And.right).mono fun _ _ _ ⟨n, f, e, ⟨_, l⟩, k⟩ => ⟨n, f, e, (l.1 · · |>.1), ⟨_, fun y m => ⟨_, l.2.2.1 y m⟩,
      forall_mem_map.2 fun y m => (wrote y m).imp fun _ => .imp_right And.left⟩, by simpa only [add_assoc, add_comm (x.pending ..)] using k⟩
/-- What holds behind a stage, whose late claim read the tables θ. -/
structure PassedStage [Behind] (a : Spot') (g : Aside) (d : Descent.V) (x : Due.V) (D : Duty) (more : List ℕ)
    (y : List Copy.V × (Behind.β × Option (LateClaim.V × Cells)) × Sheet × List SecretV) (d' : Descent.V) (b : Spot') (g' : Aside)
    (θ : Hid → Tabs F) : Prop where
  (far : a.Far b) (base : g.base ⊆ g'.base) (old : ∀ i < a.s.count, ∀ h, θ h i = a.θ h i) (same : d'.commitments = d.commitments)
  copies : y.1 = b.w.1.copies.filter (·.source.isSome) ∧ ∀ k ∈ y.1, ∀ t ∈ k.source, ∀ u ∈ x.closing, u.id = t.id → u = t ∧ b.Sheer k.whole.id
  further : Forall₂ (b.L.Shares θ) (more.map (·, y.2.1.2.elim 0 fun z => z.1.folded z.2)) y.2.2.2
  late : ∀ z ∈ y.2.1.2, D.Post z.1.rest ∧ b.L.Noted (z.1.rest.last D.more) fun h => D.Owed z.1.rest (exactly x.named (θ h)) (z.1.rest.at (θ h))
variable [Unclassed] [Behind] (h : Poised A lo named s d a g (v + r)) {x : Due.V} {after : FV Behind.β} {lead : Lead.V} {D : Duty} {more : List ℕ}
  (fine : Due.V.Fine { x with held := [] } lo d a.w) (kept : Due.V.Kept { x with closing := [] } lo named a)
  (closing : ∀ t ∈ x.closing, a.Right t ∧ (a.Sheer t.id ∨ t.hashed ∧ ∀ h, a.L.path h → ∀ l, l.length = 5 → Bit (a.θ h t.id l)))
  (held : ∀ t ∈ x.held, t.id < a.s.count) (lasting : a.L.Lasting l v)
  {G : Behind.β → Ledger → Prop} (mono : ∀ y L L', L.Grown L' → G y L → G y L')
  (inner : ∀ b g, a.Far b → Amidst A b g (v + r) d → A.Goes after d (b.w, b.L) fun y d' w => ∃ ν, let b' : Spot' := ⟨w.1, w.2, ν⟩
    b.Level g b' ∧ Amidst A b' g (v + r) d' ∧ d'.commitments = d.commitments ∧ G y w.2)
attribute [local irreducible] beginAdvised.V endAdvised.V lateClaim.V LateSum.close.V descend.V maskTable.V closeRows.V prime
include h fine kept closing held lasting mono inner
/-- **A stage.** -/
theorem Poised.wide (does : lead.Does D) (duty : ∀ b, a.Far b → D.Kept lead b.L b.θ (exactly x.named <| b.θ ·)) :
    hp A (exactAny.V x after lead more) ({ s with riders := l }, d, a.w) a.L fun y p L => ∃ ν g' θ, let b : Spot' := ⟨p.2.2, L, ν⟩
      PassedStage a g d x D more y p.2.1 b g' θ ∧ G y.2.1.1 L ∧
      Poised A lo named p.1 p.2.1 b g' (fun h => r h + y.2.1.2.elim 0 fun z => z.1.pending z.2 (θ h)) ∧ ∀ z ∈ p.1.carried, z ∈ s.carried ∨ z.x ∈ x.named := by
  let _ := A.judge; let _ := A.walk
  unfold exactAny.V; extract_lets tables closed none'
  refine hp_bind (hp_get (hp_iteThen (fun masks p L => ∃ b, p = (_, d, b.w) ∧ L = b.L ∧ a.On g b g ∧ Poised A lo named s d b g (v + r) ∧ ∀ t ∈ masks.toList, b.Masks t)
    (fun _ => hp_pure ⟨_, rfl, rfl, .refl h.stands.1.toBase, h, forall_mem_nil _⟩) (fun _ => ?_) ?_))
  · obtain ⟨⟨_, _, _, _, _, _⟩, _⟩ := a; hp_use h.masks; exact fun _ _ _ q => ⟨_, rfl, rfl, q.1, q.2.1, forall_mem_singleton.2 q.2.2⟩
  rintro masks _ _ ⟨b₀, rfl, rfl, k₀, h₀, M⟩
  hp_use hp_beginAdvised (s := { s with riders := l }) h₀.stands h₀.idle { h₀.pages with } (forall_mem_append.2 ⟨fun t m => (closing t m).1.on k₀, (M · · |>.right)⟩)
    (forall_mem_append.2 ⟨fun t m => (kept.laid t m).imp_right (·.trans_le k₀.count), fun t m => ⟨(M t m).right.1.paged, (M t m).right.2.1⟩⟩)
    fun t m => (held t m).trans_le k₀.count
  rintro ⟨st, ripe⟩ ⟨_, d, w₁⟩ L₁ ⟨waiting, ν₁, g₁, N, rfl, rfl, k₁, st₁, begun, last, pages, sub⟩; dsimp only at *
  have low n m := h.under (h.weights n m); have base : g.base ⊆ g₁.base := k₁.base ▸ Set.subset_union_left
  refine hp_bind (hp_lift (hp_walks (inner _ g₁ (k₀.far.trans k₁.far) (.of (h₀.owed k₁.far ▸ st₁) h.fine ((k₀.far.trans k₁.far).supplied h.supplied low)
    (by simp [Descent.V.readings, h.shared]))) ?_))
  rintro y d₂ w₂ L₂ ⟨ν₂, lev, mid, com, told⟩; have st₂ := mid.stands; dsimp only at *
  let b₂ : Spot' := ⟨w₂, L₂, ν₂⟩; have far : a.Far b₂ := (k₀.far.trans k₁.far).trans lev.1.far
  replace begun := begun.on lev.1 lev.2.1.1; replace pages := pages.far st₁.1.base lev.1.far le_rfl
  have supplied {e d'} (k : a.Far e) (u : d'.commitments = d₂.commitments) : Supplied A e d' := by
    rw [Supplied, u, com]; exact k.supplied h.supplied low
  have zero {e} (k : a.Far e) t (m : t ∈ x.rules) : t.Sound ∧ ∀ z, e.L.path z → t.Zero (e.θ z) := let ⟨u, w, n⟩ := kept.rules t m
    ⟨u.sound, fun z p η i => (u.val_reads fun j m => k.tables j (h.under (w j m)) z).trans (n z (k.grown.le.path p) η i)⟩
  let Mid (z : Option (LateClaim.V × Cells)) (p : Floats.V × Descent.V × All) (L : Ledger) := ∃ e : Spot', b₂.Far e ∧ e.θ = b₂.θ ∧ e.Steady g₁ ∧
    e.Begun g₁ st ∧ e.Pages g₁ p.1 ∧ e.L.SpentUnder e.s.count ∧ (d₂.Near p.2.1 ∧ p.2.1.Fine ∧ p.2.1.shared = []) ∧ (∃ l', p.1.riders = l ++ l' ∧ e.L.Ridden l' ∧
      Borne e (e.owing (g₁.plus (v + r))) (p.2.2, L) fun θ μ => p.2.1.owed θ + z.elim 0 (fun z => z.1.pending z.2 θ) + riding l' θ μ) ∧
    (∀ y ∈ p.1.carried, (y ∈ s.carried ∨ y.x ∈ x.named) ∧ y.Fine ∧ (∀ i ∈ y.x.reads, lo i) ∧ e.L.Carrying (fun h => up named (a.θ h)) y) ∧
    ∀ y ∈ z, D.Post y.1.rest ∧ e.L.Noted (y.1.rest.last D.more) fun h => D.Owed y.1.rest (exactly x.named (b₂.θ h)) (y.1.rest.at (b₂.θ h))
  have old {e} (k : a.Far e) y (m : y ∈ s.carried) : y.Fine ∧ (∀ i ∈ y.x.reads, lo i) ∧ e.L.Carrying (fun h => up named (a.θ h)) y :=
    (h.carried y m).imp_right (.imp_right (·.congr (h.carried y m).1 k.grown fun _ _ _ _ => rfl))
  have spent : L₂.SpentUnder w₂.2.s.count := h₀.spent.mono (lev.1.own.trans k₁.own) (k₁.count.trans lev.1.count)
  have ⟨_, _, _, _, reading⟩ := mid.2.firm
  refine hp_then (P := fun z p L => if masks.isNone then z = none ∧ p = (_, d₂, w₂) ∧ L = L₂ else Mid z p L)
    (hp_optionMapM (fun e => (if_pos (e ▸ rfl)).mpr ⟨rfl, rfl, rfl⟩) ?_) fun z p L u => ?_
  · rintro t rfl; replace M := ((M t (.head _)).on k₁).on lev.1
    obtain ⟨S, B, q, i, o, u⟩ := w₂; obtain ⟨z₀, p₀⟩ := st₂.1.sure.some
    have sized := kept.sized; simp only [Limbed, ← kept.weights] at sized
    have up {z} (p : L₂.path z) i (m : a.Sheer i) := m.up far kept.weights p
    have back y (m : y ∈ (partition (·.x.toP.reads.any (· ∈ closed)) s.carried).1) : y ∈ s.carried := by
      rw [partition_eq_filter_filter] at m; exact mem_of_mem_filter m
    have I := fine.inputs _ _ _ M.laid (fun y m => (h.carried y (back y m)).1) st₂.1.d.1.queries far.queries
    hp_use hp_ledClaim I does (fun w m n => by_contra fun e => ((if_neg e).mp (sized.2 z₀ (far.grown.le.path p₀) w m 0)).1 n) st₂.1.sure M.room
      M.bits M.spent (forall_mem_append.2 ⟨forall_mem_flatMap.2 fun t m j n => (((kept.exact t m).1 j n).far far).2.1,
        forall_mem_flatMap.2 fun t m j n => ((h.low j ((kept.atoms t m).1 j n)).2.far far).2.1⟩) (duty _ far)
      (fun z p t m η n => ((I.rules t m).val_reads fun j e => up p.1 j ((kept.exact t m).1 j e)).trans ((kept.exact t m).2 z (far.grown.le.path p.1) η n))
      (fun z p t m n => by
        unfold Dy.Atom.V.Short; rw [(I.good t m).fine.reads _ _ fun j e => up p j (h.low j ((kept.atoms t m).1 j e)).2]
        exact (kept.atoms t m).2 n z (far.grown.le.path p))
      fun y m => let ⟨f, e, n⟩ := h.carried y (back y m); n.congr f far.grown fun z p j m => up p j (h.low j (e j m)).2
    rintro z _ L₃ ⟨n, o₃, s₃, rfl, went, ⟨post, _, made, -⟩, spent, carrying, noted, right⟩; dsimp only at *
    obtain ⟨k₃, θ, st₃, begun₃⟩ := st₂.late (n := n) went; replace k₃ := k₃.far' went.sure; have far₃ := far.trans k₃
    have wrote : ∀ y ∈ z.toLateSum.named, L₃.Wrote y := by
      have : ∀ y ∈ z.returned, L₃.Wrote y := made.same.2.2.1 ▸ forall_mem_append.2 ⟨forall_mem_map.2 fun y m => (old far₃ y (back y m)).2.2.wrote,
        (duty _ far₃).gaps.wrote⟩
      exact forall_mem_append.2 ⟨made_numbers made ▸ forall_mem_append.2 ⟨this, forall_mem_append.2 ⟨forall_mem_map.2 (carrying · · |>.wrote), noted.wrote⟩⟩, this⟩
    hp_step; rename_i reach
    refine hp_walks (hp_closing made.fine (.of (θ ▸ st₃) mid.2.fine (supplied far₃ rfl) reading) wrote (fun e D μ p n => ?_) (zero far₃)) ?_
    · have p' := far₃.grown.le.path p.path; have is i (l : List ℕ) (m : l.length ≠ 4) : z.read (L₂.tables e) i l = L₂.tables e i l := if_neg m
      refine ⟨_, _, θ ▸ ⟨fun y m _ _ _ _ _ _ _ _ _ _ _ _ => ?_, fun y m k _ => ?_, fun y m => lifts_ranged ((wrote _ (mem_append_left _ (mem_map_of_mem m))).ranged p),
        fun y m i u j t => ⟨(ZMod.coe_valMinAbs _).symm, does.small _ post _ _ _ (mem_zipIdx_iff_getElem?.1 m) i u j t⟩⟩, right e D μ p n⟩
      · have bit l (n : l.length = 5) : Bit (L₂.tables e y.1.id l) := by
          have sheer (u : a.Sheer y.1.id) := (u.far far).2.2 e (k₃.grown.le.path p.path) l n
          rcases (of_decide_eq_true (all_eq_true.1 reach y m)).imp_right mem_cons.1 with u | u | u
          · exact sheer (h.low _ (fine.stays _ (.inl u)).1).2
          · exact u ▸ (congrArg Bit (congrFun (M.bits e) l)).mpr (maskBits_bit l)
          refine (mem_append.1 u).elim (fun u => ?_) (sheer <| kept.copies _ ·); obtain ⟨t, u, n'⟩ := mem_map.1 u
          exact (closing t u).2.elim (sheer <| n' ▸ ·) fun q => n' ▸ (congrArg Bit (congrFun (far.tables _ (closing t u).1.2.1 e) l)).mpr (q.2 e p' l n)
        simp only [Slab.entry, Table.V.slab]; rw [is _ _ (by simp)]
        exact ⟨by simp, by rcases bit [_, _, _, _, _] rfl with u | u <;> rw [u] <;> simp [ZMod.valMinAbs_def_pos, ZMod.val_one, prime]⟩
      have e' : L₂.tables _ _ = _ := far.tables _ (h.under (sized.1 _ (made.weights y m))) e; have := sized.2 e p' _ (made.weights y m) k
      dsimp only at *; simp only [is _ [_, _] (by simp), is _ [_, _, _] (by simp), ZMod.coe_valMinAbs, e', true_and]
      split_ifs at *; exacts [this, fun _ => this.2]
    rintro ⟨new, l', cells⟩ d₄ w₄ L₄ ⟨near, f, alone, paged, ridden, k⟩; replace pages := pages.far st₂.1.base k₃ le_rfl
    refine hp_modifyGet ⟨_, k₃, θ, st₃.1, begun₃ _ begun, { pages with made := forall_mem_append.2 ⟨paged, pages.made⟩ },
      spent.mono rfl (M.right.2.1.trans_le k₃.count), ⟨near, f, alone⟩, ⟨l', rfl, ridden, k⟩, forall_mem_append.2 ⟨fun y m => (fun m => ⟨.inl m, old far₃ y m⟩) ?_, fun y m => ?_⟩, ?_⟩
    · rw [partition_eq_filter_filter] at m; exact mem_of_mem_filter m
    · have e := (kept.atoms _ (made.carried y m).2).1
      exact ⟨.inr (made.carried y m).2, (made.carried y m).1, e, (carrying y m).congr (made.carried y m).1 (grown_refl went.sure) fun _ p j n => (up (k₃.grown.le.path p) j (h.low j (e j n)).2).symm⟩
    · rintro _ ⟨⟩; exact ⟨post, noted⟩
  refine hp_when (Mid z) (fun e => ?_) (fun e => (if_neg e).mp u) ?_
  · obtain ⟨rfl, rfl, rfl⟩ := (if_pos e).mp u
    exact hp_lift (hp_walks (mid.2.descend (zero far) (by simp)) fun _ _ _ _ ⟨k, _, e⟩ =>
      ⟨b₂, (Spot'.On.refl (g := g) st₂.1.toBase).far, rfl, st₂.1, begun, pages, spent, ⟨k.near, k.fine, e⟩, ⟨[], (append_nil _).symm, ⟨[], nofun, nofun⟩,
        (Firm.floor (A := A)).forget (k.firm.shift fun _ _ _ _ _ => by simp [riding, b₂])⟩, fun y m => ⟨.inl m, old far y m⟩, nofun⟩)
  rintro ⟨s₄, d₄, S, B, q, i, o, u⟩ L₄ ⟨e, k, θ, steady, begun, pages, spent, ⟨near, f, alone⟩, ⟨l', riders, ridden, borne⟩, carried, late⟩
  dsimp only at *; have far₃ := far.trans k; replace near := (near_same near).1
  hp_use borne.closeAll s₄ (supplied far₃ near)
  rename_i read; rintro _ _ L₅ ⟨w₅, rfl, ν₅, p, b, claim, -⟩; obtain ⟨steady₅, k₅, same, owing⟩ := steady.past p b
  have far₅ := far₃.trans k₅.far; have stays i m := (fine.stays i m).1; have θ₅ := p.tables.trans θ
  hp_use hp_endAdvised (r := fun h => d₄.owed (b₂.θ h) + (r h + z.elim 0 fun z => z.1.pending z.2 (b₂.θ h))) steady₅ (fun h D μ m n => by
      convert claim h D μ m n using 2
      simp only [owing, riders, riding, map_append, sum_append, Spot'.θ, p.tables, θ]
      rw [show List.sum _ = _ from lasting.2 h D μ (far₅.grown.allows m.1) _]; simp [Spot'.owing, Aside.plus]; ring)
    (begun.on k₅ same.1) last (pages.far steady.base k₅.far le_rfl) (supplied far₅ near) (fun n m => (low n (com ▸ near ▸ m)).trans_le far₅.count)
    (fun i m => base (h.low i (stays i (.inl m))).1) (riders ▸ (lasting.1.grown far₅.grown).append (ridden.grown k₅.grown))
  rintro ⟨ks, sheet, us⟩ ⟨_, d₄, w₆⟩ L₆ ⟨_, _, _, ν₆, g₆, rfl, rfl, k₆, own, base₆, st₆, idle, pages, before, is, shares⟩
  have far₆ := far₅.trans k₆; replace k₅ := k₅.far.trans k₆
  have reads t m f n i j : lo i := stays i (com ▸ near ▸ (of_decide_eq_true (all_eq_true.1 (all_eq_true.1 (all_eq_true.1 (of_decide_eq_true read).2.2 t m) f n) i j)).2)
  refine hp_pure ⟨ν₆, g₆, b₂.θ, ⟨far₆, base₆ ▸ base, far.tables, near.trans com, ⟨is, fun y m t src u n e => ?_⟩, θ₅ ▸ shares,
    fun z m => (late z m).imp_right (·.grown k₅.grown fun _ _ _ => id)⟩, mono _ _ _ (k.trans k₅).grown told, ⟨?_, idle, pages, rfl, f, alone, supplied far₆ near,
    fun n m => h.weights n (com ▸ near ▸ m), reads, fun i m => (h.low i m).imp (base₆ ▸ base ·) (·.far far₆), spent.mono (own.trans p.after.own) k₅.count,
    fun y m => let ⟨_, u, n, z⟩ := carried y m; ⟨u, n, z.congr u k₅.grown fun _ _ i m => far₆.up (h.under (n i m)) _⟩⟩, (carried · · |>.1)⟩
  · have K := idle.copies y (mem_of_mem_filter (is ▸ m)); have apart := begun.laid.2.1.apart.imp And.left; rw [Stage.V.layout, layoutOf, pairwise_map] at apart
    obtain rfl : u = t := inj_on_of_nodup_map (f := (·.id)) (by rw [map_map]; exact pairwise_map.2 apart) (sub (mem_append_left _ n)) (before ▸ K.of.source_mem src) e
    exact ⟨rfl, K.sheer (begun.laid.2.2.1 ▸ Nat.pos_of_dvd_of_pos begun.laid.2.1.cards (by decide)) src (((closing u n).2.resolve_right fun z => by simp [(K.of.own _ src).2.1] at z).far far₆)⟩
  · rwa [funext fun z => congrArg (· + _) (owed_reads f fun t m j n i e => (far₆.tables i (h.under (reads t m j n i e)) z).trans
      (far.tables i (h.under (reads t m j n i e)) z).symm)]
end Readable.Direct
