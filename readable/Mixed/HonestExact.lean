-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- A stage with exact constraints and houses, for the honest prover. -/
import Floats.HonestExact
import Mixed.HonestAdvised
set_option linter.unusedSectionVars false
noncomputable section
attribute [-instance] Readable.Direct.decoded
namespace Readable.Direct.Ho
open List
variable [Setting] [Unclassed] {A : Aim} {a : Spot'} {g : Aside} {lo : ℕ → Prop} {named : List Dy.Atom.V} {σ : Hid → Sides} {s : Floats.V} {l : Lodging.V} {d : Descent.V}
local notation "c" => cardCount
theorem closeAll {y w t} {l : List ℕ} (s : Floats.V × Lodging.V) (h : Borne a y w t) (u : Supplied A a d) :
    hp A (l.forM fun i => (StateT.lift (closeRows.V i) : Ho.LV Unit)) (s, d, w.1) w.2 fun _ p L => ∃ w', p = (s, d, w') ∧ Borne a y (w', L) t := by
  let _ := A.walk; let _ := A.judge
  induction l generalizing w with | nil => exact hp_pure ⟨_, rfl, h⟩ | cons n l ih => ?_
  refine hp_bind (hp_lift (hp_bind (hp_get ?_)))
  rcases e : d.commitments[n]? with _ | q | q | q <;>
    first | exact fun _ _ => trivial | exact hp_lift (hp_mono ((u n _ e).closes h) fun _ _ _ => ih)
theorem hp_when {L p} [Decidable p] {β} {m : Ho.LV Unit} {k : Ho.LV β} {s Q} (P) (h : p → hp A m s L fun _ => P) (h' : ¬p → P s L)
    (g : ∀ s L, P s L → hp A k s L Q) : hp A (if p then m >>= fun _ => k else k) s L Q :=
  letI := A.judge; hp_ite (fun e => hp_then (h e) fun _ => g) fun e => g _ _ (h' e)
theorem newMasks (h : Poised A lo named s d a g) : hp A maskTable.V a.s a.L fun t u L => let b := a.below a.o u L
    a.On g b g ∧ Poised A lo named s d b g ∧ b.Masks t ∧ a.s.count ≤ t.id := by
  let _ := A.judge
  unfold maskTable.V; hp_step; refine hp_wp (wp_fresh fun n le => ?_); hp_step; rename_i room
  generalize e : Table.V.mk .. = t; obtain rfl : n = t.id := by rw [← e]
  have is : ((a.L.mind.set "table" t.id (·.maskBits t)).get "table") = Function.update (a.L.mind.get "table") t.id (·.maskBits t) := Mind.get_set
  obtain ⟨k, u⟩ := h.tables (f := (·.set "table" t.id (·.maskBits t))) (le.trans t.id.le_succ) (fun _ => Mind.get_set_ne)
    (fun i lt => by rw [is, Function.update_of_ne (lt.trans_le le).ne]) (.pi fun j => by
      simp only [Mind.tabs, is, Function.update_apply]; split; exacts [maskBits_settled, h.stands.1.tables.map (· j)])
  have bits x : (a.L.think (·.set "table" t.id (·.maskBits t))).tables x t.id = x.maskBits t := congrFun ((congrFun is _).trans (Function.update_self ..)) x
  have rows : Table.rows.V t = 44 := by rw [← e]; simp [Table.rows.V, roundUp, ceilDiv]
  refine ⟨k, u, ⟨⟨e ▸ rfl, e ▸ rfl, rows⟩, e ▸ of_decide_eq_true room, ⟨e ▸ ⟨rfl, nofun, four_pos, Nat.zero_le _, nofun⟩, t.id.lt_succ_self, fun x _ => ⟨?_, fun _ _ _ _ _ _ _ _ _ _ =>
    ⟨fun _ _ => (congrArg Bit (congrFun (bits x) _)).mpr (maskBits_bit _), ?_⟩⟩⟩, bits, h.spent.mono rfl le⟩, le⟩
  · refine (congrArg _ (bits x)).trans (.trans (funext fun l => ?_) (bits x).symm); unfold Hid.maskBits KL.clip; split <;> simp [*]
  · rw [rows, ← e]; constructor <;> simp; omega
theorem lodged_waits (h : a.Lodged g σ l) (z) : a.Lodged g σ { l with waits := z } :=
  { h with keyed := { h.keyed with keys e D μ p := { h.keyed.keys e D μ p with } } }
theorem poised_grow (h : Poised A lo named s d a g) {N : Set ℕ} {n} (k : ∀ i ∈ N, n ≤ i ∧ i < a.s.count)
    (old : ∀ t ∈ a.w.1.syndromes ++ a.w.1.copies.map (·.whole), t.id < n) : Poised A lo named s d a (g.grow N) := { h with
  stands := ⟨h.stands.1.grow fun i m => (k i m).2, h.stands.2⟩, low i m := (h.low i m).imp_left .inl
  idle := h.idle.grow ⟨fun Y m z => (old Y (mem_append_left _ m)).not_ge (k _ z).1, fun y m z => (old _ (mem_append_right _ (mem_map_of_mem m))).not_ge (k _ z).1⟩
  pages := { h.pages with rooted y m := (h.pages.rooted y m).imp_left .inl } }
/-- A tenant's copy has entries of its tenant. -/
theorem tenant_sheer {x y : Tenant.V} {X q e m k} (C : x.Copied X q e m k y) (B : X.Built) (own : x ∈ X.tenants) (pos : 0 < c) (right : a.Right k.whole)
    (some : 0 < k.whole.J1 * k.whole.A * Table.rows.V k.whole) (is : ∀ h, a.L.path h → k.IsBy q (a.θ h) (a.θ h)) (u : a.Sheer x.id) : a.Sheer k.whole.id := by
  obtain ⟨-, -, -, -, J2, J1, A, -⟩ := C.whole; obtain ⟨p1, -, p2, -⟩ := B.pos own
  simp only [CanonicallyOrderedAdd.mul_pos] at some
  have box (P : List ℕ → Prop) (l) (i : KL.In l (k.whole.slab.shape c)) (all : ∀ card < c, ∀ j < k.whole.J1, ∀ b < k.whole.A,
      ∀ row < Table.rows.V k.whole, ∀ lane < 32, P [card, j, b, Table.rows.V k.whole * 0 + row, lane]) : P l := by
    rw [show k.whole.slab.shape _ = [c - 1, k.whole.J1 - 1, k.whole.A - 1, Table.rows.V k.whole - 1, 31] by simp [Slab.shape, Table.V.slab, J2]] at i
    obtain _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, ⟨⟩⟩⟩⟩⟩⟩ := i
    simpa using all _ (by omega) _ (by omega) _ (by omega) _ (by omega) _ (by omega)
  have cut z (p : a.L.path z) := (right.2.2 z p).1
  refine ⟨right.2.1, fun z z' p p' same => (cut z p).symm.trans ((KL.clip_congr fun l i => box (fun l => _ = a.θ z' _ l) l i fun _ n j v b w _ r _ t => ?_).trans
    (cut z' p')), fun z p l _ => cut z p ▸ ?_⟩
  · let G := ceilDiv x.toTable.A q.g; let N := k.whole.A * j + b
    have lt : N < x.toTable.J1 * x.toTable.J2 * G := (digits_lt v w).trans_eq (by rw [A, ← Table.chunks.V, ← J1]; ring)
    have G₀ : 0 < G := Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt lt)
    have at' z p := is z p _ (C.queried ▸ mem_singleton_self _)
    simp only [Table.chunks.V, Nat.mul_div_cancel_left _ (Nat.mul_pos p1 p2)] at at'
    replace at' z p := at' z p (N / G / x.toTable.J2) (Nat.div_lt_of_lt_mul (Nat.div_lt_of_lt_mul (by rwa [mul_comm, mul_comm x.toTable.J2])))
      _ (Nat.mod_lt (N / G) p2) _ (Nat.mod_lt N G₀) _ n _ r _ t
    simp only [zero_add, show ceilDiv _ _ = G from rfl, Nat.div_add_mod, N, two_digits w, Copy.V.source'] at at'
    refine (at' z p).trans (.trans ?_ (at' z' p').symm)
    simp only [Slab.entry, Placed.V.slab, Table.V.slab, show a.θ z x.toTable.id = a.θ z' x.toTable.id from u.2.1 z z' p p' same]
  · unfold KL.clip; split; swap; · exact .inl rfl
    exact box (fun l => Bit (a.θ z k.whole.id l)) l ‹_› fun _ n j v b w _ r _ t => ((right.2.2 z p).2 j v 0 (J2 ▸ one_pos) b w _ n _ t).1 _ r
theorem returned_sheer (h : a.Lodged g σ l) (idle : a.Idle g) (pos : 0 < c) {k} (m : k ∈ l.returned a.w.1) {t} (src : t ∈ k.source) :
    t.hashed = false ∧ (a.Sheer t.id → a.Sheer k.whole.id) := by
  obtain ⟨some, m | ⟨C, u, m⟩⟩ := returned_cases m
  · have K := idle.copies k m; exact ⟨(K.of.own _ src).2.1, K.sheer pos src⟩
  obtain ⟨housed, X, z, v, K, hX, is⟩ := h.houses C u
  obtain ⟨d, -, -, each, len⟩ := K.each; obtain ⟨i, lt, rfl⟩ := getElem_of_mem m
  have lt' : i < (C.copies.zip C.tenants).length := by simp [← len, lt]
  have e := each.get (each.length_eq ▸ lt') lt'; simp only [get_eq_getElem, getElem_zip] at e
  have own : X.ownWords = false := by rw [e.source] at some; split at some <;> simp_all
  rw [e.source, own] at src; cases src
  have q := K.built.2.pos (getElem_mem (len ▸ lt)); rw [Tenant.V.rows, e.tenant.1] at q
  exact ⟨Bool.eq_false_iff.2 fun z => by simpa [K.plain.1, own] using K.built.1.free _ (getElem_mem _) z, tenant_sheer e K.built.1 (getElem_mem _) pos (e.tenant.1 ▸ housed.1 _ (getElem_mem _)) (Nat.mul_pos (Nat.mul_pos q.1 q.2.1) q.2.2.2) (is _ m)⟩
attribute [local irreducible] beginAdvised.V endAdvised.V lateClaim.V LateSum.close.V descend.V maskTable.V closeRows.V prime
/-- **A stage.** Tables whose side is off are idle. -/
theorem hp_stage (h : Poised A lo named s d a g) (lodged : a.Lodged g σ l) {x : Due.V} {after} {first : First} (fine : Fine l x lo d a.w) (kept : x.Kept lo named a)
    (based : ∀ t ∈ x.closing, t.id ≺ g.base)
    (vacant : l.bits.isSome → ∀ t ∈ x.closing, ∀ τ ∈ l.tenancies.lookup t.id, ∀ h, a.L.path h → (σ h).at τ.bit τ.side = false → τ.Idles t (a.θ h))
    {G : _ → Ledger → Prop} (mono : ∀ b L L', L ≤ L' → G b L → G b L') (during : ∀ b g d₁ d w, a.Far b → Afoot A b g d₁ d w →
      A.Goes after d w fun y d' w' => Afoot A b g d₁ d' w' ∧ G y w'.2) :
    hp A (exactPlain.V x after first []) ((s, l), d, a.w) a.L fun y p L => ∃ ν g', let b : Spot' := ⟨p.2.2, L, ν⟩
      a.Far b ∧ Poised A lo named p.1.1 p.2.1 b g' ∧ b.Lodged g' σ p.1.2 ∧ l.After p.1.2 ∧ Unlet p.1.2 p.1.1 b.s.count ∧
      p.2.1.commitments = d.commitments ∧ G y.2.1.1 L ∧ y.1 = p.1.2.returned p.2.2.1 ∧
      ∀ k ∈ y.1, ∀ t ∈ k.source, ∀ u ∈ x.closing, u.id = t.id → u = t ∧ b.Sheer k.whole.id := by
  let _ := A.judge; let _ := A.walk
  have inner b g (k : a.Far b) (u : Amidst A b g 0 d) : A.Goes after d (b.w, b.L) fun y d' w => ∃ ν, let b' : Spot' := ⟨w.1, w.2, ν⟩
      b.Level g b' ∧ Amidst A b' g 0 d' ∧ d'.commitments = d.commitments ∧ G y w.2 :=
    (during b _ _ _ _ k u.2).mono fun _ _ _ q => let ⟨ν, e⟩ := Amidst.afoot u.1 q.1; ⟨ν, e.1, e.2, (near_same q.1.near).1, q.2⟩
  have duty (b : Spot') (_ : a.Far b) : Duty.none.Kept first.lead b.L b.θ (exactly x.named <| b.θ ·) := kept_none rfl nofun fun _ _ => nofun
  unfold exactPlain.V; extract_lets tables closed none'
  refine hp_bind (hp_get (hp_iteThen (fun masks p L => ∃ b, p = (_, d, b.w) ∧ L = b.L ∧ a.On g b g ∧ a.Same b ∧ Poised A lo named s d b g ∧
    ∀ t ∈ masks.toList, b.Masks t ∧ a.s.count ≤ t.id) (fun _ => hp_pure ⟨_, rfl, rfl, .refl h.stands.1.toBase, .refl, h, forall_mem_nil _⟩) (fun _ => ?_) ?_))
  · obtain ⟨⟨_, _, _, _, _, _⟩, _⟩ := a; hp_use newMasks h; exact fun _ _ _ q => ⟨_, rfl, rfl, q.1, .refl, q.2.1, forall_mem_singleton.2 q.2.2⟩
  rintro masks _ _ ⟨b₀, rfl, rfl, k₀, same₀, h₀, M⟩
  refine hp_bind (hp_get (hp_then (P := fun _ p L => (∃ z, p = ((s, { l with waits := z }), d, b₀.w)) ∧ L = b₀.L)
    (hp_either (fun _ => hp_pure ⟨⟨_, rfl⟩, rfl⟩) fun _ => hp_modifyGet ⟨⟨_, rfl⟩, rfl⟩) ?_))
  rintro _ _ _ ⟨⟨waits, rfl⟩, rfl⟩
  let N₀ : Set ℕ := {i | ∃ t ∈ masks.toList, t.id = i}
  have fresh i (m : i ∈ N₀) : a.s.count ≤ i ∧ i < b₀.s.count := let ⟨t, u, e⟩ := m; e ▸ ⟨(M t u).2, (M t u).1.right.2.1⟩
  replace h₀ := poised_grow h₀ fresh (by
    rw [same₀.2.2.2.1, same₀.2.2.1]; exact forall_mem_append.2 ⟨fun Y m => (h.idle.syndromes Y m).1.2.1, forall_mem_map.2 fun y m => (h.idle.copies y m).lt⟩)
  have lodged₀ : b₀.Lodged (g.grow N₀) σ l := (lodged_grow lodged fun i m => (fresh i m).1).on
    (h.idle.grow ⟨fun Y m z => (h.idle.syndromes Y m).1.2.1.not_ge (fresh _ z).1, fun y m z => (h.idle.copies y m).lt.not_ge (fresh _ z).1⟩) { k₀ with base := rfl } same₀
  have lets i (m : l.Lets i) : i < a.s.count ∧ ∃ t ∈ x.closing, t.id = i := let ⟨t, u, e⟩ := fine.2.2.keys i m; ⟨e ▸ (kept.closing t u).1.2.1, t, u, e⟩
  rw [show x.held = [] from fine.1.held]
  hp_use hp_beginAdvised h₀.stands h₀.idle (lodged_waits lodged₀ waits) h₀.pages (forall_mem_append.2 ⟨fun t m => ⟨(kept.closing t m).1.on k₀, .inl (based t m)⟩,
      fun t m => ⟨(M t m).1.right, .inr ⟨t, m, rfl⟩⟩⟩)
    (forall_mem_append.2 ⟨fun t m => (kept.laid t m).imp_right (·.trans_le k₀.count), fun t m => ⟨(M t m).1.right.1.paged, (M t m).1.right.2.1⟩⟩)
    (fun i m => (lets i m).imp (·.trans_le k₀.count) fun ⟨t, u, e⟩ => .inl ⟨t, mem_append_left _ u, e⟩) fun e => forall_mem_append.2 ⟨fun t m τ u z p v => by
      simpa only [Tenancy.Idles, Table.V.Columns, Slab.entry, Table.V.slab, k₀.tables _ (kept.closing t m).1.2.1 z] using vacant e t m τ u z (k₀.grown.le.path p) v,
      fun t m τ u => ((lets _ ⟨e, Option.isSome_of_mem u⟩).1.not_ge (M t m).2).elim⟩
  rintro ⟨st, ripe⟩ ⟨_, d, w₁⟩ L₁ ⟨waiting, ν₁, g₁, N, houses, rfl, rfl, k₁, st₁, begun, pages, unlet, once, sub⟩; dsimp only at *
  replace M t m := (M t m).1
  set l₂ : Lodging.V := { l with waits, houses := houses ++ l.houses }
  have low n m := h.under (h.weights n m); have base : g.base ⊆ g₁.base := k₁.base ▸ fun _ m => .inl (.inl m)
  refine hp_bind (hp_lift (hp_walks (inner _ g₁ (k₀.far.trans k₁.far) (.of (r := 0) (h₀.owed k₁.far ▸ st₁) h.fine ((k₀.far.trans k₁.far).supplied h.supplied low)
    (by simp [Descent.V.readings, h.shared]))) ?_))
  rintro y d₂ w₂ L₂ ⟨ν₂, lev, mid, com, told⟩; have st₂ := mid.stands; dsimp only at *
  let b₂ : Spot' := ⟨w₂, L₂, ν₂⟩; have far : a.Far b₂ := (k₀.far.trans k₁.far).trans lev.1.far
  replace begun := begun.on lev.1 lev.2.1; replace pages := pages.far st₁.1.base lev.1.far le_rfl
  have supplied {e d'} (k : a.Far e) (u : d'.commitments = d₂.commitments) : Supplied A e d' := by
    rw [Supplied, u, com]; exact k.supplied h.supplied low
  have zero {e} (k : a.Far e) t (m : t ∈ x.rules) : t.Sound ∧ ∀ z, e.L.path z → t.Zero (e.θ z) := let ⟨u, w, n⟩ := kept.rules t m
    ⟨u.sound, fun z p η i => (u.val_reads fun j m => k.tables j (h.under (w j m)) z).trans (n z (k.grown.le.path p) η i)⟩
  let Mid (z : Option (LateClaim.V × Cells)) (p : (Floats.V × Lodging.V) × Descent.V × All) (L : Ledger) := ∃ e : Spot', b₂.Far e ∧ e.θ = b₂.θ ∧ e.Steady g₁ ∧
    (p.1.2 = l₂ ∧ p.1.1.rooted = waiting ++ []) ∧ e.BegunIn g₁ σ l₂ st ∧ e.Pages g₁ p.1.1 ∧ e.L.SpentUnder e.s.count ∧ (d₂.Near p.2.1 ∧ p.2.1.Fine ∧ p.2.1.shared = []) ∧ (∃ l', p.1.1.riders = s.riders ++ l' ∧ e.L.Ridden l' ∧
      Borne e (e.owing (g₁.plus 0)) (p.2.2, L) fun θ μ => p.2.1.owed θ + z.elim 0 (fun z => z.1.pending z.2 θ) + riding l' θ μ) ∧
    (∀ y ∈ p.1.1.carried, y.Fine ∧ (∀ i ∈ y.x.reads, lo i) ∧ e.L.Carrying (fun h => up named (a.θ h)) y) ∧
    ∀ y ∈ z, y.1.cells = []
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
    have I := fine.1.inputs _ _ _ M.laid (fun y m => (h.carried y (back y m)).1) st₂.1.d.1.queries far.queries
    hp_use hp_ledClaim I (does_plain first) (fun w m n => by_contra fun e => ((if_neg e).mp (sized.2 z₀ (far.grown.le.path p₀) w m 0)).1 n) st₂.1.sure M.room
      M.bits M.spent (forall_mem_append.2 ⟨forall_mem_flatMap.2 fun t m j n => (((kept.exact t m).1 j n).far far).2.1,
        forall_mem_flatMap.2 fun t m j n => ((h.low j ((kept.atoms t m).1 j n)).2.far far).2.1⟩) (duty _ far)
      (fun z p t m η n => ((I.rules t m).val_reads fun j e => up p.1 j ((kept.exact t m).1 j e)).trans ((kept.exact t m).2 z (far.grown.le.path p.1) η n))
      (fun z p t m n => by
        unfold Dy.Atom.V.Short; rw [(I.good t m).fine.reads _ _ fun j e => up p j (h.low j ((kept.atoms t m).1 j e)).2]
        exact (kept.atoms t m).2 n z (far.grown.le.path p))
      fun y m => let ⟨f, e, n⟩ := h.carried y (back y m); n.congr f far.grown fun z p j m => up p j (h.low j (e j m)).2
    rintro z _ L₃ ⟨n, o₃, s₃, rfl, went, ⟨post, _, made, -⟩, spent, carrying, noted, right⟩; dsimp only at *
    obtain ⟨k₃, θ, st₃, -⟩ := st₂.late (n := n) went
    replace begun := begunIn_retouch (own := L₃.own) (fun _ _ => rfl) (begun.on k₃ ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩)
    replace k₃ := k₃.far' went.sure; have far₃ := far.trans k₃
    have wrote : ∀ y ∈ z.toLateSum.named, L₃.Wrote y := by
      have : ∀ y ∈ z.returned, L₃.Wrote y := made.same.2.2.1 ▸ forall_mem_append.2 ⟨forall_mem_map.2 fun y m => (old far₃ y (back y m)).2.2.wrote,
        (duty _ far₃).gaps.wrote⟩
      rw [LateSum.V.named, made.numbers, range_add, map_append, ← made.next.2]
      refine forall_mem_append.2 ⟨forall_mem_append.2 ⟨this, forall_mem_append.2 ⟨forall_mem_map.2 (carrying · · |>.wrote), fun y m => noted.wrote y ?_⟩⟩, this⟩
      simpa [Rest.last, LateClaim.V.rest, made.next.1, Number.later, add_assoc] using m
    hp_step; rename_i reach
    refine hp_walks (hp_closing made.fine (.of (θ ▸ st₃) mid.2.fine (supplied far₃ rfl) reading) wrote (fun e D μ p n => ?_) (zero far₃)) ?_
    · have p' := far₃.grown.le.path p.path; have is i (l : List ℕ) (m : l.length ≠ 4) : z.read (L₂.tables e) i l = L₂.tables e i l := if_neg m
      refine ⟨_, _, θ ▸ ⟨fun y m _ _ _ _ _ _ _ _ _ _ _ _ => ?_, fun y m k _ => ?_, fun y m => lifts_ranged ((wrote _ (mem_append_left _ (mem_map_of_mem m))).ranged p),
        fun y m i u j t => ⟨(ZMod.coe_valMinAbs _).symm, (does_plain first).small _ post _ _ _ (mem_zipIdx_iff_getElem?.1 m) i u j t⟩⟩, right e D μ p n⟩
      · have bit l (n : l.length = 5) : Bit (L₂.tables e y.1.id l) := by
          have sheer (u : a.Sheer y.1.id) := (u.far far).2.2 e (k₃.grown.le.path p.path) l n
          rcases (of_decide_eq_true (all_eq_true.1 reach y m)).imp_right mem_cons.1 with u | u | u
          · exact sheer (h.low _ (fine.1.stays _ (.inl u)).1).2
          · exact u ▸ (congrArg Bit (congrFun (M.bits e) l)).mpr (maskBits_bit l)
          refine (mem_append.1 u).elim (fun u => ?_) (sheer <| kept.copies _ ·); obtain ⟨t, u, n'⟩ := mem_map.1 u
          exact sheer (n' ▸ (kept.closing t u).2)
        simp only [Slab.entry, Table.V.slab]; rw [is _ _ (by simp)]
        exact ⟨by simp, by rcases bit [_, _, _, _, _] rfl with u | u <;> rw [u] <;> simp [ZMod.valMinAbs_def_pos, ZMod.val_one, prime]⟩
      have e' : L₂.tables _ _ = _ := far.tables _ (h.under (sized.1 _ (made.weights y m))) e; have := sized.2 e p' _ (made.weights y m) k
      dsimp only at *; simp only [is _ [_, _] (by simp), is _ [_, _, _] (by simp), ZMod.coe_valMinAbs, e', true_and]
      split_ifs at *; exacts [this, fun _ => this.2]
    rintro ⟨new, l', cells⟩ d₄ w₄ L₄ ⟨near, f, alone, paged, ridden, k⟩; replace pages := pages.far st₂.1.base k₃ le_rfl
    refine hp_modifyGet ⟨_, k₃, θ, st₃.1, ⟨rfl, rfl⟩, begun, { pages with made := forall_mem_append.2 ⟨paged, pages.made⟩ },
      spent.mono rfl (M.right.2.1.trans_le k₃.count), ⟨near, f, alone⟩, ⟨l', rfl, ridden, k⟩, forall_mem_append.2 ⟨fun y m => old far₃ y ?_, fun y m => ?_⟩, ?_⟩
    · rw [partition_eq_filter_filter] at m; exact mem_of_mem_filter m
    · have e := (kept.atoms _ (made.carried y m).2).1
      exact ⟨(made.carried y m).1, e, (carrying y m).congr (made.carried y m).1 (grown_refl went.sure) fun _ p j n => (up (k₃.grown.le.path p) j (h.low j (e j n)).2).symm⟩
    · rintro _ ⟨⟩; exact post.1
  refine hp_when (Mid z) (fun e => ?_) (fun e => (if_neg e).mp u) ?_
  · obtain ⟨rfl, rfl, rfl⟩ := (if_pos e).mp u
    exact hp_lift (hp_walks (mid.2.descend (zero far) (by simp)) fun _ _ _ _ ⟨k, _, e⟩ =>
      ⟨b₂, (Spot'.On.refl (g := g) st₂.1.toBase).far, rfl, st₂.1, ⟨rfl, rfl⟩, begun, pages, spent, ⟨k.near, k.fine, e⟩, ⟨[], (append_nil _).symm, ⟨[], nofun, nofun⟩,
        (Firm.floor (A := A)).forget (k.firm.shift fun _ _ _ _ _ => by simp [riding, b₂])⟩, old far, nofun⟩)
  rintro ⟨⟨s₄, _⟩, d₄, S, B, q, i, o, u⟩ L₄ ⟨e, k, θ, steady, ⟨rfl, rooted⟩, begun, pages, spent, ⟨near, f, alone⟩, ⟨l', riders, ridden, borne⟩, carried, late⟩
  dsimp only at *; have far₃ := far.trans k; replace near := (near_same near).1
  hp_use closeAll (s₄, l₂) borne (supplied far₃ near)
  rename_i read; rintro _ _ L₅ ⟨w₅, rfl, ν₅, p, b, claim, -⟩; obtain ⟨steady₅, k₅, same, owing⟩ := steady.past p b
  have far₅ := far₃.trans k₅.far; have stays i m := (fine.1.stays i m).1; have θ₅ := p.tables.trans θ
  have none θ : z.elim 0 (fun z => z.1.pending z.2 θ) = 0 := by
    rcases z with _ | z; · rfl
    simp [LateSum.V.pending, show z.1.cells = [] from late z rfl]
  rw [h.riders, nil_append] at riders
  hp_use hp_endAdvised (r := fun h => d₄.owed (b₂.θ h) + 0) steady₅ (fun h D μ m n => by
      convert claim h D μ m n using 2
      simp only [owing, riders, Spot'.θ, p.tables, θ, none]; simp [Spot'.owing, Aside.plus])
    (begun.on k₅ same) (pages.far steady.base k₅.far le_rfl) f (supplied far₅ near) (fun n m => (low n (com ▸ near ▸ m)).trans_le far₅.count)
    (fun i m => base (h.low i (stays i (.inl m))).1) (riders ▸ ridden.grown k₅.grown)
  rintro ⟨ks, sheet, us⟩ ⟨⟨_, l₆⟩, d₄, w₆⟩ L₆ ⟨_, _, _, ν₆, g₆, rfl, after, rfl, k₆, own, base₆, st₆, idle, lodged₆, pages, fewer, is, sources⟩
  have far₆ := far₅.trans k₆; replace k₅ := k₅.far.trans k₆
  have reads t m f n i j : lo i := stays i (com ▸ near ▸ (of_decide_eq_true (all_eq_true.1 (all_eq_true.1 (all_eq_true.1 (of_decide_eq_true read).2.2 t m) f n) i j)).2)
  refine hp_pure ⟨ν₆, g₆, far₆, ⟨?_, idle, pages, rfl, f, alone, supplied far₆ near,
    fun n m => h.weights n (com ▸ near ▸ m), reads, fun i m => (h.low i m).imp (base₆ ▸ base ·) (·.far far₆), spent.mono (own.trans p.after.own) k₅.count,
    fun y m => let ⟨u, n, z⟩ := carried y m; ⟨u, n, z.congr u k₅.grown fun _ _ i m => far₆.up (h.under (n i m)) _⟩⟩, lodged₆, after,
    fun i m => ⟨(lets i (after.lets m)).1.trans_le far₆.count, fun y n => (unlet i (after.lets m)).2 y (rooted ▸ fewer n :)⟩, near.trans com,
    mono _ _ _ (k.trans k₅).grown.le told, is, fun y m t src u n e => ?_⟩
  · rwa [funext fun z => congrArg (· + _) (owed_reads f fun t m j n i e => (far₆.tables i (h.under (reads t m j n i e)) z).trans
      (far.tables i (h.under (reads t m j n i e)) z).symm)]
  · obtain ⟨free, sheer⟩ := returned_sheer lodged₆ idle (begun.laid.2.2.1 ▸ begun.laid.2.1.cards_pos) (is ▸ m) src
    obtain rfl : u = t := inj_on_of_nodup_map once (mem_append_left _ n) ((sub t (sources y m t src)).resolve_right (by simp [free])) e
    exact ⟨rfl, sheer ((kept.closing u n).2.far far₆)⟩
end Readable.Direct.Ho
