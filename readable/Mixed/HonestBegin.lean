-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Root A of a stage with houses, for the honest prover. -/
import Mixed.HonestLater
import Mixed.Housing
import Direct.HonestBegin
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical
attribute [-instance] Readable.Direct.decoded
namespace Readable.Direct
open KL hiding State
open Finset Stand
variable [Setting] [Unclassed] {A : Aim} {a a' : Spot'} {g g' : Aside} {σ : Hid → Sides} {l : Lodging.V} {d : Descent.V} {r : Hid → F} {x : Stage.V}
local notation "c" => cardCount
/-- hp_step, which stops at steps of S that have lemmas. -/
macro "hp_stage" : tactic => `(tactic| repeat (with_reducible_and_instances first
  | refine hp_bind ?_ | refine hp_pure ?_ | refine hp_get ?_ | refine hp_modifyGet ?_ | refine hp_ghost ?_ | dsimp only [LiftSem.lift, id]
  | refine hp_wp (wp_require fun _ => ?_)
  | (fail_if_success refine (?_ : wpg (StateT.lift (hashTables.V _ _)) _ _ _)); (fail_if_success refine (?_ : wpg (StateT.lift (drawFingerprint.V _ _)) _ _ _))
    (fail_if_success refine (?_ : wpg (StateT.lift (StateT.lift (StateT.lift commitSigns.V))) _ _ _)); refine hp_lift ?_))
theorem hp_giveBits {oracle part n sides} (st : a.Stands g r) (low : oracle < a.s.count) (bits : ∀ h, a.L.path h → ∀ j < n,
      Bit (∑ k ∈ range 4, (fraction (2 ^ (64 * k)) (2 ^ 133) : ℤ) * a.θ h oracle [part, j, k])) :
    hp A (giveBits.V oracle part n sides) (⟨[], [], [], none, default, default, false, [], [], none⟩, d, a.w) a.L fun _ p L => ∃ ν b s,
      p = (⟨sides, [], [], some (oracle, part), b, default, false, [], [], none⟩, d, (a.below a.o s L).w) ∧ L = a.L ∧ b.shape = [n] ∧
      a.Till g ⟨p.2.2, L, ν⟩ g r ∧ Spot'.Keyed ⟨p.2.2, L, ν⟩ (fun h => .read (some (oracle, part)) (a.θ h)) p.1 := by
  let _ := A.judge
  unfold giveBits.V
  hp_sure wp_newSecret st.1.stateFine; rename_i dvd; rintro b s ⟨gains, shape, entry, odd, new, old⟩
  let σ (h : Hid) : Sides := .read (some (oracle, part)) (a.θ h)
  have t := st.gains (r' := r) (ν := fun h => Function.update (a.ν h) b.key fun i => if InBox i b.shape then (σ h).val (i.getD 0 0) 0 else 0) gains
    (fun _ _ m => Function.update_of_ne (fun e => by have := m.1; omega) ..) fun _ _ _ _ _ _ => (add_zero _).symm
  have fixed : s.Fixed b.key := ⟨old, fun m => let ⟨_, _, f⟩ := st.1.sure.shape; Nat.not_even_iff.2 odd (f.pending _ (gains.pending ▸ m)).1⟩
  refine hp_modifyGet ⟨_, b, s, rfl, rfl, shape, t, fun _ _ => rfl, fun h p q m j lt => ?_, by rintro _ ⟨⟩; exact low.trans_le t.1.count,
    fun h D μ m => ⟨nofun, fun _ => ⟨n, of_decide_eq_true dvd, ⟨Nat.odd_iff.2 odd, fixed, entry, shape⟩,
      fun i => (congrFun (m.2 _ (Nat.odd_iff.2 odd) fixed) i).trans (by dsimp only; rw [Function.update_self])⟩, nofun, nofun, rfl⟩, nofun⟩
  cases m; obtain e | e := bits h p j (by simpa [shape] using lt) <;> simp only [Sides.val, Sides.at, Sides.read, if_true, Option.mem_def, Option.some.injEq, exists_eq_left'] <;>
    erw [e] <;> simp
omit [Setting] in
theorem lift_forIn {m : Type → Type} [Monad m] [LawfulMonad m] {τ α} (l : List α) (f : α → PUnit → m (ForInStep PUnit)) :
    forIn l ⟨⟩ (fun y u => (StateT.lift (f y u) : StateT τ m _)) = StateT.lift (forIn l ⟨⟩ f) := by
  induction l with
  | nil => funext; simp [StateT.lift]; rfl
  | cons y l ih => funext s; simp only [List.forIn_cons, bind, StateT.bind, StateT.lift, bind_assoc, pure_bind]; congr; funext z; cases z; · simp; rfl
                   exact congrFun ih s
omit [Setting] in
theorem lift_bind' {m : Type → Type} [Monad m] [LawfulMonad m] {τ α β} (x : m α) (f : α → m β) :
    (StateT.lift (x >>= f) : StateT τ m β) = StateT.lift x >>= fun a => StateT.lift (f a) := by
  funext s; simp [bind, StateT.bind, StateT.lift]
omit [Setting] in
theorem forIn_two {m : Type → Type} [Monad m] [LawfulMonad m] {τ υ α β} (l : List α) (f : α → m β) (k : α → β → m PUnit) :
    forIn l ⟨⟩ (fun y _ => (StateT.lift (StateT.lift (f y)) : StateT τ (StateT υ m) β) >>= fun z => StateT.lift (StateT.lift (k y z)) >>= fun _ => pure (.yield PUnit.unit)) =
      StateT.lift (StateT.lift (forIn l ⟨⟩ fun y _ => f y >>= fun z => k y z >>= fun _ => pure (.yield PUnit.unit))) := by
  rw [← lift_forIn, ← lift_forIn]; simp only [lift_bind']; congr; funext y _; congr; funext z; congr; funext _ _ _; simp [StateT.lift, pure, StateT.pure, bind, StateT.bind]
theorem hp_prints (st : a.Stands g r) {tables : List Placed.V} {copies : List Copy.V} (right : ∀ t ∈ tables, a.Right t.toTable)
    (apart : (tables.map (·.toTable.id)).Nodup) (same : ∀ y ∈ copies, y.pieces.id = y.whole.id) (of : ∀ y ∈ copies, y.source = none →
      0 < a.w.2.d.queries.size ∧ y.Prints a.w.last (a.w.2.d.queries.size - 1) False ∧ a.Right y.pieces ∧ (∀ d ∈ y.queried, a.Right d.table.toTable) ∧
      ∀ h, a.L.path h → y.Is a.w.last (a.θ h) (a.θ h)) :
    hp A (StateT.lift (drawFingerprint.V tables copies)) a.w a.L fun x w L => ∃ u v, w = (a.below a.o (a.s.at u v) a.L).w ∧ L = a.L ∧
      ∀ f ∈ x, (f.Formed a.w.2.b.hashed False ∧ f.Roomy ∧ ∀ θ, f.Codes θ (f.shown θ)) ∧ ∀ y ∈ f.tables, (∃ t ∈ tables, t.toTable.id = y.toTable.id) ∧
        ∀ h, a.L.path h → y.slab.Bits c (f.shown (a.θ h)) ∧ y.Agrees (g.Ω h) (f.shown (a.θ h)) := by
  let _ := A.judge
  refine hp_lift (hp_of (wp_drawFingerprintCoded False.elim 0 0) ?_)
  rintro x _ ⟨⟨u, v, rfl⟩, -, all⟩
  refine ⟨u, v, rfl, rfl, fun f m => ?_⟩
  obtain ⟨is, formed, -⟩ := all f m; have codes := codes_of is formed apart (fun t m => (right t m).1) same fun y m n => (of y m n).2.1
  refine ⟨⟨formed, codes⟩, fun y k => ?_⟩
  have bits h p := bits_of is (codes.2 (a.θ h)) (fun t m => ⟨(right t m).1, ((right t m).2.2 h p).2⟩)
    (fun y m n => ⟨(of y m n).2.1, ((of y m n).2.2.1.2.2 h p).2⟩) y k
  have held := formed.held y k; replace codes h := codes.2 (a.θ h) y k; simp only [code_eq] at codes
  obtain ⟨z, m, e⟩ := (is.mem fun s l => ∃ z ∈ printedOf tables copies, s = z.1 ∧ l = z.2.map fun d => (d, a.w.2.d.picksOf d)).2 (fun z m => ⟨z, m, rfl, rfl⟩) y k
  obtain ⟨t, u, ⟨-, -, rfl⟩ | ⟨z, b, alike, none, rfl⟩⟩ := of_printed m
  · obtain ⟨_, _, _⟩ := y; obtain ⟨rfl, rfl⟩ := e
    refine ⟨⟨t, u, rfl⟩, fun h p => ⟨bits h p, ?_⟩⟩
    have := st.words (right t u) held.2 p
    exact agrees_of_ownCoded formed k rfl this.1 fun _ h0 _ h1 _ h2 _ h3 _ h4 _ h5 => (codes h _ h0 _ h1 _ h2 _ h3 _ h4 _ h5).trans (this.2 _ h0 _ h1 _ h2 _ h3 _ h4 _ h5)
  · obtain ⟨pos, o, -, sources, w⟩ := of z b none; have ok := st.1.d.1.1 a.w.last (get_mem (by omega))
    refine ⟨⟨t, u, alike.symm.trans (e.1 ▸ same z b)⟩, fun h p => ⟨bits h p, ?_⟩⟩
    rw [e.2, if_neg (by simpa using List.ne_nil_of_mem o.head), List.forall_mem_map] at held
    rw [o.forms e.2] at codes; unfold Printed.V.slab at codes held; rw [e.1] at codes held
    have words d (m : d ∈ z.queried) := st.words (sources d m) ⟨(held.2.2 d m).1, (held.2.2 d m).2.1, if n : z.forms = [] then
      (hashed_rows ((o.each d m).2.2.2.1.trans n)).le else (held.2.2 d m).2.2.1.trans_eq ((o.each d m).2.2.2.2 n).2.2.2.symm⟩ p
    refine o.agrees formed k e ok rfl (fun d m => (words d m).1) fun d m j1 h1 j2 h2 i hi card hc lane hl row hr => ?_
    have lt := (o.mem m).2.2 j1 h1 j2 h2 i hi; have is r hr := w h p d m j1 h1 j2 h2 i hi card hc r hr lane hl
    refine (codes h _ hc _ (Nat.div_lt_of_lt_mul (mul_comm z.whole.J1 _ ▸ lt)) _ (Nat.mod_lt _ o.pos.1) 0 (o.one ▸ one_pos :) _ hr _ hl).trans ?_
    simp only [Copy.V.source', Copy.V.row, none, Option.filter_none, Option.elim, ← ok.lies.half] at is
    replace words r u := (words d m).2 _ hc _ h1 (a.w.last.picked d.table (card / (c / a.w.last.sides)) j1 j2 i)
      (pickIn_lt (Nat.pos_of_dvd_of_pos ok.g (by decide)) hi _).1 _ h2 r u _ hl
    obtain ⟨-, -, -, like, kind⟩ := o.each d m; rw [like] at words
    by_cases n : z.forms = []
    · simp only [formsAt, if_pos n] at words ⊢
      refine (is row hr).trans ?_; split_ifs with u; exacts [words row u, (if_neg (hashed_rows (like.trans n) ▸ u)).symm]
    obtain ⟨q₁, q₂, -, q₄⟩ := kind n; rw [q₁, q₂, q₄] at words; rw [q₄] at is
    exact (forms_congr n fun r u => have u := u.trans_le (le_roundUp o.pos.2); (is r u).trans (if_pos u)).trans (words row hr)
theorem hp_printIn (st : a.Stands g r) {new : List House.V} {n} (lodged : a.Lodged g σ l) (of : ∀ y ∈ a.w.1.copies, a.Copied g y)
    (L : Lodges { l with houses := new ++ l.houses } x n) (bare : ∀ X ∈ new, X.copies = [] ∧ ∀ y ∈ X.tenants, a.Right y.toTable)
    (right : ∀ t ∈ x.tables, a.Right t.toTable) (apart : (x.tables.map (·.toTable.id)).Nodup) :
    hp A (StateT.lift (drawFingerprint.V (printedIn (new ++ l.houses) x.tables) (a.w.1.copies ++ (new ++ l.houses).flatMap (·.copies)))) a.w a.L fun y w L =>
      ∃ u v, w = (a.below a.o (a.s.at u v) a.L).w ∧ L = a.L ∧ ∀ f ∈ y, (f.Formed a.w.2.b.hashed False ∧ f.Roomy ∧ ∀ θ, f.Codes θ (f.shown θ)) ∧ ∀ y ∈ f.tables,
        ((∃ t ∈ x.tables, t.toTable.id = y.toTable.id) ∨ Lodging.V.Has { l with houses := new ++ l.houses } y.toTable.id) ∧
        ∀ h, a.L.path h → y.slab.Bits c (f.shown (a.θ h)) ∧ y.Agrees (g.Ω h) (f.shown (a.θ h)) := by
  let _ := A.judge
  have guest (k : Copy.V) (m : k ∈ (new ++ l.houses).flatMap (·.copies)) : k.pieces = k.whole ∧ (k.source = none → 0 < a.w.2.d.queries.size ∧
      k.Prints a.w.last (a.w.2.d.queries.size - 1) False ∧ a.Right k.pieces ∧ (∀ d ∈ k.queried, a.Right d.table.toTable) ∧
      ∀ h, a.L.path h → k.Is a.w.last (a.θ h) (a.θ h)) := by
    obtain ⟨C, u, v⟩ := List.mem_flatMap.1 m
    obtain ⟨housed, X, z, i, copied, housed', is⟩ := lodged.houses C ((List.mem_append.1 u).resolve_left fun w => by simp [(bare C w).1] at v)
    have w := of z i; have ok := st.1.d.1.1 a.w.last (get_mem (by have := w.some; omega))
    obtain ⟨e, ⟨y, j, whole⟩, more⟩ := copied.copy' w.of (Nat.pos_of_dvd_of_pos ok.g (by decide)) v
    refine ⟨e, fun none => ?_⟩
    obtain ⟨-, t, j', source, prints⟩ := more none; replace prints := prints False nofun
    refine ⟨w.some, prints, e ▸ whole ▸ housed.1 y j, fun d m => ?_, fun h p d m j1 h1 j2 h2 i hi => ?_⟩
    · have := List.mem_map_of_mem (f := fun d : Queried.V => d.table.toTable) m
      rw [source] at this; rw [List.mem_singleton.1 this]; exact housed'.1 t j'
    · have := is k v h p d m j1 h1 j2 h2 i
      rw [(prints.mem m).2.1, Nat.mul_div_cancel_left _ (Nat.mul_pos (Nat.zero_lt_of_lt h1) (Nat.zero_lt_of_lt h2))] at this
      exact this hi
  have tenant X (m : X ∈ new ++ l.houses) y (u : y ∈ X.tenants) : a.Right y.toTable :=
    (List.mem_append.1 m).elim (fun m => (bare X m).2 y u) fun m => (lodged.houses X m).1.1 y u
  refine hp_mono (hp_prints st (fun t m => (of_printedIn m).elim (right t) fun ⟨X, u, y, v, e⟩ => e ▸ tenant X u y v) (L.printed_once apart)
    (List.forall_mem_append.2 ⟨fun y m => let ⟨_, _, e, _⟩ := (of y m).of.pieces; e ▸ rfl, fun y m => (guest y m).1 ▸ rfl⟩)
    (List.forall_mem_append.2 ⟨fun y m none => have w := of y m; ⟨w.some, Copy.V.Of.prints (st.1.d.1.1 a.w.last (get_mem (by have := w.some; omega))) (w.last ▸ w.of) none
      fun d k => (w.sources d k).1, w.right, w.sources, fun h _ => w.is h⟩, fun y m => (guest y m).2⟩)) ?_
  rintro y _ _ ⟨u, v, rfl, rfl, all⟩
  exact ⟨u, v, rfl, rfl, fun f m => (all f m).imp_right fun k t n => (k t n).imp_left fun ⟨z, i, e⟩ => (of_printedIn i).imp (⟨z, ·, e⟩)
    fun ⟨X, j, y, p, q⟩ => ⟨y, List.mem_flatMap.2 ⟨X, j, p⟩, by rw [← e, q]⟩⟩
/-- The prover fills the new houses. -/
theorem Spot'.Stands.houses (st : a.Stands g r) (idle : a.Idle g) (keyed : a.Keyed σ l) (bits : l.bits.isSome) {xs n new} (le : a.s.count ≤ n)
    (F : Founded xs a.s.count n new) (right : ∀ y ∈ xs, a.Right y.toTable ∧ ∀ h, a.L.path h → y.here (σ h) = false → y.toTenancy.Idles y.toTable (a.θ h)) :
    let b := a.below a.o { a.s with count := n } (a.L.think (Mind.houses new l.bits))
    a.Till g b g r ∧ ∀ X ∈ new, b.Right X.toTable ∧ b.Housed σ X := by
  intro b
  have tab h id : b.θ h id = ((new.find? (·.id = id)).map (·.gathered (a.L.mind.sides l.bits h) (a.θ h))).getD (a.θ h id) := by
    simp [b, Spot'.θ, Ledger.tables, Ledger.think, Mind.houses, Mind.tablesOf]; rfl
  have t := st.newTables (f := Mind.houses new l.bits) (st.1.stateFine.more le) (fun n m => Function.update_of_ne (by rintro rfl; simp at m) ..)
    (fun id lt => funext fun h => (tab h id).trans (by rw [List.find?_eq_none.2 fun X m => by simpa using (lt.trans_le (F.each X m).2.2.2.1).ne']; rfl))
    (fun h h' e => funext fun id => (tab h id).trans (Eq.trans (by
      have : a.θ h = a.θ h' := st.1.tables h h' e
      rw [Mind.sides, show a.L.mind.tabs h = a.L.mind.tabs h' from this, this]; rfl) (tab h' id).symm))
    fun id y m => (idle.rows id y m).elim (·.trans_le st.1.base) fun ⟨Y, u, e⟩ => e ▸ (idle.syndromes Y u).1.2.1
  refine ⟨t, fun X m => ?_⟩
  obtain ⟨built, -, -, -, lt, each⟩ := F.each X m
  have its y (u : y ∈ X.tenants) : a.Right y.toTable ∧ ∀ h, a.L.path h → y.here (σ h) = false → y.toTenancy.Idles y.toTable (a.θ h) := by
    obtain ⟨⟨z, v, p, q⟩, -⟩ := each y u; simpa only [Tenant.V.here, p, q] using right z v
  have is h : b.θ h X.id = X.gathered (σ h) (a.θ h) := by
    obtain ⟨Y, k⟩ := Option.isSome_iff_exists.1 (List.find?_isSome (p := fun Y : House.V => Y.id = X.id).2 ⟨X, m, by simp⟩)
    rw [tab, k, List.inj_on_of_nodup_map F.once (List.mem_of_find?_eq_some k) m (by simpa using List.find?_some k), keyed.read bits]; rfl
  have same h y u := t.1.tables _ (its y u).1.2.1 h
  refine ⟨⟨built.plain, lt, fun h p => built.gathered_clean (is h) fun y u j1 a j2 b i d card e lane f =>
    (((its y u).1.2.2 h (t.1.grown.le.path p)).2 j1 a j2 b i d card e lane f).1⟩, fun y u => (its y u).1.on t.1, fun h p => ?_⟩
  have gathers : X.Gathers (σ h) (b.θ h) := (is h).trans (House.V.gathered_congr (same h)).symm
  refine ⟨built.lodges (let ⟨_, _, f⟩ := st.1.sure.shape; f.state.2.1) gathers (fun y u => (((its y u).1.on t.1).2.2 h p).1) fun y u off => ?_, gathers⟩
  unfold Tenancy.Idles Table.V.Columns; rw [t.1.entry (t := y.toTable.slab) (its y u).1.2.1]; exact (its y u).2 h (t.1.grown.le.path p) off
theorem Spot'.Idle.kinds (idle : a.Idle g) {new tables} {ts : List Placed.V}
    (all : ts.map (·.toTable) = housedOf new tables ++ a.w.1.copies.map (·.pieces) ++ a.w.1.syndromes) (t) (m : t ∈ ts) :
    (t.toTable ∈ tables ∧ (∀ X ∈ new, ∀ y ∈ X.tenants, y.id ≠ t.toTable.id) ∨ ∃ X ∈ new, X.toTable = t.toTable) ∨
      a.Right t.toTable ∧ t.toTable.hashed ∧ g.base ∌ t.toTable.id ∧ ∃ u ∈ a.w.1.copies.map (·.whole) ++ a.w.1.syndromes, u.id = t.toTable.id := by
  have := all ▸ List.mem_map_of_mem (f := Placed.V.toTable) m
  simp only [List.mem_append, List.mem_map] at this ⊢
  obtain (u | ⟨y, u, e⟩) | u := this
  · exact .inl ((of_housed u).imp (.imp_right fun n X m y v e => n ⟨X, m, y, v, e⟩) (.imp fun _ => .imp_right .symm))
  · have w := idle.copies y u; obtain ⟨_, _, p, _⟩ := w.of.pieces
    exact e ▸ .inr ⟨w.right, p ▸ w.of.whole.2.1, p ▸ w.rider, _, .inl ⟨y, u, rfl⟩, p ▸ rfl⟩
  · exact .inr ⟨(idle.syndromes _ u).1, (idle.syndromes _ u).2.2, (idle.syndromes _ u).2.1, _, .inr u, rfl⟩
theorem Spot'.Lodged.lodges (lodged : a.Lodged g σ l) (idle : a.Idle g) {xs n new tables} (F : Founded xs a.s.count n new) (once : (tables.map (·.id)).Nodup)
    (right : ∀ t ∈ tables, a.Right t ∧ t.id ≺ g.base) (guest : ∀ X ∈ new, ∀ y ∈ X.tenants, y.toTable ∈ tables)
    (all : x.tables.map (·.toTable) = housedOf new tables ++ a.w.1.copies.map (·.pieces) ++ a.w.1.syndromes) (none : x.plain = none)
    (past : a.s.count ≤ x.Y.id) : Lodges { l with houses := new ++ l.houses } x a.s.count := by
  have kind := idle.kinds all
  have old C (m : C ∈ l.houses) : C.Built ∧ C.toTable.hashed ∧ C.toTable ∈ a.w.1.copies.map (·.pieces) ∧ C.id < a.s.count := by
    obtain ⟨-, X, z, u, v, -⟩ := lodged.houses C m
    exact ⟨v.built.2, v.hashed.1, v.rider.2.1 ▸ List.mem_map_of_mem u, by have := (idle.copies z u).right.2.1; rwa [v.rider.2.1] at this⟩
  have low y (m : y ∈ l.all) : y.id < a.s.count := let ⟨C, u, v⟩ := List.mem_flatMap.1 m; ((lodged.houses C u).1.1 y v).2.1
  refine ⟨List.forall_mem_append.2 ⟨fun X m => ⟨(F.each X m).1, ?_, fun _ => (F.each X m).2.1⟩, fun C m => ⟨(old C m).1, ?_, by simp [(old C m).2.1]⟩⟩, ⟨?_, ?_⟩, none, ?_⟩
  · obtain ⟨y, u⟩ := List.exists_mem_of_ne_nil _ (F.each X m).1.some
    exact all ▸ List.mem_append_left _ (List.mem_append_left _ (housed_house (List.nodup_append.2 ⟨once, F.once, List.forall_mem_map.2 fun t m =>
      List.forall_mem_map.2 fun X u => ((right t m).1.2.1.trans_le (F.each X u).2.2.2.1).ne⟩) F.apart m u (guest X m y u)))
  · exact all ▸ List.mem_append_left _ (List.mem_append_right _ (old C m).2.2.1)
  · simp only [Lodging.V.all, List.flatMap_append, List.map_append]
    refine List.nodup_append.2 ⟨F.apart, lodged.apart.1, List.forall_mem_map.2 (List.forall_mem_flatMap.2 fun X m y u => List.forall_mem_map.2 fun z v e => ?_)⟩
    exact (lodged.apart.2 z v).1 (e ▸ (right _ (guest X m y u)).2)
  · simp only [Lodging.V.all, List.flatMap_append]
    refine List.forall_mem_append.2 ⟨List.forall_mem_flatMap.2 fun X m y u => ?_, fun y u => ?_⟩
    · have lt := (right _ (guest X m y u)).1.2.1
      refine ⟨lt, (lt.trans_le past).ne, fun t v e => ?_⟩
      obtain (w | ⟨Z, w, e'⟩) | w := kind t v
      exacts [w.2 X m y u e.symm, (lt.trans_le (F.each Z w).2.2.2.1).ne' ((congrArg (·.id) e').trans e), w.2.2.1 (e ▸ (right _ (guest X m y u)).2)]
    · refine ⟨low y u, ((low y u).trans_le past).ne, fun t v e => ?_⟩
      obtain (w | ⟨Z, w, e'⟩) | ⟨-, -, -, z, w, e'⟩ := kind t v
      exacts [(lodged.apart.2 y u).1 (e ▸ (right _ w.1).2), ((low y u).trans_le (F.each Z w).2.2.2.1).ne' ((congrArg (·.id) e').trans e),
        (lodged.apart.2 y u).2 z w (e'.trans e)]
  · rw [List.map_append]
    exact List.nodup_append.2 ⟨F.once, lodged.once, List.forall_mem_map.2 fun X m => List.forall_mem_map.2 fun C u =>
      ((old C u).2.2.2.trans_le (F.each X m).2.2.2.1).ne'⟩
/-- The prover lays the syndromes' bits. -/
theorem Spot'.Stands.syndromes (st : a.Stands g r) (fine : ∀ t ∈ x.tables, a.Right t.toTable) (laid : wellLaid.V x.tables x.A x.Y c 2 x.rows) (two : x.sides = 2)
    (none : x.plain = none) (bare : x.regions = []) (ok : x.layout.Ok) (cards : x.layout.cards = c) (long : x.Y.J2 * Table.rows.V x.Y = x.layout.rows * x.A.width) (fits : x.A.Fits c)
    (full : x.Y.slots * x.Y.width = Table.rows.V x.Y) (listed : x.A ∈ matrices) (room : x.numbers ≤ x.A.places) (signs : a.w.2.i.signs.isSome) {s}
    (gains : Gains a.s s 0) (Y : x.Y.Plain ∧ x.Y.hashed ∧ x.Y.J1 = 1 ∧ a.s.count ≤ x.Y.id ∧ x.Y.id < s.count ∧ x.Y.rules = [] ∧ x.Y.zeros = 0)
    (rows : a.w.1.Open (· < a.s.count)) : let b := a.below a.o s (a.L.think (Mind.syndromes x.layout x.A x.Y))
    a.Till g b g r ∧ ∀ p q, p.Drawn x.layout → b.Within g { x with chain := p, fingerprint := q } := by
  intro b; obtain ⟨Y₁, Y₂, Y₃, Y₄, Y₅, Y₆, Y₇⟩ := Y
  have known : a.L.Settled (a.L.mind.committed x.layout x.A) := fun h h' e => by
    unfold Mind.committed Mind.syndromeSums; rw [show a.L.mind.tabs h = a.L.mind.tabs h' from st.1.tables h h' e, signs_settled h h' e]
  have tab := (syndromes_get a.L.mind x.layout x.A x.Y).1
  have t := st.newTables gains (f := Mind.syndromes x.layout x.A x.Y) (syndromes_get ..).2
    (fun id lt => by rw [tab]; exact Function.update_of_ne (lt.trans_le Y₄).ne ..) (fun h h' e => funext fun id => by
      simp only [Mind.tabs, tab, Function.update_apply, ite_apply, known h h' e]; exact congrArg _ (congrFun (st.1.tables h h' e) id)) rows
  have Y₀ : b.Right x.Y := ⟨Y₁, Y₅, fun h _ => by
    have e : b.θ h x.Y.id = _ := congrFun ((congrFun tab x.Y.id).trans (Function.update_self ..)) h
    refine ⟨by rw [e]; exact clip_clip .., fun _ _ _ _ _ _ _ _ _ _ => ⟨fun _ _ => ?_, fun i u v => absurd (full ▸ v) u.not_ge, by simp [Y₇], by simp [Y₆]⟩⟩
    simp only [Slab.entry, show x.Y.slab.id = x.Y.id from rfl, e, clip, Bit]; split_ifs <;> simp⟩
  refine ⟨t, fun p q drawn => ⟨⟨two ▸ laid, ok, cards, by simp [two, none]⟩, ⟨signs, listed, fits, room⟩, fun u m => (fine u m).on t.1,
    ⟨Y₀, Y₃, st.1.base.lacks Y₄, by simp [none]⟩, fun h D μ p => ?_, drawn, ⟨lodged_bare bare (List.nodup_cons.2 ⟨fun m => let ⟨t, m, e⟩ := List.mem_map.1 m
      ((fine t m).2.1.trans_le Y₄).ne e, List.pairwise_map.2 ((List.pairwise_map.1 ok.apart).imp And.left)⟩), by simp [bare]⟩, by simp [none], Y₂⟩⟩
  simp only [none, Option.elim]
  have := committed_congr (L := x.layout) (m := a.L.mind) (m' := b.L.mind) x.A (List.forall_mem_map.2 fun u m => t.1.tables _ (fine u m).2.1 h)
  replace p := t.1.grown.le.path p.path
  change x.layout.All fun card row lane => ∀ side < x.sides, ∀ q < x.Y.A, _ = b.L.mind.committed x.layout x.A h card row lane side q
  rw [this]; exact spelled_committed (m := a.L.mind) ok cards listed fits room (fun t j1 j2 i u card hc row hr lane hl => by
      obtain ⟨t, m, rfl⟩ := List.mem_map.1 u.1
      rw [ok.part_laid u, if_pos hr]; exact (((fine t m).2.2 h p).2 _ u.2.1 _ u.2.2.1 _ u.2.2.2 _ (hc.trans_eq cards) _ hl).1 _ hr) Y₃ long
/-- A tenant that isn't there is idle. -/
theorem hp_housedBegin {tables laid} (st : a.Stands g r) (idle : a.Idle g) (lodged : a.Lodged g σ l) (bits : l.bits.isSome)
    (right : ∀ t ∈ tables, a.Right t ∧ t.id ≺ g.base) (once : (tables.map (·.id)).Nodup) (plain : ∀ t ∈ laid, t.paged = none ∧ t.id < a.s.count)
    (vacant : ∀ t ∈ tables, ∀ τ ∈ l.tenancies.lookup t.id, ∀ h, a.L.path h → (σ h).at τ.bit τ.side = false → τ.Idles t (a.θ h)) :
    hp A (Housed.begin.V tables laid) (l, d, a.w) a.L fun x p L => ∃ ν g' new N, let b : Spot' := ⟨p.2.2, L, ν⟩
      p.1 = { l with houses := new ++ l.houses } ∧ p.2.1 = d ∧ (∀ i ∈ N, a.s.count ≤ i) ∧ a.On (g.grow N) b g' ∧ b.Stands g' r ∧ b.BegunIn g' σ p.1 x ∧
      b.w.1.Open (x.OpensIn p.1 g'.base) ∧ b.w.1.copies = a.w.1.copies ∧ b.w.1.before = a.w.1.before ∧ b.w.2.d.queries.size = a.w.2.d.queries.size ∧
      (∀ X ∈ new, ∀ y ∈ X.tenants, y.toTable ∈ tables) ∧ (∀ t ∈ x.tables, t.toTable ∈ tables ∨ t.toTable.hashed ∨ ∃ X ∈ new, X.toTable = t.toTable) ∧
      ∀ id, id ≺ g.base → ∀ y, b.w.1.Has id y → a.w.1.Has id y := by
  let _ := A.judge
  unfold Housed.begin.V
  set xs := tables.filterMap fun t => (l.tenancies.lookup t.id).map fun τ => (⟨t, τ, 0⟩ : Tenant.V)
  have its y (m : y ∈ xs) : y.toTable ∈ tables ∧ y.toTenancy ∈ l.tenancies.lookup y.id := by
    obtain ⟨t, u, e⟩ := List.mem_filterMap.1 m; obtain ⟨τ, v, rfl⟩ := Option.map_eq_some_iff.1 e; exact ⟨u, v⟩
  have ids : (xs.map (·.id)).Nodup := List.pairwise_map.2 ((List.pairwise_map.1 once).filterMap _ fun t u n x p y q => by
    obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 p; obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 q; exact n)
  hp_sure wp_newHouses (xs := xs) ids fun y m => (right _ (its y m).1).1.1
  rintro new _ ⟨n, le, rfl, F⟩
  obtain ⟨t₀, filled⟩ := st.houses idle lodged.keyed bits le F fun y m => ⟨(right _ (its y m).1).1, vacant _ (its y m).1 _ (its y m).2⟩
  have guest X (m : X ∈ new) y (u : y ∈ X.tenants) : y.toTable ∈ tables := let ⟨⟨z, v, p, _⟩, _⟩ := (F.each X m).2.2.2.2.2 y u; p ▸ (its z v).1
  hp_stage
  refine hp_mono (hp_stageSigns t₀.2) ?_
  rintro _ ⟨_, b₁, _, w₁⟩ L ⟨ν, g₁, on, k, rfl, rfl, signs⟩
  have t₁ := t₀.trans (Spot'.Till.trans ⟨on, k⟩ (k.books (S := { a.w.1 with begun := a.w.1.begun + 1 }) k.1.plain (fun _ _ => id) ⟨rfl, rfl⟩))
  hp_sure wp_pickMatrix; rintro M _ ⟨rfl, listed, room⟩
  hp_sure wp_syndromeTable (fineP k.1.sure); rintro Y s ⟨gains, Y₁, Y₂, Y₃, Y₄, Y₅, Y₆, Y₇⟩
  hp_stage; rename_i tests; obtain ⟨laid', full⟩ := of_decide_eq_true tests
  obtain ⟨ok, long, -⟩ := wellLaid_ok laid' (by simp); obtain ⟨ok, cards, -⟩ := ok _ rfl
  set ts := numbered.V (housedOf new tables ++ a.w.1.copies.map (·.pieces) ++ a.w.1.syndromes)
  have all : ts.map (·.toTable) = housedOf new tables ++ a.w.1.copies.map (·.pieces) ++ a.w.1.syndromes := by simp [ts, numbered.V, Function.comp_def]
  have kind := idle.kinds all
  have fine t (m : t ∈ ts) : Spot'.Right ⟨(a.w.1, b₁, a.w.2.d, w₁), L, ν⟩ t.toTable := ((kind t m).elim (·.elim (fun u => (right _ u.1).1.on t₀.1)
    fun ⟨X, u, e⟩ => e ▸ (filled X u).1) (·.1.on t₀.1)).on on
  let x (p q) : Stage.V := ⟨ts, 2, roundUp (ts.map fun t => Table.chunks.V t.toTable * Table.blocks.V t.toTable * block).sum
    (c * 2 * block), Y.J2 * Table.rows.V Y / M.width, M, Y, none, p, q, []⟩
  let K := (x default none).layout; have sizes := of_decide_eq_true laid'
  obtain ⟨t₂, within⟩ := t₁.2.syndromes (x := x default none) (fun t m => { fine t m with }) laid' rfl rfl rfl ok cards long
    (fits_of M listed _ sizes.2.2.2.1.1 sizes.1) full listed room signs gains ⟨Y₁, Y₂, Y₃, Y₄, Y₅, Y₆, Y₇⟩
    fun id y m => Nat.lt_of_lt_of_le ((idle.rows id y m).elim (·.trans_le st.1.base) fun ⟨Y, u, e⟩ => e ▸ (idle.syndromes Y u).1.2.1) t₁.1.count
  set a₂ := Spot'.below _ _ s _
  have t₃ := t₁.trans t₂
  have high : n ≤ Y.id := on.count.trans Y₄
  refine hp_mono (hp_hashTables t₃.2 fun t m => ?_) ?_
  · simp only [List.mem_append, List.mem_map, List.mem_cons] at m
    obtain ⟨y, u, rfl⟩ | rfl | u := m
    · exact (idle.copies y u).right.2.1.trans_le t₃.1.count
    · exact Y₅
    · exact (of_housed u).elim (fun v => (plain t v.1).2.trans_le t₃.1.count) fun ⟨X, v, e⟩ =>
        e ▸ ((F.each X (List.mem_of_mem_filter v)).2.2.2.2.1.trans_le high).trans Y₅
  rintro _ ⟨_, w₄⟩ L₄ ⟨ν₄, g₄, on₄, k₄, rfl, same⟩
  hp_sure wp_drawChain_all (L := K) rfl cards sizes.1; rintro p _ ⟨⟨u, v, rfl⟩, drawn⟩
  have still {a : Spot'} (k : a.Stands g₄ r) u v := k.gains (r' := r) ((Gains.refl (fineP k.1.sure)).to_at u v) (fun _ _ _ => rfl) fun _ _ _ _ _ _ => (add_zero _).symm
  have t₅ := still k₄ u v; have on₅ := on₄.trans t₅.1; have far := t₃.1.trans on₅
  have of y m := (idle.copies y m).on far rfl same.2.2.2.2.1
  have lodges q := lodged.lodges (x := x p q) idle F once right guest all rfl (le.trans high)
  have from₀ := on.trans ((show Spot'.On ⟨(a.w.1, b₁, a.w.2.d, w₁), L, ν⟩ g₁ a₂ g₁ from { t₂.1 with }).trans on₅)
  have lodged₅ := lodged.on' idle far ⟨rfl, rfl, rfl, same.2.2.2.2.1⟩
  hp_stage
  refine hp_mono (hp_printIn (x := x p none) t₅.2 lodged₅ of (lodges none) (fun X m => ⟨(F.each X m).2.2.1, fun y u => (right _ (guest X m y u)).1.on far⟩)
    (within p none drawn |>.on on₅ same.1).1.tables (List.pairwise_map.2 ((List.pairwise_map.1 ok.apart).imp And.left))) ?_
  rintro q _ _ ⟨u, v, rfl, rfl, print⟩
  have t₆ := still t₅.2 u v
  refine hp_bind ?_
  rw [forIn_two]
  refine hp_lift (hp_lift (hp_mono (hp_foldCopies t₆.2 fun y m => (of y m).on t₆.1 rfl rfl) ?_))
  rintro _ w L ⟨ν, t₇, same', fresh⟩
  replace t₇ := t₆.trans t₇
  have mem (t : Table.V) (m : t ∈ ts.map (·.toTable)) : ∃ t' ∈ ts, t'.toTable.id = t.id := let ⟨s, a, e⟩ := List.mem_map.1 m; ⟨s, a, e ▸ rfl⟩
  refine hp_pure ⟨ν, g₄, new, ∅, rfl, rfl, nofun, { far.trans t₇.1 with base := far.base.trans (Set.union_empty _).symm }, t₇.2,
    Spot'.BegunIn.on ⟨⟨{ lodges q with apart := (lodges q).apart.imp_right fun u y m => (u y m).imp_left (·.trans_le far.count) },
      ((within p q drawn).on on₅ same.1).1, { lodged₅.keyed with keys := fun h D μ m => { lodged₅.keyed.keys h D μ m with unhoused := fun e => absurd (e ▸ bits :) nofun } },
      List.forall_mem_append.2 ⟨fun X m => (filled X m).2.on (F.each X m).2.2.2.2.1 from₀, fun C m => (lodged₅.houses C m).1⟩⟩, print⟩ t₇.1 same',
    fun id y m => ?_, same'.2.2.1, same'.2.1, same'.2.2.2.2.1.trans same.2.2.2.2.1, guest, fun t m => ?_,
    fun id lt y m => (fresh id y m).resolve_right fun ⟨y, m, e⟩ => lt.not_ge (e ▸ (idle.copies y m).rider)⟩
  · exact (fresh id y m).elim (fun m => (idle.rows id y m).imp (far.base ▸ ·) fun ⟨t, m, e⟩ => .inl (e ▸ mem t (by simp [all, m]))) fun ⟨y, m, e⟩ =>
      let ⟨_, _, p, _⟩ := (idle.copies y m).of.pieces
      .inr (.inl (e ▸ ((show y.pieces.id = y.whole.id by rw [p]) ▸ mem y.pieces (by simp [all, List.mem_map_of_mem m]) :)))
  · obtain (w | w) | w := kind t m; exacts [.inl w.1, .inr (.inr w), .inr (.inl w.2.1)]
end Readable.Direct
