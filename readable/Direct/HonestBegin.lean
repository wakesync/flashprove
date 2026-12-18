-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The honest prover at root A. -/
import Direct.HonestInRegions
import Direct.StageBegin
import Direct.BinaryClaimHonest
import Direct.IndexSignsHonest
import Direct.HonestWords
import Direct.HonestBits
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical
attribute [-instance] Readable.Direct.decoded
namespace Readable.Direct
open KL hiding State
open Finset
variable [Setting] {A : Aim} {a : Spot'} {g : Aside} {r : Hid → F}
local notation "c" => Setting.parameters.cards
theorem committedAt_lt {M : Matrix} {sides s q} (fits : M.Fits c) (two : sides = 1 ∨ sides = 2) (low : M.committed < 16) (hs : s < sides)
    (hq : q < M.count M.committed sides) : M.committedAt M.committed sides s q < M.syndromes := by
  obtain ⟨j, hj, h, hh, b, hb, l, hl, rfl⟩ := Matrix.exists_number fits two hq
  rw [Matrix.committedAt_number fits two s hj hh hb hl]
  have := Matrix.blocks_ok fits hj
  have : M.inHalf j * (2 / sides * s + h) ≤ M.inHalf j * 1 := Nat.mul_le_mul_left _ (by rcases two with rfl | rfl <;> omega)
  rw [Matrix.syndrome, show M.sums[j]! / 32 = M.inHalf j by omega]; omega
theorem committed_congr {m m' : Mind} {L : Layout} {h} (M) (e : ∀ t ∈ L.tables, m'.tabs h t.id = m.tabs h t.id) : m'.committed L M h = m.committed L M h := by
  have : L.laid (m'.tabs h) = L.laid (m.tabs h) := by
    funext _ _ _ _ _; exact congrArg List.sum (List.map_congr_left fun t u => by simp only [Slab.entry, e t u])
  unfold Mind.committed Mind.syndromeSums; rw [this]
theorem syndromes_get (m : Mind) (L M Y) : let y := m.committed L M
    (m.syndromes L M Y).get "table" = Function.update (m.get "table") Y.id (fun h => clip (Y.slab.shape c) fun l =>
      if (y h (l[0]! % L.half) (l[3]! / M.width) l[4]! (l[0]! / L.half) l[2]!).val.testBit (l[3]! % M.width) then 1 else 0) ∧
    (∀ n ∉ ["next", "operand", "table"], (m.syndromes L M Y).get n = m.get n) := by
  simp +contextual [Mind.syndromes, Mind.operands, Mind.get_set, Mind.get_set_ne]
/-- The bits that the prover lays spell the committed syndromes. -/
theorem spelled_committed {m : Mind} {L : Layout} {M : Matrix} {Y : Table.V} {h} (ok : L.Ok) (cards : L.cards = c) (listed : M ∈ matrices) (fits : M.Fits c)
    (room : L.numbers ≤ M.places) (bits : L.Entries (L.laid (m.tabs h)) Bit) (one : Y.J1 = 1) (long : Y.J2 * Table.rows.V Y = L.rows * M.width) :
    L.All fun card row lane => ∀ side < L.sides, ∀ q < Y.A,
      L.spelled Y.slab M.width ((m.syndromes L M Y).tabs h) card row lane side q = m.committed L M h card row lane side q := by
  intro card hc row hr lane hl side hs q hq
  obtain ⟨n, lt, e⟩ : ∃ n : ℕ, n < 2 ^ M.width ∧ m.committed L M h card row lane side q = n := by
    unfold Mind.committed; split
    · rw [Mind.syndromeSums, ← cards]; exact Matrix.fits listed (by decide +kernel) ok room (fun _ _ _ _ => by simp [Mind.signs, ← pow_mul])
        (fun _ u _ _ => ok.laid_all (.inl rfl) bits hc hl u) (committedAt_lt fits ok.sides (Matrix.listed_sizes M listed).2.2.2.2.1 hs ‹_›)
    · exact ⟨0, by positivity, Nat.cast_zero.symm⟩
  have small : n < prime := lt.trans_le ((Nat.pow_le_pow_right two_pos (Matrix.listed_sizes M listed).2.2.2.2.2).trans (by decide))
  rw [e, ← Nat.mod_eq_of_lt lt, ← sum_testBit]
  refine sum_congr rfl fun b hb => congrArg _ ?_
  rw [mem_range] at hb
  have : _ < c := (Layout.card_lt hs hc).trans_eq cards
  have : _ < Y.J2 * Table.rows.V Y := (digits_lt hr hb).trans_eq long.symm
  simp only [Mind.tabs, (syndromes_get ..).1, Table.V.slab, Function.update_self, Slab.shape]
  rw [clip, if_pos (.cons (by omega) (.cons (by omega) (.cons (by omega) (.cons (by omega) (.cons (by omega) .nil)))))]
  simp [two_digits hc, two_digits hb, e, ZMod.val_natCast_of_lt small]
variable (st : a.Stands g r)
include st
theorem hp_hashTables {tables rootA} (named : ∀ t ∈ tables, t.id < a.s.count) : Treads A (StateT.lift (hashTables.V tables rootA)) a g (fun _ => r)
    fun _ a' _ => a'.w.1 = a.w.1 ∧ a.Same a' := by
  let _ := A.judge
  refine hp_lift (hp_mono (serves_hashTables (fun t _ => st.1.tables.map (· t.id)) _ st.1.sure st.1.b.1) ?_)
  rintro _ _ L ⟨b, Ω, _, s, rfl, goes, ⟨rfl, -, all, new⟩, holds⟩
  have := st.goes goes (fun _ _ _ => rfl) (fun t m => (List.mem_append.1 (all ▸ m)).symm.imp_right fun m => ⟨?_, (new t m).2⟩)
    fun h D μ p v => holds h D μ p.1 v trivial
  · exact ⟨_, _, this.1, this.2, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · obtain ⟨t, u, rfl⟩ := List.mem_map.1 m; exact (named t u).trans_le goes.after.count
theorem hp_hashRegions {pre tables rootA} (rows : a.w.1.Open (· < a.s.count)) (named : ∀ t ∈ pre ++ tables, t.id < a.s.count)
    (ok : Enter tables g.base) : hp A (inRegions.V tables true) a.w a.L fun out w L =>
      hp A (StateT.lift (hashTables.V (pre ++ out) rootA)) w L fun _ w L => ∃ ν g' Rs, let a' : Spot' := ⟨w, L, ν⟩
        a.Till g a' g' r ∧ w.1 = { a.w.1 with regions := Rs } ∧ a.Same a' := by
  let _ := A.judge
  refine hp_mono (hp_inRegions st rows ok) ?_
  rintro out _ L ⟨new, s, rfl, k, lodges⟩
  refine hp_mono (hp_hashTables k.2 (List.forall_mem_append.2 ⟨fun t m => (named t (by simp [m])).trans_le k.1.count, fun t m => (lodges.out t m).elim
    (fun p => (named t (by simp [p.1])).trans_le k.1.count) fun ⟨R, b, e, _⟩ => e ▸ (k.2.1.plain.1.each R (List.mem_append_right _ b)).2.2 _ (.head _)⟩)) ?_
  rintro _ _ _ ⟨ν, g', on, st', e, same⟩; exact ⟨ν, g', new ++ a.w.1.regions, k.trans ⟨on, st'⟩, e, same⟩
/-- A region whose members are right. -/
theorem Spot'.Stands.paged {R} (m : R ∈ a.w.1.regions) (fair : ∀ u ∈ R.members, ∃ t, a.Fair t ∧ Table.cut.V u = Table.cut.V t) :
    a.Paged R ∧ a.Right R.toTable := by
  obtain ⟨G, -, lt⟩ := st.1.plain.1.each R (List.mem_append_right _ m)
  have : a.Paged R := fun h p => by
    have each u (b : u ∈ R.members) : u.Lives (a.θ h) ∧ clip (u.slab.shape c) (a.θ h u.id) = a.θ h u.id := by
      obtain ⟨t, ⟨x, -, y⟩, e⟩ := fair u b; obtain ⟨id, -, slab, paged, -⟩ := of_cut e; obtain ⟨v, z⟩ := G.each b
      exact ⟨(lives_cut e ((v.zeros.2 (.inr z)).trans (x.zeros.2 (.inr (paged ▸ z))).symm)).2 (y h p).2, by rw [id, slab]; exact (y h p).1⟩
    exact ⟨⟨st.1.plain.2 R m h, (each · · |>.1)⟩, Fine.viewed G (st.1.plain.2 R m h) fun u b => (each u b).imp_left And.left⟩
  exact ⟨this, (Fine.plain G).1, lt _ (.head _), fun h p => (Fine.clean G (this h p).1).symm⟩
theorem hp_stageSigns : Treads A (StateT.lift (StateT.lift (StateT.lift commitSigns.V))) a g (fun _ => r) fun _ a' _ =>
    a'.w.1 = a.w.1 ∧ a'.w.2.d = a.w.2.d ∧ a'.w.2.i.signs.isSome := by
  let _ := A.judge
  unfold commitSigns.V
  refine hp_lift (hp_lift (hp_lift (hp_bind (hp_get (hp_ite (fun no => hp_bind (hp_lift (serves_newSigns.use st.1.sure ?_))) fun yes =>
    hp_pure ⟨_, _, st.till.1, st, rfl, rfl, by simpa [Option.isSome_iff_ne_none] using yes⟩)))))
  rintro q o s L went ⟨new, -, -, b, d, e, f, stops, has, y, m, held⟩
  obtain ⟨u, v⟩ := signed st.1.i.1 no ⟨d, e, f, b⟩ stops
  obtain ⟨on, k, claim⟩ := st.went (r' := r) went (fun _ _ _ => rfl) fun _ _ _ _ _ _ => rfl
  refine hp_modifyGet ⟨_, g, { on with }, ⟨{ k with i := ⟨u, k.i.2⟩, signs := ?_, onU := ?_ }, fun h D μ p w => ?_⟩, rfl, rfl, rfl⟩
  · rintro _ ⟨⟩; refine ⟨has, y, m, ?_⟩
    obtain e | ⟨_, e, -⟩ := st.1.b.1.held q.1.number
    · exact e ▸ held
    · simp [new] at e
  · have := st.1.onU; revert this; show _ → a.w.1.onU.elim _ _; cases a.w.1.onU; · exact id
    exact fun ⟨_, _, w⟩ => absurd w.matrix.1 (by simpa using no)
  · simpa only [Spot'.owing, (v μ μ).1] using claim h D μ p w
/-- The words under the root of a table that is right. -/
theorem Spot'.Stands.words {t h} (right : a.Right t) (held : let u := Table.asHashed.V t; u ∈ a.w.2.b.hashed ∧ 2 ∣ u.rows ∧ u.rows ≤ Table.rows.V t)
    (p : a.L.path h) : (g.Ω h).Low (Table.asHashed.V t) ∧ ∀ card < c, ∀ j1 < t.J1, ∀ x < t.A, ∀ j2 < t.J2, ∀ row < Table.rows.V t, ∀ lane < 32,
      formsAt t.coded t.slots t.width (t.slab.entry (a.θ h) card j1 x j2 · lane) row = (g.Ω h).column (Table.asHashed.V t) card j1 x j2 lane row := by
  obtain ⟨held, even, room⟩ := held; have words := (st.1.hashed _ held).2 h
  have bits l (m : InBox l [c, t.J1, t.A, t.J2 * (Table.asHashed.V t).rows, 32]) : Bit ((Table.asHashed.V t).of (a.θ h t.id) l) := by
    rcases m with _ | ⟨u0, _ | ⟨u1, _ | ⟨u2, _ | @⟨n, _, _, _, u3, _ | ⟨u4, _ | _⟩⟩⟩⟩⟩
    have lt := Nat.mod_lt n (Nat.pos_of_mul_pos_left (n.zero_le.trans_lt u3))
    rw [← Nat.div_add_mod n (Table.asHashed.V t).rows, of_at lt]
    exact forms_bit right.1 ((right.2.2 h p).2 _ u1 _ (Nat.div_lt_of_lt_mul (mul_comm t.J2 _ ▸ u3)) _ u2 _ u0 _ u4) _ (lt.trans_le room)
  refine ⟨fun card h0 j1 h1 x h2 k h3 => ?_, fun card h0 j1 h1 x h2 j2 h3 row h4 lane h5 => ?_⟩; swap
  · unfold Hashes.column; split_ifs with lt
    · exact ((Hashes.bits_eq (even.mul_left _) words bits _ (.cons h0 (.cons h1 (.cons h2 (.cons (digits_lt h3 lt) (.cons h5 .nil)))))).trans (of_at lt)).symm
    · exact forms_past (fun e => lt (hashed_rows e ▸ h4)) (not_lt.1 lt)
  rw [← Nat.mul_div_assoc _ even] at h3
  have e := words card h0 j1 h1 x h2 k h3
  exact e.trans (spell_congr fun j hj => ((bits_of_spell (fun j _ => bits _ (.cons h0 (.cons h1 (.cons h2 (.cons (by change k < t.J2 * _ / 2 at h3; omega)
    (.cons (by omega) .nil)))))) e.symm j (by omega)).trans (if_pos hj)).symm)
theorem hp_stagePrint {tables : List Placed.V} {copies : List Copy.V} (right : ∀ t ∈ tables, a.Right t.toTable) (of : ∀ y ∈ copies, a.Copied g y)
    (apart : (tables.map (·.toTable.id)).Nodup) :
    hp A (StateT.lift (drawFingerprint.V tables copies)) a.w a.L fun x w L => ∃ u v, w = (a.below a.o (a.s.at u v) a.L).w ∧ L = a.L ∧
      ∀ f ∈ x, (f.Formed a.w.2.b.hashed False ∧ f.Roomy ∧ ∀ θ, f.Codes θ (f.shown θ)) ∧ ∀ y ∈ f.tables, (∃ t ∈ tables, t.toTable.id = y.toTable.id) ∧
        ∀ h, a.L.path h → y.slab.Bits c (f.shown (a.θ h)) ∧ y.Agrees (g.Ω h) (f.shown (a.θ h)) := by
  let _ := A.judge
  refine hp_lift (hp_of (wp_drawFingerprintCoded False.elim 0 0) ?_)
  rintro x _ ⟨⟨u, v, rfl⟩, -, all⟩
  refine ⟨u, v, rfl, rfl, fun f m => ?_⟩
  obtain ⟨is, formed, -⟩ := all f m; have codes := printed_codes is formed apart (fun t m => (right t m).1) fun y m => ⟨_, _, _, (of y m).of⟩
  refine ⟨⟨formed, codes⟩, fun y k => ?_⟩
  have bits h p := shown_bits is (codes.2 (a.θ h)) (fun t m => ⟨(right t m).1, ((right t m).2.2 h p).2⟩)
    (fun y m => ⟨⟨_, _, _, (of y m).of⟩, ((of y m).right.2.2 h p).2, fun d k => ((of y m).sources d k).1⟩) y k
  have held := formed.held y k; replace codes h := codes.2 (a.θ h) y k; simp only [code_eq] at codes
  obtain ⟨z, m, e⟩ := (is.mem fun s l => ∃ z ∈ printedOf tables copies, s = z.1 ∧ l = z.2.map fun d => (d, a.w.2.d.picksOf d)).2 (fun z m => ⟨z, m, rfl, rfl⟩) y k
  obtain ⟨t, u, ⟨-, -, rfl⟩ | ⟨z, b, same, none, rfl⟩⟩ := of_printed m
  · obtain ⟨_, _, _⟩ := y; obtain ⟨rfl, rfl⟩ := e
    refine ⟨⟨t, u, rfl⟩, fun h p => ⟨bits h p, ?_⟩⟩
    have := st.words (right t u) held.2 p
    exact agrees_of_ownCoded formed k rfl this.1 fun _ h0 _ h1 _ h2 _ h3 _ h4 _ h5 => (codes h _ h0 _ h1 _ h2 _ h3 _ h4 _ h5).trans (this.2 _ h0 _ h1 _ h2 _ h3 _ h4 _ h5)
  · have w := of z b; have o := w.last ▸ w.of; have ok := st.1.d.1.1 a.w.last (get_mem (by have := w.some; omega))
    refine ⟨⟨t, u, let ⟨_, _, p, _⟩ := o.pieces; same.symm.trans (e.1 ▸ p ▸ rfl)⟩, fun h p => ⟨bits h p, ?_⟩⟩
    rw [e.2, if_neg (by simpa using List.ne_nil_of_mem (Of.head o)), List.forall_mem_map] at held
    rw [forms_copy o e.2] at codes; unfold Printed.V.slab at codes held; rw [e.1] at codes held
    have words d (m : d ∈ z.queried) := st.words (w.sources d m) ⟨(held.2.2 d m).1, (held.2.2 d m).2.1, if n : z.forms = [] then
      (hashed_rows ((o.coded d m).1.trans n)).le else (held.2.2 d m).2.2.1.trans_eq ((o.coded d m).2 n).2.2.2.2.symm⟩ p
    refine agrees_of_copyCoded formed k e ok o rfl (fun d m => (words d m).1) fun d m j1 h1 j2 h2 i hi card hc lane hl row hr => ?_
    have lt := (Of.mem o m).2.2.2 j1 h1 j2 h2 i hi; have is r hr := w.is h d m j1 h1 j2 h2 i hi card hc r hr lane hl
    refine (codes h _ hc _ (Nat.div_lt_of_lt_mul (mul_comm z.whole.J1 _ ▸ lt)) _ (Nat.mod_lt _ o.pos.2.1) 0 (o.whole.1 ▸ one_pos :) _ hr _ hl).trans ?_
    simp only [Copy.V.source', Copy.V.row, none, Option.filter_none, Option.elim, ← ok.lies.half] at is
    replace words r u := (words d m).2 _ hc _ h1 (a.w.last.picked d.table (card / (c / a.w.last.sides)) j1 j2 i)
      (pickIn_lt (Nat.pos_of_dvd_of_pos ok.g (by decide)) hi _).1 _ h2 r u _ hl
    obtain ⟨like, kind⟩ := o.coded d m; rw [like] at words
    by_cases n : z.forms = []
    · simp only [formsAt, if_pos n] at words ⊢
      refine (is row hr).trans ?_; split_ifs with u; exacts [words row u, (if_neg (hashed_rows (like.trans n) ▸ u)).symm]
    obtain ⟨-, q₁, q₂, -, q₄⟩ := kind n; rw [q₁, q₂, q₄] at words; rw [q₄] at is
    exact (forms_congr n fun r u => have u := u.trans_le (le_roundUp o.pos.2.2.2.2); (is r u).trans (if_pos u)).trans (words row hr)
theorem hp_foldCopies {copies : List Copy.V} (of : ∀ y ∈ copies, a.Copied g y) :
    hp A (forIn copies PUnit.unit fun y _ => StateT.lift (StateT.lift (foldsToU.V y a.w.1.before)) >>= fun z => keep.V y.whole z >>= fun _ => pure (.yield ⟨⟩)) a.w a.L
      fun _ w L => ∃ ν, a.Till g ⟨w, L, ν⟩ g r ∧ a.Same ⟨w, L, ν⟩ ∧ ∀ id z, w.1.Has id z → a.w.1.Has id z ∨ ∃ y ∈ copies, y.whole.id = id := by
  let _ := A.judge
  refine hp_for (fun (l : List Copy.V) w L => ∃ ν, a.Till g ⟨w, L, ν⟩ g r ∧ a.Same ⟨w, L, ν⟩ ∧ ∀ id z, w.1.Has id z → a.w.1.Has id z ∨ ∃ y ∈ l, y.whole.id = id)
    ⟨_, st.till, .refl, fun _ _ => .inl⟩ ?_
  rintro l y _ w L rfl ⟨ν, ⟨on, k⟩, same, has⟩
  have u := (of y (by simp)).on on same.2.1 same.2.2.2.2.1; have pos := u.some
  rw [← same.2.1, ← u.last]
  refine hp_bind (hp_lift (hp_lift (hp_of (wp_foldsToU k.1.d (Nat.sub_one_lt_of_lt pos) rfl (u.last ▸ u.of) (fineP k.1.sure) 0 0 0) ?_)))
  rintro z _ ⟨d, s, gain, rfl, ⟨fine, alike, table, secret, δ, gains, -⟩, equal, -⟩
  obtain ⟨x₁, x₂, x₃, -⟩ := sure_gains k.1.sure gains
  have t := k.below (r' := r) (ν := fun h => Function.update (ν h) z.z.key (y.whole.slab.read c z.weight (L.tables h))) x₁ x₂ x₃
    (fun _ _ m => Function.update_of_ne (ne_of_apply_ne w.2.s.Fixed fun e => secret.2.2.2.1 (e.mp m)) ..) fine alike.1 alike.2.1 (alike.2.2 ▸ fun _ => id) fun h D μ p q _ _ e =>
      (holds_gains (k.1.sure.fine _ _ _ q.1).1 gains).2 (by
        have := equal μ _ ((p.2 _ (Nat.odd_iff.2 secret.2.2.1) secret.2.2.2.2).trans (Function.update_self ..)) (u.last ▸ u.folds h D μ q.1)
        convert e using 1; linear_combination this - gains.worth μ)
  refine hp_then (hp_keep t.2 (congrArg _ table.1) (fun h => ⟨⟨secret.2.1, secret.2.2.1, secret.2.2.2.2, table.1 ▸ secret.1⟩,
    by rw [RowValues.V.read, table.1]; exact Function.update_self ..⟩) fun id x m e => secret.2.2.2.1 (e ▸ ((k.1.rows id x m).2.1 default).z.2.2.1)) ?_
  rintro _ ⟨S, _⟩ _ ⟨rfl, rfl, e, new, t'⟩
  refine hp_pure ⟨rfl, _, .trans ⟨on, k⟩ (t.trans t'), same.trans ⟨rfl, congrArg (·.before) e, congrArg (·.copies) e, congrArg (·.syndromes) e, alike.1, congrArg (·.regionCopies) e⟩, fun id x m => ?_⟩
  rcases (new id x).1 m with m | ⟨rfl, -⟩
  · exact (has id x m).imp_right (.imp fun _ p => ⟨List.mem_append_left _ p.1, p.2⟩)
  · exact .inr ⟨y, by simp, rfl⟩
abbrev Spot'.On.target {a' g'} (_ : a.On g a' g') := a'
omit st in
theorem hp_iteThen {M S α β} [Monad M] [Layer M S] {p} [Decidable p] {a b : M α} {f : α → M β} {s L} (P) {Q} (h : p → hp A a s L P) (h' : ¬p → hp A b s L P)
    (g : ∀ a s' L', P a s' L' → hp A (f a) s' L' Q) : hp A (if p then a >>= f else b >>= f) s L Q :=
  letI := A.judge; hp_ite (fun e => hp_then (h e) g) fun e => hp_then (h' e) g
theorem hp_beginWith {tables laid} {last : Bool} (h : a.Idle g) (right : ∀ t ∈ tables, a.Fair t)
    (plain : Enter tables g.base ∧ Enter laid g.base) (named : ∀ t ∈ laid, t.id < a.s.count) (alone : last → tables = [] := by simp) :
    Treads A (beginStage.V tables laid last) a g (fun _ => r) fun x a' g' => a'.Begun g' x ∧ a'.w.1.Open (x.opens g) ∧ x.plain.isSome = last ∧
      a'.w.1.copies = a.w.1.copies ∧ a'.w.1.before = a.w.1.before ∧ a'.w.2.d.queries.size = a.w.2.d.queries.size ∧
      x.Seats tables a.w.1 g.base ∧ ∀ id, id ≺ g.base → ∀ y, a'.w.1.Has id y → a.w.1.Has id y := by
  let _ := A.judge
  unfold beginStage.V
  refine hp_then (hp_stageSigns st) ?_
  rintro _ ⟨_, b₁, _, w₁⟩ L ⟨ν, g₁, on, k, rfl, rfl, signs⟩
  have rows id y (m : a.w.1.Has id y) : id < a.s.count := (h.rows id y m).elim (·.trans_le st.1.base) fun ⟨Y, u, e⟩ => e ▸ (h.syndromes Y u).1.2.1
  rw [← on.base] at plain
  have t₁ := Spot'.Till.trans ⟨on, k⟩ (k.books (S := { a.w.1 with begun := a.w.1.begun + 1 }) k.1.plain (fun _ _ => id) ⟨rfl, rfl⟩)
  hp_step
  refine hp_mono (hp_inRegions t₁.2 (fun id y m => (rows id y m).trans_le on.count) plain.1) ?_
  clear on k; rintro out _ L ⟨new, s₀, rfl, t₀, lodges⟩
  replace t₁ := t₁.trans t₀; obtain ⟨on, k⟩ := id t₁
  let a₁ := on.target
  hp_sure wp_pickMatrix; rintro M _ ⟨rfl, listed, room⟩
  hp_sure wp_syndromeTable (fineP k.1.sure); rintro Y s ⟨gains, Y₁, Y₂, Y₃, Y₄, Y₅, Y₆, Y₇⟩
  hp_step; rename_i laid' full
  obtain ⟨ok, long, -⟩ := wellLaid_ok laid' (by split <;> simp); obtain ⟨ok, cards, -⟩ := ok _ rfl
  set ts := numbered.V (out ++ (a.w.1.copies.map (·.pieces) ++ a.w.1.syndromes))
  generalize rs : List.filterMap _ out ++ _ = Rs
  let x (l : List Words) (p q) : Stage.V := ⟨ts, if last then 1 else 2, roundUp (ts.map fun t => Table.chunks.V t.toTable * Table.blocks.V t.toTable * block).sum
    (c * 2 * block), Y.J2 * Table.rows.V Y / M.width, M, Y, l.head?, p, q, Rs⟩
  have ride : ∀ t ∈ a.w.1.copies.map (·.pieces) ++ a.w.1.syndromes, a.Right t ∧ g.base ∌ t.id ∧ t.hashed := List.forall_mem_append.2
    ⟨List.forall_mem_map.2 fun y u => let k := h.copies y u; let ⟨_, _, p, _⟩ := k.of.pieces; ⟨k.right, p ▸ ⟨k.rider, k.of.whole.2.1⟩⟩, h.syndromes⟩
  have z l p q := lodges.seated (S := a₁.w.1) (x := x l p q) rfl k.1.plain.1 h.lodged.1 
    (fun t m => ⟨(right t m).2.1.trans_le on.count, (plain.1.own · t m |>.2)⟩) Y₄
    (fun t m => ⟨(ride t m).2.2, on.base ▸ (ride t m).2.1, (ride t m).1.2.1.trans_le on.count⟩) (numbered_tables _) (laid_apart ok) rs.symm
  have z₀ := z [] default none; have all : ts.map _ = _ := numbered_tables _
  have paged R (m : R ∈ Rs) : a₁.Paged R ∧ a₁.Right R.toTable := (z₀.mem R m).elim (fun p => let ⟨y, u, e⟩ := (h.lodged.1 R p.1).1
    ⟨(h.named R p.1).elim ((h.lodged.2 R p.1).on on), e ▸ (h.copies y u).right.on on⟩) fun p =>
      k.paged p.1 fun u b => (p.2.1 u b).imp fun t q => ⟨(right t q.1).on on, q.2⟩
  have kind t (m : t ∈ ts) : a₁.Right t.toTable ∧ (last → t.toTable.hashed) :=
    (List.mem_append.1 (all ▸ List.mem_map_of_mem m)).symm.elim (fun u => ⟨(ride _ u).1.on on, fun _ => (ride _ u).2.2⟩) fun u => (z₀.cases _ u).elim
      (fun u => ⟨((right _ u.1).on on).imp (housable_iff u.2).1 (.imp_right fun e h k => (e h k).imp_right (lives_iff u.2).1), fun l => by simp [alone l] at u⟩)
      fun ⟨R, u, e, v⟩ => ⟨e ▸ (paged R u).2, fun l => v.2 (alone l)⟩
  replace right t m := (kind t m).1
  let K := (x [] default none).layout
  have sizes := of_decide_eq_true laid'; have fits := fits_of M listed _ sizes.2.2.2.1.1 sizes.1
  have known : L.Settled (L.mind.committed K M) := fun h h' e => by
    unfold Mind.committed Mind.syndromeSums; rw [show L.mind.tabs h = L.mind.tabs h' from k.1.tables h h' e, signs_settled h h' e]
  have tab := (syndromes_get L.mind K M Y).1
  have t₂ := t₁.2.newTables gains (f := Mind.syndromes K M Y) (syndromes_get ..).2
    (fun id lt => by rw [tab]; exact Function.update_of_ne (lt.trans_le Y₄).ne ..) (fun h h' e => funext fun id => by
      simp only [Mind.tabs, tab, Function.update_apply, ite_apply, known h h' e]; exact congrArg _ (congrFun (k.1.tables h h' e) id))
    fun id y m => (rows id y m).trans_le on.count
  set a₂ := Spot'.below _ _ s _
  have Y₀ : a₂.Right Y := ⟨Y₁, Y₅, fun h _ => by
    have e : a₂.θ h Y.id = _ := congrFun ((congrFun tab Y.id).trans (Function.update_self ..)) h
    refine ⟨by rw [e]; exact clip_clip .., fun _ _ _ _ _ _ _ _ _ _ => ⟨fun _ _ => ?_, fun i u v => absurd (of_decide_eq_true full ▸ v) u.not_ge,
      by simp [Y₇], by simp [Y₆]⟩⟩
    simp only [Slab.entry, show Y.slab.id = Y.id from rfl, e, clip, Bit]; split_ifs <;> simp⟩
  have within l {a₃ : Spot'} (on₃ : a₂.On g₁ a₃ g₁) (i : a₃.w.2.i = a₂.w.2.i) (some : l.head?.isSome = last) (words : ∀ y ∈ l.head?, y.places = Y.A ∧ y.width = K.rows * 32)
      (sums : ∀ h (D : Decoding) μ, a₃.L.Allows h D μ → K.All fun card row lane => ∀ side < K.sides, ∀ q < Y.A, l.head?.elim
        (K.spelled Y.slab M.width (a₃.θ h) card row lane side q) (μ ·.key [card, q, 32 * row + lane]) = L.mind.committed K M h card row lane side q)
      p q (drawn : p.Drawn K) : a₃.Within g₁ (x l p q) :=
    ⟨⟨laid', ok, cards, by cases last <;> simp [x, some]⟩, ⟨i ▸ signs, listed, fits, room⟩, fun t m => (right t m).on (t₂.1.trans on₃),
      ⟨Y₀.on on₃, Y₃, k.1.base.lacks Y₄, words⟩, fun h D μ p => committed_congr (L := K) (m := L.mind) (m' := a₃.L.mind) M (List.forall_mem_map.2 fun t m =>
        (t₂.1.trans on₃).tables _ (right t m).2.1 h) ▸ sums h D μ p, drawn, ⟨(z l p q).lodged.more (t₂.1.trans on₃).count, fun R m => (paged R m).1.on
        (t₂.1.trans on₃) (z₀.lodged.each R m).1 (List.forall_mem_cons.2 ⟨(paged R m).2.2.1, (z₀.lodged.each R m).2.2⟩)⟩, fun e t m => (kind t m).2 (some ▸ e), Y₂⟩
  refine hp_iteThen (fun l w L => ∃ o s, w = (a₂.below o s L).w ∧ a₂.Till g₁ (a₂.below o s L) g₁ r ∧ l.head?.isSome = last ∧
    ∀ p q, p.Drawn K → (a₂.below o s L).Within g₁ (x l p q)) (fun e => hp_lift (hp_lift (hp_lift (hp_lift ((serves_commitWords fun j _ l _ => ?_).use t₂.2.1.sure ?_)))))
    (fun e => hp_pure ⟨_, _, rfl, t₂.2.till, by simpa using e, within [] t₂.2.till.1 rfl (by simpa using e) nofun fun h _ _ p => spelled_committed ok cards listed fits room
      (fun t j1 j2 i u card hc row hr lane hl => ?_) Y₃ long⟩) ?_
  · exact fun h h' e => congrArg (fun y : Wide F => y l[0]! (l[2]! / 32) (l[2]! % 32) 0 l[1]!) (known h h' ((Ledger.le_think _).same h h' e))
  · rintro l o s L' went ⟨-, -, u, v⟩
    obtain ⟨y, rfl, u'⟩ := List.map_eq_singleton_iff.1 u; obtain ⟨places, width⟩ := Prod.mk.inj u'; obtain ⟨-, -, le, written, v⟩ := v 0 y rfl
    have t₃ := t₂.2.went (r' := r) went (fun _ _ _ => rfl) fun _ _ _ _ _ _ => rfl
    refine ⟨o, s, rfl, t₃, e.symm, within [y] t₃.1 rfl e.symm (by rintro _ ⟨⟩; exact ⟨places, width⟩) fun h D μ p card hc row hr lane hl side hs q hq => ?_⟩
    obtain rfl : side = 0 := Nat.lt_one_iff.1 (hs.trans_eq (if_pos e))
    refine (p.secret _ _ (written _)).trans ((v h card (by simpa using (Layout.card_lt hs hc).trans_eq cards) q ((places ▸ hq).trans_le le) _
      (width ▸ digits_lt hr hl)).trans ((if_pos (places ▸ hq)).trans ?_))
    show L.mind.committed K M h card ((32 * row + lane) / 32) ((32 * row + lane) % 32) 0 q = _
    rw [(two_digits hl).1, (two_digits hl).2]
  · obtain ⟨t, m, rfl⟩ := List.mem_map.1 u.1
    rw [(show K.Ok from ok).part_laid u, if_pos hr]; exact (((right t m).2.2 h p.path).2 _ u.2.1 _ u.2.2.1 _ u.2.2.2 _ (hc.trans_eq cards) _ hl).1 _ hr
  rintro l _ L₃ ⟨o, s, rfl, t₃, some, within⟩
  replace Y₅ := Y₅.trans_le t₃.1.count
  replace right t m := (right t m).on (t₂.trans t₃).1
  replace t₃ := (t₁.trans t₂).trans t₃
  refine hp_then (hp_hashRegions t₃.2 (fun id y m => (rows id y m).trans_le t₃.1.count) (List.forall_mem_append.2 ⟨List.forall_mem_append.2
    ⟨List.forall_mem_map.2 fun y u => (h.copies y u).right.2.1.trans_le t₃.1.count, by split <;> simpa using Y₅⟩, (named · · |>.trans_le t₃.1.count)⟩) plain.2) fun _ _ _ k => hp_then k ?_
  rintro _ ⟨_, w₄⟩ L₄ ⟨ν₄, g₄, _, ⟨on₄, k₄⟩, rfl, same⟩
  hp_sure wp_drawChain_all (L := K) rfl cards sizes.1; rintro p _ ⟨⟨u, v, rfl⟩, drawn⟩
  have still {a : Spot'} (k : a.Stands g₄ r) u v := k.gains (r' := r) ((Gains.refl (fineP k.1.sure)).to_at u v) (fun _ _ _ => rfl) fun _ _ _ _ _ _ => (add_zero _).symm
  have t₅ := still k₄ u v; have on₅ := on₄.trans t₅.1
  have of y m := (h.copies y m).on (t₃.1.trans on₅) rfl same.2.2.2.2.1
  refine hp_then (hp_stagePrint t₅.2 (fun t m => (right t m).on on₅) of
    (List.pairwise_map.2 ((List.pairwise_map.1 ok.apart).imp And.left))) ?_
  rintro q _ _ ⟨u, v, rfl, rfl, print⟩
  have t₆ := still t₅.2 u v
  refine hp_then (hp_foldCopies t₆.2 fun y m => (of y m).on t₆.1 rfl rfl) ?_
  rintro _ w L ⟨ν, t₇, same', new⟩
  replace t₇ := t₆.trans t₇
  refine hp_pure ⟨ν, g₄, t₃.1.trans (on₅.trans t₇.1), t₇.2, Spot'.Begun.on ⟨((within p q drawn).on on₅ same.1).1, print⟩ t₇.1 same'.1, fun id y m => ?_, some,
    same'.2.2.1, same'.2.1, same'.2.2.2.2.1.trans same.2.2.2.2.1, on.base ▸ { (z l p q).seats with }, fun id lt y m => (new id y m).resolve_right fun ⟨y, m, e⟩ => lt.not_ge (e ▸ (h.copies y m).rider)⟩
  have mem (t : Table.V) (m : t ∈ ts.map (·.toTable)) : (x l p q).Closes t.id := let ⟨s, a, e⟩ := List.mem_map.1 m; .inl ⟨s, a, e ▸ rfl⟩
  exact (new id y m).elim (fun m => (h.rows id y m).imp_right fun ⟨t, m, e⟩ => e ▸ mem t (by simp [all, m])) fun ⟨y, m, e⟩ =>
    let ⟨_, _, p, _⟩ := (h.copies y m).of.pieces; .inr (e ▸ ((show y.pieces.id = y.whole.id by rw [p]) ▸ mem y.pieces (by simp [all, List.mem_map_of_mem m]) :))
theorem hp_beginStage {tables laid} {last : Bool} (h : a.Idle g) (right : ∀ t ∈ tables, a.Fair t)
    (plain : ∀ t ∈ tables ++ laid, t.Housable ∧ t.id ≺ g.base) (alone : last → tables = [] := by simp) :
    Treads A (beginStage.V tables laid last) a g (fun _ => r) fun x a' g' => a'.Begun g' x ∧ a'.w.1.Open (x.opens g) ∧ x.plain.isSome = last ∧
      a'.w.1.copies = a.w.1.copies ∧ a'.w.1.before = a.w.1.before ∧ a'.w.2.d.queries.size = a.w.2.d.queries.size ∧
      x.Seats tables a.w.1 g.base ∧ ∀ id, id ≺ g.base → ∀ y, a'.w.1.Has id y → a.w.1.Has id y := have k := List.forall_mem_append.1 plain
  hp_beginWith st h right (k.imp .inl .inl) (fun t m => (k.2 t m).2.trans_le st.1.base) alone
/-- Without regions. -/
theorem hp_beginBare [Unclassed] {tables laid} {last : Bool} (h : a.Idle g) (right : ∀ t ∈ tables, a.Right t)
    (plain : ∀ t ∈ laid, t.paged = none ∧ t.id < a.s.count) (alone : last → tables = [] := by simp) :
    Treads A (beginStage.V tables laid last) a g (fun _ => r) fun x a' g' => a'.Begun g' x ∧ a'.w.1.Open (x.opens g) ∧ x.plain.isSome = last ∧
      a'.w.1.copies = a.w.1.copies ∧ a'.w.1.before = a.w.1.before ∧ a'.w.2.d.queries.size = a.w.2.d.queries.size ∧
      x.tables.map (·.toTable) = tables ++ (a.w.1.copies.map (·.pieces) ++ a.w.1.syndromes) ∧ ∀ id, id ≺ g.base → ∀ y, a'.w.1.Has id y → a.w.1.Has id y := by
  let _ := A.judge; have n t m := (right t m).1.paged
  have step : hp A _ _ _ _ := hp_beginWith st h (fun t m => (right t m).imp (housable_iff (n t m)).2 (.imp_right fun e h k => (e h k).imp_right (lives_iff (n t m)).2))
    ⟨.inr ⟨Unclassed.out, n⟩, .inr ⟨Unclassed.out, (plain · · |>.1)⟩⟩ (plain · · |>.2) alone
  refine hp_mono step ?_
  rintro _ _ _ ⟨ν, g', p, q, b, d, e, f, i, j, k, l⟩; exact ⟨ν, g', p, q, b, d, e, f, i, j, k.plain Unclassed.out n, l⟩
end Readable.Direct
