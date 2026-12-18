-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The honest prover commits oracles and sheets. -/
import Direct.HonestRoom
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical
attribute [-instance] Readable.Direct.decoded
namespace Readable.Direct
open KL Finset Function
variable [Setting] {A : Aim} {o : Oracles.V} {s : State} {L L' L'' : Ledger} {sheet : Sheet} {y : SheetState.V} {code : Readable.Code} {rows : ℕ}
  {x : Oracle.V} {uniform : ℕ × ℕ}
local notation "c" => cardCount
theorem Ledger.Grown.self (g : L.Grown L') : L'.Grown L' := ⟨le_rfl, g.calm, g.some, fun _ _ m => ⟨m, fun _ => rfl⟩, fun _ _ => rfl, g.rows, g.blank⟩
/-- The rows that the register next gives. -/
def Ledger.coded (L : Ledger) (x : Oracle.V) (uniform : ℕ × ℕ) : Rows :=
  L.oracle ⟨x.code.randomness + x.code.length, x.code.randomness, x.code.padStart, x.code.points, uniform⟩ x.word.id x.code.n x.rows false
/-- The oracle x has entered the ledger. -/
structure Ledger.Entered (L L' : Ledger) (x : Oracle.V) (uniform : ℕ × ℕ) : Prop where
  (grown : L.Grown L') (barred : L'.barred = L.barred) (own : L'.own = L.own) (rows : x.rows ≠ 0) (apart : x.word.id ≠ indexWord)
  registers : ∀ name ≠ "rows", L'.mind.get name = L.mind.get name
  word : L.coded x uniform ∈ L'.words x.word.id
  fine : ∀ [Decoding], ¬Decoding.lucky → ∀ answers : LeafV, answers.shape = [x.code.points, x.rows] → Oracle.V.Fine { x with answers }
namespace Ledger.Entered
variable (e : L.Entered L' x uniform)
include e
theorem knows : L'.Knows x uniform := (if_neg e.apart).mpr ⟨_, e.word, rfl, rfl, rfl, rfl, rfl, rfl, rfl, le_rfl⟩
theorem value {h D μ} (a : L'.Allows h D μ) {z : Oracle.V} (same : z.word.id = x.word.id) : D.value z = (L.coded x uniform).value h := by
  rw [a.rows z (.inl (same ▸ Option.isSome_of_mem e.word)), same, (e.grown.rows _ _ e.word).1]
theorem more (le : L' ≤ L'') (calm : L''.Calm) (some : ∃ h, L''.path h) (same : L''.words = L'.words ∧ L''.mind = L'.mind ∧ L''.barred = L'.barred ∧ L''.own = L'.own)
    (answers) : L.Entered L'' { x with answers } uniform :=
  let ⟨a, b, d, f⟩ := same
  ⟨e.grown.trans ⟨le, calm, some, b ▸ fun _ _ m => ⟨m, fun _ => rfl⟩, b ▸ fun _ _ => rfl, a ▸ b ▸ e.grown.rows, b ▸ e.grown.blank⟩, d ▸ e.barred, f ▸ e.own, e.rows, e.apart,
    b ▸ e.registers, a ▸ e.word, e.fine⟩
theorem «seal» {id} (new : L'.new id) : let w := L.coded x uniform
    L.Entered (L'.seal id (w.answers · x.points) fun l => w.covers (l.getD 1 0) ∨ ¬In l (tops [2, x.rows])) x uniform :=
  e.more (Ledger.le_seal new ..) (e.grown.calm.seal new ..) e.grown.some ⟨rfl, rfl, rfl, rfl⟩ _
omit e in
theorem entry (h) {i row} (a : i < x.code.length) (b : row < x.rows) :
    (L.coded x uniform).value h [x.code.randomness + i, row] = L.mind.next h [x.code.randomness + i, row] :=
  (clip_in _ (In.pair (show _ ≤ x.code.randomness + x.code.length - 1 by omega) (show _ ≤ x.rows - 1 by omega))).trans
    (if_neg fun u => (Nat.le_add_right ..).not_gt u.1)
end Ledger.Entered
variable (g : L.Grown L) (load : L.SettledBut (fun _ => True) L.mind.next)
include g load
theorem hp_commitWord {name} : hp A (commitWord.V name code rows uniform) s L fun q s' L' => (∃ u o, s' = s.at u o) ∧
    L.Entered L' ⟨code, rows, q.1, default, q.2⟩ uniform := by
  letI := A.judge
  refine hp_bind (hp_wp (wp_require fun fits => hp_bind (hp_commit g.calm.going fun w e pos new => hp_bind (hp_wp (wp_toss (hp_bind (hp_wp
    (wp_strings_all fun _ _ => ?_))))))))
  hp_step
  exact ⟨⟨_, _, rfl⟩, grown_keep (w := L.oracle _ w.id _ _ false) g new load, rfl, rfl, pos.2.2.ne', fun u => absurd (u ▸ new.1) (by decide),
    fun _ => Mind.get_set_ne, update_self .., fun n _ a => ⟨⟨congrArg (·.n) e, congrArg (·.rows) e, a⟩, (Code.fits_iff fits).1, (absurd · n), (absurd · n)⟩⟩
theorem hp_commitOracle {name} (fine : s.Fine) : hp A (commitOracle.V name code rows) s L fun x s' L' => Gains s s' 0 ∧ x.code = code ∧ x.rows = rows ∧
    L.Entered L' x (0, 0) ∧ ∀ h (D : Decoding) μ, L'.Allows h D μ → x.Fine ∧ x.Answered := by
  letI := A.judge
  refine hp_then (hp_commitWord g load) ?_
  rintro q _ L' ⟨⟨_, _, rfl⟩, e⟩
  refine hp_bind (hp_answers e.grown.calm.going e.word ⟨rfl, rfl⟩ (fun _ => .inr (Nat.zero_le _)) fun a shape => hp_some fun h p => hp_pure ?_)
  have e' := e.more (Ledger.le_said ..) (e.grown.calm.said ..) ⟨h, p⟩ ⟨rfl, rfl, rfl, rfl⟩ a
  refine ⟨(Gains.refl fine).to_at .., rfl, rfl, e', fun h D μ u => ⟨e.fine u.plain a shape, fun z m row n => ?_⟩⟩
  rw [Oracle.V.value, e'.value u rfl, CodesKit.pastF_cut]
  refine (congrFun u.path.2.symm _).trans ?_
  beta_reduce; rw [Rows.answers, if_neg nofun, encoded]
  exact (clip_in _ (In.pair (Nat.le_sub_one_of_lt m) (Nat.le_sub_one_of_lt n))).trans rfl
omit g load
theorem sheet_at (m : y ∈ o.sheets[sheet.number]?) : o.sheets[sheet.number]! = y := by simp [getElem!_def, show o.sheets[sheet.number]? = _ from m]
theorem settled_mem {key z} (u : z ∈ (settled key o).stack) : ∃ z' ∈ o.stack, z = settledStack key z' := by simpa [settled, eq_comm] using u
/-- The sheet y has become f y, whose oracle has entered the ledger. -/
theorem hp_settle {f : SheetState.V → SheetState.V} {F : Mind → Mind} (h : o.Sure s L) (m : y ∈ o.sheets[sheet.number]?)
    (same : ∀ y, (f y).all = y.all ∧ (f y).maskedWeights = y.maskedWeights ∧ (f y).grain = y.grain) (dealt : (f y).dealt = y.dealt)
    (room : (f y).held = y.held ∧ y.size ≤ (f y).size) (closed : ∀ name ≠ "next", (F L.mind).get name = (L.mind.close y.all).get name)
    (g : L.Grown (L.think F)) (e : (L.think F).Entered L' (f y).oracle uniform) (new : ∀ s', s'.Fixed y.all.key → (f y).Sure s' L')
    (meant : ∀ h (D : Decoding) μ, L'.Allows h D μ → μ y.all.key = (f y).value ∧ (f y).answered.Fine ∧ (!(f y).last → (f y).oracle.Answered))
    (sizes : if (f y).last then (f y).oracle.code.length = (f y).size ∧ 3 * c ≤ (f y).oracle.rows ∧ (f y).oracle.code.points = 2
      else (f y).oracle.code.length = c * (f y).columns ∧ (f y).size = (f y).oracle.rows * (f y).columns) :
    let o₁ := { o with sheets := o.sheets.modify sheet.number f }
    hp A (Sheet.settle.V sheet) (o₁, s) L' fun _ p L'' => L'' = L' ∧ p.1 = settled y.all.key o₁ ∧ Went o s L p.1 p.2 L' 0 0 ∧ SheetCommitted sheet o s L p.1 p.2 L' := by
  let _ := A.judge; intro o₁; obtain ⟨D₀, μ₀, h₀⟩ := h.shape
  refine hp_of (wp_settle h₀ m same dealt) ?_
  rintro _ ⟨_, s'⟩ ⟨rfl, pending, now, -, go⟩
  have G := g.trans e.grown; have m' := Array.mem_of_getElem? m
  have get name (a : name ≠ "rows") (b : name ≠ "next") := (e.registers name a).trans (closed name b)
  have back k (a : k < 2 * s.count) (b : ¬y.keys k) (u : s'.Fixed k) : s.Fixed k := ⟨a, fun v => u.2 ((pending k).2 ⟨v, b⟩)⟩
  have sub x (u : x ∈ (settled y.all.key o₁).promised ++ (settled y.all.key o₁).valued ++ o.folded) : x ∈ o.promised ++ o.valued ++ o.folded := by
    simp [settled, o₁] at u ⊢; tauto
  have step g (D : Decoding) μ (a : L'.Allows g D μ) := go μ μ (h.fine _ _ _ (G.allows a)).1 (fun _ _ => rfl)
    ⟨(same y).1 ▸ (meant _ _ _ a).1, dealt ▸ (h.fine _ _ _ (G.allows a)).2.dealt y m'⟩ (meant _ _ _ a).2.1 e.rows sizes
  have registers name (u : name ∉ ["next", "secret", "written", "rows"]) : L'.mind.get name = L.mind.get name := by
    simp only [List.mem_cons, not_or] at u; exact (get _ u.2.2.2.1 u.1).trans (Mind.get_write u.2.1 u.2.2.1)
  obtain ⟨b1, b2, b3, b4⟩ := sure_modify (o' := settled y.all.key o₁) (s' := s') h G m rfl ⟨fun _ => id, h.pools.1, rfl, rfl, fun _ _ => rfl⟩
    ⟨sub, fun z u => let ⟨z', a, b⟩ := settled_mem u; ⟨z', a, b ▸ rfl⟩⟩ (fun _ => .inl) (fun g D μ a => ⟨(step g D μ a).2.2.1, by
      obtain ⟨u, r⟩ := h.fine _ _ _ (G.allows a)
      refine { r with answered := ⟨fun z v => ?_, r.answered.2.1, fun x v => r.answered.2.2.1 x (sub x v), fun z v => ?_⟩
                      dealt z v := (mem_modify m v).elim (fun e => by rw [e, dealt]; exact r.dealt y m') (r.dealt z)
                      values := ⟨fun x v => r.values.1 x (mem_partition.2.1 v).1, fun x v => r.values.2 x (sub x v)⟩, stack z v := ?_ }
      · obtain ⟨i, v⟩ := Array.getElem?_of_mem v
        replace v := (Array.getElem?_modify ..).symm.trans v; split at v
        · subst i; rw [show o.sheets[sheet.number]? = _ from m] at v; cases v; exact fun _ => (meant _ _ _ a).2.2
        · have w := Array.mem_of_getElem? v
          exact fun k => r.answered.1 z w (back _ (u.sheets.1 z w).all.2.2.2 (fun b => ‹¬_› (key_apart u m v b (.head _))) k)
      · obtain ⟨z, k, rfl⟩ := settled_mem v; exact r.answered.2.2.2 z k
      · obtain ⟨z, k, rfl⟩ := settled_mem v; exact (r.stack z k).imp_left fun a q w => a q (mem_partition.2.1 w).1, (step g D μ a).2.1⟩)
    e.barred (fun k ne _ => ⟨funext₂ fun g l => (congrFun₃ (get "secret" (by decide) (by decide)) k g l).trans ((Mind.secret_write g).trans (if_neg fun u => ne u.1)),
      funext fun l => propext (by rw [Mind.written, get _ (by decide) (by decide)]; exact Mind.written_write.trans (or_iff_left fun u => ne u.1))⟩)
    ⟨room.1 ▸ (h.sheets _ y m).1, new s' (now _ (.head _)).2, (same y).1, room.2⟩ (fun _ _ _ => dealt ▸ fun _ => id) back
    (fun n u => registers n (by simp at u ⊢; tauto)) e.own
  have k : key o sheet = y.all.key := by rw [key, sheet_at m]
  refine ⟨rfl, rfl, ⟨b1, b2, b4 (by rw [room.1]; rfl) (absurd (now _ (.head _)).2), fun g D μ a _ r v => ?_⟩, Quiet.refl (o := o), b3, k ▸ (now _ (.head _)).2,
    ⟨rfl, rfl⟩, fun i ne => (Array.getElem?_modify ..).trans (if_neg ne.symm), fun k u v => (pending k).2 ⟨u, sheet_at m ▸ v⟩,
    Array.ext' (by simp [settled, settledStack]), registers _ (by simp), k ▸ ⟨rfl, rfl, rfl⟩⟩
  have r := (h.fine _ _ _ (G.allows a)).2
  have owes : (settled y.all.key o₁).Owes μ s' := ⟨fun x u => by
      have := v.2.valued x; have := r.values.1 x; simp [settled, o₁] at *; tauto, fun _ n => by
    obtain ⟨z, u, rfl⟩ := settled_mem n
    exact (v.2.stack z u).imp_left fun a => List.forall_mem_append.2 ⟨a, List.forall_mem_map.2 fun q w => (r.stack z u).1 q (mem_partition.1.1 w).1⟩,
    fun z u _ => (r.bounded z u).1⟩
  exact ⟨((step g D μ a).2.2.2 owes).2 ▸ v.1, owes⟩
/-- The prover closes the sheet, and says rows that read its entries. -/
theorem closing {i : ℕ} (h : o.Sure s L) (m : y ∈ o.sheets[i]?) (no : ¬s.Fixed y.all.key) (v : Hid → Values) : let M := L.mind.close y.all
    L.Grown (L.think fun _ => M.say v) ∧ L.SettledBut y.keys (M.secret y.all.key) ∧ (∀ l, M.written y.all.key l) ∧
      ∀ g l, ¬InBox l [c, y.size] → M.secret y.all.key g l = 0 := by
  have a := (h.sheets i y m).2; have g := grown_write (v := 0) (key := y.all.key) (places := ⊤) (grown_refl h)
  refine ⟨{ g with le := Ledger.le_think _, calm := h.calm.think _ }, fun u w e k => funext fun l => ?_, fun l => Mind.written_write.2 (.inr ⟨rfl, trivial⟩),
    fun g l n => (Mind.secret_write g).trans (if_pos ⟨rfl, trivial, mt ((a.pending no).2 l) n⟩)⟩
  refine (Mind.secret_write u).trans (.trans ?_ (Mind.secret_write w).symm); split; exacts [rfl, congrFun (a.settled u w e k) l]
theorem SheetCommitted.gains {o' t s' δ} (h : o.Sure s L) (g : Gains s t δ) (a : SheetCommitted sheet o t L o' s' L') : SheetCommitted sheet o s L o' s' L' :=
  { a with light := light_trans (sure_gains h g).2.2.2 a.light, pending := g.pending ▸ a.pending }
theorem serves_commit' : Serves A (Sheet.commit.V sheet) o s L 0 0 fun _ o' s' L' => SheetCommitted sheet o s L o' s' L' ∧
    ∃ y ∈ o.sheets[sheet.number]?, ∃ x columns, y.size ≤ x.rows * columns ∧ y.grain ∣ columns ∧
      o' = { settled y.all.key o with sheets := o.sheets.modify sheet.number ({ · with oracle := x, columns, size := x.rows * columns })
                                      openSheets := o.openSheets ++ [sheet] } := serves_of fun h => by
  let _ := A.judge; obtain ⟨D₀, μ₀, h₀⟩ := h.shape; have pos := h₀.state.2.1
  unfold Sheet.commit.V; refine hp_bind (hp_wp (wp_state_of fun y m _ => ?_))
  hp_sure wp_chooseCode h₀.state.1; rintro ⟨code, rows⟩ t ⟨g, two, points, length, -⟩; hp_step; rename_i room
  replace room := of_decide_eq_true room; have u := h₀.sheets.1 y (Array.mem_of_getElem? m)
  have no : ¬s.Fixed y.all.key := fun e => (u.committed e).2.1 room.1
  have early : y.last = false := Bool.eq_false_iff.2 fun e => no (u.last e)
  obtain ⟨a1, a2, a3, a4⟩ := closing h m no (Mind.sheetRows y.all code L.mind).next
  replace a1 : L.Grown (L.think (Mind.sheetRows y.all code)) := by rw [Mind.sheetRows, Mind.next_say] at a1; exact a1
  have next := Mind.next_say.symm.trans (show _ = (L.think (Mind.sheetRows y.all code)).mind.next from rfl)
  have load : (L.think (Mind.sheetRows y.all code)).SettledBut y.keys (L.think (Mind.sheetRows y.all code)).mind.next := fun u w e k => by
    simp only [← next, a2 u w (a1.le.same u w e) k]
  refine hp_mono (hp_commitOracle a1.self (load.mono le_rfl fun _ _ => trivial) g.fine) ?_
  rintro x t' L' ⟨g', rfl, rfl, e, fine⟩; hp_step; refine hp_wp (wp_change ?_)
  have G := (g.trans g').congr (δ' := 0) (by simp)
  have secret : L'.mind.secret = (L.mind.close y.all).secret := (e.registers _ (by decide)).trans (Mind.get_set_ne (by decide))
  have written l : L'.mind.written y.all.key l := (e.grown.wrote _ l (a3 l)).1
  dsimp only at length two
  have columns := (congrArg (· / c) length).trans (Nat.mul_div_cancel_left _ pos)
  have len : x.code.length = c * (x.code.length / c) := by rw [columns]; exact length
  hp_use hp_settle (sure_gains h G).1 m (fun _ => ⟨rfl, rfl, rfl⟩) rfl ⟨rfl, room.2⟩ (fun _ => Mind.get_set_ne) a1 e
    (fun s' k => ⟨(h.sheets _ y m).2.key, secret ▸ a2.mono (a1.le.trans e.grown.le) fun _ => id, (absurd k ·), fun _ => ⟨written, e.apart, by simpa [early] using e.knows,
      fun w n => by cases e.word.symm.trans n; exact ⟨rfl, (if_neg (by simp [early])).mpr (load.mono e.grown.le fun _ => id)⟩⟩⟩)
    (fun g D μ a => ⟨funext fun l => ?_, by simpa [SheetState.V.answered, early] using (fine g D μ a).1, fun _ => (fine g D μ a).2⟩) (by simpa [early] using len)
  · rw [a.secret _ l (written l), secret, SheetState.V.value]; split <;> rename_i b
    · obtain _ | ⟨b1, _ | ⟨b2, _ | _⟩⟩ := b; rename_i card i; dsimp only at b2
      generalize x.code.length / c = n at *
      have n0 : 0 < n := Nat.pos_of_ne_zero (by rintro rfl; omega)
      have := Nat.mod_lt i n0
      rw [if_neg (by simp [early]), Oracle.V.share, Oracle.V.value, e.value a rfl, add_assoc,
        Ledger.Entered.entry _ (by simp; nlinarith) (by simpa using Nat.div_lt_of_lt_mul (mul_comm n _ ▸ b2)), ← next]
      simp [Nat.mul_add_div pos, Nat.div_eq_of_lt b1, Nat.mod_eq_of_lt b1, Nat.div_add_mod]
    · exact a4 g l fun k => b (by obtain _ | ⟨b1, _ | ⟨b2, b3⟩⟩ := k; exact .cons b1 (.cons (b2.trans_le room.2) b3))
  rintro _ ⟨_, s'⟩ _ ⟨rfl, rfl, w, k⟩; hp_step
  replace w := (went_gains h G).trans w
  refine ⟨⟨{ w.sure with fine g D μ a := (w.sure.fine g D μ a).imp (fun b => { b with sheets := ⟨b.sheets.1, List.forall_mem_append.2 ⟨b.sheets.2,
      List.forall_mem_singleton.2 ⟨_, (Array.getElem?_modify ..).trans ((if_pos rfl).trans (congrArg _ m)), by simpa [key, sheet_at m] using k.fixed, by simp [early], points⟩⟩⟩ }) fun r =>
      { r with } }, { w.after with allows g D μ a := (w.after.allows g D μ a).imp_right fun l => { l with } }, w.frame,
      fun g D μ a v r b => (w.holds g D μ a v r b).imp_right fun b => { b with }⟩, { k.gains h G with }, y, m, x, _, room.2, ?_, rfl⟩
  rw [columns]; simpa using Dvd.dvd.mul_left (Nat.dvd_lcm_left ..) _
theorem serves_commit : Serves A (Sheet.commit.V sheet) o s L 0 0 fun _ => SheetCommitted sheet o s L :=
  serves_of fun h => serves_commit'.use h fun _ _ _ _ w k => ⟨w, k.1⟩
theorem serves_commitLast' : Serves A (Sheet.commitLast.V sheet) o s L 0 0 fun _ o' s' L' => SheetCommitted sheet o s L o' s' L' ∧ ∃ y ∈ o.sheets[sheet.number]?,
    ∃ x answers, o' = { settled y.all.key o with sheets := o.sheets.modify sheet.number ({ · with oracle := x, answers, last := true }) } := serves_of fun h => by
  let _ := A.judge; obtain ⟨D₀, μ₀, h₀⟩ := h.shape; have pos := h₀.state.2.1
  unfold Sheet.commitLast.V; refine hp_bind (hp_lift (hp_wp (wp_choice fun l => ?_)))
  rcases l with _ | ⟨bits, _ | ⟨t, _ | _⟩⟩ <;> try exact hp_lift (hp_wp wp_fail)
  hp_step; refine hp_wp (wp_state_of fun y m _ => ?_); hp_step; rename_i room
  replace room := of_decide_eq_true room; have u := h₀.sheets.1 y (Array.mem_of_getElem? m)
  have no : ¬s.Fixed y.all.key := fun e => (u.committed e).2.1 room.1
  set code : Readable.Code := ⟨2 ^ bits, t, roundUp (t + 4) 4, roundUp (t + 4) 4 - 2, y.size, 2⟩
  have three : 3 * c ≤ c * (3 + if Setting.parameters.salted then 0 else ceilDiv 3 c) := by rw [mul_add, mul_comm]; exact Nat.le_add_right ..
  obtain ⟨a1, a2, a3, a4⟩ := closing h m no (Mind.lastRows y.all code L.mind).next
  replace a1 : L.Grown (L.think (Mind.lastRows y.all code)) := by rw [Mind.lastRows, Mind.next_say] at a1; exact a1
  have next := Mind.next_say.symm.trans (show _ = (L.think (Mind.lastRows y.all code)).mind.next from rfl)
  refine hp_mono (hp_commitWord a1.self (next ▸ fun u w e k => by
    simp only [a2 u w (a1.le.same u w e) fun b j i _ => k b j i trivial, Mind.random, k _ _ _ trivial])) ?_
  rintro q _ L₁ ⟨⟨_, _, rfl⟩, e₁⟩; hp_step
  refine hp_sealAnswers e₁.grown.calm.going e₁.word ⟨rfl, rfl⟩ fun answers shape new => hp_bind (hp_wp (wp_change ?_))
  have e := e₁.seal new
  have G := (Gains.refl h₀.state.1).to_at none ‹_›
  have secret := (e.registers "secret" (by decide)).trans (Mind.get_set_ne (by decide))
  have written l := (e.grown.wrote _ l (a3 l)).1
  refine hp_mono (hp_settle (sure_gains h G).1 m (fun _ => ⟨rfl, rfl, rfl⟩) rfl ⟨rfl, le_rfl⟩ (fun _ => Mind.get_set_ne) a1 e
    (fun s' k => ⟨(h.sheets _ y m).2.key, ?_, (absurd k ·), fun _ => ⟨written, e.apart, e.knows, fun w n => ?_⟩⟩)
    (fun g D μ a => ⟨funext fun l => ?_, e.fine a.plain _ shape, nofun⟩) ⟨rfl, three, rfl⟩) ?_
  · rw [Mind.secret, secret]; exact a2.mono (a1.le.trans e.grown.le) fun _ => id
  · cases e.word.symm.trans n
    exact ⟨rfl, update_self .., room.2, fun g i row => by rw [Mind.secret, secret]; exact (congrFun₂ next g _).symm⟩
  · rw [a.secret _ l (written l), Mind.secret, secret, SheetState.V.value]
    by_cases b : InBox l [c, y.size]; swap; · exact (a4 g l b).trans (if_neg b).symm
    rw [if_pos b]; obtain _ | ⟨b1, _ | ⟨b2, _ | _⟩⟩ := b
    rw [if_pos rfl, Oracle.V.value, e.value a (z := SheetState.V.answered _) (by rfl)]
    exact .symm ((Ledger.Entered.entry _ b2 (b1.trans_le (le_trans (by omega) three))).trans (by simp [← next, b1, code, Mind.secret]))
  · rintro _ ⟨_, s'⟩ _ ⟨rfl, rfl, w, k⟩; exact ⟨(went_gains h G).trans w, k.gains h G, y, m, _, _, rfl⟩
theorem serves_commitLast : Serves A (Sheet.commitLast.V sheet) o s L 0 0 fun _ => SheetCommitted sheet o s L :=
  serves_of fun h => serves_commitLast'.use h fun _ _ _ _ w k => ⟨w, k.1⟩
end Readable.Direct
