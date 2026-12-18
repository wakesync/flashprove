-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The plan knows that all checks pass. -/
import Direct.HonestPlanWalk
import Direct.HonestPlanScene
import KL.CompleteMind
noncomputable section
open scoped Classical
namespace Readable.Direct.Rig
open KL Function
local notation "F" => ZMod prime
variable (R : Rig) {say : ℕ → Scene → Hid → List ℕ → F} {G : Ground prime} {data ω σ : Leaves F} {ρ : Coins F} {rand : ℕ → List ℕ → List ℕ → F}
/-- What is true from the start on. -/
structure Begun (G : Ground prime) (data σ : Leaves F) (ρ : Coins F) : Prop where
  (one : R.cfg.book.OneSetting G data) (based : R.cfg.book.Based G σ data)
  facts : ∀ f ∈ R.start.facts, f.Says G σ ρ
  all : R.start.all.Holds G σ ρ R.fin.now
  seen : R.Open G σ ρ
/-- The promise reads public data, weights, the witness and, if mine, a reader's arrays. -/
def Names (P : Props) (mine : Bool) : Prop := P.names = [] ∧ (∀ i ∈ P.ids, if i ∈ wts :: R.cfg.book.base ++ R.cfg.own then reidBy R.renamed i = i ∧ i ≠ mask
    else (reidBy R.renamed i, .witness i) ∈ R.start.made ++ R.firsts) ∧
  ∀ i ∈ (P.reid (reidBy R.renamed)).ids, i ∈ R.fin.ids ++ (R.start.made ++ R.firsts).map (·.1) ∧ (¬mine → i ∉ R.cfg.own)
/-- The promises give a right state. -/
structure Promised (owed : Props) (valid : Leaves F → Hid → Prop) (serves : Leaves F → Hid → Leaves F → Prop) : Prop where
  vow : R.vow.sub owed ∧ R.Names R.vow false ∧ reidBy R.renamed wts = wts
  mine : R.batch → R.mine.sub owed ∧ R.Names R.mine true ∧ mask ∈ R.cfg.own ∧ R.fin.fixed.lookup mask = some R.maskShape ∧
    ∀ q ∈ R.maskKen, q.1 ≠ mask ∧ q.1 ∈ R.cfg.book.base ++ R.cfg.own
  alone : ¬R.batch → R.P.reads = []
  valid : ∀ G data σ ρ, R.Begun G data σ ρ → (R.vow.reid (reidBy R.renamed)).Holds G σ ρ R.fin.now → ∀ b, valid (R.scene σ ρ).τ ((R.again b).hid σ)
  serves : ∀ G data σ ρ, R.Begun G data σ ρ → (R.vow.reid (reidBy R.renamed)).Holds G σ ρ R.fin.now → (R.mine.reid (reidBy R.renamed)).Holds G σ ρ R.fin.now →
    (∀ l, In l R.maskShape → σ mask l = R.maskOf (numbers σ) (Ken.cut ⟨R.maskKen, []⟩ σ) l) → ∀ b, serves (R.scene σ ρ).τ ((R.again b).hid σ) σ
theorem Promised.again {R : Rig} {owed valid serves} (k : R.Promised owed valid serves) (b) : (R.again b).Promised owed valid serves :=
  { k with valid G data σ ρ a := k.valid G data σ ρ { a with seen := { a.seen with } }, serves G data σ ρ a := k.serves G data σ ρ { a with seen := { a.seen with } } }
/-- The kept words are those of the prover's state. -/
def Holding : Prop := ∀ G data σ ρ, R.Begun G data σ ρ → (∀ id shape, .send id shape ∈ R.P.moves → ∀ how ∈ R.special.lookup id, σ id = how.val 0 0 σ ρ) →
  (∀ f ∈ R.start.z.oracles, ∃ w ∈ R.P.kept.find? (·.id = f), ∀ s, (f, s) ∈ R.start.z.fixed → ∀ l, In l s → σ f l = w.word (R.hid σ) G l) ∧
  ∀ w ∈ R.P.kept, ∀ id z, (id, .answers w.id z) ∈ R.P.covers → clip [1, w.rows - 1] ((R.scene σ ρ).τ id) = w.answers (R.hid σ) ((R.scene σ ρ).τ z)
variable {R} {h : KL.Mind}
theorem steps_of {cfg y m} : ∀ {ms z}, run cfg ms z = some y → m ∈ ms → ∃ a b, Steps cfg a m b ∧ Tidy cfg z ≤ Tidy cfg y
  | n :: ms, z, e, mem => by
    obtain ⟨x, u, v⟩ := Option.bind_eq_some_iff.1 e
    have tidy : ∀ {ms z}, run cfg ms z = some y → Tidy cfg z → Tidy cfg y := fun {ms} => by
      induction ms with
      | nil => rintro z ⟨⟩; exact id
      | cons n ms ih => exact fun e t => let ⟨_, u, v⟩ := Option.bind_eq_some_iff.1 e; ih v (t.steps (step_cases u))
    rcases List.mem_cons.1 mem with rfl | mem
    exacts [⟨_, _, step_cases u, tidy e⟩, let ⟨a, b, k, _⟩ := steps_of v mem; ⟨a, b, k, tidy e⟩]
theorem Ok.steps (ok : R.Ok) {m} (mem : m ∈ R.P.moves) : ∃ a b, Steps R.cfg a m b :=
  let ⟨_, _, e⟩ := ok.left; let ⟨a, b, k, _⟩ := steps_of ok.ran (e ▸ List.mem_append_left _ mem); ⟨a, b, k⟩
theorem Ok.tidied (ok : R.Ok) : Tidy R.cfg R.fin :=
  let ⟨g, _, e⟩ := ok.left; let ⟨_, _, _, k⟩ := steps_of ok.ran (e.symm ▸ List.mem_append_right _ (.head _) : .assert 0 g true ∈ R.start.left); k ok.tidy
theorem run_fixed {cfg y} : ∀ {ms z}, run cfg ms z = some y → z.fixed ⊆ y.fixed
  | [], _, e => Option.some.inj e ▸ fun _ => id
  | _ :: _, _, e => let ⟨_, u, v⟩ := Option.bind_eq_some_iff.1 e; fun _ m => run_fixed v ((step_cases u).fixed_sub m)
theorem Ok.fixed (ok : R.Ok) : R.start.z.fixed ⊆ R.fin.fixed := run_fixed ok.ran
theorem owns_val (ok : R.Ok) {a m b} (e : R.P.moves = a ++ m :: b) : ∀ q ∈ R.owns say a m, q.2.val ω rand σ ρ = q.2.val 0 0 σ ρ ∧
    ∀ s, m.takes = some (q.1, some s) → clip s (q.2.val 0 0 σ ρ) = q.2.val 0 0 σ ρ := by
  unfold owns; split; swap; · nofun
  rename_i id shape takes
  have cut {x : List ℕ → F} {i} s (u : m.takes = some (i, some s)) : clip s (clip (KL.tops (anyAxes shape)) x) = clip (KL.tops (anyAxes shape)) x := by
    cases takes.symm.trans u; rw [tops_anyAxes, clip_clip]
  cases k : R.special.lookup id with
  | none =>
    dsimp only [Option.elim]; split
    exacts [List.forall_mem_singleton.2 ⟨rfl, cut⟩, List.forall_mem_cons.2 ⟨⟨rfl, cut⟩, List.forall_mem_singleton.2 ⟨rfl, cut⟩⟩]
  | some how =>
    cases m <;> try cases takes
    case commit.refl => cases k.symm.trans (ok.unspecial _ _ _ (e ▸ List.mem_append_right _ (.head _))).1
    case ghost => simp [Move.takes] at takes
    obtain ⟨-, x, y, -⟩ := (ok.special _ _ _ _ e).2 how k
    refine List.forall_mem_singleton.2 ?_
    cases how <;> cases y <;> cases x <;> exact ⟨rfl, by rintro _ ⟨⟩; exact clip_clip _ _⟩
theorem owns_mem {a id shape} : ∃ how, (id, how) ∈ R.owns say a (.send id shape) ∧ ∀ x ∈ R.special.lookup id, how = x := by
  simp only [owns, Move.takes]
  cases R.special.lookup id with
  | none => dsimp only [Option.elim]; split; exacts [⟨_, .head _, nofun⟩, ⟨_, .tail _ (.head _), nofun⟩]
  | some how => exact ⟨how, .head _, fun _ x => Option.some.inj x⟩
/-- What a plan may take for granted makes a run. -/
theorem Walked.run (w : R.Walked say h) (ok : R.Ok) (keeps : R.Holding) (one : R.cfg.book.OneSetting G data) (based : R.cfg.book.Based G σ data)
    (made : ∀ q ∈ h.made, σ q.1 = q.2.val ω rand σ ρ) (draws : ∀ q ∈ h.draws, Drew G σ ρ q) (facts : ∀ f ∈ h.facts, f.Says G σ ρ)
    (all : h.all.Holds G σ ρ R.fin.now) : R.Begun G data σ ρ ∧ R.Shut say G σ ρ := by
  have own {a m b} (e : R.P.moves = a ++ m :: b) q (x : q ∈ R.owns say a m) := (made q (w.made.2 a m b e x)).trans (owns_val ok e q x).1
  have fact {m} (mem : m ∈ R.P.moves) {f} (x : f ∈ m.facts) := facts f (w.facts.2 m mem x)
  have begun : R.Begun G data σ ρ := ⟨one, based, fun f m => facts f (w.facts.1 m), all.sub w.all, based.1, fun r d m => draws _ (w.draws r d m),
    fun id ps ts m => ?_, fun id g m => fact m (.head _), fun id shape m => ?_, fun _ _ _ _ _ _ m => fact m (.head _)⟩
  · have k := keeps G data σ ρ begun fun id shape m how x => by
      obtain ⟨a, b, e⟩ := List.append_of_mem m; obtain ⟨_, u, v⟩ := owns_mem (R := R) (say := say) (a := a) (id := id) (shape := shape)
      cases v how x; exact own e _ u
    refine ⟨begun, fun a m b _ _ e _ _ => own e, fun id f M s i r m => ?_, k.1, k.2⟩
    have apart : [s, i, r].Nodup := by obtain ⟨_, _, k⟩ := ok.steps m; cases k; assumption
    refine (begun.seen.opened _ _ _ _ _ _ m).symm.trans (clip_congr fun l x => ?_)
    simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil] at apart
    obtain ⟨e, he, rfl, -⟩ := In.exists_env (vs := [s, r]) (by simp [apart.1.2.1]) x ok_zero
    obtain ⟨lt, k⟩ := placeOf_hot (facts _ (w.opened _ _ _ _ _ _ m).2) (Nat.lt_succ_of_le (he s))
    refine ((RulesKit.holds_picked (by simp [apart.2.1.1])).1 (all.1 _ (w.opened _ _ _ _ _ _ m).1) e he ρ (.refl _ _)).trans ?_
    simp [leaf, update_of_ne apart.1.1, k, Nat.le_of_lt_succ lt]
  · obtain ⟨closed, apart⟩ : (∀ t ∈ ts, t.free ⊆ ps) ∧ ps.Nodup := by obtain ⟨_, _, k⟩ := ok.steps m; cases k; exact ⟨‹closedIn _ _ _ _›.2, ‹_›⟩
    refine (show clip _ _ = _ from fact m (.head _)).symm.trans ((clip_congr fun l x => ?_).trans (clip_clip _ _))
    obtain ⟨e, he, rfl, -⟩ := In.exists_env apart x ok_zero
    exact (RulesKit.holds_leaf (all.1 _ (w.defined _ _ _ m)) he).trans (bodyVal_env (pend := []) closed he).symm
  · obtain ⟨a, b, e⟩ := List.append_of_mem m; obtain ⟨_, u, -⟩ := owns_mem (R := R) (say := say) (a := a) (id := id) (shape := shape)
    have := own e _ u
    exact (congrArg _ this).trans (((owns_val (ω := 0) (rand := 0) ok e _ u).2 _ rfl).trans this.symm)
theorem Walked.grow (w : R.Walked say h) (P Q : Props) : R.Walked say { h with all := P.add h.all, mine := Q } :=
  { w with all := ⟨fun _ m => List.mem_append_right _ (w.all.1 m), fun _ m => List.mem_append_right _ (w.all.2 m)⟩
           defined := fun _ _ _ m => List.mem_append_right _ (w.defined _ _ _ m)
           opened := fun _ _ _ _ _ _ m => (w.opened _ _ _ _ _ _ m).imp_left (List.mem_append_right _)
           hoped := w.hoped.imp_right fun k _ m => List.mem_append_right _ (k m) }
/-- The hopes say that primes and masks are fair. -/
theorem Walked.lucky (w : R.Walked say h) (ok : R.Ok) (a : R.Open G σ ρ) (made : ∀ q ∈ h.made, σ q.1 = q.2.val ω rand σ ρ)
    (all : h.all.Holds G σ ρ R.fin.now) : (R.hid σ).Lucky R.P.covers (R.scene σ ρ).τ := by
  refine (em R.second).imp R.hid_second.2 fun first id q c wide => ?_
  have flag q (m : q ∈ R.primes) : largePrime (oddPart (σ q [0])) ∧ ∀ j ≤ R.top q, longOf 352 (rand (0 + j)) + 2 ^ 126 ≤ 2 ^ 352 := by
    obtain ⟨v, lo, hi, e⟩ := all.2 _ (w.hoped.2 (List.mem_map_of_mem m)) [] .nil
    rw [show σ _ = _ from made _ (w.hoped.1 (List.mem_map_of_mem m)), le_antisymm hi lo, Int.cast_one] at e
    exact of_not_not fun x => zero_ne_one ((if_neg x).symm.trans e)
  have m : q ∈ R.primes := List.mem_ite_nil_left.2 ⟨first, List.mem_dedup.2 (List.mem_map_of_mem (f := (·.2)) (List.mem_filter.2 ⟨mem_late.2 c, decide_eq_true wide⟩))⟩
  refine ⟨a.shows ok q (drawn_shows (ok.primed m).1) ▸ (flag q m).1, fun s lt => ?_⟩
  have ne := List.ne_nil_of_mem m
  have := (flag _ (List.head_mem ne)).2 s (by rw [top, if_pos (List.head?_eq_some_head ne)]; omega)
  have word : σ (longId s) = wordsOf (rand s) [5] := made (_, .words s [5]) (w.made.1 (List.mem_append_right _ (List.mem_append_left _
    (List.mem_append_right _ (List.mem_append_right _ (List.mem_map_of_mem (List.mem_range.2 (by unfold cellSlots; exact lt))))))))
  rw [zero_add, longOf, ← show _ = wordsOf _ [352 / 64] from word] at this
  rw [Hid.long, Hid.wide, long, Finset.sum_congr rfl fun i u => ?_]; · exact this
  have u := Finset.mem_range.1 u
  simp only [hid, List.headD_cons, Bool.not_true, Bool.false_eq_true, if_false, if_pos u, if_pos (show Cell.ok (true, s, i) from ⟨lt, u.trans (by decide)⟩)]
  rw [ZMod.val_cast_of_lt ((Nat.mod_lt _ (by decide)).trans (by decide)), Nat.mod_mod]
theorem know_step {cfg owed plan slots size mine why P} (d : h.derive cfg owed plan mine why = some P) (a : P.ids ⊆ h.ids) (b : ¬mine → ∀ i ∈ P.ids, i ∉ cfg.own) :
    h.step cfg owed plan slots size (.know mine why) = some (if mine then { h with mine := P.add h.mine } else { h with all := P.add h.all }) := by
  rw [KL.Mind.step, d, Option.bind_some, if_pos ⟨a, b⟩]
theorem Walked.ids (w : R.Walked say h) : R.fin.ids ++ (R.start.made ++ R.firsts).map (·.1) ⊆ h.ids := fun _ m =>
  List.mem_append.2 ((List.mem_append.1 m).imp (w.z ▸ ·) (List.map_subset _ w.made.1 ·))
theorem Walked.rule (w : R.Walked say h) {owed plan slots size P mine} (sub : P.sub owed) (k : R.Names P mine) (e : reidBy R.renamed wts = wts) :
    h.step R.cfg owed plan slots size (.know mine (.rule P R.renamed)) = let Q := P.reid (reidBy R.renamed)
      some (if mine then { h with mine := Q.add h.mine } else { h with all := Q.add h.all }) :=
  know_step (if_pos ⟨sub, k.1, e, fun i m => by have := k.2.1 i m; split_ifs at this ⊢; exacts [this, w.made.1 this]⟩) (fun i m => w.ids (k.2.2 i m).1) fun n i m => (k.2.2 i m).2 n
theorem number_made (w : R.Walked say h) {i} (m : i ∈ (tapeKen false).map (·.1)) : ¬(i < 2 ^ 44 ∨ i % 8 = 0) ∧ ∃ s, (i, .random s [2 ^ 64 - 1]) ∈ R.start.made ++ R.firsts := by
  have far (b s : ℕ) (e : b % 8 = 0) : ¬(b + 8 * s + 1 + false.toNat < b ∨ (b + 8 * s + 1 + false.toNat) % 8 = 0) := by rw [Bool.toNat_false]; omega
  obtain ⟨_, u, e⟩ := List.mem_map.1 m; obtain ⟨s, v, rfl⟩ := List.mem_map.1 u
  obtain rfl : tapeId false s = i := e
  exact ⟨by rw [tapeId]; exact far _ s (by decide), s,
    List.mem_append_right _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_map.2 ⟨s, v, rfl⟩)))⟩
theorem mask_only : Ken.Only ⟨R.maskKen ++ tapeKen false, []⟩ fun σ _ => R.maskOf (numbers σ) (Ken.cut ⟨R.maskKen, []⟩ σ) := fun σ ρ σ' ρ' k => by
  have : numbers σ = numbers σ' := funext₂ fun s i => ite_congr rfl (fun x => k.1 (tapeId false s, [2 ^ 64 - 1])
    (List.mem_append_right _ (List.mem_map_of_mem (List.mem_range.2 (by unfold cellSlots; exact x.1)))) _ (In.single (Nat.le_sub_one_of_lt x.2))) fun _ => rfl
  beta_reduce
  rw [this, (Ken.Agree.cut (R := ⟨R.maskKen, []⟩) (ρ := ρ) (ρ' := ρ') ⟨fun q m => k.1 q (List.mem_append_left _ m), nofun⟩).1]
/-- **The plan runs, and is complete.** -/
theorem completes (ok : R.Ok) (keeps : R.Holding) {owed valid serves slots} (T : Strategy R.P valid serves) (k : R.Promised owed valid serves) (room : 2 ^ 44 ≤ slots) :
    ∃ h, (R.plan T.say).acts.foldlM (fun h a => h.step R.cfg owed (R.plan T.say) slots (2 ^ 64) a) R.start = some h ∧ R.Walked T.say h ∧ h.complete R.cfg := by
  obtain ⟨h, e, w⟩ := walk (say := T.say) ok room owed (R.plan T.say)
  let V := R.vow.reid (reidBy R.renamed); let M := R.mine.reid (reidBy R.renamed)
  have sub {l : List Claim} {f} (e : l = R.fin.checks.filter f) {h} (w : R.Walked T.say h) : Props.ids ⟨l, []⟩ ⊆ h.ids := fun i m => by
    simp only [Props.ids, List.flatMap_nil, List.append_nil, List.mem_flatMap, e] at m
    obtain ⟨c, m, n⟩ := m; exact w.ids (List.mem_append_left _ (ok.final.2 c (List.mem_of_mem_filter m) n))
  have core {h mine P} (w : R.Walked T.say h) (vow : V.sub h.all) (f : ∀ G data σ ρ, R.Begun G data σ ρ → V.Holds G σ ρ R.fin.now → (h.holds mine).Holds G σ ρ R.fin.now →
      (R.P.Passes (R.scene σ ρ) ∧ ∀ mine, serves (R.scene σ ρ).τ (R.hid σ) mine → ∀ c ∈ R.P.reads, c.check (fun i => if i ∈ R.P.own then mine i else (R.scene σ ρ).τ i) (R.scene σ ρ).ρ) →
      ∀ c ∈ P, c.Holds σ ρ R.fin.now) : h.Grants R.cfg mine ⟨P, []⟩ := by
    intro p _ G data ω σ rand ρ hp one based _ _ made draws facts held
    obtain rfl : prime = p := ok.prime.symm.trans hp
    rw [w.z] at held ⊢
    have all := (Props.holds_add.1 held).1
    obtain ⟨a, b⟩ := w.run ok keeps one based made draws facts all
    exact ⟨f G data σ ρ a (all.sub vow) held (T.complete _ _ (a.seen.fits ok) (a.seen.follows ok T b) (k.valid G data σ ρ a (all.sub vow) _)
      (w.lucky ok a.seen made all)), nofun⟩
  have w₁ := w.grow V h.mine
  have s₁ := w.rule (plan := R.plan T.say) (slots := slots) (size := 2 ^ 64) k.vow.1 k.vow.2.1 k.vow.2.2
  have s₂ := know_step (owed := owed) (plan := R.plan T.say) (slots := slots) (size := 2 ^ 64) (why := .trust _) (if_pos (core (mine := false) w₁
    ⟨List.subset_append_left _ _, List.subset_append_left _ _⟩ fun G data σ ρ a _ _ x => (a.seen.passes ok).1 x.1)) (sub ok.play.2.2.1 w₁) fun _ i m => by
      simp only [Props.ids, List.flatMap_nil, List.append_nil, List.mem_flatMap, ok.play.2.2.1] at m
      obtain ⟨c, m, n⟩ := m; exact of_decide_eq_true (List.mem_filter.1 m).2 i n
  have w₂ := w₁.grow ⟨R.P.shared, []⟩
  have done {Q : Props} (x : R.P.reads ⊆ Q.claims) : KL.Mind.complete R.cfg { h with all := .add ⟨R.P.shared, []⟩ (V.add h.all), mine := Q } :=
    decide_eq_true ⟨by simp [w.left], fun c m => by
      rw [show _ = R.fin from w.z] at m
      cases u : c.shared R.cfg
      · exact List.mem_append_right _ (x (ok.play.2.2.2 ▸ List.mem_filter.2 ⟨m, by simp [u]⟩))
      · exact List.mem_append_left _ (List.mem_append_left _ (ok.play.2.2.1 ▸ List.mem_filter.2 ⟨m, u⟩))⟩
  rw [plan, List.foldlM_append, ← plan, e, lasts]
  simp only [List.cons_append, List.foldlM_cons, Option.bind_eq_bind, Option.bind_some, s₁, Bool.false_eq_true, if_false, List.nil_append] at s₂ ⊢
  erw [s₂]
  cases batch : R.batch
  · exact ⟨_, rfl, w₂ _, done (k.alone (by simp [batch]) ▸ nofun)⟩
  obtain ⟨m₁, m₂, m₃, m₄, m₅⟩ := k.mine batch
  have s₃ := (w₂ h.mine).rule (plan := R.plan T.say) (slots := slots) (size := 2 ^ 64) m₁ m₂ k.vow.2.2
  have body : (R.plan T.say).maskBody = _ := if_pos batch
  have reads i (m : i ∈ ids (R.plan T.say).maskBody) : i ∈ R.maskKen.map (·.1) ∨ i ∈ (tapeKen false).map (·.1) := by
    rw [body, anyTerms_ids, Ken.ids, List.map_append, List.mem_append] at m; exact m
  have s₄ := know_step (h := { h with all := .add ⟨R.P.shared, []⟩ (V.add h.all), mine := M.add h.mine }) (cfg := R.cfg) (owed := owed) (plan := R.plan T.say)
    (slots := slots) (size := 2 ^ 64) (mine := true) (why := .seal) (if_pos ⟨rfl, m₃, body ▸ anyTerms_closed nofun, by rw [show _ = R.fin from w.z, m₄, plan, tops_anyAxes], fun i m => by
      rcases reads i m with m | m
      · obtain ⟨q, n, rfl⟩ := List.mem_map.1 m; exact (m₅ q n).imp_right .inl
      · obtain ⟨big, s, x⟩ := number_made w m
        exact ⟨by unfold mask; omega, .inr (by rw [lookup_of_mem w.apart (w.made.1 x)]; rfl)⟩⟩) (fun i m => w.ids (by
      have : i = mask ∨ i ∈ ids (R.plan T.say).maskBody := by simpa [Props.ids, equal, ids, one, leaf, Head.ids, Term.neg] using m
      rcases this with rfl | m
      · exact List.mem_append_left _ (ok.tidied.own m₃)
      rcases reads i m with m | m
      · obtain ⟨q, n, rfl⟩ := List.mem_map.1 m
        exact List.mem_append_left _ ((List.mem_append.1 (m₅ q n).2).elim (fun x => (ok.tidied.base _ (.tail _ (.tail _ x))).1) (ok.tidied.own ·))
      · obtain ⟨-, s, x⟩ := number_made w m; exact List.mem_append_right _ (List.mem_map_of_mem (f := (·.1)) x))) nofun
  have s₅ := know_step (owed := owed) (plan := R.plan T.say) (slots := slots) (size := 2 ^ 64) (why := .trust _) (if_pos (core (mine := true)
    (w₂ (.add ⟨[equal (leaf mask (R.plan T.say).maskParams) (R.plan T.say).maskBody], []⟩ (M.add h.mine)))
    ⟨fun _ m => List.mem_append_right _ (List.mem_append_left _ m), fun _ m => List.mem_append_right _ (List.mem_append_left _ m)⟩ fun G data σ ρ a v held x c m => by
      obtain ⟨sealed, mine⟩ := Props.holds_add.1 (Props.holds_add.1 held).2
      refine (a.seen.check ok c (List.mem_of_mem_filter (ok.play.2.2.2 ▸ m))).1 (x.2 σ (k.serves G data σ ρ a v (Props.holds_add.1 mine).1 (fun l y => ?_) _) c m)
      obtain ⟨e, he, rfl, -⟩ := In.exists_env (anyAxes_nodup R.maskShape) (l := l) (by rwa [tops_anyAxes]) ok_zero
      exact (RulesKit.holds_leaf (sealed.1 _ (.head _)) he).trans (body ▸ anyTerms_val mask_only he))) (sub ok.play.2.2.2 (w₂ _)) nofun
  simp only [if_true, List.foldlM_cons, Option.bind_eq_bind, Option.bind_some] at s₃ s₄ s₅ ⊢
  erw [s₃, Option.bind_some, s₄, Option.bind_some, s₅]
  exact ⟨_, rfl, w₂ _, done (List.subset_append_left _ _)⟩
end Readable.Direct.Rig
