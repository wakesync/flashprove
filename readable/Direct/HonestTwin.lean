-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The plans of links and of a same-weights proof. -/
import Prover.Promise
import Direct.TwinCount
import Direct.HonestKey
import Direct.HonestLinkText
import Direct.TwinText
noncomputable section
namespace Readable
open KL KL.Klv KL.Bond Function Direct Rig Key
theorem Direct.Plays.unkinded [Setting] {last result c ω t} (p : Plays last result c ω t) (h : c.indexSteps = #[] → c.kinds = []) : last.indexSteps = #[] → last.kinds = [] := by
  induction p
  case accept => exact h
  case index ih => exact ih 0 0 (by simp)
  all_goals rename_i ih; first | exact ih h | exact ih 0 h
/-- The commitment has the frame's sizes. -/
def Committed.Framed (C : Committed) (f : Frame) : Prop := (C.rows + C.spare = f.cards * f.rows.sum ∧ C.rows + C.spare ≠ 0) ∧
  C.columns + C.tails = f.randomness + f.length ∧ C.tails = f.randomness ∧ C.skipped = padStartOf f.randomness ∧ C.symbols = f.n
variable {K : Key} {N : Labels} {H : Hiding} {A : Asides} {f : Frame} {choices : Choices}
def Key.linkSpoken {g l wit} (e : (linkText f).expand choices = .ok ((K.side g).program l)) (framed : (K.side g).Framed f) :
    ((K.side g).program l).Spoken (K.onceGiven N (linkText f).parameters ((linkText f).future choices) g l) (K.onceRig N H A g l).P
      [(givenAns, .answers KL.given givenZ)] wit ⊤ where
  α := _
  choices
  mind := .start (K.onceRig N H A g l).P.keptAt
  role := .link f
  m := proveLink (f.stack 1 1) f.oracles
  g x y := { y with result := (x.points.id, x.answers.id) }
  expands := ⟨⟨_, e, .refl _⟩, fun _ _ => { Program.Within.refl _ with }, rfl⟩
  plain := once_bound rfl
  kinds := (absurd ((link_twinned f).finished e false id |>.kinds rfl) ·)
  law _ _ := .inl rfl
  some _ _ _ := ⟨0, trivial⟩
  proves := by
    obtain ⟨⟨a, pos⟩, b, c, d, n⟩ := framed
    refine proves_link (n := (K.side g).copySymbols) (a ▸ pos) ⟨rfl, rfl⟩ ⟨by rw [← a, ← n]; exact .head _, fun _ m => .tail _ (List.mem_append_left _ m)⟩ (.head _) ?_
    simp only [Frame.kept]; rw [← a, ← b, ← d, ← c, ← n]; cases g <;> cases l <;> rfl
namespace Twinned
variable {t : Twinned} {W : Promise} {choices : String → Choices} (p : t.Plain K)
/-- The weights' side is the key's. -/
theorem rig (l) : (t.key K).onceRig (t.labels N) (picks H) (t.asides K N A) false l = K.onceRig N H A false l := by
  have k (L : Listing) (V) (T T' : Papers) (a : T'.model = T.model) (b : T'.certs = T.certs) : let S (T : Papers) := (if l then T.pair.atLink else T.pair).side false
      L.onceRig (S T') V = L.onceRig (S T) V := by cases T; cases T'; cases a; cases b; cases l <;> rfl
  exact k _ _ _ _ rfl rfl
include p
theorem Plain.told : t.batch.told ∈ t.batch.own.map (·.id) ∧ t.batch.told ∉ [5, 4, 12, 11, 7] := by rw [p.own.1, p.own.2]; decide
theorem Plain.mine : t.batch.told ∈ (t.papers K N H A).pair.config.own := .tail _ (by erw [List.map_map]; exact p.told.1)
theorem Plain.kept (w : W.Kept K N H A) : (t.promise K W).Kept (t.key K) (t.labels N) (picks H) (t.asides K N A) := by
  refine ⟨⟨⟨.nil, nofun⟩, nofun⟩, Bool.forall_bool.2 ⟨fun l => ?_, fun l => ⟨⟨rfl, rfl, List.nil_subset _⟩, fun _ _ _ _ _ => trivial, fun _ _ _ => id,
      List.forall_mem_singleton.2 (.inl ⟨.head _, .inl rfl⟩)⟩⟩, ⟨⟨⟨rfl, rfl, List.Subset.refl _⟩, fun G σ ρ now h l u => ?_, fun σ σ' e k l u => ?_, ?_⟩,
      ⟨rfl, rfl, List.Subset.refl _⟩, fun G σ ρ now h => ?_, fun σ σ' e k => (e _ (.head _) _ .nil).symm.trans k, ?_⟩, ?_⟩
  · rw [rig]; exact w.once false l
  · obtain ⟨e, he, rfl, -⟩ := In.exists_env (vs := [⟨_, 0⟩, ⟨_, 1⟩]) (by simp) u ok_zero
    simpa [stated, cube, sumT, Term.val, sumOver, prodF, Head.val, add_neg_eq_zero, var, Aff.val] using h.1 _ (.head _) e he ρ fun _ _ => rfl
  · exact (e _ (.head _) l u).symm.trans ((k l u).trans (e _ (.tail _ (.head _)) l u))
  · exact List.forall_mem_cons.2 ⟨.inl ⟨.head _, .inl rfl⟩, List.forall_mem_singleton.2 (.inl ⟨.tail _ (.tail _ (.head _)), .inr (.head _)⟩)⟩
  · simpa [promise] using RulesKit.holds_zero.1 (h.1 _ (.head _)) _ ok_zero
  · exact List.forall_mem_singleton.2 (.inr (.inr (.inr ⟨rfl, p.mine, fun e => p.told.2 (by simp [show t.batch.told = 7 from e])⟩)))
  · exact ⟨Bool.forall_bool.2 ⟨w.laws.1 false, .head _⟩, .head _, .inl p.data.2.2⟩
theorem Plain.blend (τ a w) : let R := (t.key K).batchRig (t.labels N) (picks H) (t.asides K N A) (t.promise K W); R.blend (R.P.mix τ a) w t.batch.told = a t.batch.told :=
  (if_neg fun m => p.told.2 (List.mem_append_left [7] m)).trans (if_pos p.mine)
variable (e : t.Expanded K f choices)
include e
omit p in
theorem Expanded.frames (sized : K.weights.Sized) : K.weights.Framed f ∧ K.weights.copySymbols = f.copy.n :=
  ⟨⟨⟨by rw [e.framed]; rfl, sized.2.2.2.1.ne'⟩, by rw [e.framed]; exact ⟨add_comm .., rfl, rfl, rfl⟩⟩, by rw [e.framed]; rfl⟩
theorem Plain.pins : t.batch.Pins ∧ t.batch.kinds = [] := by
  let X : Given := ⟨(twinText f t.symbols).parameters, id, [0, 2, 3, 9, 10], [(1, f.copy.n, f.cards * f.rows.sum), (8, t.symbols, f.cards * f.rows.sum)], default, [], ⊤⟩
  let _ := blankSetting (X := X) ⟨⟨show ∀ i ∈ [0, 2, 3, 9, 10], ¬isAdvised i by decide, absurd rfl⟩, .head _⟩; have o : X.Frames := ⟨rfl, rfl, rfl, rfl, rfl⟩
  have a := den_stack (f := f.copy) (width := 1) (ω := .bare) (Direct.starts o (word := 1) (by decide) ⟨.head _, by simp [X]⟩); have c := den_app Frame.oracles.den (den_refl .bare f)
  have b := den_stack (f := { f with n := t.symbols }) (width := 1) (ω := .bare) (Direct.starts o (word := 8) (by decide) ⟨.tail _ (.head _), by simp [X]⟩)
  obtain ⟨_, s, Q, run, last, is⟩ := expand_ok e.batch
  have d := den_app (den_app (den_app proveTwin.den a) b) c
  refine ⟨is ▸ pins_finish (n := 9) last rfl (by decide) (twin_pins rfl ⟨a, b, c⟩ run), ?_⟩
  obtain ⟨-, -, _, _, -, -, rfl⟩ := finish_ok last
  have none := p.index.2.1; rw [is] at none ⊢
  exact (played (out := fun _ => []) d run (fun _ _ _ => .nil) (.plain rfl) nofun).unkinded (fun _ => rfl)
    (by simpa [Program.arranged, Transcript.program, Transcript.script] using none)
def Plain.spoken (sized : K.weights.Sized) (z : K.Honest N H A W) : (t.key K).Honest (t.labels N) (picks H) (t.asides K N A) (t.promise K W) :=
  let root := linkText { f with n := t.symbols }; let y := twinText f t.symbols
  let own := [[1], [], [], [1], [1], [1], [1], [1, 1], []].mapIdx fun i => Own.mk (i + 1)
  have framed := (e.frames sized).1.imp_right (.imp_right (.imp_right (.imp_right fun _ => rfl)))
  { parameters | none => y.parameters | some (true, _) => root.parameters | q => z.parameters q
    future | none => y.future (choices "twin") | some (true, l) => root.future (choices (bif l then "root-link" else "root")) | q => z.future q
    owns := ⟨fun | (true, _) => rfl | (false, _) => z.owns.1 _, p.own.1⟩
    once | false, l => by rw [rig]; exact z.once false l | true, false => Program.Spoken.voiced (linkSpoken e.root.1 framed) | true, true => Program.Spoken.voiced (linkSpoken e.root.2 framed)
    batch := Program.Spoken.voiced
      { α := _, choices := choices "twin", mind := .start ((t.key K).batchRig (t.labels N) (picks H) (t.asides K N A) (t.promise K W)).P.keptAt
        role := .twin f t.symbols, m := proveTwin (f.copy.stack 1 1) ({ f with n := t.symbols }.stack 8 1) f.oracles, g _ y := { y with own := own.map (·.leaf), told := own.getLast!.leaf.id }
        expands := ⟨⟨_, (congrArg (Text.expand · _) (by rfl)).trans e.batch, .refl _⟩, fun _ _ => { Program.Within.refl _ with },
          (congrArg (Text.future · _) (by rfl) : y.future _ = _)⟩
        plain := batch_bound rfl, kinds := (absurd (p.pins e).2 ·), law _ _ := .inl rfl
        some τ h _ := ⟨0, congrFun (p.blend ..) _, fun _ _ => rfl⟩
        proves := by
          obtain ⟨⟨⟨a, pos⟩, b, c, d, -⟩, n⟩ := e.frames sized
          refine proves_twin (C := K.weights.code K.weights.symbols) (a ▸ pos) ⟨rfl, rfl⟩ ⟨b, d⟩ ⟨rfl, List.cons_subset.2 ⟨p.own.2 ▸ p.mine, List.cons_subset.2 ⟨.head _, List.nil_subset _⟩⟩⟩
            ⟨⟨by rw [← a, ← n]; exact .head _, by simp [batchGiven]⟩, by rw [← a]; exact .tail _ (.head _), by simp [batchGiven]⟩ ?_
            (fun τ h y k => ⟨p.own.2 ▸ (congrFun (p.blend ..) _).symm.trans k.1, k.2 _ (show In [] (tops t.batch.mask) by rw [(p.pins e).1.2.1]; exact .nil)⟩) fun τ w ⟨k, u, v⟩ => a ▸ ⟨u.1, v.1, fun i x r y => ?_⟩
          · simp only [Frame.kept]; rw [← n]; simp only [Frame.copy]; rw [← a, ← b, ← d]; rfl
          have x : i ≤ K.weights.columns + K.weights.tails - K.weights.tails - 1 := by omega
          exact c ▸ (u.2.2 i x r (Nat.le_sub_one_of_lt y)).symm.trans ((k _ (In.pair x (Nat.le_sub_one_of_lt y))).trans (v.2.2 i x r (Nat.le_sub_one_of_lt y))) } }
/-- **The plans pass beside those of the key's weights**, and their messages are those that the hints name. -/
theorem Plain.served (c : (t.key K).Covered (t.labels N) (picks H) (t.asides K N A)) (yes : (t.papers K N H A).pair.passes) (budget : (t.key K).Budgeted (picks H))
    (door : (A.once false).door = .opened) (w : W.Kept K N H A) (z : K.Honest N H A W) (model : ∀ l, Prover (K.onceRig N H A false l)) : let T := t.papers K N H A; let J := t.key K; let y := p.spoken e (c.sized false) z
    ∃ x : Provers T.pair (J.onceListing (picks H) offered false) (J.onceListing (picks H) offered true) (J.batch.listing (picks H).batch []),
      (∀ X : Scrolls, X.model = (model false).scroll → X.link = (model true).scroll → honest T (scrolls false X x.scrolls) ⟨[], [], []⟩ (tier T.pair) ∧ (t.key K).proofs ≤ (scrolls false X x.scrolls).serves T.pair) ∧
      x.scrolls.guard.1.promised = [] ∧ x.scrolls.batch.1.promised = [t.vow K] ∧ (t.promise K W).Has J (t.labels N) (t.asides K N A) x ∧
      (y.once true false).By (x.once true) ∧ (y.once true true).By (x.renew true) ∧ y.batch.By x.online := by
  intro T J y
  choose root named using once_prover c yes (p.kept w) y true
  obtain ⟨ok, -, online, said⟩ := batch_prover c yes (p.kept w) y (p.starts rfl).1
  obtain ⟨maskCheck, pin, pinning⟩ := (p.pins e).1.pinning yes rfl ⟨List.map_map, rfl, rfl⟩ Nat.one_le_two_pow
  obtain ⟨own, same⟩ : ∃ own : ∀ l, Prover (J.onceRig (t.labels N) (picks H) (t.asides K N A) false l), ∀ l, (model l).scroll = (own l).scroll := by
    rw [funext rig]; exact ⟨model, fun _ => rfl⟩
  let W' := t.promise K W
  let x : Provers T.pair _ _ _ := ⟨fun g => ((t.asides K N A).once g).rule, W'.vow, W'.mine, J.maskKen _, W'.maskOf, fun | false => own false | true => root false,
    fun | false => own true | true => root true, online, maskCheck, pin⟩
  obtain ⟨lies, test⟩ := veiled c (wit := offered) (wit' := []) ⟨fun _ _ => offered_low, .nil, nofun⟩
  obtain ⟨a, -⟩ := x.accepted ⟨fun g => by cases g <;> rfl, rfl⟩ yes rfl (fun _ => ⟨List.Subset.refl _, List.Subset.refl _⟩)
    ⟨rfl, fun g l => by cases g <;> cases l <;> rfl⟩ lies (test x).1 pinning (by
      erw [show T.pair.index.made = [] from p.data.2.2, List.forall_mem_singleton]
      exact ⟨.inl (p.own.2.trans_lt (by decide)), by simp [x, J, Key.maskKen, Program.shapes, key, p.data, T, Key.papers, thin, papersBy, Papers.pair]⟩)
  obtain ⟨-, n₁, n₂, n₃, -, n₅, n₆, n₇⟩ := budget.numbers (N := t.labels N) (A := t.asides K N A) ⟨Bool.forall_bool.2 ⟨door, rfl⟩, rfl⟩
  obtain ⟨n₁, n₈, n₉⟩ := n₁ _ (.head _)
  obtain ⟨-, -, none, few, -⟩ := x.laid
  refine ⟨x, fun X u v => ?_, rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl⟩, named false, named true, said⟩
  erw [show scrolls false X x.scrolls = x.scrolls by simp only [scrolls, u, v, same]; rfl]
  refine ⟨honest_open (Door.opened_lets.2 trivial) none a (decide_eq_true (List.forall_mem_singleton.2 (decide_eq_true (show ∀ i ∈ [5, 12, t.batch.told], i ∉ keyLeaves by rw [p.own.2]; decide))))
    ⟨by show 0 < ite ..; split <;> decide, (n₅ _ (test x).2).1.trans' (show 1 ≤ 2 ^ 12 by decide), n₁, n₈⟩
    ⟨⟨n₂.1, fun b => ⟨(n₆ b).1, fun g => ((n₆ b).2 g).1⟩⟩, few.trans_le (hopes_rare ok.late.1), n₇, n₃.1, n₂.2, n₃.2, n₉⟩, budget.proofs_le _ (test x).2⟩
omit p e in
/-- **The messages on the root and of the twin are those of the pages Prover/.** -/
def Speaks (t : Twinned) (K : Key) (N : Labels) (H : Hiding) (A : Asides) (choices : String → Choices) (Z : Scrolls) : Prop := let J := t.key K; ∃ f W, t.Expanded K f choices ∧
  ∃ y : J.Honest (t.labels N) (picks H) (t.asides K N A) (t.promise K W), ((∀ l, (y.once true l).Of (linkText { f with n := t.symbols })
    (choices (bif l then "root-link" else "root")) (.link { f with n := t.symbols })) ∧ y.batch.Of (twinText f t.symbols) (choices "twin") (.twin f t.symbols)) ∧
  ∃ x : Provers (t.papers K N H A).pair (J.onceListing (picks H) offered false) (J.onceListing (picks H) offered true) (J.batch.listing (picks H).batch []), Z = x.scrolls ∧
    (t.promise K W).Has J (t.labels N) (t.asides K N A) x ∧
    (y.once true false).By (x.once true) ∧ (y.once true true).By (x.renew true) ∧ y.batch.By x.online
/-- **What Passes.plans asks**, beside the plans x that Key.planned gives. -/
theorem Plain.plans (coded : K.Coded) (last : ∀ l, ((H.once false l).last.map (·.1)).Sublist [14]) (o : (t.key K).Tidy) (r : (t.key K).Runs (t.labels N) (picks H) (t.asides K N A)) (test : (t.key K).hides)
    (budget : (t.key K).Budgeted (picks H)) (w : W.Kept K N H A) (z : K.Honest N H A W) {batch}
    (x : Provers (K.papers N H A).pair (K.onceListing H offered false) (K.onceListing H offered true) batch) (vows : x.vows = fun g => (A.once g).rule) :
    let T := t.papers K N H A; ∃ Z : Scrolls, (∀ X : Scrolls, X.model = x.scrolls.model → X.link = x.scrolls.link → honest T (scrolls false X Z) ⟨[], [], []⟩ (tier T.pair) ∧ (t.key K).proofs ≤ (scrolls false X Z).serves T.pair) ∧
      (Z.guard.1.promised.getD 0 {} = {} ∧ (Z.batch.1.promised.getD 0 {}).sub (t.vow K)) ∧ t.Speaks K N H A choices Z := by
  obtain ⟨_, _, _, _, _, once, renew, _⟩ := x; cases vows
  let u := p.spoken e (r.sized.1 false) z
  obtain ⟨y, a, b, d, n⟩ := p.served e ⟨o, p.coded coded, r.sized.1, r.form, ⟨u.batch.recorded (.head _), fun g l => (u.once g l).recorded (.head _)⟩, test,
    List.nil_sublist _, Bool.forall_bool.2 ⟨last, fun _ => List.nil_sublist _⟩⟩ (prepared_safe (M := ⟨⊤, ⊤, ⊤, ⊤⟩) r.prepared).1 budget (r.doors.1 false) w z fun | false => once false | true => renew false
  exact ⟨_, a, ⟨by rw [b]; rfl, by rw [d]; exact ⟨List.Subset.refl _, List.Subset.refl _⟩⟩, f, W, e, u,
    ⟨Bool.rec (Program.Spoken.Of.voiced ⟨⟨rfl, rfl⟩, .head _⟩) (Program.Spoken.Of.voiced ⟨⟨rfl, rfl⟩, .head _⟩), Program.Spoken.Of.voiced ⟨⟨rfl, rfl⟩, List.mem_cons.2 (.inl (by rfl))⟩⟩, y, rfl, n⟩
end Twinned
end Readable
