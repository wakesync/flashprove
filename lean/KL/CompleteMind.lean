-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/CompleteMind.lean. -/
import KL.CompleteHow
set_option linter.unusedSectionVars false
namespace KL
open Finset Function FlashProve FlashProve.Compiler
open scoped ENNReal NNRat
open RulesKit
variable {p : ℕ} [Big p] {G : Ground p} {cfg : Config} {data ω σ σ' : Leaves (ZMod p)} {rand : ℕ → List ℕ → List ℕ → ZMod p} {ρ ρ' : Coins (ZMod p)}
  {slots size : ℕ} {src : Bool} {h h' fin : Mind} {owed : Props} {plan : Plan} {m : Move} {z z' : State} {mine : Bool} {a : Act}

variable (G σ ρ src) in
/-- The prover's leaves and coins after a move. -/
noncomputable def cpAfter (now : ℕ) (coins : List Bytes) : Move → Leaves (ZMod p) × Coins (ZMod p)
  | .draw _ counts made _ => (make G (rawOf counts coins) made σ, drawAt ρ now (coinsOf p (rawOf counts coins)))
  | .send .. | .commit .. => (σ, ρ)
  | .query id f M s i r => (act G σ ρ (.query id f M s i r), ρ)
  | m => (if src then σ else act G σ ρ m, ρ)
theorem cp_after_old (now coins) {i} (hi : i ∉ m.news ∨ src ∧ m.takes.isSome) : (cpAfter G σ ρ src now coins m).1 i = σ i := by
  rcases hi with hi | ⟨rfl, hi⟩
  · have := act_old (G := G) (σ := σ) (ρ := ρ) hi
    cases m <;> simp only [cpAfter] <;> first | exact make_old hi | exact this | (split; exacts [rfl, this])
  · cases m <;> first | rfl | cases hi
theorem cp_after_ext (now coins) : Ext now ρ (cpAfter G σ ρ src now coins m).2 := by cases m <;> first | exact .refl _ _ | exact .drawAt _
theorem Steps.cp_news (s : Steps cfg z m z') : m.news ⊆ z'.ids := s.news.1 ▸ List.subset_append_left _ _

theorem Mind.cp_next_cases {n} (s : h.step cfg owed plan slots size (.next src n) = some h') : ∃ m, h.left = m :: h'.left ∧ KL.step cfg h.z m = some h'.z ∧
    (∀ i ∈ h.ids, i ∉ m.news ∨ src ∧ m.takes.isSome) ∧ h'.made = h.made ∧
    (src = false ∧ (∀ q ∈ m.takes, q.2 = none) ∧ h'.dep = h.look.newDeps m ++ h.dep ∧ h'.facts = m.facts ++ h.facts ∧ h'.all = (h.gained cfg n h'.z m false).add h.all ∧
        h'.mine = (h.gained cfg n h'.z m true).add h.mine ∨
      src ∧ (h'.dep = h.dep ∧ h'.facts = h.facts ∧ h'.all = h.all ∧ h'.mine = h.mine) ∧ ∃ q ∈ m.takes, ∃ how, (q.1, how) ∈ h.made ∧ if q.2 = none then q.1 ∉ h'.z.shown else how.shape = q.2 ∧ (width q.1 = 16 ∨ how.short)) := by
  cases src <;> simp only [Mind.step, Option.bind_eq_some_iff, Option.ite_none_right_eq_some, Option.some.injEq] at s
  · obtain ⟨m, hm, z, hz, ⟨new, plain⟩, rfl⟩ := s
    exact ⟨m, List.eq_cons_of_mem_head? hm, hz, fun i a => .inl fun b => new i b a, rfl, .inl ⟨rfl, plain, rfl, rfl, rfl, rfl⟩⟩
  · obtain ⟨m, hm, z, hz, q, hq, how, made, fit, rfl⟩ := s
    exact ⟨m, List.eq_cons_of_mem_head? hm, hz, fun _ _ => .inr ⟨rfl, by simp [hq]⟩, rfl, .inr ⟨rfl, ⟨rfl, rfl, rfl, rfl⟩, q, hq, how, mem_of_lookup made, fit⟩⟩

def Mind.CpBelow (h h' : Mind) : Prop := h.made ⊆ h'.made ∧ h.z.fixed ⊆ h'.z.fixed ∧ h.z.now ≤ h'.z.now
theorem Mind.CpBelow.ids (b : h.CpBelow h') : h.ids ⊆ h'.ids := fun _ a =>
  List.mem_append.2 ((List.mem_append.1 a).imp (List.map_subset _ b.2.1 ·) (List.map_subset _ b.1 ·))
theorem Mind.cp_step_below (s : h.step cfg owed plan slots size a = some h') : h.CpBelow h' ∧ run cfg h'.left h'.z = run cfg h.left h.z ∧
    (∀ q, q ∈ h'.made ↔ q ∈ h.made ∨ a = .own q.1 q.2) ∧ ∀ d, a = .hope d → ∀ i ∈ d.ids, i ∉ cfg.own := by
  cases a
  case next =>
    obtain ⟨m, e, s, -, made, -⟩ := Mind.cp_next_cases s
    exact ⟨⟨by simp [made], (step_cases s).fixed_sub, (step_cases s).now⟩, by simp [e, run, s], by simp [made], nofun⟩
  all_goals simp only [Mind.step, Option.bind_eq_some_iff, Option.ite_none_right_eq_some, Option.some.injEq] at s
  case own => obtain ⟨d, -, -, rfl⟩ := s; exact ⟨by simp [Mind.CpBelow], rfl, fun q => by simp [Prod.ext_iff, or_comm, eq_comm], nofun⟩
  case know => obtain ⟨P, -, -, rfl⟩ := s; split <;> simp [Mind.CpBelow]
  case hope => obtain ⟨g, rfl⟩ := s; simpa [Mind.CpBelow] using g.2
  case drop => subst s; simp [Mind.CpBelow]
theorem Mind.cp_run_below : ∀ {as : List Act} {h}, as.foldlM (fun h a => h.step cfg owed plan slots size a) h = some fin →
    h.CpBelow fin ∧ run cfg fin.left fin.z = run cfg h.left h.z ∧ (∀ q, q ∈ fin.made ↔ q ∈ h.made ∨ .own q.1 q.2 ∈ as) ∧ ∀ d, .hope d ∈ as → ∀ i ∈ d.ids, i ∉ cfg.own
  | [], h, s => by obtain rfl : h = fin := by simpa using s
                   simp [Mind.CpBelow]
  | a :: as, h, s => by
    simp only [List.foldlM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff] at s
    obtain ⟨h', s, t⟩ := s
    obtain ⟨a1, a2, a3, a4⟩ := Mind.cp_step_below s
    obtain ⟨b1, b2, b3, b4⟩ := Mind.cp_run_below t
    exact ⟨⟨List.Subset.trans a1.1 b1.1, List.Subset.trans a1.2.1 b1.2.1, a1.2.2.trans b1.2.2⟩, b2.trans a2, fun q => by rw [b3, a3, List.mem_cons, or_assoc, eq_comm],
      fun d hd => (List.mem_cons.1 hd).elim (fun e => a4 d e.symm) (b4 d)⟩

def Mind.cpClean (cfg : Config) (h : Mind) (i : ℕ) : Prop := i ∈ h.ids ∧ i ∉ cfg.own
def Mind.CpNear (cfg : Config) (h : Mind) (σ σ' : Leaves (ZMod p)) : Prop := ∀ i, h.cpClean cfg i → σ' i = σ i
variable (cfg ω σ rand ρ slots size h) in
def CpMade (q : ℕ × How) : Prop := h.cpClean cfg q.1 ∧ (∀ i ∈ q.2.reads, h.cpClean cfg i) ∧ q.2.ok h.z.now slots size ∧ σ q.1 = q.2.val ω rand σ ρ
variable (G cfg σ h) in
def CpFact (f : Fact) : Prop := (∀ ρ, f.Says G σ ρ) ∧ f.names = [] ∧ ∀ i ∈ f.ids, h.cpClean cfg i
theorem Mind.cpClean.up {i} (c : h.cpClean cfg i) (b : h.CpBelow h') : h'.cpClean cfg i := ⟨b.ids c.1, c.2⟩
theorem CpMade.up {q} (c : CpMade cfg ω σ rand ρ slots size h q) (b : h.CpBelow h') (hσ : h.CpNear cfg σ σ') (hρ : Ext h.z.now ρ ρ') : CpMade cfg ω σ' rand ρ' slots size h' q :=
  ⟨c.1.up b, fun i hi => (c.2.1 i hi).up b, How.cp_ok_mono c.2.2.1 b.2.2, by rw [hσ _ c.1, How.cp_val_congr c.2.2.1 (fun i hi => hσ i (c.2.1 i hi)) hρ, c.2.2.2]⟩
theorem CpFact.up {f} (c : CpFact G cfg σ h f) (b : h.CpBelow h') (hσ : h.CpNear cfg σ σ') : CpFact G cfg σ' h' f :=
  ⟨fun ρ => (f.congr (fun i hi => hσ i (c.2.2 i hi)) fun _ _ => rfl).2 (c.1 ρ), c.2.1, fun i hi => (c.2.2 i hi).up b⟩
variable (G cfg σ ρ h) in
def CpDrew (q : ℕ × List ℕ × List (ℕ × ℕ × Made)) : Prop := q.1 < h.z.now ∧ (∀ x ∈ q.2.2, h.cpClean cfg x.1) ∧ Drew G σ ρ q
theorem CpDrew.up {q} (c : CpDrew G cfg σ ρ h q) (b : h.CpBelow h') (hσ : h.CpNear cfg σ σ') (hρ : Ext h.z.now ρ ρ') : CpDrew G cfg σ' ρ' h' q :=
  ⟨c.1.trans_le b.2.2, fun x m => (c.2.1 x m).up b, c.2.2.imp fun _ k => ⟨fun x m => (hσ _ (c.2.1 x m)).trans (k.1 x m), fun l => (hρ (q.1, l) c.1).trans (k.2 l)⟩⟩
theorem Mind.cp_next_draws {n} (s : h.step cfg owed plan slots size (.next src n) = some h') (e : h.left = m :: h'.left) : h'.draws = (if src then [] else m.draws h.z.now) ++ h.draws := by
  cases src <;> simp only [Mind.step, Option.bind_eq_some_iff, Option.ite_none_right_eq_some, Option.some.injEq] at s
  · obtain ⟨m, hm, z, hz, -, rfl⟩ := s; rw [e] at hm; cases hm; rfl
  · obtain ⟨m, hm, z, hz, q, hq, how, made, fit, rfl⟩ := s; rfl
theorem Mind.CpBelow.refl (h : Mind) : h.CpBelow h := by simp [Mind.CpBelow]

variable (G cfg data z σ ρ) in
structure Firm : Prop extends Tidy cfg z where
  based : cfg.book.Based G σ data
  units : cfg.p = p ∧ ∀ k i, k.1 < z.now → ρ k i ≠ 0 ∧ ρ k i ≠ 1
theorem Sure.firm (t : Sure G cfg z data σ ρ) : Firm G cfg data σ ρ z := ⟨t.toTidy, t.based, t.units⟩
theorem Firm.congr (t : Firm G cfg data σ ρ z) (hσ : ∀ i ∈ z.ids, i ∉ cfg.own → σ' i = σ i) : Firm G cfg data σ' ρ z :=
  have c i hi := hσ i (t.base i hi).1 (t.base i hi).2
  ⟨t.toTidy, ⟨(c _ (by simp)).trans t.based.1, fun i hi => (c i (by simp [hi])).trans (t.based.2 i hi)⟩, t.units⟩
theorem Firm.steps (t : Firm G cfg data σ' ρ z) (s : Steps cfg z m z') (coins) : Firm G cfg data σ' (cpAfter G σ ρ src z.now coins m).2 z' := by
  refine ⟨t.toTidy.steps s, t.based, t.units.1, ?_⟩
  cases s <;> try exact t.units.2
  intro k i hk
  simp only [cpAfter, drawAt]; split
  exacts [coinOf_ne _, t.units.2 k i (by dsimp only at hk; omega)]
variable (G cfg data ω σ rand ρ slots size h) in
/-- What holds of the prover's leaves along a plan, at all coins. -/
structure CpCore : Prop where
  sure : Firm G cfg data σ ρ h.z
  made : ∀ q ∈ h.made, CpMade cfg ω σ rand ρ slots size h q
  facts : ∀ f ∈ h.facts, CpFact G cfg σ h f
  dep : ∀ q ∈ h.dep, h.cpClean cfg q.1
  tape : ∀ slot shape, clip shape (rand slot shape) = rand slot shape
  draws : ∀ q ∈ h.draws, CpDrew G cfg σ ρ h q
theorem CpCore.near (c : CpCore G cfg data ω σ rand ρ slots size h) (n : h.CpNear cfg σ σ') : CpCore G cfg data ω σ' rand ρ slots size h :=
  ⟨c.sure.congr fun i a b => n i ⟨List.mem_append_left _ a, b⟩, fun q hq => (c.made q hq).up (.refl _) n (.refl _ _), fun q hq => (c.facts q hq).up (.refl _) n, c.dep, c.tape, fun q hq => (c.draws q hq).up (.refl _) n (.refl _ _)⟩
theorem CpCore.rule (c : CpCore G cfg data ω σ rand ρ slots size h) (one : cfg.book.OneSetting G data) {r : Rule} {q} (e : r.apply cfg.book h.facts = some q)
    (t : q.1.Holds G σ ρ h.z.now) : q.2.Holds G σ ρ h.z.now := Rule.sound e one c.sure.based (fun f a => ⟨(c.facts f a).1 ρ, by simp [(c.facts f a).2.1]⟩) t
theorem CpCore.claims (c : CpCore G cfg data ω σ rand ρ slots size h) {q} (e : q ∈ h.made) : ∀ x ∈ q.2.claims q.1, x.Holds σ ρ h.z.now :=
  How.cp_claims_hold (c.made q e).2.2.1 (c.made q e).2.2.2
theorem CpCore.clipped (c : CpCore G cfg data ω σ rand ρ slots size h) {id how s} (e : (id, how) ∈ h.made) (g : how.shape = some s) : clip s (σ id) = σ id := by
  rw [show σ id = _ from (c.made _ e).2.2.2]
  cases how <;> cases g <;> first | exact clip_clip _ _ | exact c.tape _ _ | (rename_i g; cases g <;> exact clip_clip _ _)
theorem CpCore.reads (c : CpCore G cfg data ω σ rand ρ slots size h) {how d} (e : h.look.needs how = some d) : ∀ i ∈ how.reads, h.cpClean cfg i := by
  have deps {is d} (e : h.look.deps is = some d) i (hi : i ∈ is) : h.cpClean cfg i := let ⟨_, _, x⟩ := most_some e i hi; c.dep _ (mem_of_lookup x)
  have bound {ts} (e : h.look.bound ts = some d) i (hi : i ∈ ids ts) : h.cpClean cfg i := by
    obtain ⟨t, ht, f, hf, hi⟩ := mem_ids.1 hi
    obtain ⟨_, -, x⟩ := most_some e f (List.mem_flatMap_of_mem ht hf)
    unfold Look.reach at x; split at x
    exacts [List.mem_singleton.1 hi ▸ (c.made _ (mem_of_lookup ‹_›)).1, deps x i hi]
  have late {q ks ts d} (e : h.look.boundL q ks ts = some d) : ∀ i ∈ q :: under (ids ts ++ ks.map (·.2)), h.cpClean cfg i := by
    obtain ⟨_, a, e⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨_, e, -⟩ := Option.map_eq_some_iff.1 e
    refine List.forall_mem_cons.2 ⟨deps a q (.head _), fun i hi => (mem_under hi).elim (fun ⟨t, ht, f, hf, hi⟩ => ?_) fun hi => deps a _ (.tail _ hi)⟩
    obtain ⟨_, -, x⟩ := most_some e f (List.mem_flatMap_of_mem ht hf)
    unfold Look.reachL at x; split at x
    exacts [List.mem_singleton.1 (under_sub hi) ▸ (c.made _ (mem_of_lookup ‹_›)).1, deps x _ hi]
  cases how
  case lateCoefs | lateStack => exact late e
  case lateMasks | fairFlag => exact (Option.map_eq_some_iff.1 e).elim fun _ x => deps x.1
  case fairStack => exact (Option.map_eq_some_iff.1 e).elim fun _ x => late x.1
  case thirdStack =>
    refine List.forall_mem_map.2 fun j hj => ?_
    obtain ⟨hj, y⟩ := List.mem_filter.1 hj
    obtain ⟨t, ht, f, hf, hi⟩ : ∃ t ∈ _, ∃ f ∈ Term.fs t, j ∈ f.1.ids ++ f.1.names.map (·.2) := (List.mem_append.1 hj).elim (fun a => (mem_ids.1 a).imp fun _ => .imp_right (.imp fun _ => .imp_right (List.mem_append_left _)))
      fun a => let ⟨_, a, b⟩ := List.mem_map.1 a; (mem_names.1 a).imp fun _ => .imp_right (.imp fun _ => .imp_right fun c => List.mem_append_right _ (b ▸ List.mem_map_of_mem c))
    obtain ⟨_, -, x⟩ := most_some e f (List.mem_flatMap_of_mem ht hf)
    replace hi : j / 8 ∈ under _ := List.mem_map_of_mem (List.mem_filter.2 ⟨hi, y⟩)
    unfold Look.reachG at x; split at x
    exacts [List.mem_singleton.1 (under_sub hi) ▸ (c.made _ (mem_of_lookup ‹_›)).1, deps x _ hi]
  all_goals first | exact bound e | exact deps e | exact nofun

variable (G cfg ω σ fin owed plan mine) in
/-- The hopes came true, the witness meets what is owed, and a client's mask is sealed. -/
structure CpGood : Prop where
  hopes : ∀ d, .hope d ∈ plan.acts → d.Holds G σ
  owed : ∀ P : Props, P.sub owed → (∀ i ∈ P.ids, i ∈ cfg.own → mine ∧ i ≠ mask) → P.Holds G (fun i => if i ∈ wts :: cfg.book.base ++ cfg.own then σ i else ω i) 0 0
  sealed : mine → (∀ i ∈ ids plan.maskBody, i ≠ mask ∧ (i ∈ cfg.book.base ++ cfg.own ∨ ∃ slot shape, (i, .random slot shape) ∈ fin.made)) →
    (mask, tops plan.maskParams) ∈ fin.z.fixed → closedIn 0 plan.maskParams [] plan.maskBody → σ mask = bodyVal σ 0 plan.maskParams [] plan.maskBody
theorem CpGood.shared (g : CpGood G cfg ω σ fin owed plan mine) : CpGood G cfg ω σ fin owed plan false :=
  ⟨g.hopes, fun P a b => g.owed P a fun i c d => absurd (b i c d).1 nofun, nofun⟩

theorem Props.cp_ids_reid {P : Props} {r : ℕ → ℕ} {i} (hi : i ∈ P.ids) (hr : r i = i) : i ∈ (P.reid r).ids := by
  simp only [Props.mem_ids, Props.reid, KL.mem_ids] at hi ⊢
  rcases hi with ⟨c, hc, t, ht, f, hf, hi⟩ | ⟨d, hd, hi⟩
  · refine .inl ⟨_, List.mem_map_of_mem hc, _, List.mem_map_of_mem ht, _, List.mem_map_of_mem hf, ?_⟩
    revert hi; cases f.1 <;> simp [Head.ids, Head.reid] <;> rintro rfl <;> exact hr.symm
  · refine .inr ⟨_, List.mem_map_of_mem hd, ?_⟩
    revert hi; cases d
    case «over» o => exact o.ids_reid hr
    case third o => exact o.ids_reid hr
    case ranged x => simpa [Over.ids, Claim.reads, Over.reid, Claim.reid, Debt.ids, Debt.reid] using Over.ids_reid ⟨[], 0, [], x.terms⟩ hr
    case late q o => exact fun h => List.mem_append.2 ((List.mem_append.1 h).imp (by cases q <;> simp; rintro rfl; exact hr.symm) (o.ids_reid hr))
    all_goals simp only [Debt.ids, Debt.reid, Word.ids, Word.reid, List.mem_cons, List.not_mem_nil] <;> grind

theorem CpCore.derive (c : CpCore G cfg data ω σ rand ρ slots size h) (one : cfg.book.OneSetting G data) (g : CpGood G cfg ω σ fin owed plan mine) (b : h.CpBelow fin)
    (t : (h.holds mine).Holds G σ ρ h.z.now) {why P} (s : h.derive cfg owed plan mine why = some P) (hP : ¬mine → ∀ i ∈ P.ids, i ∉ cfg.own) : P.Holds G σ ρ h.z.now := by
  have claim {c : Claim} (hc : c.Holds σ ρ h.z.now) : Props.Holds G σ ρ h.z.now ⟨[c], []⟩ := ⟨by simpa using hc, by simp⟩
  cases why <;> simp only [Mind.derive, Option.bind_eq_some_iff, Option.ite_none_right_eq_some, Option.some.injEq] at s
  case rule P ps =>
    obtain ⟨⟨sub, nameless, hw, hi⟩, rfl⟩ := s
    rw [Props.holds_reid _ _ (by rw [hw]) nameless, Props.holds_nameless nameless]
    refine (P.congr fun i a => ?_).1 (g.owed P sub fun i a e => ?_)
    · have := hi i a
      split at this <;> rename_i e
      · rw [if_pos e, comp, this.1]
      · rw [if_neg e]; exact (c.made _ this).2.2.2.symm
    · have := hi i a
      rw [if_pos (List.mem_append_right _ e)] at this
      exact ⟨by_contra fun n => hP n i (Props.cp_ids_reid a this.1) e, this.2⟩
  case trust => obtain ⟨e, rfl⟩ := s; exact e p G data ω σ rand ρ c.sure.units.1 one c.sure.based c.sure.units.2 c.tape (fun q a => (c.made q a).2.2.2) (fun q a => (c.draws q a).2.2) (fun f a => (c.facts f a).1 ρ) t
  case infer r => obtain ⟨q, hq, sub, rfl⟩ := s; exact c.rule one hq (t.sub sub)
  case back => obtain ⟨q, hq, sub, rfl⟩ := s; exact Back.sound hq (fun _ _ x => (c.made _ (mem_of_lookup x)).2.2) (fun f a => (c.facts f a).1 ρ) (t.sub sub)
  case prove => obtain ⟨e, rfl⟩ := s; exact claim (reduces_sound e t.1)
  case twin =>
    obtain ⟨e, rfl⟩ := s
    obtain ⟨how, x, e⟩ := (Option.any_eq_true _ _).1 e
    exact claim (holds_same.2 fun _ _ => congrFun ((c.made _ (mem_of_lookup x)).2.2.2.trans (c.made _ (mem_of_lookup (of_decide_eq_true e).1)).2.2.2.symm) _)
  case swap x like =>
    obtain ⟨⟨held, same, inside⟩, rfl⟩ := s
    refine claim ((x.holds_reid _).2 fun e he r hr => Eq.trans (congrFun (congrArg _ (funext fun u => congrArg List.sum (List.map_congr_left fun w hw => congrArg _ (sumOver_congr _ he
      fun e he _ => congrArg List.prod (List.map_congr_left fun f hf => ?_))))) r) (t.1 x held e he r hr))
    by_cases all : ∀ j ∈ f.1.ids, like.lookup j = none
    · exact f.1.congr (fun j hj => by simp [all j hj]) (fun _ _ => rfl) _
    · push Not at all
      obtain ⟨j, hj, ne⟩ := all
      obtain ⟨q, hq⟩ := Option.ne_none_iff_exists'.1 ne
      obtain ⟨e1, e2⟩ := inside w hw f hf j hj q hq
      obtain ⟨apart, held⟩ := same _ (mem_of_lookup hq)
      simpa [e1, hq] using all_env apart (P := fun l => σ q.1 l = σ j l) (holds_same.1 (t.1 _ held)) _ (inShape_val e2 he)
  case «seal» =>
    obtain ⟨⟨hm, -, closed, shape, hi⟩, rfl⟩ := s
    have := g.sealed hm (fun i a => (hi i a).imp_right (.imp_right fun e => ?_)) (b.2.1 (mem_of_lookup shape)) closed
    · rw [bodyVal_congr (ρ' := ρ) closed (fun _ _ => rfl) nofun] at this
      have key := bodyVal_holds (σ := σ) (ρ := ρ) (closed.cp_mono h.z.now.zero_le) .nil fun a => (hi _ a).1 rfl
      rw [← this, update_eq_self] at key
      exact claim key
    · obtain ⟨how, e, f⟩ := Option.any_eq_true _ _ |>.1 e
      cases how <;> cases f
      exact ⟨_, _, b.1 (mem_of_lookup e)⟩

variable (G cfg ω σ ρ h fin owed plan) in
/-- What the mind holds is true of all good leaves that agree with the prover's. -/
def CpTruth : Prop := ∀ σ' mine, h.CpNear cfg σ σ' → CpGood G cfg ω σ' fin owed plan mine → h.all.Holds G σ' ρ h.z.now ∧ (mine → h.mine.Holds G σ' ρ h.z.now)
theorem CpTruth.holds (t : CpTruth G cfg ω σ ρ h fin owed plan) (n : h.CpNear cfg σ σ') (g : CpGood G cfg ω σ' fin owed plan mine) : (h.holds mine).Holds G σ' ρ h.z.now := by
  refine Props.holds_add.2 ⟨(t _ _ n g).1, ?_⟩
  split
  exacts [(t _ _ n g).2 ‹_›, ⟨nofun, nofun⟩]

variable (G ω σ rand ρ h) in
noncomputable def Act.cpAfter (coins : List Bytes) : Act → Leaves (ZMod p) × Coins (ZMod p)
  | .own id how => (update σ id (how.val ω rand σ ρ), ρ)
  | .next src _ => h.left.head?.elim (σ, ρ) (KL.cpAfter G σ ρ src h.z.now coins)
  | _ => (σ, ρ)

theorem new_facts (t : Tidy cfg z) (s : Steps cfg z m z') (coins) : ∀ f ∈ m.facts, (∀ r, f.Says G (cpAfter G σ ρ false z.now coins m).1 r) ∧ f.names = [] ∧ z'.clean cfg f.ids := fun f hf => by
  have clean (x : f ∈ z'.sure) := ((t.steps s).facts f (List.mem_append_left _ x)).1
  have fresh {i} (a : i ∉ z.ids) (b : i ∈ m.news) : i ∈ z'.ids ∧ i ∉ cfg.own := ⟨s.cp_news b, fun c => a (t.own c)⟩
  cases s
  case define new _ _ _ | query new _ _ _ _ _ =>
    obtain rfl := List.mem_singleton.1 hf
    exact ⟨fun _ => by simp only [cpAfter, act, Fact.Says, Bool.false_eq_true, if_false, update_self]; exact clip_clip _ _, rfl, List.forall_mem_singleton.2 (fresh ‹_ ∉ z.ids› (.head _))⟩
  case draw counts _ _ _ _ apart new _ _ =>
    replace hf := List.mem_cons.1 hf
    rcases hf with rfl | hf
    · exact ⟨fun _ => ⟨_, fun q hq => make_new apart hq⟩, rfl, List.forall_mem_map.2 fun q hq => fresh (new q hq).1 (List.mem_map_of_mem hq)⟩
    refine (and_assoc.1 ⟨?_, clean (List.mem_append_left _ hf)⟩)
    clear clean; revert f
    refine forall_drawFacts (fun q hq => ?_) fun q hq r hr e => ⟨fun _ => ⟨_, make_new apart hq, e ▸ make_new apart hr⟩, rfl⟩
    have := make_new (G := G) (raw := rawOf counts coins) (σ := σ) apart hq
    have fit := (new q hq).2
    revert this fit
    cases q.2.2 <;> intro h fit <;> simp only [cpAfter, Made.facts, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true, Fact.Says, Fact.names, h, forall_const]
    exacts [⟨groups_oneHot _ fit _, groups_grouped _ fit _⟩, spots_oneHot _ fit _, matrix_narrow _ _ _ _ _, fun _ a => Bin.ext_unit _ a _, cells_oneHot _ fit _, fun _ a => third_unit _ a _, ⟨wires_oneHot _ fit _, wires_wired _ fit _⟩, bytes_oneHot _ fit _, lot_oneHot _ fit _]
  all_goals cases hf
  case head new old hq => exact ⟨fun r => by simp only [cpAfter, act, hq]; exact (ghost_says hq fun a => new (old _ a).1).1, (ghost_ids hq).2, clean (.head _)⟩
  case tail x => cases x
/-- What a move gives is true if what it rests on is. -/
theorem CpCore.gains (c : CpCore G cfg data ω σ rand ρ slots size h) (c' : CpCore G cfg data ω σ' rand ρ slots size h) (one : cfg.book.OneSetting G data) (s : Steps cfg h.z m z') {coins n}
    (near : ∀ i ∈ z'.ids, i ∉ cfg.own → σ' i = (cpAfter G σ ρ false h.z.now coins m).1 i) : ∀ q ∈ h.gains cfg n z' m, q.1.Holds G σ' ρ h.z.now → q.2.Holds G σ' ρ h.z.now := by
  have t := c.sure.toTidy
  have known {P : Props} (x : P.sub z'.known) (y : P.Holds G (cpAfter G σ ρ false h.z.now coins m).1 ρ h.z.now) : P.Holds G σ' ρ h.z.now :=
    (P.congr fun i hi => have a := (t.steps s).known i (Props.ids_sub x hi); near i a.1 a.2).2 y
  have claim {σ : Leaves (ZMod p)} {x : Claim} (hc : x.Holds σ ρ h.z.now) : Props.Holds G σ ρ h.z.now ⟨[x], []⟩ := ⟨by simpa using hc, by simp⟩
  have first {d u u'} (e : h.z.sides[d]? = some u) : (h.z.sides.set d u')[d]? = some u' := List.getElem?_set_self (List.getElem?_eq_some_iff.1 e).1
  have ne {i id} (a : i ∈ h.z.ids ∧ i ∉ cfg.own) (b : id ∉ h.z.ids) : i ≠ id := ne_of_mem_of_not_mem a.1 b
  cases s <;> simp only [Mind.gains, List.forall_mem_singleton, List.not_mem_nil, false_imp_iff, implies_true, Option.mem_toList, List.forall_mem_flatMap, List.forall_mem_map]
  case draw counts _ _ _ _ apart new _ _ =>
    refine fun _ => known ⟨nofun, List.subset_append_right _ _⟩ ⟨nofun, List.forall_mem_flatMap.2 fun q hq d hd => ?_⟩
    have := make_new (G := G) (raw := rawOf counts coins) (σ := σ) apart hq
    revert hd this; cases q.2.2 <;> simp only [Made.debts, List.mem_singleton, List.not_mem_nil, false_imp_iff, cpAfter]
    case prime => exact fun hd h => prime_debts h d hd
    all_goals rintro rfl h; rw [Debt.Holds, h]
    exacts [bits_within G.gen _ _, lanes_within G.gen _ _, late_within G.gen _ _, expo_within G.gen _ _]
  case query new hf _ hM _ apart =>
    split; swap; · nofun
    exact List.forall_mem_singleton.2 fun _ => known ⟨List.subset_append_right _ _, nofun⟩ (claim (query_holds (G := G) (ne (t.oracles _ hf) new) (ne (t.shown _ hM) new) ((c.facts (.oneHot ..) ‹_›).1 ρ) apart))
  case define new clean closed _ => exact fun _ => known ⟨List.subset_append_right _ _, nofun⟩ (claim (bodyVal_holds closed .nil fun a => new (clean _ a).1))
  case claim x _ _ _ hs hq hx _ =>
    simp only [hs, hq, Option.bind_some, Option.map_eq_some_iff, Mind.first, first hs, List.head?_cons, Option.toList_some]
    rintro _ ⟨l, e, rfl⟩ ⟨y, -⟩
    split at e
    · obtain ⟨how, made, e⟩ := Option.bind_eq_some_iff.1 e
      exact claim (rounds_ok e (c'.made _ (mem_of_lookup made)).2.2.1 (c'.claims (mem_of_lookup made)) (y _ (.head _)) (fun _ a => y _ (.tail _ a)) hx)
    · cases e; exact claim (Step.forward (Step.apply_uses hx fun _ a => a) ‹_› (fun _ a => y _ (.tail _ a)) (y _ (.head _)))
  case merge hs ha hb hc _ =>
    simp only [hs, ha, hb, Option.bind_some, Option.map_some, Option.some.injEq, Mind.first, first hs, List.head?_cons, Option.toList_some]
    rintro _ rfl ⟨y, -⟩
    exact claim ((merge_sound hc).2 ⟨y _ (by simp), y _ (by simp)⟩)
  case learn => exact fun q e => c'.rule one e
  case pay => exact fun q e => let ⟨_, _, x⟩ := Option.bind_eq_some_iff.1 e; c'.rule one x
  case prove hc _ => exact fun y => claim (reduces_sound (reduces_uses hc fun _ a => a) y.1)
  case invert past => exact fun y => claim (inverse_holds c'.sure.units y.1 past)
  case first => nofun
  case choose =>
    refine fun q _ x _ u hu y => claim fun e he r hr => ?_
    have := y.1 u (.head _) e he r hr
    have val : sumT σ' e (x.terms.map (Term.times (leaf q.1 []) 1)) = fun r => σ' q.1 [] * sumT σ' e x.terms r := funext fun r => by
      have (fs : List Factor) : prodF σ' r (leaf q.1 [] :: fs) = fun e => σ' q.1 [] * prodF σ' r fs e := rfl
      induction x.terms <;> simp_all [Term.val, Term.times, sumOver_mul, mul_add, mul_left_comm]
    rw [val, cube_mul]
    rcases List.mem_cons.1 hu with rfl | hu
    · exact mul_eq_zero_of_right _ this
    · obtain rfl := List.mem_singleton.1 hu
      exact mul_eq_zero_of_left (by simpa [zero] using this) _
theorem gained_holds {now} {l : List (Props × Props)} (e : ∀ q ∈ l, q.2.Holds G σ ρ now) : (l.foldr (·.2.add ·) ({} : Props)).Holds G σ ρ now := by
  induction l with
  | nil => exact ⟨nofun, nofun⟩
  | cons q l ih => exact Props.holds_add.2 ⟨e q (.head _), ih fun u a => e u (.tail _ a)⟩
theorem Mind.newDeps_news : ∀ q ∈ h.look.newDeps m, q.1 ∈ m.news := by
  cases m <;> simp +contextual [Look.newDeps, Move.news, Option.bind_eq_some_iff]
  exact fun _ _ _ _ _ a e _ => ⟨_, _, e ▸ a⟩

theorem CpCore.step (c : CpCore G cfg data ω σ rand ρ slots size h) (one : cfg.book.OneSetting G data) (s : h.step cfg owed plan slots size a = some h') (coins) :
    let next := a.cpAfter G ω σ rand ρ h coins
    (∀ i ∈ h.ids, next.1 i = σ i) ∧ CpCore G cfg data ω next.1 rand next.2 slots size h' ∧
      (a ∈ plan.acts → h.CpBelow fin → CpTruth G cfg ω σ ρ h fin owed plan → CpTruth G cfg ω next.1 next.2 h' fin owed plan) := by
  have b := (Mind.cp_step_below s).1
  have fresh {i} (x : i ∉ h.ids) (y : i ∈ h'.ids) : h'.cpClean cfg i := ⟨y, fun e => x (List.mem_append_left _ (c.sure.own e))⟩
  have add {σ' ρ' now} {P : Props} {cs} (x : P.Holds G σ' ρ' now) (y : ∀ c ∈ cs, c.Holds σ' ρ' now) : (P.add ⟨cs, []⟩).Holds G σ' ρ' now := Props.holds_add.2 ⟨x, y, nofun⟩
  cases a
  case next src vs =>
    have drew m := Mind.cp_next_draws (m := m) s
    obtain ⟨m, e, s, new, made, rest⟩ := Mind.cp_next_cases s
    replace drew := drew m e
    simp only [Act.cpAfter, e, List.head?_cons, Option.elim]
    have st := step_cases s
    have old i (hi : i ∈ h.ids) := cp_after_old (G := G) (σ := σ) (ρ := ρ) h.z.now coins (new i hi)
    have ext := cp_after_ext (G := G) (σ := σ) (ρ := ρ) (src := src) (m := m) h.z.now coins
    have near : h.CpNear cfg σ _ := fun i hi => old i hi.1
    have facts f a := (c.facts f a).up b near
    refine ⟨old, ⟨(c.near near).sure.steps st coins, fun q hq => (c.made q (made ▸ hq)).up b near ext, ?_, ?_, c.tape, ?_⟩, fun _ _ t σ' mine n g => ?_⟩
    · rcases rest with ⟨rfl, -, -, e, -⟩ | ⟨-, ⟨-, e, -⟩, -⟩ <;> rw [e]
      · exact List.forall_mem_append.2 ⟨fun f a => (new_facts c.sure.toTidy st coins f a).imp_right (.imp_right fun x i hi => (x i hi).imp_left (List.mem_append_left _)), facts⟩
      · exact facts
    · rcases rest with ⟨rfl, -, e, -⟩ | ⟨-, ⟨e, -⟩, -⟩ <;> rw [e]
      · exact List.forall_mem_append.2 ⟨fun q a => have x := h.newDeps_news q a; fresh (fun y => (new _ y).elim (· x) nofun) (List.mem_append_left _ (st.cp_news x)), fun q a => (c.dep q a).up b⟩
      · exact fun q a => (c.dep q a).up b
    · refine drew ▸ List.forall_mem_append.2 ⟨?_, fun q a => (c.draws q a).up b near ext⟩
      cases src; swap; · nofun
      cases m <;> try exact List.forall_mem_nil _
      have k := new_facts (G := G) (σ := σ) (ρ := ρ) c.sure.toTidy st coins _ (.head _)
      have lt : h.z.now < h'.z.now ∧ (List.map (·.1) ‹List (ℕ × ℕ × Made)›).Nodup := by generalize h'.z = y at st; cases st; exact ⟨Nat.lt_succ_self _, ‹_›⟩
      exact List.forall_mem_singleton.2 ⟨lt.1, fun x a => (k.2.2 _ (List.mem_map_of_mem a)).imp_left (List.mem_append_left _), coins, fun x a => make_new lt.2 a, fun l => if_pos rfl⟩
    have n' : h.CpNear cfg σ σ' := fun i hi => (n i (hi.up b)).trans (old i hi.1)
    refine And.imp (·.later (fun _ _ => rfl) ext b.2.2) (fun x e => (x e).later (fun _ _ => rfl) ext b.2.2) (?_ : h'.all.Holds G σ' ρ h.z.now ∧ (mine → h'.mine.Holds G σ' ρ h.z.now))
    rcases rest with ⟨rfl, -, -, -, e, e'⟩ | ⟨-, ⟨-, -, e, e'⟩, -⟩ <;> rw [e, e']
    · have gain {me} (g : CpGood G cfg ω σ' fin owed plan me) : (h.gained cfg vs h'.z m me).Holds G σ' ρ h.z.now := gained_holds fun q a =>
        c.gains (c.near n') one st (fun i x y => n i ⟨List.mem_append_left _ x, y⟩) q (List.mem_filter.1 a).1 ((t.holds n' g).sub (of_decide_eq_true (List.mem_filter.1 a).2))
      exact (t σ' mine n' g).imp (Props.holds_add.2 ⟨gain g.shared, ·⟩) fun x e => Props.holds_add.2 ⟨gain (e ▸ g), x e⟩
    · exact t σ' mine n' g
  all_goals simp only [Mind.step, Option.bind_eq_some_iff, Option.ite_none_right_eq_some, Option.some.injEq] at s
  case own id how =>
    obtain ⟨d, hd, ⟨new, ok⟩, rfl⟩ := s
    have old i (hi : i ∈ h.ids) : update σ id (how.val ω rand σ ρ) i = σ i := update_of_ne (ne_of_mem_of_not_mem hi new) _ _
    have reads := c.reads hd
    have me := fresh new (by simp [Mind.ids])
    have near : h.CpNear cfg σ _ := fun i hi => old i hi.1
    have val := (update_self id _ σ).trans (How.cp_val_congr (ω := ω) (rand := rand) ok (fun i hi => near i (reads i hi)) (.refl _ ρ)).symm
    refine ⟨old, (fun (A B : Prop) (a : A) (f : A → B) => And.intro a (f a)) _ _ ⟨(c.near near).sure, List.forall_mem_cons.2 ⟨⟨me, fun i hi => (reads i hi).up b, ok, val⟩,
      fun q hq => (c.made q hq).up b near (.refl _ _)⟩, List.forall_mem_append.2 ⟨fun f a => ?_, fun q hq => (c.facts q hq).up b near⟩,
      List.forall_mem_cons.2 ⟨me, fun q hq => (c.dep q hq).up b⟩, c.tape, fun q hq => (c.draws q hq).up b near (.refl _ _)⟩ fun c' _ _ t σ' mine n g => ?_⟩
    · cases how <;> simp only [How.facts, List.mem_singleton, List.not_mem_nil] at a <;> subst a <;>
        exact ⟨fun _ => val, rfl, List.forall_mem_cons.2 ⟨me, fun i hi => (reads i hi).up b⟩⟩
    exact (t σ' mine (fun i hi => (n i (hi.up b)).trans (old i hi.1)) g).imp_left fun x => add x ((c'.near n).claims List.mem_cons_self)
  case know me why =>
    obtain ⟨P, hP, ⟨-, clean⟩, rfl⟩ := s
    cases me <;> refine ⟨fun _ _ => rfl, ⟨c.sure, c.made, c.facts, c.dep, c.tape, c.draws⟩, fun _ b t σ' mine n g => ?_⟩
    · exact (t σ' mine n g).imp_left fun x => Props.holds_add.2 ⟨(c.near n).derive one g.shared b (t.holds n g.shared) hP clean, x⟩
    · refine (t σ' mine n g).imp_right fun x e => ?_
      subst e
      exact Props.holds_add.2 ⟨(c.near n).derive one g b (t.holds n g) hP clean, x rfl⟩
  case hope d =>
    obtain ⟨-, rfl⟩ := s
    exact ⟨fun _ _ => rfl, ⟨c.sure, c.made, c.facts, c.dep, c.tape, c.draws⟩, fun x b t σ' mine n g => (t σ' mine n g).imp_left fun y =>
      Props.holds_add.2 ⟨y, nofun, List.forall_mem_singleton.2 (g.hopes d x)⟩⟩
  case drop => subst s; exact ⟨fun _ _ => rfl, c, fun _ _ t => t⟩
end KL
