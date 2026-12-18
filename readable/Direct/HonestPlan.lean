-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The compiler accepts the plans of honest provers. -/
import Prover.Attempts
noncomputable section
namespace Readable.Direct
open KL KL.Klv Function Rig
local notation "F" => ZMod prime

theorem Prover.under {R owed} (x : Prover R) (sub : (R.vow.add R.mine).sub owed) : R.Promised owed x.valid x.serves :=
  { x.promised with vow := x.promised.vow.imp_left (·.then sub), mine b := (x.promised.mine b).imp_left (·.then sub) }
/-- What a program's text leaves. -/
structure Listing where
  (moves : List Move) (covers : List (ℕ × Covered)) (revealed : List ℕ) (wit : List (ℕ × List ℕ))
namespace Listing
variable (L : Listing)
/-- The schedule is the text's, and shows all that it defines. -/
def Lies (schedule : List Move) (last : KL.State) : Prop :=
  (∃ goal checks, schedule = trusting L.moves goal checks) ∧ L.moves.all (·.plain) ∧ L.moves.flatMap showsOf ⊆ last.shown
/-- **The test of a one-time proof or a link.** -/
def once (S : Programs) (spare served : ℕ) : Bool := let t := S.offline false
  (0 < S.tail ∧ S.tail * S.rows ≤ 2 ^ 64 ∧ ∀ i ∈ [tail₀, tail₁, copyVal], i ∉ (S.start false).ids) ∧ onceRuns S L.moves L.covers (L.wit.map (·.1)) ∧
  Covering L.moves ((givenAns, .answers KL.given givenZ) :: L.covers) [(KL.given, (S.codeAt false).n, S.rows, S.tail), (copy, (S.codeAt true).n, S.rows, S.tail)] L.revealed ∧
  PlanTied L.moves L.covers t.ans t.z ∧ ((t.ans, [1, S.rows - 1]) ∈ sendsIn L.moves ∧ t.z ∈ L.moves.flatMap showsOf) ∧
  onceRoom (onceView S.rows S.tail L.moves L.covers) L.moves S.code.skip spare served
/-- **The test of a batch.** -/
def batch (S : Pair) : Bool := batchRuns S L.moves L.covers (L.wit.map (·.1)) ∧
  Covering L.moves L.covers [(KL.given, (S.codeAt true).n, S.rows, 0), (guardWord, (S.guard.codeAt true).n, S.guard.rows, 0)] L.revealed ∧
  batchRoom (viewOf L.covers [] L.moves) L.moves S.parts
abbrev onceRig (S : Programs) (vow : Props) := Direct.onceRig S L.moves L.covers L.wit vow
abbrev batchRig (S : Pair) := Direct.batchRig S L.moves L.covers L.wit
end Listing
theorem sameMask_self (a : Plan) : a.sameMask a := decide_eq_true ⟨rfl, rfl, fun _ _ => rfl⟩
theorem code_sizes {S : Programs} (yes : S.accepts) : S.tail < S.code.len ∧ 0 < S.rows ∧ (∀ b, 0 < (S.codeAt b).n) ∧ S.code.skip ≤ S.tail := by
  obtain ⟨a, b, c, -, ⟨-, d⟩, -⟩ := of_decide_eq_true yes
  refine ⟨b, c, fun x => ?_, d⟩
  have := of_decide_eq_true (of_decide_eq_true (a x)).1; omega
variable {L : Listing} {vow rule : Props}
/-- **One side.** -/
theorem side_accepts {S : Programs} {H : Plans} (one : S.once.rules = [rule]) (yes : S.alone.accepts) (modulus : S.modulus = prime) (same : S.offline true = S.offline false)
    (lies : L.Lies (S.offline false).moves (S.alone.last false (S.offline false).moves)) (test : L.once S.alone H.spare (H.opens * H.serves))
    (x : Prover (L.onceRig S.alone vow)) (sub : (vow.add {}).sub (H.owed S false 0)) (plans : ∀ b, H.offline b = [(L.onceRig S.alone vow).plan x.strategy.say])
    (view : H.viewOnce = (L.onceRig S.alone vow).view x.strategy.rule ([], [])) (slots : H.slots = 2 ^ 45) (size : H.size = 2 ^ 64) (certs tails) (none : ∀ b, (tails b).getD 0 [] = []) :
    (H.alone 1).accepts S.alone ∧ (H.alone 1).tailed S.alone certs tails ∧ ∀ q ∈ H.viewOnce.answers, q.2.1 = KL.given → q.1 = givenAns := by
  obtain ⟨⟨t₀, t₁, t₂⟩, runs, cov, tied, sent, room⟩ := of_decide_eq_true test
  obtain ⟨⟨goal, checks, left⟩, plain, shown⟩ := lies
  obtain ⟨c₁, c₂, c₃, c₄⟩ := code_sizes yes
  have ok := onceRig_ok (vow := vow) yes modulus left plain shown runs
  have few : (L.onceRig S.alone vow).primes = [] := show primesIn L.covers = [] by rw [primesIn, (of_decide_eq_true runs).2.2.1.2]; rfl
  obtain ⟨i₁, i₂, i₃, idle⟩ := idle_ok (H := H) one
  obtain ⟨d₁, d₂⟩ := once_determined ⟨t₀, c₁, c₂, c₃⟩ ok cov x.strategy (H := H.alone 1) view room
  have seen := view.trans (once_view ⟨t₀, c₁, c₂, c₃⟩)
  obtain ⟨h, e, w, done⟩ := completes (slots := 2 ^ 45) ok (once_holding ok ⟨t₀, c₁, c₂⟩ c₄ (fun _ _ m => (tied.1 _ (mem_answers.2 m)).1 rfl) fun id z m => by
    cases (tied.1 _ (mem_answers.2 m)).2 rfl; exact ⟨rfl, rfl, mem_sends.1 sent.1, sent.2⟩) x.strategy (x.under sub) (by norm_num)
  have plan b : (H.alone 1).plan false b 0 = (L.onceRig S.alone vow).plan x.strategy.say := congrArg (List.getD · 0 _) (plans b)
  have tie b : S.alone.offline b = S.alone.offline false := by cases b; exacts [rfl, same]
  have last b : (H.alone 1).last S.alone false b 0 = some h := by
    have : Plans.start S.alone false b = Plans.start S.alone false false := by simp only [Plans.start, Plans.moves, tie b]; rfl
    rw [Plans.last, plan, this, show (H.alone 1).slots = _ from slots, show (H.alone 1).size = _ from size]; exact e
  have zero {d} (lt : d < S.alone.batch.rules.length) : d = 0 := by simpa [Programs.alone, one] using lt
  refine ⟨decide_eq_true ⟨t₀, slots.ge.trans' (by norm_num), size.ge.trans' t₁, t₂, (List.length_map _).symm, ?_, ⟨?_, d₂⟩, i₁.trans_le (Nat.zero_le _), i₂, fun b => ?_⟩,
    decide_eq_true fun b d lt => ?_, fun q m g => ?_⟩
  · rw [show (H.alone 1).viewOnce = _ from seen]; exact List.subset_append_left _ _
  · rw [show (H.alone 1).viewOnce = _ from seen]; exact .head _
  · cases b
    · refine ⟨d₁, fun d lt b => ?_⟩
      cases zero lt
      rw [plan, plan, last]
      refine ⟨fun _ => plan_hopes few, sameMask_self _, decide_eq_true ⟨done, fun _ => .inr ?_, fun _ => ?_⟩⟩
      · rw [show (H.alone 1).viewOf false = _ from view, show (H.alone 1).slots = _ from slots, show (H.alone 1).size = _ from size]
        refine once_veils ⟨t₀, c₁, c₂, c₃⟩ ok cov _ tied w ?_
        have := (of_decide_eq_true room).1
        rw [once_view ⟨t₀, c₁, c₂, c₃⟩]; dsimp only; omega
      · obtain ⟨a, c, u⟩ := List.append_of_mem (mem_sends.1 sent.1)
        obtain ⟨_, m, k⟩ := owns_mem (R := L.onceRig S.alone vow) (say := x.strategy.say) (a := a) (id := (S.offline false).ans) (shape := [1, S.rows - 1])
        cases k _ (List.lookup_cons_self ..)
        rw [tie]; exact lookup_of_mem w.apart (w.made.2 _ _ _ u m)
    · refine ⟨i₃, fun d lt b => ?_⟩
      cases zero lt
      obtain ⟨a, b, -, g, e, u, v⟩ := idle b
      rw [show _ = some g from e]
      exact ⟨fun _ => a, b, decide_eq_true ⟨u, fun _ => .inl v, fun n => absurd rfl n⟩⟩
  · cases zero lt
    rw [none]
    cases b
    · exact ⟨nofun, tailed_of (plan false ▸ by simp [plan_hoped, few]) (last false)⟩
    · obtain ⟨-, -, a, g, e, -⟩ := idle false; exact ⟨nofun, tailed_of a e⟩
  · rw [seen] at m
    rcases List.mem_cons.1 m with rfl | m
    exacts [rfl, ((tied.1 q m).1 g).elim]
/-- The readers' checks give the mask and pin the verdict. -/
def Pinning (S : Pair) (maskCheck : List Var × List KL.Term) (pin : Claim) : Prop := let z := S.final false
  View.masked ⟨[], [], [], maskCheck, [], [], []⟩ S.config z S.maskShape ∧ S.verdicts ≤ 2 ^ 127 ∧ S.told ∈ S.batch.own.map (·.1) ∧
  pin.pins S.told ∧ pin.pending = [] ∧ (∀ k ∈ names pin.terms, k.1 < z.now) ∧ entails z.now (z.checks.filter (!·.shared S.config)) pin []
theorem sameMask_again (R : Rig) {say} (b) : ((R.again false).plan say).sameMask ((R.again b).plan say) :=
  have axes b : ((R.again b).plan say).maskParams = anyAxes R.maskShape := rfl
  have body b : ((R.again b).plan say).maskBody = R.maskBody := rfl
  decide_eq_true ⟨(axes false).trans (axes b).symm, (body false).trans (body b).symm, fun _ _ => by rw [plan_randoms false, plan_randoms b]⟩
/-- **The batch.** -/
theorem batch_passes {S : Pair} {H : PairPlans} {mine maskKen maskOf maskCheck pin} (one : S.once.rules.length = 1 ∧ S.batch.rules.length = 1) (yes : S.passes)
    (modulus : S.modulus = prime) (same : S.online true = S.online false) (lies : L.Lies (S.online false) (S.final false)) (test : L.batch S)
    (x : Prover (L.batchRig S vow mine maskKen maskOf)) (sub : (vow.add mine).sub (H.owed S.toPrograms true 0))
    (plans : ∀ b, H.online b = [((L.batchRig S vow mine maskKen maskOf).again b).plan x.strategy.say])
    (view : H.view = (L.batchRig S vow mine maskKen maskOf).view x.strategy.rule maskCheck) (slots : H.slots = 2 ^ 45) (size : H.size = 2 ^ 64)
    (pins : ∀ b, H.pin b = (pin, [])) (pinning : Pinning S maskCheck pin) (opens : ∀ f ∈ S.begin.oracles, asked (S.online false) f ≤ H.opens)
    (blind : ∀ i ∈ S.told :: S.index.made.map (·.1), (i < 2 ^ 44 ∨ i % 8 = 0) ∧ i ∉ maskKen.map (·.1)) {certs} {tails : PairTails}
    (hoped : (tails.tails true).getD 0 [] = (L.batchRig S vow mine maskKen maskOf).hopes)
    (sides : ∀ g, (H.side S g).accepts (S.side g) ∧ (H.side S g).tailed (S.side g) certs (tails.side g)) : H.passes S ∧ H.hopeful S certs tails ∧ H.shut S 3 := by
  obtain ⟨runs, cov, room⟩ := of_decide_eq_true test
  obtain ⟨⟨goal, checks, left⟩, plain, shown⟩ := lies
  have c := fun g => code_sizes ((of_decide_eq_true yes).1 g)
  have sized : ∀ O ∈ [S.word, S.other], 0 < O.code.n ∧ 0 < O.rows :=
    List.forall_mem_cons.2 ⟨⟨(c false).2.2.1 true, (c false).2.1⟩, List.forall_mem_singleton.2 ⟨(c true).2.2.1 true, (c true).2.1⟩⟩
  have ok := batchRig_ok (vow := vow) (mine := mine) (maskKen := maskKen) (maskOf := maskOf) yes modulus left plain shown runs
  obtain ⟨d₁, d₂⟩ := batch_follows sized ok cov x.strategy view size room
  choose h e w done using fun b => completes (slots := 2 ^ 45) (ok.again b) (batch_holding ok ⟨Nat.zero_lt_of_lt (c false).1, Nat.zero_lt_of_lt (c true).1⟩
    (fun _ _ _ n m => (of_decide_eq_true runs).2 _ (mem_answers.2 m) n) b) x.strategy ((x.under sub).again b) (by norm_num)
  have plan b : H.plan true b 0 = ((L.batchRig S vow mine maskKen maskOf).again b).plan x.strategy.say := congrArg (List.getD · 0 _) (plans b)
  have tie b : S.online b = S.online false := by cases b; exacts [rfl, same]
  have last b : H.final S b 0 = some (h b) := by
    have : PairPlans.begin S b = PairPlans.begin S false := by simp only [PairPlans.begin, Plans.start, Plans.moves, tie b]; rfl
    rw [PairPlans.final, plan, this, slots, size]; exact e b
  obtain ⟨p₁, p₂, p₃, p₄⟩ := pinning
  refine ⟨decide_eq_true ⟨fun g => (sides g).1, one.1.trans one.2.symm, opens, view ▸ p₁, ⟨p₂, p₃, fun b => ?_⟩, d₁, fun d lt => ?_⟩,
    decide_eq_true ⟨fun g => (sides g).2, fun d lt => ?_⟩, d₂⟩
  · rw [pins, Pair.final, tie]; exact p₄
  all_goals obtain rfl : d = 0 := by omega
  · refine ⟨fun i m n => ?_, fun b => ?_⟩
    · rw [plan] at n
      have n := anyTerms_ids.1 n
      rw [Ken.ids, List.map_append, List.mem_append] at n
      exact n.elim (blind i m).2 fun n => (number_made (w false) n).1 (blind i m).1
    rw [plan, plan, last]
    refine ⟨fun u => plan_hopes (if_pos u), sameMask_again _ b, decide_eq_true ⟨done b, fun u => .inr ?_⟩⟩
    rw [view, slots, size, eq_false_of_ne_true u]
    refine batch_veils sized ok cov _ (w false) ?_
    exact (Nat.add_le_add_left (of_decide_eq_true room).1 _).trans (by norm_num)
  · obtain ⟨-, drew, -, ⟨-, made⟩, -⟩ := left_eq ok
    rw [hoped]
    exact ⟨List.forall_mem_map.2 fun q m => ⟨nofun, List.forall_mem_singleton.2 (drawn_new (e false) (w false).left (drew ▸ (ok.primed m).1 :))⟩,
      tailed_fair (last false) (w false).left (w false).apart (w false).hoped.1 (fun q u => by
        have := ok.small _ (List.mem_append_left _ (List.mem_append_left _ ((w false).z ▸ u :))); unfold flagId at this; omega)
        (fun _ => plan false ▸ plan_hoped.1) fun q m => (ok.primed m).imp (.inr <| drew ▸ ·) (made ▸ ·)⟩
theorem links_pass {S : Pair} {H : PairPlans} {J certs} {t t' : PairTails} (yes : H.passes S) (ok : H.hopeful S certs t) (same : t'.tails true = t.tails true)
    (sides : ∀ g, ((H.atLink S J).side S.atLink g).accepts (S.atLink.side g) ∧ ((H.atLink S J).side S.atLink g).tailed (S.atLink.side g) certs (t'.side g)) :
    (H.atLink S J).passes S.atLink ∧ (H.atLink S J).hopeful S.atLink certs t' :=
  let ⟨_, a, b⟩ := of_decide_eq_true yes
  ⟨decide_eq_true ⟨fun g => (sides g).1, (List.length_map _).trans a, b⟩, decide_eq_true ⟨fun g => (sides g).2, same ▸ (of_decide_eq_true ok).2⟩⟩
theorem side_at {S : Pair} {H : PairPlans} (g) : let U := S.side g; let J := H.side S g
    U.once.rules = [rule] → U.accepts → S.modulus = prime → U.offline true = U.offline false → L.Lies (U.offline false).moves (U.last false (U.offline false).moves) →
    L.once U H.spare (H.opens * H.serves) → ∀ x : Prover (L.onceRig U vow), (vow.add {}).sub (J.owed U false 0) → (∀ b, J.offline b = [(L.onceRig U vow).plan x.strategy.say]) ∧
      J.viewOnce = (L.onceRig U vow).view x.strategy.rule ([], []) ∧ J.slots = 2 ^ 45 ∧ J.size = 2 ^ 64 → ∀ certs tails, (∀ b, (tails b).getD 0 [] = []) →
    (J.accepts U ∧ J.tailed U certs tails) ∧ ∀ q ∈ J.viewOnce.answers, q.2.1 = KL.given → q.1 = givenAns := by
  intro U J one yes modulus same lies test x sub k certs tails none
  simp only [J, PairPlans.side, show (S.side g).once.rules.length = 1 from congrArg _ one, and_assoc]
  exact side_accepts one yes (by cases g <;> exact modulus) same lies (by cases g <;> exact test) x sub k.1 k.2.1 k.2.2.1 k.2.2.2 _ _ none
theorem scrolls_at {S : Pair} {plan link : Bool → Plan} {view seen : Bool → View} {promise v pin} {p : Bool → Plan} {R : Rig} : let one := (scrollOf [] · · ⟨[], []⟩)
    let X : Scrolls := ⟨one (plan false) (view false), one (plan true) (view true), scrollOf [promise] (p false) v pin R.hopes (p true), one (link false) (seen false), one (link true) (seen true), []⟩
    let H := X.plans S; let has (J : Plans) (p v) := (∀ b, J.offline b = [p]) ∧ J.viewOnce = v ∧ J.slots = 2 ^ 45 ∧ J.size = 2 ^ 64
    (∀ g, has (H.side S g) (plan g) (view g) ∧ has ((H.atLink S (X.links S)).side S.atLink g) (link g) (seen g) ∧
      ∀ b, (X.tails.side g b).getD 0 [] = [] ∧ (X.renewed.tails.side g b).getD 0 [] = []) ∧ (∀ b, H.online b = [p b] ∧ H.pin b = (pin, [])) ∧
    X.certs = [] ∧ X.tails.count = tailErr R.hopes ∧ X.renewed.tails.count = tailErr R.hopes ∧ [H.slots, H.size, H.guard.slots, H.guard.size] = [2 ^ 45, 2 ^ 64, 2 ^ 45, 2 ^ 64] ∧
    (Klp.Rooms.wide X).core S = X.core S := by
  have drafted {a p v k cfg h} b : ((scrollOf a p v k).at b).drafts.map (·.plan cfg h) = [p] := by cases b <;> exact congrArg ([Plan.mk · _ _]) (expand_acts ..)
  have three {f a b c d n} (x : f a = n) (y : f b ≤ n) (u : f d = n) (z : f c = n) : Scrolls.most f [(a, none), (b, some d), (c, none)] = n := by simp [Scrolls.most, KL.most, Tries.at, *]
  have two {f a b n} (x : f a = n) (z : f b = n) : Scrolls.most f [(a, none), (b, none)] = n := by simp [Scrolls.most, KL.most, Tries.at, *]
  intro one X H has
  have s₁ : H.slots = 2 ^ 45 ∧ H.size = 2 ^ 64 := ⟨three rfl le_rfl rfl rfl, three rfl le_rfl rfl rfl⟩
  have s₂ : H.guard.slots = 2 ^ 45 ∧ H.guard.size = 2 ^ 64 := ⟨two rfl rfl, two rfl rfl⟩
  refine ⟨fun g => ?_, fun b => by cases b <;> exact ⟨congrArg ([Plan.mk · _ _]) (expand_acts ..), rfl⟩,
    by simp [X, one, Scrolls.certs, scrollOf, Tries.at, hopes, Hope.tail], ?_, ?_, by rw [s₁.1, s₁.2, s₂.1, s₂.2], ?_⟩
  rotate_right
  · have : ((Klp.Rooms.wide X).core S).slots = H.slots ∧ ((Klp.Rooms.wide X).core S).size = H.size := by
      rw [s₁.1, s₁.2]; exact ⟨three rfl (by exact Nat.pow_le_pow_right two_pos (by decide)) rfl rfl, three rfl (by exact Nat.pow_le_pow_right two_pos (by decide)) rfl rfl⟩
    have k {online pin slots size} (a : online = H.online) (b : pin = H.pin) (c : slots = H.slots ∧ size = H.size) : { X.core S with online, pin, slots, size } = X.core S := by
      rw [a, b, c.1, c.2]; rfl
    exact k (funext fun b => by cases b <;> rfl) (funext fun b => by cases b <;> rfl) this
  · cases g
    exacts [⟨⟨(drafted ·), rfl, s₁⟩, ⟨(drafted ·), rfl, s₁⟩, fun b => by cases b <;> exact ⟨rfl, rfl⟩⟩, ⟨⟨(drafted ·), rfl, s₂⟩, ⟨(drafted ·), rfl, s₂⟩, fun b => by cases b <;> exact ⟨rfl, rfl⟩⟩]
  all_goals simp [X, one, PairTails.count, Tails.count, Scrolls.tails, Scrolls.renewed, PairTails.side, scrollOf, show tailErr [] = 0 from rfl]
/-- The provers of a key: by secret (true for the safeguard) the commit proof and the link, and the batch. -/
structure Provers (S : Pair) (first link : Bool → Listing) (batch : Listing) where
  (vows : Bool → Props) (vow mine : Props) (maskKen : List (ℕ × List ℕ)) (maskOf : (ℕ → ℕ → F) → Leaves F → List ℕ → F)
  once : ∀ g, Prover ((first g).onceRig (S.side g) (vows g))
  renew : ∀ g, Prover ((link g).onceRig (S.atLink.side g) (vows g))
  online : Prover (batch.batchRig S vow mine maskKen maskOf)
  (maskCheck : List Var × List KL.Term) (pin : Claim)
variable {S : Pair} {first link : Bool → Listing} {batch : Listing} (x : Provers S first link batch)
/-- **All plans.** -/
def Provers.scrolls : Scrolls :=
  ⟨(x.once false).scroll, (x.once true).scroll, x.online.scroll x.maskCheck x.pin, (x.renew false).scroll, (x.renew true).scroll, []⟩
theorem Provers.laid : type_of% (@scrolls_at S (x.once · |>.plan) (x.renew · |>.plan) (x.once · |>.view ([], [])) (x.renew · |>.view ([], []))
    (x.vow.add x.mine) (x.online.view x.maskCheck) x.pin x.online.try (batch.batchRig S x.vow x.mine x.maskKen x.maskOf)) :=
  @scrolls_at S (x.once · |>.plan) (x.renew · |>.plan) (x.once · |>.view ([], [])) (x.renew · |>.view ([], [])) _ _ _ _ _
/-- **The compiler accepts them**: what stands behind the doors of Klv.honest and Klv.honestLinks. -/
theorem Provers.accepted {rules : Bool → Props} (one : (∀ g, (S.side g).once.rules = [rules g]) ∧ S.batch.rules.length = 1) (yes : S.passes) (modulus : S.modulus = prime)
    (ruled : ∀ g, (x.vows g).sub (rules g)) (same : S.online true = S.online false ∧ ∀ g l, (S.side g).tie l true = (S.side g).tie l false)
    (lies : batch.Lies (S.online false) (S.final false) ∧ ∀ g, (first g).Lies ((S.side g).offline false).moves ((S.side g).last false ((S.side g).offline false).moves) ∧
      (link g).Lies ((S.side g).link false).moves ((S.atLink.side g).last false ((S.side g).link false).moves))
    (test : batch.batch S ∧ ∀ g, let served := Scrolls.opens S * x.scrolls.serves S
      (first g).once (S.side g) (x.scrolls.spare S) served ∧ (link g).once (S.atLink.side g) 0 served)
    (pinning : Pinning S x.maskCheck x.pin) (blind : ∀ i ∈ S.told :: S.index.made.map (·.1), (i < 2 ^ 44 ∨ i % 8 = 0) ∧ i ∉ x.maskKen.map (·.1)) :
    let X := x.scrolls; let H := X.plans S
    (H.passes S ∧ H.hopeful S X.certs X.tails ∧ H.shut S 3) ∧ (X.links S).passes S H ∧ (H.atLink S (X.links S)).hopeful S.atLink X.certs X.renewed.tails := by
  intro X H
  obtain ⟨k, k', -⟩ := x.laid
  have len g : (S.side g).once.rules.length = 1 := congrArg _ (one.1 g)
  have owed g : ((x.vows g).add {}).sub (((S.side g).once.rules.getD 0 {}).add {}) := by rw [one.1]; simpa [Props.add, Props.sub] using ruled g
  have a g := (side_at (H := H) g (one.1 g) ((of_decide_eq_true yes).1 g) modulus (same.2 g false) (lies.2 g).1 (test.2 g).1 (x.once g) (by cases g <;> exact owed _)
    (k g).1 X.certs _ fun b => ((k g).2.2 b).1).1
  have b g := side_at (H := H.atLink S (X.links S)) (rule := {}) g (by rw [S.side_atLink]; exact congrArg (List.map _) (one.1 g))
    ((of_decide_eq_true (Pair.atLink_passes yes fun g => by simp [one.1])).1 g) modulus (by rw [S.side_atLink]; exact same.2 g true)
    (by cases g <;> exact (lies.2 _).2) (test.2 g).2 (x.renew g) (.then (by
      have : ((x.vows g).add {}).sub (((List.range (S.side g).once.rules.length).map fun d => ((S.side g).once.rules.getD d {}).add {}).getD 0 {}) := by rw [len]; exact owed g
      cases g <;> exact this) Props.sub_add.2) (k g).2.1 X.certs _ fun b => ((k g).2.2 b).2
  obtain ⟨c₁, c₂, c₃⟩ := batch_passes (H := H) ⟨len false, one.2⟩ yes modulus same.1 lies.1 test.1 x.online (by
      refine .then ?_ Props.sub_add.2
      change Props.sub _ (((List.range S.batch.rules.length).map _).getD 0 _); rw [one.2]; exact Props.sub_add.1)
    (k' · |>.1) rfl (k false).1.2.2.1 (k false).1.2.2.2 (k' · |>.2) pinning (fun f m => le_foldr_max (List.mem_map_of_mem m)) blind rfl a
  have k := links_pass (t' := X.renewed.tails) c₁ c₂ rfl fun g => (b g).1
  exact ⟨⟨c₁, c₂, c₃⟩, decide_eq_true ⟨k.1, fun g => ⟨le_foldr_max (List.mem_map_of_mem (by cases g <;> simp)), by have := (b g).2; cases g <;> exact this⟩⟩, k.2⟩
end Readable.Direct
