-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The plans of a key whose texts have honest twins. -/
import Direct.HonestText
import Direct.VeilsKey
import Direct.HonestPinned
import Direct.HonestPlanMask
import Direct.Asides
import Direct.Counted
import Direct.Labels
import Prover.Offer
import KL.KlpRooms
noncomputable section
namespace Readable.Key
open KL KL.Klv Function Direct Rig
local notation "F" => ZMod prime
local notation "Values" => List ℕ → ZMod prime
theorem _root_.Readable.Program.Tidy.unkeyed {P : Program} {B} (t : P.Tidy B) : (∀ q ∈ P.data, q.1 ≠ indexErrors) ∧ ∀ q ∈ P.drawn, q.1 ≠ indexErrors :=
  have := (t.free (i := indexErrors) (by simp)).2
  ⟨fun _ m e => this (List.mem_append_right _ (e ▸ List.mem_map_of_mem m)), fun _ m e => this (List.mem_append_left _ (e ▸ List.mem_map_of_mem m))⟩
/-- Views answer once on the first table and once on its copy. -/
def Sparing (X : Scrolls) : Prop := ∀ t ∈ [X.model, X.guard, X.link, X.guardLink], let v := t.1.view
  (∀ f ∈ [KL.given, copy], v.points [] f = 2) ∧ ∀ q ∈ v.answers, q.2.1 = KL.given → q.1 = givenAns
/-- What the plans owe. -/
def Served (T : Papers) (X : Scrolls) : Prop := let S := T.pair; let P := X.plans S
  (honest T X ⟨[], [], []⟩ (2 ^ 51) ∧ honestLinks T X) ∧ (X.fills = [] ∧ (X.core S).fills S X.fills) ∧ (2 ^ 13 ≤ X.serves S ∧ 0 < X.spare S / Scrolls.reads S ∧ Sparing X) ∧
    [P.slots, P.size, P.guard.slots, P.guard.size] = [2 ^ 45, 2 ^ 64, 2 ^ 45, 2 ^ 64]
theorem Served.wide {T X} (h : Served T X) (e : (Klp.Rooms.wide X).core T.pair = X.core T.pair) : Served T (Klp.Rooms.wide X) := by
  have : (Klp.Rooms.wide X).online = X.online := funext₂ fun b d => by obtain ⟨_, _, ⟨_, _ | _⟩, _⟩ := X <;> cases b <;> rfl
  simp only [Served, honest, honestLinks, Scrolls.plans, e, this] at h ⊢
  obtain ⟨_, _, ⟨_, _ | _⟩, _⟩ := X <;> exact h
/-- The witness of a one-time proof, beside the secret. -/
abbrev offered (_ _ : Bool) := [Offer.array]
theorem offered_low : Low [Offer.array] := ⟨List.nodup_singleton _, List.forall_mem_singleton.2 (by decide : 2 ^ 24 + 14 < _)⟩
variable (K : Key) (N : Labels) (H : Hiding) (A : Asides)
def onceRig (g l : Bool) : Rig := let S := (K.papers N H A).pair
  (K.onceListing H offered l g).onceRig ((if l then S.atLink else S).side g) (A.once g).rule
/-- A mask reads the listed arrays, and the reader's own but for its bits. -/
def maskKen : List (ℕ × List ℕ) := K.batch.shapes ++ (K.slim N).part.own.filter (·.1 ≠ K.batch.told)
/-- The witness of a batch, the promises, and the readers' masks. -/
structure Promise where
  (wit reads owns : List (ℕ × List ℕ)) (vow mine : Props) (aim held : Leaves F → Prop) (maskOf : (ℕ → ℕ → F) → Leaves F → Values)
  (secret : Bool → Values → Prop) (Fits : (Bool → Array ℕ) → Prop)
variable (W : Promise)
def batchRig : Rig := (K.batch.listing H.batch W.wit).batchRig (K.papers N H A).pair W.vow W.mine (K.maskKen N) W.maskOf
structure Promise.Kept : Prop where
  wit : Low W.wit ∧ ∀ q ∈ W.wit, q.1 ∉ (K.slim N).pair.begin.ids
  once : ∀ g l, Vow (K.onceRig N H A g l) ((K.side g).program l) (A.once g).rule false (K.onceRig N H A g l).held (W.secret g <| · wts)
  batch : Vow (K.batchRig N H A W) K.batch W.vow false W.reads W.aim ∧ Vow (K.batchRig N H A W) K.batch W.mine true W.owns W.held
  laws : (∀ g, (K.side g).commit.dataLaw N.files ⊤ ∈ (A.once g).laws) ∧ K.batch.dataLaw N.files W.Fits ∈ A.batch.laws ∧ (K.batch.drawn = [] ∨ K.batch.drawnFact K.kinds ∈ A.granted)
/-- **What the pages prove** of the five programs. -/
structure Honest where
  (parameters : Option (Bool × Bool) → Parameters) (future : Option (Bool × Bool) → List ℕ → List ℕ)
  owns : (∀ q, (parameters (some q)).owns = 0) ∧ K.batch.own.map (·.id) = (List.range' 1 (parameters none).owns).map ownNumber
  once : ∀ g l, ((K.side g).program l).Voiced (K.onceGiven N (parameters (some (g, l))) (future (some (g, l))) g l)
    [(givenAns, .answers KL.given givenZ)] (fun _ w => W.secret g (w wts) ∧ clip ((K.slim N).pair.side g).shape (w wts) = w wts) ⊤ (K.onceRig N H A g l) (K.side g).start
  batch : K.batch.Voiced (K.batchGiven N (parameters none) (future none) W.Fits) []
    (batchWitness (K.batchRig N H A W) W.aim (K.papers N H A).pair) ((K.batchRig N H A W).whom W.held) (K.batchRig N H A W) K.start
/-- The plans have these promises and masks. -/
def Promise.Has {S first link batch} (x : Provers S first link batch) : Prop :=
  (x.vows = fun g => (A.once g).rule) ∧ x.vow = W.vow ∧ x.mine = W.mine ∧ x.maskKen = K.maskKen N ∧ x.maskOf = W.maskOf
/-- The steps are those of this text, with or without its circuit. -/
def _root_.Readable.Program.Spoken.Of {P X Q first wit whom} (z : Program.Spoken P X Q first wit whom) (y : Text) (choices : Choices) (role : Role) : Prop :=
  (z.choices = choices ∧ z.role = role) ∧ ⟨X.parameters, z.m >>= fun a => finish >>= fun y => pure (z.g a y)⟩ ∈ [y, y.direct]
/-- The messages are those of these steps, or of these steps under the prover's words. -/
def _root_.Readable.Program.Voiced.Of {P X first wit whom R B} (v : Program.Voiced P X first wit whom R B) (y : Text) (choices : Choices) (role : Role) : Prop := ∀ say, v.Named say →
  (∃ z : P.Spoken X R.P first wit whom, z.Of y choices role ∧ z.Named say) ∨ ∃ (Q : Program) (share words wit' whom' : _) (z : Q.Spoken (X.worded share) R.P first wit' whom') (h run : _),
    (P = Q.blinded ∧ y.run = run >>= Menu.blind ∧ z.Of { y with run } choices role) ∧ role.Words words ∧
    (∀ σ l, wit σ l → wit' (Function.update σ wordsNumber (words (l wts))) l) ∧ (z.at (Q.moves h)).NamedWith (words <| · wts) say
theorem _root_.Readable.Program.Spoken.Of.voiced {P X first wit whom B y c r} {R : Rig} {z : Program.Spoken P X R.P first wit whom} (h : z.Of y c r) : (z.voiced (B := B)).Of y c r :=
  fun _ n => .inl ⟨z, h, n⟩
variable {K N H A W} (c : K.Covered N H A) (yes : (K.papers N H A).pair.passes) (w : W.Kept K N H A) (z : K.Honest N H A W)
include c yes w
theorem once_prover (g l) : ∃ x : Prover (K.onceRig N H A g l), (z.once g l).By x := by
  obtain ⟨⟨-, plain, shown⟩, s, formed⟩ := c.once (wit := offered) g l offered_low
  obtain ⟨-, runs, cov, -⟩ := of_decide_eq_true (s.once (Nat.zero_le _) (Nat.zero_le _))
  obtain ⟨t, -, -, none, -⟩ := c.tidy.each g l; have k := (c.tidy.side g).link
  obtain ⟨b, apart⟩ := c.tidy.once_begins (N := N) (A := A) c.coded g l
  obtain ⟨ids, seen⟩ := once_ids (N := N) (A := A) c.coded g
  have linked := Pair.atLink_passes yes fun g => by cases g <;> exact Nat.one_pos
  have left : (K.onceRig N H A g l).start.left = trusting (K.onceSteps H g l) (K.onceGoal N A g l) ((K.side g).program l).checks := by cases g <;> cases l <;> rfl
  have ok : (K.onceRig N H A g l).Ok := onceRig_ok (by cases l; exacts [(of_decide_eq_true yes).1 g, (of_decide_eq_true linked).1 g]) (by cases g <;> cases l <;> rfl) left plain shown runs
  have same : (K.onceRig N H A g l).cfg = ((K.thin N A).pair.side g).cfg false ∧ (K.onceRig N H A g l).start.z = ((K.thin N A).pair.side g).start false ∧
    (K.onceRig N H A g l).start.facts = ((K.thin N A).pair.side g).told false := by cases g <;> cases l <;> exact ⟨rfl, rfl, rfl⟩
  have data : ((K.side g).program l).data ⊆ (K.side g).commit.data := by cases l; exacts [List.Subset.refl _, by erw [k.1]; nofun]
  have near x (m : x ∈ ((K.side g).program l).near) : x ∈ (K.side g).commit.near := by cases l; exacts [m, by erw [Program.near, k.2] at m; cases m]
  have near' x (m : x ∈ ((K.side g).program l).near) : ((K.thin N A).pair.side g).near false = some x := by
    have : (K.side g).commit.near.filter (·.2.exact) = some x := by rw [near x m]; exact if_pos (of_decide_eq_true (c.coded.side g _ (near x m)).1).1
    cases g <;> exact this
  have starts := once_starts (future := z.future (some (g, l))) ((c.tidy.apart c.coded).1 g) (z.owns.1 (g, l)) none data (fun i => by
    obtain ⟨y, e⟩ := Option.isSome_iff_exists.1 ((Option.isSome_map ..).trans i : ((K.side g).program l).near.isSome)
    exact (Option.any_eq_true ..).2 ⟨y, near y e, (of_decide_eq_true (c.coded.side g y (near y e)).1).1⟩) (w.laws.1 g)
  have test : (K.side g).hides := by have := of_decide_eq_true c.test; cases g; exacts [this.1, this.2.1]
  rw [← same.1, ← same.2.1] at b starts; rw [← same.2.1] at ids seen apart
  obtain ⟨T, named⟩ := (z.once g l).strategy ok (formed _) t (by simp only [Committed.start]; cases (K.side g).commit.index <;> simp only [Option.toList, List.map] <;> decide) b starts
    ⟨by cases l <;> cases e : (K.side g).commit.index <;> simp [onceGiven, Committed.start, Committed.program, e, k.2], (by decide : indexWord ∉ [1]),
      by simp only [onceGiven]; cases ((K.side g).program l).index <;> simp⟩ ⟨rfl, left, rfl⟩ nofun
    (List.forall_mem_cons.2 ⟨⟨(by decide : 1 < _), rfl⟩, List.forall_mem_singleton.2 ⟨(by decide : 6 < _), rfl⟩⟩)
    (List.forall_mem_singleton.2 ⟨_, .head _, _, .tail _ (.tail _ (.head _)), .tail _ (.head _), rfl⟩)
    ((of_decide_eq_true test).2 _ (by cases l <;> simp [Committed.program])) cov ⟨c.last.2 g l, by
      have := fun m => (List.forall_mem_map.2 (c.tidy.each g false).1.listed.2 wordsNumber m).1.not_gt (by decide)
      rw [ids]; cases (K.side g).commit.index <;> simpa [wordsNumber, Committed.program, -List.mem_map] using this, List.cons_subset.2 ⟨.head _, List.nil_subset _⟩, by simp [onceGiven],
      List.forall_mem_singleton.2 (by rintro _ (_ | ⟨_, _ | ⟨_, ⟨⟩⟩⟩) <;> exact (apply_ite How.shape ..).trans (ite_self _))⟩
  have base : (K.onceRig N H A g l).cfg.book.base = (K.side g).commit.data.map (·.1) := by cases g <;> cases l <;> exact List.map_map
  have fixed : (K.side g).commit.shapes ⊆ (K.onceRig N H A g l).start.z.fixed := by
    cases g <;> cases l <;> exact fun _ m => List.mem_append_left _ (List.mem_append_right _ m)
  have new : 2 ^ 24 + 14 ∉ [0, 1, 2, 3, 4, 5, 6, 7] ++ ((K.side g).commit.index.elim [] (fun _ => [indexZ, indexErrors, indexNought]) ++ (K.side g).commit.data.map (·.1)) := fun m =>
    (List.mem_append.1 (List.append_assoc .. ▸ m)).elim (by cases (K.side g).commit.index; exacts [by decide, by dsimp only [Option.elim]; decide])
      fun m => absurd (List.forall_mem_map.2 (c.tidy.each g false).1.listed.2 _ m).1 (by decide)
  rw [ids] at apart
  have off i (m : i ∈ [0, 1, 2, 3, 4, 5, 6, 7]) u := (List.nodup_append.1 apart).2.2 i m i u rfl
  have shape : ((K.slim N).pair.side g).shape = ((if l then (K.papers N H A).pair.atLink else (K.papers N H A).pair).side g).shape := by cases g <;> cases l <;> rfl
  refine ⟨⟨_, _, T, shape ▸ once_promised ok ⟨(by decide : [5, 2 ^ 24 + 14].Nodup), List.forall_mem_singleton.2 ⟨ids ▸ List.mem_append_left _ (by decide : 5 ∈ _), fun m => ?_⟩, List.forall_mem_singleton.2 (ids ▸ new),
    base ▸ ⟨List.map_subset _ data, fun m => off _ (by decide) (List.mem_append_right _ m)⟩⟩ (w.once g l) fun G _ σ ρ a => a.opened ok (z.once g l).plain (.head _)
      starts.law (.inl none) ?_ (fun x m => by erw [same.2.2]; rw [Programs.told, near' x m]; exact .head _) t.unkeyed⟩, rfl, named⟩
  · erw [List.append_nil, ok.play.1, seen] at m
    exact (List.mem_append.1 m).elim (by decide : 5 ∉ _) (off 5 (by decide))
  simp only [none, List.map_nil, List.append_nil, List.forall_mem_append, Program.shapes, List.forall_mem_map, Option.mem_toList]
  refine ⟨fun q m => ⟨fixed (List.mem_map_of_mem (data m)), ok.base (base ▸ List.mem_map_of_mem (data m))⟩, fun x m => ?_⟩
  erw [ok.play.1, same.2.1]; simp [Programs.start, Programs.lent, near' x m]
theorem batch_prover (starts : K.batch.Starts K.batch (K.batchGiven N (z.parameters none) (z.future none) W.Fits) (K.thin N A).pair.config (K.thin N A).pair.begin) :
    (K.batchRig N H A W).Ok ∧ (K.batchRig N H A W).Parted K.batch ∧
    ∃ x : Prover (K.batchRig N H A W), z.batch.By x := by
  obtain ⟨⟨-, plain, shown⟩, test, formed⟩ := c.batch w.wit.1
  obtain ⟨runs, cov, -⟩ := of_decide_eq_true test
  obtain ⟨b, apart⟩ := c.tidy.batch_begins (N := N) (A := A)
  obtain ⟨base, ids, seen, own⟩ := batch_ids (K := K) (N := N) (A := A)
  have ok : (K.batchRig N H A W).Ok := batchRig_ok yes rfl rfl plain shown runs
  obtain ⟨T, named⟩ := z.batch.strategy ok (formed ..) c.tidy.batch.1 (by simp only [Key.start]; cases K.batch.index <;> simp only [Option.toList, List.map] <;> decide) b starts
    ⟨by cases e : K.batch.index <;> simp [batchGiven, Key.start, e], (by decide : indexWord ∉ [1, 8]), by simp only [batchGiven]; cases K.batch.index <;> simp⟩ ⟨rfl, rfl, rfl⟩ (fun i m => by
      replace m : i ∈ K.batch.brought := own ▸ m
      rw [Program.brought, z.owns.2] at m
      rcases List.mem_cons.1 m with rfl | m; · exact ⟨0, Nat.zero_le _, rfl⟩
      obtain ⟨n, u, rfl⟩ := List.mem_map.1 m; exact ⟨n, Nat.le_of_lt_succ ((List.mem_range'_1.1 u).2.trans_eq (add_comm ..)), rfl⟩)
    (List.forall_mem_cons.2 ⟨⟨(by decide : 1 < _), rfl⟩, List.forall_mem_singleton.2 ⟨(by decide : 8 < _), rfl⟩⟩) nofun (of_decide_eq_true c.test).2.2 cov ⟨c.last.1, by
      have a := fun m => (List.forall_mem_map.2 c.tidy.batch.1.listed.2 wordsNumber m).1.not_gt (by decide)
      have b := fun m => (by unfold Numbered; decide : ¬Numbered wordsNumber) (List.forall_mem_map.2 (fun q m => (c.tidy.numbers.1 q m).1) _ m)
      have d := fun m => (c.tidy.owns wordsNumber m).1.not_gt (by decide)
      erw [ids]; cases K.batch.index <;> simpa [wordsNumber, Program.base, -List.mem_map] using ⟨b, a, d⟩, List.Subset.refl _, by simp [batchGiven], nofun⟩
  rw [ids, List.append_assoc] at apart
  have off i m u := (List.nodup_append.1 apart).2.2 i m i u rfl
  have held : ∀ i ∈ [5, 4, 12, 11], i ∈ (K.thin N A).pair.begin.ids ∧ i ∉ (K.thin N A).pair.begin.shown ++ (K.thin N A).pair.config.own := fun i m => by
    have := off i; rw [ids, seen, own, Program.brought]; simp only [List.mem_append, List.mem_cons, List.not_mem_nil] at m this ⊢
    clear * - m this; grind (splits := 40)
  have p : (K.batchRig N H A W).Parted K.batch := ⟨List.map_append ▸ List.nodup_append.2 ⟨(by decide : [5, 4, 12, 11].Nodup), w.wit.1.1, fun i m _ u e =>
      let ⟨q, v, e'⟩ := List.mem_map.1 u; w.wit.2 q v (e'.trans e.symm ▸ (held i m).1 :)⟩, fun q m => held _ (List.mem_map_of_mem (f := (·.1)) m), w.wit.2,
    by erw [base]; exact ⟨fun _ m => List.mem_append_right _ (List.mem_append_right _ m), fun m => off _ (by decide) (List.mem_append_left _ m)⟩⟩
  refine ⟨ok, p, ⟨_, _, T, batch_promised yes ok p w.batch.1 w.batch.2 (fun G _ σ ρ a => a.opened ok z.batch.plain (.head _) starts.law
    (w.laws.2.2.imp_right (List.mem_append_right _ <| List.mem_append_right _ ·)) (fun q m => ?_)
      (fun x m => List.mem_append_right _ (List.mem_append_left _ (by rw [show _ = some x from m]; simp [keyFacts]))) c.tidy.batch.1.unkeyed)
      fun q m => (List.mem_append.1 m).imp (fun m => by simpa [Program.shapes] using List.mem_map_of_mem (f := (·.1)) m) fun m => ?_⟩, rfl, named⟩
  · have : q ∈ (K.thin N A).part.data := by simp only [thin, papersBy]; clear * - m; revert m; cases K.batch.near <;> simp +contextual [or_imp, -List.mem_map]
    exact ⟨List.mem_append_right _ (List.mem_append_left _ (List.mem_append_right _ this)), ok.base (List.mem_map_of_mem this)⟩
  · have m := List.mem_map_of_mem (f := (·.1)) (List.mem_of_mem_filter m)
    exact ⟨.tail _ m, fun x => off 7 (by decide) (List.mem_append_right _ (by erw [List.map_map, x] at m; exact m))⟩
/-- **The plans pass**, and their messages are those that the hints name. -/
theorem planned (indexed : K.batch.index.isSome) (some : K.strings ≠ []) (drawn : K.batch.drawnFact K.kinds ∈ A.granted) (budget : K.Budgeted H) (door : (∀ g, (A.once g).door = .opened) ∧ A.batch.door = .opened) (pins : K.batch.Pins ∧ K.verdicts ≤ 2 ^ 127)
    (free : ∀ i ∈ K.batch.drawn.map (·.1), i ∉ A.batch.rule.ids) : let S := (K.papers N H A).pair
    ∃ x : Provers S (K.onceListing H offered false) (K.onceListing H offered true) (K.batch.listing H.batch W.wit), W.Has K N A x ∧
      (∀ X ∈ [x.scrolls, Klp.Rooms.wide x.scrolls], Served (K.papers N H A) X ∧
        (X.core S).promised = [W.vow.add W.mine] ∧ (X.core S).promisedOnce = [] ∧ (X.core S).guard.promisedOnce = []) ∧
      (∀ g, (z.once g false).By (x.once g) ∧ (z.once g true).By (x.renew g)) ∧ z.batch.By x.online := by
  intro S
  choose once named using once_prover c yes w z
  obtain ⟨ok, p, online, said⟩ := batch_prover c yes w z (batch_starts (c.tidy.apart c.coded).2 z.owns.2 w.laws.2.1 drawn indexed)
  obtain ⟨base, ids, -, own⟩ := batch_ids (K := K) (N := N) (A := A)
  obtain ⟨b, apart⟩ := c.tidy.batch_begins (N := N) (A := A)
  obtain ⟨maskCheck, pin, m₁, m₂⟩ := Fastened.asked (told := K.batch.told) ok.final.1 (by erw [own, trusting_checks ok.plain b.now.2 ok.ran]; exact pins.1.1)
  let x : Provers S _ _ _ := ⟨fun g => (A.once g).rule, W.vow, W.mine, K.maskKen N, W.maskOf, (once · false), (once · true), online, maskCheck, pin⟩
  obtain ⟨lies, test⟩ := veiled c (wit := offered) ⟨fun _ _ => offered_low, w.wit.1⟩
  obtain ⟨e, u⟩ := Option.isSome_iff_exists.1 indexed
  have numbers := List.forall_mem_map.2 fun q m => (c.tidy.numbers.1 q m).1
  simp only [ids, u, Option.elim, Program.base, List.nodup_append, List.mem_append] at apart
  have apart' i (m : i ∈ keyLeaves ∨ i ∈ K.batch.drawn.map (·.1)) : i ∈ (K.batchRig N H A W).cfg.book.base ∧ i ∉ K.batch.data.map (·.1) ∧ i ∉ K.batch.own.map (·.id) := by
    erw [base]; have := apart.1.2.1.2.2 i; have := apart.1.2.1.2.1.2.2 i; have := apart.2.2 i
    simp only [u, Option.elim, Program.base, List.mem_append, List.mem_cons, List.not_mem_nil] at *; grind
  have blind {V mine R aim} (v : Vow (K.batchRig N H A W) K.batch V mine R aim) i (m : i ∈ keyLeaves ∨ i ∈ K.batch.drawn.map (·.1)) (n : i ∈ V.ids) : False := by
    obtain ⟨q, k, rfl⟩ := List.mem_map.1 (v.form.2.2 n); obtain ⟨a, b, -⟩ := apart' _ m; have old := ok.tidy.base _ (.tail _ (.tail _ a))
    rcases v.lies q k with ⟨y, -⟩ | y | y | ⟨-, y, -⟩
    exacts [(p.held q y).2 (List.mem_append_left _ (ok.base a)), p.wit q y old.1, b y, old.2 y]
  have vows i m (n : i ∈ (W.vow.add W.mine).ids) := (Props.ids_add.1 n).elim (blind w.batch.1 i m) (blind w.batch.2 i m)
  obtain ⟨a₁, a₂⟩ := x.accepted (rules := fun g => (A.once g).rule) ⟨fun g => by cases g <;> rfl, rfl⟩ yes rfl (fun _ => ⟨List.Subset.refl _, List.Subset.refl _⟩)
    ⟨rfl, fun g l => by cases g <;> cases l <;> rfl⟩ lies (test x).1 ⟨by erw [show S.maskShape = [] from congrArg tops pins.1.2.1]; exact m₁, pins.2, by erw [List.map_map]; exact pins.1.2.2, m₂⟩ fun i m => by
      have ken : i ∈ (K.maskKen N).map (·.1) → i ∈ K.batch.data.map (·.1) ∨ i ∈ K.batch.own.map (·.id) ∧ i ≠ K.batch.told := by
        simp only [maskKen, Program.shapes, slim, papersBy, List.map_append, List.mem_append, List.mem_map, List.mem_filter]; grind
      rcases List.mem_cons.1 m with rfl | m
      · have := c.tidy.owns _ pins.1.2.2
        exact ⟨.inl (this.2.trans (by norm_num)), fun n => (ken n).elim (fun y => apart.2.2 _ (.inr (.inr (.inr y))) _ pins.1.2.2 rfl) (·.2 rfl)⟩
      · have := numbers i m; have k := apart' i (.inr m)
        exact ⟨by unfold Numbered at this; omega, fun n => (ken n).elim k.2.1 (k.2.2 ·.1)⟩
  obtain ⟨-, n₁, n₂, n₃, n₄, n₅, n₆, n₇⟩ := budget.numbers (N := N) door
  obtain ⟨n₁, n₈, n₉⟩ := n₁ _ (.tail _ (.head _)); have room := (n₅ _ (test x).2).imp_left (if_neg some).ge.trans
  have o : (K.papers N H A).part.door.lets True := show A.batch.door.lets _ from door.2 ▸ Door.opened_lets.2 trivial
  obtain ⟨-, -, none, few, few', tape, wide⟩ := x.laid
  have spare g l := let s := (c.once (wit := offered) g l offered_low).2.1
    And.intro (s.points (first := [])) (List.forall_mem_cons.2 ⟨fun _ => rfl, fun q m e => absurd e (s.tied.1 q m).1⟩ : ∀ q ∈ (givenAns, KL.given, givenZ) :: _, q.2.1 = KL.given → q.1 = givenAns)
  have served : Served (K.papers N H A) x.scrolls :=
    ⟨⟨honest_open o none a₁ (decide_eq_true (List.forall_mem_singleton.2 (decide_eq_true fun i n m => vows i (.inl m) ((Props.ids_add.1 n).resolve_right nofun))))
        ⟨by simp [papers, thin, papersBy, Papers.pair, Papers.programs, indexed], room.1.trans' (by norm_num), n₁, n₈⟩
        ⟨⟨n₂.1, fun b => ⟨(n₆ b).1, fun g => ((n₆ b).2 g).1⟩⟩, few.trans_le (hopes_rare ok.late.1), n₇, n₃.1, n₂.2, n₃.2, n₉⟩,
      Bool.and_eq_true_iff.2 ⟨Door.or_iff.2 (.inl ⟨o, a₂⟩), decide_eq_true ⟨fun b g => ((n₆ b).2 g).2, few'.trans_le (hopes_rare ok.late.1), n₄⟩⟩⟩,
    ⟨rfl, decide_eq_true ⟨fun _ _ => rfl, fun i m => ⟨fun d lt n => by
        cases Nat.lt_one_iff.1 lt; exact (Props.ids_add.1 n).elim (free i m) (vows i (.inr m)), fun d lt n => by
        cases Nat.lt_one_iff.1 lt
        have : i ∈ (A.once true).rule.ids := Props.ids_sub (P := ⟨_, _⟩) ⟨List.filter_subset_self _, List.Subset.refl _⟩ ((Props.ids_add.1 n).resolve_right nofun)
        cases List.mem_singleton.1 ((w.once true false).form.2.2 this); exact absurd (numbers _ m) (by decide : ¬Numbered 5)⟩⟩⟩, ⟨room.1, room.2, by
      rintro _ (_ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, ⟨⟩⟩⟩⟩⟩); exacts [spare false false, spare true false, spare false true, spare true true]⟩, tape⟩
  exact ⟨x, ⟨rfl, rfl, rfl, rfl, rfl⟩, List.forall_mem_cons.2 ⟨⟨served, rfl, rfl, rfl⟩, List.forall_mem_singleton.2 ⟨served.wide wide, rfl, rfl, rfl⟩⟩, fun g => ⟨named g false, named g true⟩, said⟩
variable (K N H A) in
/-- The plans are those of the text's provers. -/
def Lends (X : Scrolls) : Prop := ∃ (W : Promise) (batch : _), W.Kept K N H A ∧ Nonempty (K.Honest N H A W) ∧
  ∃ x : Provers (K.papers N H A).pair (K.onceListing H offered false) (K.onceListing H offered true) batch, (x.vows = fun g => (A.once g).rule) ∧ x.scrolls = X
end Readable.Key
