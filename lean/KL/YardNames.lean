-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/YardNames.lean: names that swap first states by a list of statements; statements of copies differ and miss a table; draws that are made late or early. After KL/KeysVeil and KeysGuess. -/
import KL.AfterTop
import KL.KeysPair
set_option autoImplicit false
set_option linter.ambiguousOpen false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
open scoped ENNReal Classical
namespace FlashProve.Compiler.Keys
open VerifiableInference Prob Ride Counted Star Kits Function
open Star.At (table size Chance Seldom Thread strand seen)
open RandomizedOracleAlgorithm (each)
open HashCore (bitsOfBytes)
open HashCore.ZK (lrun askL Ans)
local notation "RA" => RandomizedOracleAlgorithm
variable {α X : Type} {h : Hash}
section
variable {n : ℕ} (S : Fin n × Bool → Bytes)
/-- Statements of copies and of the empty ones beside them. -/
def Apart : Prop := (∀ p, (S p).length = 96) ∧ Injective S
def Pair (y y' : BitString) : Prop := ∃ e c u, List.length u = 66 ∧ y = first (c ++ u ++ S (e, false)) ∧ y' = first (c ++ S (e, false) ++ u ++ S (e, true))
def swapped (y : BitString) : BitString := if c : Apart S ∧ ∃ y', Pair S y y' ∨ Pair S y' y then c.2.choose else y
variable {S}
theorem swapped_eq (k : Apart S) {y y'} (p : Pair S y y' ∨ Pair S y' y) : swapped S y = y' := by
  have c : Apart S ∧ ∃ y', Pair S y y' ∨ Pair S y' y := ⟨k, _, p⟩
  have last {a b p q} (e : first (a ++ S p) = first (b ++ S q)) : a = b ∧ p = q := (List.append_inj' (first_inj e) ((k.1 p).trans (k.1 q).symm)).imp_right (k.2 ·)
  rw [swapped, dif_pos c]; have := c.2.choose_spec; generalize c.2.choose = z at this
  obtain ⟨e, a, u, l, rfl, rfl⟩ | ⟨e, a, u, l, rfl, rfl⟩ := p <;> obtain ⟨e', a', u', l', v, rfl⟩ | ⟨e', a', u', l', rfl, v⟩ := this <;> obtain ⟨w, ⟨⟩⟩ := last v <;> obtain ⟨s, rfl⟩ := List.append_inj' w (l.trans l'.symm)
  exacts [by rw [List.append_cancel_right w], by rw [List.append_cancel_right (List.append_cancel_right w)]]
theorem swapped_or (y) : swapped S y = y ∨ Apart S ∧ (Pair S y (swapped S y) ∨ Pair S (swapped S y) y) := by
  unfold swapped; split <;> rename_i c; exacts [.inr ⟨c.1, c.2.choose_spec⟩, .inl rfl]
theorem swapped_back : Involutive (swapped S) := fun y => (swapped_or y).elim (fun e => by rw [e, e]) fun k => swapped_eq k.1 k.2.symm
theorem swapped_ends {y} (ne : swapped S y ≠ y) : (∃ a p, y = first (a ++ S p)) ∧ ∃ a p, swapped S y = first (a ++ S p) := by
  obtain ⟨-, ⟨_, _, _, -, a, b⟩ | ⟨_, _, _, -, b, a⟩⟩ := (swapped_or y).resolve_left ne <;> exact ⟨⟨_, _, a⟩, _, _, b⟩
theorem swapped_renames : Renames First (swapped S) := ⟨swapped_back.injective, fun y n => by_contra fun ne => let ⟨_, _, e⟩ := (swapped_ends ne).1; n ⟨_, e⟩, fun y f => by
  by_cases e : swapped S y = y; exacts [e.symm ▸ f, let ⟨_, _, e⟩ := (swapped_ends e).2; ⟨_, e⟩]⟩
theorem swapped_hits (k : Apart S) (e M) : Hits (swapped S) true M (S (e, false)) (S (e, true)) := fun cfg u l => swapped_eq k (.inl ⟨e, cfg ++ M, u, l, rfl, by simp⟩)
def Closes (d : Digest) (y : BitString) : Prop := ∃ a, y = first (a ++ digestBytes d)
variable [At.Given]
variable (S) in
/-- They are apart, and end in digests that no first state of the table ends in. -/
def Clean : Prop := Apart S ∧ ∀ p, ∃ a d, S p = a ++ digestBytes d ∧ d ∉ seen Closes
theorem Clean.table (k : Clean S) (y) : table (swapped S y) = table y := by
  by_cases e : swapped S y = y; · rw [e]
  have off {y} : (∃ a p, y = first (a ++ S p)) → At.table y = none := fun ⟨a, p, e⟩ => let ⟨b, d, u, v⟩ := k.2 p; by_contra fun m => v (At.mem_seen (R := Closes) (fun _ _ _ ⟨_, a⟩ ⟨_, b⟩ =>
    digestBytes_injective (List.append_inj' (first_inj (a.symm.trans b)) (by simp [length_digestBytes])).2) ⟨a ++ b, by rw [e, u, List.append_assoc]⟩ m)
  rw [off (swapped_ends e).1, off (swapped_ends e).2]
end
theorem picked_from {F} {ι : X → BitString → BitString} (k : ∀ v, Renames F (ι v)) (a : X → RA α) : ∀ (d : RA X) (T : Ans), (∀ h : Hash, (∀ y z, T y = some z → h y = z) → Avoids h (¬F ·) d) → (∀ v y, F y → T (ι v y) = T y) →
    lrun (d.bind fun v => through (ι v) (a v)) T = lrun (d.bind a) T
  | .done v, T, _, n => (through_law (k v).one _ T).trans (congrArg _ (funext fun y => by by_cases f : F y; exacts [n v y f, by rw [(k v).off y f]]))
  | .sample _ next, T, u, n => congrArg (PMF.bind _) (funext fun i => picked_from k a (next i) T (fun h e => u h e i) n)
  | .query y next, T, u, n => by
    have off : ¬F y := (u (fun y => (T y).getD default) fun _ _ e => by rw [e]; rfl).1
    simp only [RandomizedOracleAlgorithm.bind, lrun, askL]
    cases t : T y; swap; · simp only [PMF.pure_bind]; exact picked_from k a (next _) T (fun h e => e _ _ t ▸ (u h e).2) n
    simp only [PMF.bind_map]
    refine congrArg _ (funext fun d => picked_from k a (next d) _ (fun h e => ?_) fun v z f => by
      simp [show z ≠ y from fun e => off (e ▸ f), show ι v z ≠ y from fun e => off (e ▸ (k v).keeps z f), n v z f])
    exact e y d (update_self ..) ▸ (u h fun x z m => e x z ((update_of_ne (by rintro rfl; cases t.symm.trans m) ..).trans m)).2
section
variable [At.Given]
/-- **Names that are picked after a first step and leave the table as it is** don't change the law, but for bad picks. -/
theorem pickedAt {F} {ι : X → BitString → BitString} (k : ∀ v, Renames F (ι v)) {d : RA X} (blind : ∀ h, Avoids h (¬F ·) d) {Fine : X → Prop} (fix : ∀ v, Fine v → ∀ y, table (ι v y) = table y) {a b : X → RA α}
    (same : ∀ h, ∀ v ∈ (d.run h).support, Fine v → (b v).run h = (a v).run fun y => h (ι v y)) (E) :
    Chance (d.bind a) E ≤ Chance (d.bind b) E + Chance d {v | ¬Fine v} ∧ Chance (d.bind b) E ≤ Chance (d.bind a) E + Chance d {v | ¬Fine v} := by
  let κ v := if Fine v then ι v else id
  have e : Chance (d.bind a) E = Chance (d.bind fun v => through (κ v) (a v)) E := by
    rw [At.prob_eq_lrun, At.prob_eq_lrun, picked_from (F := F) (fun v => by unfold κ; split; exacts [k v, ⟨fun _ _ => id, fun _ _ => rfl, fun _ => id⟩]) a d _ (fun h _ => blind h) fun v y _ => by unfold κ; split; exacts [fix v ‹_› y, rfl]]
  have one {x y : X → RA α} (u : ∀ h, ∀ v ∈ (d.run h).support, Fine v → (x v).run h = (y v).run h) : Chance (d.bind x) E ≤ Chance (d.bind y) E + Chance d {v | ¬Fine v} := At.prob_add _ _ fun h => by
    rw [Ride.run_bind, Ride.run_bind, event_bind, event_bind, event_eq (d.run h), ← expect_add]
    refine expect_mono_support _ fun v m => ?_
    by_cases c : Fine v; exacts [le_add_right (by rw [u h v m c]), (event_le_one ..).trans (by simp [c])]
  have u h v (m : v ∈ (d.run h).support) (c : Fine v) : (b v).run h = (through (κ v) (a v)).run h := by rw [same h v m c, through_run]; simp only [κ, if_pos c]
  rw [e]; exact ⟨one fun h v m c => (u h v m c).symm, one u⟩
theorem new_rare {ok} {a : RA α} {q} (few : a.QueryBound q) (off : ∀ h, Avoids h ok a) (y y' : α → BitString) (Z : List Digest) :
    Chance (a.bind fun w => .query (y' w) fun d' => .query (y w) fun d => .done (¬ok (y w) ∧ table (y w) = none ∧ y w ≠ y' w ∧ d ∈ d' :: Z)) {p | p} ≤ (Z.length + 1 : ℕ) * (1 / 2 ^ 256) := by
  let pre : RA (α × Digest) := a.bind fun w => .query (y' w) fun d => .done (w, d)
  refine le_trans (At.prob_mono (b := (logged pre (At.Given.list.map Prod.fst)).bind fun r => .query (y r.1.1) fun d => .done (y r.1.1 ∉ r.2 ∧ d ∈ r.1.2 :: Z)) (F := {p | p}) fun h => ?_) ?_
  · rw [logged_bind, Ride.assoc, Ride.run_bind, Ride.run_bind, ← logged_run a (At.Given.list.map Prod.fst), PMF.bind_map, event_bind, event_bind]
    refine expect_mono_support _ fun r m => ?_
    simp only [comp_apply, logged, RandomizedOracleAlgorithm.bind, RandomizedOracleAlgorithm.run, Twin.event_pure]
    split; swap; · exact zero_le
    obtain ⟨no, new, ne, hit⟩ := ‹_ ∈ _›
    exact (if_pos ⟨fun c => (List.mem_cons.1 c).elim ne fun c => ((logged_in (off h) m).2.2 _ c).elim (At.held.2 · new) no, hit⟩).ge
  rw [At.prob_eq_lrun]
  refine after (fun r T w _ => ?_) _ _ _ (q + 1) (ManyProofsKit.qb_bind few fun _ _ => trivial) At.within le_rfl
  by_cases c : y r.1.1 ∈ r.2
  · exact event_none fun b m => let ⟨_, _, m⟩ := (PMF.mem_support_bind_iff ..).1 m; by cases (PMF.mem_support_pure_iff ..).1 m; exact fun k => k.1 c
  rw [fresh w c]
  exact (event_map' _ _ _).trans_le ((event_mono _ fun d _ m => by exact ⟨d, m.2, rfl⟩).trans (some_of (Fits := fun y => {d | y = d}) (fun y => one_digest fun _ u _ v => u.symm.trans v) (r.1.2 :: Z)))
variable {Report Tail : Type} [Fintype Tail] [Nonempty Tail] {K : Kits Report Tail} {bounds sizes moves once asks} (good : K.Good bounds sizes moves once asks) (x : K.Secrets)
omit [At.Given] in
theorem master_still (n) : (master Tail n).QueryBound 0 := ManyProofsKit.qb_bind (n := 0) (m := 0) (fun _ => trivial) fun _ => ManyProofsKit.qb_bind (n := 0) (Twin2.drawList_quiet ..) fun _ _ => trivial
omit [At.Given] in
def kitsBegun : RA (∀ e, (K.life e).Begun) := K.masters.bind fun μ => each fun e => (K.life e).begin (x e) (μ ∘ K.of e)
/-- The input whose answer ends a copy's statement. -/
def naming (y : ∀ e, (K.life e).Begun) (p : Fin K.n × Bool) : BitString := bitsOfBytes (tagged 9 ((bif p.2 then (y p.1).2.2.2 else (y p.1).2.2.1).namesFile 1))
include good
/-- **The statements of all copies end in different digests, none in the list.** -/
theorem namings_apart (Z : List Digest) (short : Z.length ≤ size) {b : RA α} {E} (k : ∀ h, eventProbability (b.run h) E ≤ eventProbability ((kitsBegun x).run h) {y | ¬(Injective (h ∘ naming y) ∧ ∀ p, h (naming y p) ∉ Z)}) :
    Chance b E ≤ (K.n * 2 * (K.n * 2) * (2 * strand once size) : ℕ) * (1 / 2 ^ 256) := by
  let root h (r : K.Own) (p : Fin K.n × Bool) := (((K.life p.1).copied p.2 (x p.1) (r p.1) (K.strings h p.1)).evaluate h).1.root
  let own := each fun e => (K.life e).honest.sample
  have quiet : own.QueryBound 0 := qb_each (c := 0) fun e => (Life.quiet (good.life e)).1
  let draw := K.masters.bind fun μ => own.bind fun r => .done (μ, r)
  have still : draw.QueryBound 0 := ManyProofsKit.qb_bind (n := 0) (m := 0) (qb_each (c := 0) fun _ => master_still _) fun _ => qb_done quiet _
  let made h (ω : (Fin K.k → Master Tail) × K.Own) e : (K.life e).Begun := (ω.2 e, ((K.life e).made (x e) (ω.1 ∘ K.of e) (ω.2 e)).evaluate h)
  have law h : (kitsBegun x).run h = (lawOf draw).map (made h) := by
    rw [lawOf, run_quiet _ h _ still]; simp only [kitsBegun, draw, Ride.run_bind, PMF.map_bind, RandomizedOracleAlgorithm.run, PMF.pure_map]
    exact congrArg _ (funext fun μ => each_map (h := h) (f := fun e => (K.life e).honest.sample) (fun e r => (r, ((K.life e).made (x e) (μ ∘ K.of e) r).evaluate h)) fun e => (Ride.run_bind ..).trans (congrArg _ (funext fun _ => step_map ..)))
  have named h ω p : ∃ v, naming (made h ω) p = bitsOfBytes (tagged 9 (littleEndian 4 1 ++ root h ω.2 p ++ v)) := by
    obtain ⟨e, c⟩ := p
    have one : ((K.life e).part c).copies = 1 := (plain good (e, c)).1.2.2.2
    cases c <;> simp only [naming, made, root, Life.made, Life.copied, cond, Committed.release, one, List.range_one, List.mapM_cons, List.mapM_nil, evaluate_bind, evaluate_pure, levels_one, neighbours, List.append_nil] <;> exact ⟨_, rfl⟩
  have long (p : Fin K.n × Bool) := ((good.life p.1).long p.2 (x _) (Classical.arbitrary _) (K.life _).any.1.1 [] ⟨default, default, default⟩).2.2
  have back h r p : digestBytes (digestIn (root h r p) 0) = root h r p := by simp only [root, Life.copied, evaluate_bind, evaluate_pure]; exact At.root_digest (long p) ..
  let Holds (d : Digest) y := ∃ v, y = bitsOfBytes (tagged 9 (littleEndian 4 1 ++ digestBytes d ++ v))
  have holds a b y : Holds a y → Holds b y → a = b := fun ⟨_, u⟩ ⟨_, v⟩ => digestBytes_injective (List.append_cancel_left (List.append_inj (hashInput_inj (by decide) (by decide) (u.symm.trans v)).2 (by simp [length_digestBytes])).1)
  have roots (i : (Fin K.n × Bool) × Fin K.n × Bool) : Seldom (lawOf draw) (fun h => {ω | i.2 ≠ i.1 ∧ digestIn (root h ω.2 i.1) 0 ∈ digestIn (root h ω.2 i.2) 0 :: seen Holds}) (strand once size * (1 / 2 ^ 256)) := by
    obtain ⟨⟨e, c⟩, e', c'⟩ := i
    refine At.thread_rare still (set := fun ω s => (ω.1, update ω.2 e ((ω.2 e).1, update (ω.2 e).2 (bif c then 5 else 1, 1, 0) s))) ?_ (fun ω => do
        let s ← drawString (K.life e).pieces; let y ← At.spine (K.at' (e, c)).copy.2 ((K.life e).copy c (x e) (ω.2 e).1 s) fun place => half c (ω.2 e).2 (1, 1, place)
        pure (y, digestIn (← (K.life e').copied c' (x e') (ω.2 e') (← drawString (K.life e').pieces)).1.root 0 :: seen Holds))
      (fun ω => step (At.few_string good _) (fun _ _ => step (At.spine_facts (h := fun _ => default) (long (e, c)) ..).1 (fun _ a => step (At.few_string good _) (fun _ _ => step (Life.few_copied (good.life _) ..) (fun _ _ =>
        done ⟨a.mono, by simp [seen]⟩) (by omega)) (by omega)) (by omega)) (by omega)) fun h ω _ s _ ⟨ne, m⟩ => ?_
    · have two := (good.life e).within.two
      simp only [draw, lawOf, Ride.run_bind, RandomizedOracleAlgorithm.run, PMF.bind_bind, PMF.pure_bind]
      refine congrArg _ (funext fun μ => ?_)
      conv_lhs => rw [At.each_anew (f := fun e => (K.life e).honest.sample) e (At.salt_anew _ (i := (bif c then 5 else 1, 1, 0)) (mem_indices (by cases c <;> decide) two.1 (by omega))), PMF.bind_bind]
      exact congrArg _ (funext fun r => PMF.bind_map ..)
    have other : root h (update ω.2 e ((ω.2 e).1, update (ω.2 e).2 (bif c then 5 else 1, 1, 0) s)) (e', c') = root h ω.2 (e', c') := by
      by_cases k : e' = e; swap; · simp only [root, update_of_ne k]
      subst k; simp only [root, Life.copied, update_self, congrFun (At.half_update c c' _ s), if_neg fun k : c' = c => ne (k ▸ rfl)]
    rw [other] at m
    simp only [evaluate_bind, evaluate_pure]
    refine Eq.mp (congrArg (· ∈ _) ?_) m
    simp only [root, Life.copied, update_self, congrFun (At.half_update c c _ s), if_true, evaluate_bind, evaluate_pure]
    erw [(At.spine_facts (long (e, c)) ..).2]
    exact Twin2.Seals.digestIn_digestBytes _
  have news (i : (Fin K.n × Bool) × Fin K.n × Bool) : Seldom (lawOf draw) (fun h => {ω | let y := naming (made h ω); table (y i.1) = none ∧ y i.1 ≠ y i.2 ∧ h (y i.1) ∈ h (y i.2) :: Z}) (strand once size * (1 / 2 ^ 256)) := by
    refine .of ((new_rare (ok := (¬HasUse [9] ·)) (a := kitsBegun x) (ManyProofsKit.qb_bind (m := 0) (qb_each (c := 0) fun _ => master_still _) fun _ => qb_each fun e => Life.begin_asks (good.life e) ..)
      (fun h => (Avoids.quiet (qb_each (c := 0) fun _ => master_still _)).bind fun μ _ => .each fun e => (Avoids.quiet (Life.quiet (good.life e)).1).bind fun r _ => (Avoids.step ?_).map _)
      (naming · i.1) (naming · i.2) Z).trans (mul_le_mul_left (Nat.cast_le.2 (by unfold strand; omega)) _)) fun h => ?_
    · have one c s σ : Only h (¬HasUse [9] ·) ((filled ((K.life e).part c)).salted.release s (((K.life e).prover c (x e) ((μ ∘ K.of e) c).1 r.1 s).salted σ)) :=
        bare.1.release (part := (filled ((K.life e).part c)).salted) _ _ (plain good (e, c)).1 (fun _ _ second => (Aside.salted default ((((good.life e).neat ..).choose_spec.2 _).2 second).2.1).2.salted _) (bare (h := h)).2
      exact (only_mapM fun _ _ => only_hash fun ⟨_, m, _, e⟩ => by cases List.mem_singleton.1 m; exact absurd (hashInput_inj (by decide) (by decide) e).1 (by decide)).bind ((one _ _ _).bind ((one _ _ _).bind (only_pure _)))
    rw [Ride.run_bind, law, PMF.bind_map]
    exact le_of_le_of_eq (event_mono _ fun ω _ m => by exact ⟨not_not.2 ⟨9, .head _, _, rfl⟩, m⟩) (event_map' _ (fun ω => let y := naming (made h ω); ¬¬HasUse [9] (y i.1) ∧ table (y i.1) = none ∧ y i.1 ≠ y i.2 ∧ h (y i.1) ∈ h (y i.2) :: Z) {p | p}).symm
  refine ((Seldom.some fun i => (roots i).or (news i)).chance fun h => (k h).trans ?_).trans_eq (by simp; ring)
  rw [law, event_map']
  refine event_mono _ fun ω _ m => ?_
  have key p q (ne : q ≠ p) (hit : h (naming (made h ω) p) ∈ h (naming (made h ω) q) :: Z) : (q ≠ p ∧ digestIn (root h ω.2 p) 0 ∈ digestIn (root h ω.2 q) 0 :: seen Holds) ∨
      table (naming (made h ω) p) = none ∧ naming (made h ω) p ≠ naming (made h ω) q ∧ h (naming (made h ω) p) ∈ h (naming (made h ω) q) :: Z := by
    have has p : Holds (digestIn (root h ω.2 p) 0) (naming (made h ω) p) := by simpa only [Holds, back] using named h ω p
    by_cases t : table (naming (made h ω) p) = none; swap; · exact .inl ⟨ne, .tail _ (At.mem_seen holds (has p) t)⟩
    by_cases e : naming (made h ω) p = naming (made h ω) q; exacts [.inl ⟨ne, holds _ _ _ (has p) (e ▸ has q) ▸ .head _⟩, .inr ⟨t, e, hit⟩]
  obtain m | m := not_and_or.1 m
  · obtain ⟨p, q, e, n⟩ := not_injective_iff.1 m; exact ⟨(p, q), key p q n.symm (List.mem_cons.2 (.inl e))⟩
  · obtain ⟨⟨e, c⟩, m⟩ := not_forall.1 m; exact ⟨((e, c), e, !c), key _ _ (by simp) (.tail _ (not_not.1 m))⟩
end
/-- A step of one world is that of another at a state that is drawn in part. -/
def Spread {A S S' : Type} (ψ : X → S) (Φ : X → PMF S') (Inv : X → Prop) (u : X) (a : PMF (A × S)) (b : S' → PMF (A × S')) : Prop :=
  ∃ κ : PMF (A × X), a = κ.map (Prod.map id ψ) ∧ (Φ u).bind b = (κ.bind fun r => (Φ r.2).map (r.1, ·)) ∧ ∀ r ∈ κ.support, Inv r.2
theorem Spread.bind {A S S' B : Type} {ψ : X → S} {Φ : X → PMF S'} {Inv u} {a : PMF (A × S)} {b} (m : Spread ψ Φ Inv u a b) {f : _ → PMF B} {g : A × S' → PMF B} (k : ∀ y v, Inv v → f (y, ψ v) = (Φ v).bind fun t => g (y, t)) :
    a.bind f = (Φ u).bind fun t => (b t).bind g := by
  obtain ⟨κ, rfl, e, i⟩ := m
  rw [← PMF.bind_bind, e, PMF.bind_map, PMF.bind_bind]; exact bind_on fun r m => (k _ _ (i r m)).trans (PMF.bind_map ..).symm
/-- **What nobody has read may be drawn at the start.** -/
theorem spread_steps {J : Interface} {W W' : World PMF J} {ψ : X → W.State} {Φ : X → PMF W'.State} {Inv} (draw : ∀ b, W.draw b = W'.draw b) (query : ∀ u y, Inv u → Spread ψ Φ Inv u (W.query (ψ u) y) (W'.query · y))
    (batch : ∀ u b, Inv u → Spread ψ Φ Inv u (W.batch (ψ u) b) (W'.batch · b)) (part : ∀ u t x, Inv u → Spread ψ Φ Inv u (W.part (ψ u) t x) (W'.part · t x)) {sched} :
    ∀ (D : Adversary J) n v u, Inv u → W.steps sched D n v (ψ u) = (Φ u).bind (W'.steps sched D n v)
  | .stop, _, _, _, _ | .nextBatch _, 0, _, _, _ => (PMF.bind_const ..).symm
  | .query x next, _, _, _, i => (query _ x i).bind fun y _ j => spread_steps draw query batch part (next y) _ _ _ j
  | .sample _ next, _, _, _, i => by
    refine .trans ?_ (PMF.bind_comm ..)
    simp only [World.steps, draw]; exact congrArg (PMF.bind _) (funext fun j => spread_steps draw query batch part (next j) _ _ _ i)
  | .nextBatch next, n + 1, v, _, i => by
    show _ = (Φ _).bind fun t => W'.steps sched (.nextBatch next) (n + 1) v t
    simp only [World.steps]
    cases sched v; · exact (PMF.bind_const ..).symm
    exact (batch _ _ i).bind fun y _ j => spread_steps draw query batch part (next y) _ _ _ j
  | .askPart t x next, _, _, _, i => (part _ t x i).bind fun y _ j => spread_steps draw query batch part (next y) _ _ _ j
end FlashProve.Compiler.Keys
