-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/PathsRoster.lean: guarded systems, each with or without a seal of its index, are members of one family. -/
import KL.AnyRoster
import KL.PathsFormed
set_option linter.unusedSectionVars false
noncomputable section
namespace KL
open Function FlashProve FlashProve.Compiler VerifiableInference AnyFiles
open scoped ENNReal NNRat Classical
variable {p : ℕ} [Big p]
def Ops.made : Ops → List (ℕ × ℕ × Made)
  | .reject | .check _ => []
  | .draw _ _ made o => made ++ o.made
  | .send _ _ o | .commit _ _ _ o | .query _ _ _ _ _ _ o | .define _ _ _ o | .ghost _ _ o | .routine _ _ o => o.made
theorem Ops.verifier_ground {G G' : Ground p} {α : Type} {out : _ → _ → α} : ∀ {o : Ops}, (∀ q ∈ o.made, q.2.2.val G.gen = q.2.2.val G'.gen) → o.verifier G out = o.verifier G' out := by
  intro o; induction o <;> intro k <;> funext σ ρ <;> simp only [Ops.verifier, Ops.made, List.forall_mem_append] at k ⊢
  case draw ih => rw [ih k.2]; simp only [make_congr k.1]
  all_goals rename_i ih; rw [ih k]
theorem opsOf_made {cfg} {G G' : Ground p} : ∀ {ms z}, Draws G G' ms → ∀ q ∈ (opsOf cfg ms z).made, q.2.2.val G.gen = q.2.2.val G'.gen
  | [], z, _ => by rw [opsOf]; split <;> nofun
  | m :: ms, z, k => by
    rw [opsOf]; split; · nofun
    have ih := opsOf_made (cfg := cfg) (z := ‹_›) (G := G) (G' := G') (ms := ms) fun m => k (.tail _ m)
    cases m <;> simp only [Move.ops] <;> first | exact ih | exact List.forall_mem_append.2 ⟨k (.head _), ih⟩ | (split <;> exact ih) | (cases Fact.told _ _ <;> exact ih)
theorem opsOf_certs {cfg : Config} {certs} : ∀ {ms z y y'}, run cfg ms z = some y → run { cfg with certs } ms z = some y' → opsOf cfg ms z = opsOf { cfg with certs } ms z
  | [], _, _, _, _, _ => rfl
  | m :: ms, z, _, _, a, b => by
    simp only [run, List.foldlM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff] at a b
    obtain ⟨u, a, a'⟩ := a; obtain ⟨_, b, b'⟩ := b; obtain rfl := step_certs a b
    simp only [opsOf, a, b, opsOf_certs a' b']
theorem Public.later_made {n rows} : ∀ {o hot clear o'}, later n rows o hot clear = some o' → o'.made = o.made := by
  intro o; induction o <;> intro hot clear o' e <;> simp only [later, Option.ite_none_left_eq_some, Option.map_eq_some_iff, Option.some.injEq] at e
  case reject => exact e ▸ rfl
  case check => exact e ▸ rfl
  case define ih =>
    obtain ⟨-, e⟩ := e
    split at e; swap
    · replace e := Option.map_eq_some_iff.1 e; obtain ⟨_, e, rfl⟩ := e; exact (ih e :)
    split at e <;> simp only [Option.ite_none_right_eq_some, Option.map_eq_some_iff, reduceCtorEq] at e
    obtain ⟨-, _, e, rfl⟩ := e; exact (ih e :)
  all_goals rename_i ih; obtain ⟨-, _, e, rfl⟩ := e; simp only [Ops.made, ih e]
theorem Public.keyed_made {n rows ans} : ∀ {o o'}, keyed n rows ans o = some o' → o'.made = o.made := by
  intro o; induction o <;> intro o' e <;> simp only [keyed, reduceCtorEq] at e
  rename_i ih
  split at e
  · split at e <;> simp only [Option.ite_none_right_eq_some, Option.map_eq_some_iff, reduceCtorEq] at e
    obtain ⟨-, _, e, rfl⟩ := e; exact (later_made e :)
  · replace e := Option.map_eq_some_iff.1 e; obtain ⟨_, e, rfl⟩ := e; exact (ih e :)
namespace Guarded
theorem SameBatch.keyed {A B : Guarded p} {m n} (k : SameBatch A m B n) (a : A.passes) (b : B.passes) :
    A.ownPass = B.ownPass ∧ A.steps = B.steps ∧ A.roundsFrom = B.roundsFrom ∧ A.seenBoth m = B.seenBoth n ∧ A.trueRows m = B.trueRows n := by
  have ran {A : Guarded p} (a : A.passes) (s) : ∃ y, run A.config (A.online s) A.begin = some y := let ⟨y, e, _⟩ := (Option.any_eq_true _ _).1 ((of_decide_eq_true a).2.2.2.2 s).1; ⟨y, e⟩
  have lay := (k.eq a b).1.2
  replace a := ran a; replace b := ran b
  have l : A.code.len = B.code.len := congrArg (·.len) k.codes.1
  have l' : A.guard.code.len = B.guard.code.len := congrArg (·.len) k.codes.2
  obtain ⟨sizes, texts, pt, ⟨c, c'⟩, ⟨d, i, r⟩, k⟩ := k
  simp only [Prod.mk.injEq] at sizes texts
  obtain ⟨s1, s2, s3, s4, s5, s6, s7, s8, s9, s0⟩ := sizes; obtain ⟨t1, t2, t3, t4⟩ := texts
  have z : B.begin = A.begin := by simp only [Pair.begin, Programs.start, Programs.lent_batch, Programs.part, Programs.shape, Programs.past, Programs.word, Pair.other, Pair.carry, if_true, *]
  have g : B.config = { A.config with certs := B.certs } := by simp only [Pair.config, Programs.cfg, Programs.part, if_true, A.prime, B.prime, *]
  simp only [z, g, ← t2] at b
  have e (s) := runs_alike (out := fun _ _ => ()) (G := A.toGround) (G' := B.toGround) (a s).choose_spec (b s).choose_spec
  have st : A.steps = B.steps := funext fun s => by rw [Pair.steps, Pair.steps, z, g, ← t2]; exact opsOf_certs (a s).choose_spec (b s).choose_spec
  have df : A.defined = B.defined := congrArg (fun f : Bool → Ops => Public.front (f false)) st
  refine ⟨?_, st, ?_, ?_, ?_⟩
  · funext o _ _; rw [ownPass, ownPass, Pair.final, Pair.final, z, g, ← t2, (b _).choose_spec, ← (e _).1, ← (a _).choose_spec, s9]; rfl
  · funext x s σ
    rw [roundsFrom, roundsFrom, Pair.indexSizes, Pair.indexSizes, ← df, ← st, ← lay]
    cases q : Public.keyed _ _ _ (A.steps s); · rfl
    rw [Option.elim_some, Option.elim_some, Ops.verifier_ground (G' := B.toGround) (Public.keyed_made q ▸ opsOf_made (k s))]
  · funext x y j; simp only [seenBoth, System.seenBatch, System.seen, System.beyond_batch, Programs.part, domLeaf, if_true, *]
  · rw [trueRows, trueRows, df]; congr 1; funext j; simp only [System.seen, System.beyond_batch, Programs.part, domLeaf, if_true, *]
/-- The index's frame, the tag that a batch hashes, and the seal. -/
structure Stamp where
  (frame tag sealed : Bytes)
/-- The seal has the tag's sample and the true answers. -/
def Takes (A : Guarded p) (mode : A.Mode) (tag sealed : Bytes) : Prop := tag.drop 32 = (sealed.drop 32).take 32 ∧ sealed.length = 64 + 32 * A.indexSizes.2.2 ∧
  readLeaf [1, A.indexSizes.2.2 - 1] (sealed.drop 64) = A.trueAnswers mode (readLeaf [1] ((sealed.drop 32).take 32))
def Parted (A : Guarded p) (mode : A.Mode) (word : Oracle) (sample : Bytes) : Prop :=
  ∀ q ∈ A.index.words, Public.Near A.pt (oracleLeaf A.indexSizes.1 A.indexSizes.2.2 word - A.trueWord mode) (readLeaf [1] sample) q.1 q.2
variable {I : Type} (S : I → Guarded p) (m : ∀ i, (S i).Mode) (wide : I → List Token → List Token → Option (ℕ → Leaves (ZMod p))) (z : I → Option Stamp) (Knows : I → HashCore.Game.Log → Prop)
def stamped (i : I) : AnyFiles.Member ℕ (System.Outcome p) ℕ :=
  { member S m wide i with
    rounds s o x y := (z i).elim ((member S m wide i).rounds s o x y) fun t =>
      if ((S i).at s).Takes (m i) t.tag t.sealed then (S i).roundsFrom t.sealed (Iop.isSecond o) (((S i).at s).seenBoth (m i) x.1 y.1) else .reject
    key := (z i).map fun t => ⟨indexWord, indexShape (S i).indexSizes.1 (S i).indexSizes.2.2, t.frame, t.tag.take 32, t.sealed, up (1 / 2 ^ 140)⟩
    Parts σ := (strungAt S i σ).Parted (m i), Knows := Knows i }
/-- **The seals' part**: the form, the tag in first bytes and points, and one index for a frame. -/
structure Stamps (more : Bytes → List HashCore.Dig) (Known : I → AnyFiles.Step → HashCore.Game.Log → Prop) : Prop where
  free : ∀ i, (S i).toPair.unkeyed ∧ (S i).Unfilled
  formed : ∀ i, ∀ t ∈ z i, (S i).Formed ∧ (S i).batchData (m i) indexZ = readLeaf [1] (t.tag.drop 32) ∧
    ∀ r, HashCore.Dig.ofBytes (t.tag.take 32) ∈ HashCore.Game.places (places more) (firstInput "batch" ((S i).describe (m i) ++ r))
  knows : ∀ i H, Known i none H → Knows i H
  early : ∀ i, ∀ t ∈ z i, ∀ r d L H, HashCore.Game.Good (places more) H → r.length = 32 → (firstInput "sample3" (r ++ t.frame), d) :: L <:+ H → Knows i H → Knows i ((firstInput "sample3" (r ++ t.frame), d) :: L)
  tags : ∀ i j L, HashCore.Game.Good (places more) L → Known i none L → Known j none L → (S i).describe (m i) = (S j).describe (m j) → (S i).frame = (S j).frame → (S i).guardFrame = (S j).guardFrame →
    (z i).map (·.tag) = (z j).map (·.tag)
  parts : ∀ i j L, HashCore.Game.Good (places more) L → Knows i L → Knows j L → ∀ t ∈ z i, ∀ t' ∈ z j, t.frame = t'.frame →
    ((S i).indexSizes, (S i).index.words, (S i).pt) = ((S j).indexSizes, (S j).index.words, (S j).pt) ∧ ∀ σ, (strungAt S i σ).trueRows (m i) = (strungAt S j σ).trueRows (m j)
variable {S m wide z Knows} {more Known} {round total : ℚ≥0} (T : ServiceTypes) (proof : T.Package → ProofFiles) (c : ∀ i, (S i).Vouched round total) (k : Alike S m wide more Known) (s : Stamps S m z Knows more Known)
theorem fed_update {A : Guarded p} (free : A.toPair.unkeyed) (string) {i} (a : i ∈ keyLeaves) (data x) : A.feed string (update data i x) = update (A.feed string data) i x := funext fun j => by
  by_cases e : j = i
  · subst e; rw [update_self]
    exact (make_old fun k => (of_decide_eq_true free).1 j (List.mem_append_left _ (List.mem_append_left _ k)) (.tail _ a)).trans (update_self ..)
  · rw [update_of_ne e]; unfold feed make; rw [update_of_ne e]
theorem strict_own (A : Guarded p) {K d x e} (string) : ((A.keyedBy K d x e).at string).ownPass = A.ownPass := by
  have (u : Bool) : ((A.keyedBy K d x e).at string).final u = A.final u := by
    have z : ((A.keyedBy K d x e).at string).begin = A.begin := A.toPair.strict_begin
    rw [Pair.final, z]; rfl
  funext o _ _; rw [ownPass, ownPass, this]; rfl
include c k s in
theorem top_sound {fine : Prop} (i σ) (told : fine → ∀ F, let A := strungAt S i σ; ∀ f ∈ A.index.sure ++ A.index.far, f.Says { A.toGround with Format := F } (A.batchData (m i)) 0) {t} (e : z i = some t) :
    ((stamped S m wide z Knows i).top σ).Sound (up round) fine fun o => ((S i).batchLayout (Iop.isSecond o)).credit ((S i).chances.online o) := by
  obtain ⟨F, pts, -⟩ := s.formed i t e
  let str := (S i).index.pieces.map (σ · |>.bytes)
  unfold Top.Sound Member.top stamped; simp only [e, Option.elim_some, Option.map_some, Option.toList_some, List.map_cons, List.map_nil, Option.mem_def, Option.some.injEq, forall_eq']
  refine ⟨fun o x y => ?_, fun ok o x y word word' entries u _ _ holds near => ?_⟩ <;> split <;> try trivial
  · obtain ⟨-, v, q, a, b⟩ := F.calm t.sealed (Iop.isSecond o) (((S i).at str).seenBoth (m i) x.1 y.1)
    exact q ▸ a.regular' (fun j => ((S i).work_le _ j).1.trans (by omega)) b (((S i).credits false o).2.2 ▸ (Pair.bounded_round (c i).count.1).2.2 _)
  rename_i takes; replace takes : ((S i).at str).Takes (m i) t.tag t.sealed := takes
  let P := readLeaf (p := p) [1] (t.tag.drop 32); let E := oracleLeaf (S i).indexSizes.1 (S i).indexSizes.2.2 u - ((S i).at str).trueWord (m i)
  let key (A : Guarded p) := A.keyedBy Unit (fun _ => []) (fun _ => P) fun _ => E
  have near' : ∀ q ∈ (S i).index.words, Public.Near (S i).pt E P q.1 q.2 := by intro q a; have := near q a; rwa [Key.sample, ← takes.1] at this
  have own (j : Mate S m wide i σ) : (S j).ownPass = (S i).ownPass := (j.2.keyed (c i).passes (c j).passes).1.symm
  have data (j) (y) : (key (S j)).feed y ((key (S j)).batchData (m j, ())) = update (update ((S j).feed y ((S j).batchData (m j))) indexZ P) indexErrors E :=
    (fed_update (s.free j).1 y (by decide) ..).trans (by rw [fed_update (s.free j).1 y (.head _)])
  have v (j : Mate S m wide i σ) : (key (S j)).Vouched round total := (c j).keyedBy (s.free j).1 (s.free j).2 fun _ q a => by
    have := near' q (by rw [show (S i).index = (S j).index from congrArg (·.2.2.2) j.2.texts]; exact a); rwa [show (S i).pt = (S j).pt from j.2.pt] at this
  have one := F.enforces (K := Unit) (describe := fun _ => []) (points := fun _ => P) (errors := fun _ => E) str (m i, ()) (sealed := t.sealed) (z := u) (takes.2.2.trans (by rw [← takes.1])) holds.1 rfl (Iop.isSecond o) x.1 y.1
    (P := fun pass => ∀ o, (S i).ownPass o = pass → (member S m wide i).shown σ x y word word' entries o) (os := [(given, word), (guardWord, word')]) (es := ((S i).dues (Iop.isSecond o)).map (up ·.2)) (by simp) ?_
  · have same : (((S i).pointed Unit (fun _ => []) fun _ => P).at str).seenBoth (m i, ()) x.1 y.1 = ((S i).at str).seenBoth (m i) x.1 y.1 := by
      funext j; simp only [seenBoth, System.seenBatch, System.seen, System.beyond_batch, «at», P, ← pts, update_eq_self]; rfl
    rw [same] at one
    exact enforces_mono (fun o a => a o rfl) _ one
  have all := batch_all (A := { (key (S i)).at str with inputs _ := wide i }) (m := (m i, ())) (B := fun j : Mate S m wide i σ => (key (S j)).at ((S j).index.pieces.map (σ · |>.bytes))) (n := fun j => (m j, ()))
    (fun j => ⟨j.2.sizes, congrArg (fun q => (q.1, q.2.1, q.2.2.1, q.2.2.2.strict)) j.2.texts, j.2.pt, j.2.codes, ⟨(data ..).trans ((congrArg (fun d : Leaves (ZMod p) => update (update d indexZ P) indexErrors E) j.2.data.1).trans (data ..).symm), j.2.data.2⟩, j.2.draws⟩)
    (Pair.strict_passes (c i).passes) (fun j => (v j).passes) ⟨(c i).distance.1, ⟨(c i).distance.2.1.1, fun _ => ⟨nofun, fun _ _ => nofun⟩⟩, fun _ => (k.wider i).1, fun x => (c i).distance.2.2.2 x.1⟩ (fun G f a => ?_)
    (fun j => ⟨((v j).settled _).1.2 _, ⟨((v j).forces _).1.2 _, ((v j).forces _).2.2 _⟩, fun _ => carries_batch (v j).granted _⟩) (Iop.isSecond o) x.1 y.1 word word' entries
  · rw [← Pair.strict_dues (S i).toPair]
    refine Iop.Proof.enforces_mono (fun o a o' same j => ?_) _ all
    intro B w g x y slot lt prompt tail yes
    have pass : ((key (S j)).at ((S j).index.pieces.map (σ · |>.bytes))).ownPass o = B.ownPass o' := (congrFun ((strict_own ..).trans (own j)) o).trans (same.symm.trans (congrFun (own j) o').symm)
    have := a j w g x y slot lt prompt tail (by unfold client at yes ⊢; rw [pass]; exact yes)
    unfold Gives read at this ⊢; rw [pass] at this; exact this
  obtain ⟨made, -, -, -, facts⟩ := of_decide_eq_true F.free
  have off (a : f ∈ (S i).index.sure ++ (S i).index.far) (b : ∀ j ∈ f.ids, j ∉ keyLeaves) : f.Says { (S i).toGround with Format := G } ((key (S i)).feed str ((key (S i)).batchData (m i, ()))) 0 :=
    (f.congr (fun j n => by have := b j n; simp only [List.mem_cons, not_or] at this; rw [data, update_of_ne this.2.1, update_of_ne this.1]; rfl) fun _ _ => rfl).2 (told ok G f a)
  have new {j} (a : j ∈ (S i).index.made.map (·.1)) : j ∉ keyLeaves := fun n => made j (List.mem_append_left _ (List.mem_append_left _ a)) (.tail _ n)
  rcases List.mem_append.1 a with a | a
  · rcases List.mem_append.1 a with a | a
    · refine off (List.mem_append_left _ (List.mem_append_left _ a)) ?_
      obtain ⟨q, b, e⟩ := List.mem_filterMap.1 a
      split at e <;> cases e
      exact List.forall_mem_singleton.2 (new (List.mem_map_of_mem b))
    obtain ⟨a, plans⟩ := List.mem_filter.1 a
    refine (facts f a).elim (fun g => Public.holds g ?_ (fun q e => ?_) fun x => by simp [x] at plans) (off (List.mem_append_left _ (List.mem_append_right _ a)))
    · exact (congrFun (data ..) _).trans ((update_of_ne (by decide) ..).trans ((update_of_ne (by decide) ..).trans ((make_old fun n => made _ (List.mem_append_left _ (List.mem_append_left _ n)) (.head _)).trans (F.none _).2)))
    · refine (congrArg₂ (Public.Near _ · · _ _) ((congrFun (data ..) _).trans (update_self ..)) ((congrFun (data ..) _).trans ((update_of_ne (by decide) ..).trans (update_self ..)))).mpr ?_
      exact near' q (List.mem_filterMap.2 ⟨f, List.mem_filter.2 ⟨a, g⟩, e⟩)
  · obtain ⟨_, h⟩ := Option.isSome_iff_exists.1 ((of_decide_eq_true (of_decide_eq_true (c i).passes).2.2.2.1.2).2.2.2.1 f a)
    exact off (List.mem_append_right _ a) fun j n => new (((watch_ids (Option.ite_none_right_eq_some.1 h).2).1 j n).resolve_right fun a => nomatch a.1)
include c in
theorem priced (i) : AnyFiles.most ((S i).model.schemeLayout.credit (S i).chances.model false) + AnyFiles.most ((S i).model.schemeLayout.credit (S i).chances.model true) +
    (AnyFiles.most ((S i).guardLayout.credit (S i).chances.safeguard false) + AnyFiles.most ((S i).guardLayout.credit (S i).chances.safeguard true)) +
    AnyFiles.most (fun o => ((S i).batchLayout (Iop.isSecond o)).credit ((S i).chances.online o)) ≤ up total := by
  have one (f : Bool → List ℚ≥0) {e : Bytes → List ℝ≥0∞} (h : ∀ o, e o = (f (Iop.isSecond o)).map up) : ∃ b, AnyFiles.most e ≤ up (f b).sum :=
    (max_choice (f false).sum (f true).sum).elim (fun q => ⟨_, iSup_le fun o => by rw [h, up_sum, ← q]; exact le_most (f · |>.sum) _⟩) fun q => ⟨_, iSup_le fun o => by rw [h, up_sum, ← q]; exact le_most (f · |>.sum) _⟩
  obtain ⟨⟨a, ha⟩, ⟨a', ha'⟩, ⟨b, hb⟩, ⟨b', hb'⟩, d, hd⟩ := And.intro (one _ ((S i).credits false · |>.1)) (And.intro (one _ ((S i).credits true · |>.1)) (And.intro (one _ ((S i).credits false · |>.2.1))
    (And.intro (one _ ((S i).credits true · |>.2.1)) (one (fun d => ((S i).dues d).map fun q => q.2 / 2 ^ q.1) ((S i).credits false · |>.2.2)))))
  refine (add_le_add (add_le_add (add_le_add ha ha') (add_le_add hb hb')) hd).trans ?_
  simp only [← up_add]
  exact up_mono (le_trans (by simp only [List.sum_append, add_assoc]; exact le_add_self) (of_decide_eq_true (c i).count.1 a a' b b' d).2)
include c k s T proof in
/-- **One family, with seals.** -/
theorem stamped_roster {fine} (told : ∀ i σ, fine σ → ∀ F, let A := strungAt S i σ; ∀ f ∈ A.index.sure ++ A.index.far, f.Says { A.toGround with Format := F } (A.batchData (m i)) 0) (small : 1 / 2 ^ 140 ≤ round) :
    Roster (stamped S m wide z Knows) (up round) (up (total + 1 / 2 ^ 140)) fine more Known :=
  have R := roster T proof c k told
  { labels := R.labels, pieces := R.pieces, slots := R.slots, words := R.words, samples := R.samples, joins := R.joins, sides := R.sides, points := R.points
    early i σ u e L H good a b := R.early i σ u e L H good a (by
      obtain ⟨r, b⟩ := b; rcases u with _ | ⟨_, _ | _⟩; exacts [⟨r, b.1, b.2.1, b.2.2.1, b.2.2.2.1, nofun⟩, ⟨r, b⟩, ⟨r, b⟩])
    sound i σ := by
      cases e : z i with
      | none =>
        obtain ⟨w, u, a, b, le⟩ := R.sound i σ
        have : (stamped S m wide z Knows i).top σ = (member S m wide i).top σ := by unfold AnyFiles.Member.top stamped; simp only [e]; congr 1; exact funext fun _ => propext ⟨fun _ => nofun, fun _ => nofun⟩
        exact ⟨w, u, a, this ▸ b, by rw [Member.sampling_direct fun _ => rfl] at le ⊢; rw [show (stamped S m wide z Knows i).key = none from congrArg (Option.map _) e]; exact le.trans (up_mono le_self_add)⟩
      | some t =>
        choose est sound using fun b => side_sound (m := m) (wide := wide) i σ c b (fine σ)
        refine ⟨_, _, sound, top_sound c k s i σ (told i σ) e, ?_⟩
        rw [Member.sampling_direct fun _ => rfl, show (stamped S m wide z Knows i).key = some _ from congrArg (Option.map _) e, up_add]
        exact add_le_add (priced c i) le_rfl
    tops i j σ L good u v x y w a b := by
      have e := R.tops i j σ L good u v x y w nofun nofun
      have q := (k.batch i j σ L good u v x y w).keyed (c i).passes (c j).passes
      have idx : (S i).index = (S j).index := congrArg (·.2.2.2) (k.batch i j σ L good u v x y w).texts
      have pt : (S i).pt = (S j).pt := (k.batch i j σ L good u v x y w).pt
      have sz : (S i).indexSizes = (S j).indexSizes := congrArg (fun f : Bool → Ops => (Public.sizes (Public.front (f false))).getD (0, 0, 0)) q.2.1
      have rows : (strungAt S i σ).trueRows (m i) = (strungAt S j σ).trueRows (m j) := q.2.2.2.2
      have tag := s.tags i j L good u v x y w
      unfold stamped at a b; unfold AnyFiles.Member.top stamped; unfold AnyFiles.Member.top at e
      simp only [Top.mk.injEq] at e ⊢
      cases f : z i <;> cases g : z j <;> simp only [f, g, Option.map_none, Option.map_some, reduceCtorEq, Option.some.injEq, Option.mem_def, forall_eq', Option.elim] at tag a b ⊢
      · exact ⟨e.1, e.2.1, e.2.2.1, e.2.2.2.1, e.2.2.2.2.1, e.2.2.2.2.2.1, trivial, funext fun _ => by simp⟩
      rename_i t t'
      obtain ⟨-, d, n, id, a, a'⟩ := a; obtain ⟨-, d', n', id', b, b'⟩ := b
      obtain rfl : n = n' := (HashCore.Dig.ofBytes_bytes n).symm.trans ((congrArg _ (id.trans (tag ▸ id'.symm))).trans (HashCore.Dig.ofBytes_bytes n'))
      obtain rfl : d = d' := (HashCore.Dig.ofBytes_bytes d).symm.trans ((congrArg _ (List.append_inj' (tagged_inj (by omega) (good.inj a' b')) (by simp [HashCore.Dig.length_bytes])).2).trans (HashCore.Dig.ofBytes_bytes d'))
      have same : t.sealed = t'.sealed := tagged_inj (by omega) (good.inj a b)
      refine ⟨e.1, e.2.1, e.2.2.1, e.2.2.2.1, funext₃ fun o x y => ?_, e.2.2.2.2.2.1, by simp only [Key.root, sz, same], funext fun _ => ?_⟩
      · refine if_congr (iff_of_eq ?_) ?_ rfl
        · show (strungAt S i σ).Takes .. = (strungAt S j σ).Takes ..
          simp only [Takes, trueAnswers, rows, tag, same, show (strungAt S i σ).indexSizes = (strungAt S j σ).indexSizes from sz]
        · exact (congrFun₃ q.2.2.1 ..).trans (congrArg₂ ((S j).roundsFrom · _ ·) same (congrFun₂ q.2.2.2.1 ..))
      · simp only [Parted, trueWord, rows, Key.sample, same, domLeaf, show (strungAt S i σ).indexSizes = (strungAt S j σ).indexSizes from sz, show (strungAt S i σ).index = (strungAt S j σ).index from idx,
          show (strungAt S i σ).pt = (strungAt S j σ).pt from pt]
    keys i u a := by
      obtain ⟨t, e, rfl⟩ := Option.map_eq_some_iff.1 a
      exact ⟨⟨⟨8 * _, by show 16 * _ = _; ring⟩, up_mono small, fun σ _ _ => (s.formed i t e).1.near _⟩, (s.formed i t e).2.2, s.knows i, s.early i t e⟩
    parts i j L good u v x a y b f := by
      obtain ⟨t, e, rfl⟩ := Option.map_eq_some_iff.1 a; obtain ⟨t', e', rfl⟩ := Option.map_eq_some_iff.1 b
      obtain ⟨q, rows⟩ := s.parts i j L good u v t e t' e' f; simp only [Prod.mk.injEq] at q
      refine ⟨by simp only [q.1], rfl, funext₃ fun σ _ _ => ?_⟩
      show (strungAt S i σ).Parted .. = (strungAt S j σ).Parted ..
      simp only [Parted, trueWord, rows, domLeaf, show (strungAt S i σ).indexSizes = (strungAt S j σ).indexSizes from q.1, show (strungAt S i σ).index.words = (strungAt S j σ).index.words from q.2.1,
        show (strungAt S i σ).pt = (strungAt S j σ).pt from q.2.2] }
end Guarded
end KL
