-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/AgainShow.lean: copies with further seals and tries that are opened to a program which makes more files. After KL/JointShow. -/
import KL.AgainTop
import KL.JointCount
set_option autoImplicit false
set_option linter.ambiguousOpen false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
noncomputable section
open scoped ENNReal Classical
namespace FlashProve.Compiler.Joint.Tried
open VerifiableInference Ride Counted Star Kits Function
open RandomizedOracleAlgorithm (each)
attribute [-simp] evaluate_hash
local notation "DA" => DeterministicOracleAlgorithm
local notation "RA" => RandomizedOracleAlgorithm
open Again (Plan)
/-- What is published, in another form. -/
theorem republished {I : Interface} {P : Type} {c c' : Star.Layer I} {a a' limits ε} (near : Below (c.world a) (c'.world a') limits ε) (g : I.Published → P) :
    let W (c : Star.Layer I) (a : RA (Commitment × I.Published × c.State)) := Layer.world (I := { I with Published := P }) ⟨c.State, c.laid, c.batch, c.part⟩ (a.bind fun y => .done (y.1, g y.2.1, y.2.2))
    Below (W c a) (W c' a') limits ε := fun run E => by
  let w : Cover I P := ⟨Unit, fun y => .done (g y, ()), fun _ _ => none, fun _ _ => (), fun _ _ => id, fun _ _ => id⟩
  have steps (c : Star.Layer I) u v : ∀ (D : Adversary w.face) k view s, ((w.upon c).world u).steps run.scheduler D k view ((), s) = (Layer.world (I := w.face) ⟨c.State, c.laid, c.batch, c.part⟩ v).steps run.scheduler D k view s := fun D => by
    induction D with
    | «stop» => exact fun _ _ _ => rfl
    | sample _ _ ih => exact fun _ _ _ => congrArg _ (funext fun _ => ih ..)
    | query x _ ih =>
      intro _ _ s
      show (ask (c.laid s x) x _).bind _ = (ask (c.laid s x) x _).bind _
      cases c.laid s x; exacts [congrArg (RandomizedOracleAlgorithm.query x) (funext fun _ => ih ..), ih ..]
    | askPart _ _ _ ih => exact fun _ _ _ => (Ride.assoc ..).trans (congrArg _ (funext fun ⟨y, _⟩ => by cases y <;> exact ih ..))
    | nextBatch _ ih =>
      rintro (_ | _) view _; · rfl
      simp only [World.steps]; cases run.scheduler view; exacts [rfl, (Ride.assoc ..).trans (congrArg _ (funext fun _ => ih ..))]
  have := Cover.near (w := w) (cost := 0) near.near (fun y => trivial) run E
  have e (c : Star.Layer I) a v : ((w.upon c).world (w.begin c a)).experiment run.scheduler run.adversary run.batchCount = (a.bind fun y => .done (y.1, g y.2.1, y.2.2)).bind fun y =>
      (Layer.world (I := w.face) ⟨c.State, c.laid, c.batch, c.part⟩ v).steps run.scheduler (run.adversary y.1 y.2.1) run.batchCount { commitment := y.1, published := y.2.1 } y.2.2 :=
    (Ride.assoc ..).trans (Eq.trans (congrArg _ (funext fun y => steps c _ v ..)) (Eq.symm (Ride.assoc ..)))
  rw [e, e] at this; exact this
variable {Report Tail X : Type} [Fintype Tail] [Nonempty Tail] {K : Kits Report Tail} (D : Plan K)
/-- Joint.above, with the further tries. -/
def above {c : Star.Layer K.face} (φ : (∀ e, (K.life e).Begun) → c.State) (x : K.Secrets) (shows : Fin K.n → ℕ) (lists : Fin K.n → Bool → List (List ℕ)) (more : (Fin K.n → Seen) → RA (X × Entries)) : World RA (K.face.also (D.Files × X)) :=
  (laid c _).world ((begun (K := D.kits) x).bind fun w => (D.further x w).bind fun t => (each fun e => (sides (K.life e).lengths (w.2 e).2).asExperimentStep).bind fun s =>
    (more fun e => if shows e = 0 then default else ((s e).1, fun g => ((s e).2 g).cut (lists e g))).bind fun y => .done (default, (shown w, t, y.1), y.2, φ w.2))
def aboveError (shows : Fin K.n → ℕ) (bounds : Fin K.n → HidingBounds) (sizes : ProverSizes) (moves once asks b q : ℕ) : ℝ≥0∞ :=
  Twice.error (K := wide K shows fun _ _ _ => []) ⟨D.tree, D.tries, D.graft⟩ bounds (Node.more sizes 0) moves once asks (b + ∑ e, shows e) (q + K.n * (once + 4))
variable {D} {shows : Fin K.n → ℕ} {lists : Fin K.n → Bool → List (List ℕ)} {bounds sizes moves once asks} (tried : D.Good bounds sizes moves once asks) {x : K.Secrets} (valid : ∀ e, (K.life e).bare.Valid (x e)) (tied : D.Tied x) (matched : D.Matched x)
  (room : ∀ e, (K.life e).batches + shows e ≤ (bounds e).serves) (inner : ∀ e g, ∀ place ∈ (lists e g).flatten, place < ((K.life e).part g).copy.2.leaves) (few : ∀ e g, (lists e g).flatten.toFinset.card ≤ shows e * (bounds e).opens)
  {more : (Fin K.n → Seen) → RA (X × Entries)} {cost} (cheap : ∀ s, (more s).QueryBound cost)
include tried valid tied matched room inner few cheap
attribute [local irreducible] DeterministicOracleAlgorithm.evaluate Life.gather sides in
theorem above_below (asked : 1 ≤ asks) {b} (most : ∀ e, (K.life e).batches ≤ b) (q p) :
    Below (above D (real x) x shows lists more) (above D (feigned x) K.blank shows lists more) (Limits.all (fun e => (K.life e).node.takes) b q p) (aboveError D shows bounds sizes moves once asks b (q + cost)) := by
  have good := tried.kits
  let all e := Life.runs (lists e) (bounds e).opens; have facts e j g := (Life.runs_facts (lists e) 0 (bounds e).opens g).1 j
  let W := wide K shows all; let f (u : Fin K.n × ℕ) : W.face.Mode := ⟨u.1, some (.inr u.2)⟩
  obtain ⟨l, long, count, has⟩ : ∃ l : List (Fin K.n × ℕ), l.length = ∑ e, shows e ∧ (∀ e, shows e = (l.map (·.1)).count e) ∧ ∀ e, ∀ j < shows e, (e, j) ∈ l := by
    refine ⟨(List.ofFn fun e => (List.range (shows e)).map (e, ·)).flatten, by simp [List.sum_ofFn, comp_def], fun e => ?_, fun e j lt => List.mem_flatten.2 ⟨_, List.mem_ofFn.2 ⟨e, rfl⟩, List.mem_map_of_mem (List.mem_range.2 lt)⟩⟩
    simp [List.count_flatten, List.sum_ofFn, comp_def, List.count_replicate]
  let fine : W.Good bounds (Node.more sizes (Finset.univ.sup fun e => (bounds e).opens + (bounds e).opens)) moves once asks := ⟨fun e => Life.wideGood (good.life e) (fun j g p m => inner e g p ((facts e j g).1 m)) (fun j g => (facts e j g).2.2)
      (fun j => le_trans (by simpa [Node.asked] using add_le_add (facts e j false).2.1 (facts e j true).2.1) (Finset.le_sup (f := fun e => (bounds e).opens + (bounds e).opens) (Finset.mem_univ e))) (room e) asked,
    good.makes, good.two, good.same, fun | e, c, e', c', .inl m => good.labels e c e' c' m | e, c, e', c', .inr _ => good.labels e c e' c' _, good.tied⟩
  let D' : Plan W := ⟨D.tree, D.tries, D.graft⟩
  have fine' : D'.Good bounds _ moves once asks := ⟨fine, fun e => let r := tried.retry e; ⟨r.few, r.keeps, r.even, r.first, r.law, r.beside⟩, tried.trees, tried.frames, tried.tied⟩
  let w₀ := passing (I := Ride.Linked Unit Report) (M' := fun e => Option (W.life e).T.Mode) (fun e (m : Option (K.life e).T.Mode) => m.map .inl) ((default : D.Files), (lawOf (more default)).support_nonempty.some.1) (l.map (·.1))
  let w : Wrap (W.face.also D.Files) K.face.Mode (K.face.Published × D.Files × X) := { w₀ with start c p := w₀.start c p.1 }
  let a (c : Star.Layer W.face) φ y := (extended (K := D'.kits) (c := c) φ y (D'.further y)).start
  let start (y : W.face.Published × D.Files) (v : Fin K.n × ℕ → W.face.BatchFile) : RA (_ × w.State) := (each fun e => ((K.life e).gather (lists e) (all e) (shows e) (y.1 e).1 fun j => fileIn (v (e, j))).asExperimentStep).bind fun s => (more s).bind fun z => .done ((y.1, y.2, z.1), z.2)
  have mid := behind_near (I := W.face.also D.Files) (f := f) (w := w) (l := l) (v := fun _ => none) (start := start) (c := also (plainly (W.service x)) _) (c' := also (feigning (K := W) x) _) (a := a _ (real (K := W) x) x) (a' := a _ (feigned (K := W) x) K.blank) (seen := fun _ s => s + (l.map (·.1)).length) (admits' := fun m => (K.life m.1).node.takes m.2) (fun _ _ _ => Nat.add_right_comm ..)
    (fun _ _ _ lt _ e => Option.some.inj e ▸ Nat.add_lt_add_right lt _) (Below.near (Twice.below (D := D') valid tied matched id (fun _ _ => (PMF.map_id _).symm) (fun _ _ => (PMF.map_id _).symm) fine' (b := b + l.length) (fun e => add_le_add (most e) ((count e).trans_le (List.count_le_length.trans_eq (List.length_map _)))) (q := q + (K.n * (once + 4) + cost)) (p := p)))
    (fun _ _ => ManyProofsKit.qb_bind (qb_each fun e => FewAlg.queryBound (Q := Any) (by
      have := (good.life e).plain.2.1; unfold Life.gather
      exact step (m := DA) (a := once + 4) (P := Any) (step (few_statement ..) (fun _ _ => step (few_statement ..) (fun _ _ => step (few_strings _) (fun _ _ => done trivial) (by omega)) (by omega)) (by omega)) (fun _ _ => done trivial) le_rfl)) fun _ => qb_done (cheap _) _)
    (fun _ => congrArg _ (List.length_map _)) ⟨fun _ => rfl, by rintro _ ⟨e, _ | m⟩ _ _ ⟨⟩ k <;> exact k⟩
  have first {α β γ : Type} h (u : RA α) (v : α → RA β) (k : β → RA γ) : ((u.bind v).bind k).run h = (u.run h).bind fun y => ((v y).bind k).run h := by rw [Ride.assoc, Ride.run_bind]
  have second {α β γ : Type} h (u : RA α) (v : α → β) (k : β → RA γ) : ((u.bind fun y => .done (v y)).bind k).run h = (u.run h).bind fun y => (k (v y)).run h := first ..
  let Shown h (u : Begun D.kits) (l : List (Fin K.n × ℕ)) (v : _ → W.face.BatchFile) := ∀ a ∈ l, (K.life a.1).Shows (all a.1) (shows a.1) a.2 h (u.2 a.1).2 (v a)
  have read {β : Type} {h y u v T} (t) (m : u ∈ ((begun (K := D.kits) y).run h).support) (k : Shown h u l v) (none : T = fun _ => none) (g : _ → β) : (((start (shown u, t) v).withValues T).bind fun z => .done (g z)).run h =
      ((more fun e => let s := (sides (K.life e).lengths (u.2 e).2).evaluate h; if shows e = 0 then default else (s.1, fun c => (s.2 c).cut (lists e c))).run h).map fun z => g ((shown u, t, z.1), z.2) := by
    rw [none, values_none, Ride.run_map, Ride.run_bind, each_sure, PMF.pure_bind, Ride.run_map, PMF.map_comp]
    exact congrArg (fun s => ((more s).run h).map _) (funext fun e => Life.gather_opens (good.life e) (inner e) ((mem_begun m).2 e).1 ((mem_begun m).2 e).2 (few e) fun j lt => k _ (has e j lt))
  let Q (l : List (Fin K.n × ℕ)) := ∀ e, (l.map (·.1)).count e ≤ shows e
  have up a b (k : Q (a ++ b)) : Q a := fun e => le_trans (by simp) (k e)
  have less {l : List (Fin K.n × ℕ)} {a : Fin K.n × ℕ} (k : Q (l ++ [a])) : (l.map (·.1)).count a.1 < shows a.1 := by simpa using k a.1
  have both {S : Fin K.n → Type} {R : ∀ e, ℕ → S e → Prop} {σ : ∀ e, S e} {h u v l} {a : Fin K.n × ℕ} {z y} (old : Shown h u l v ∧ ∀ e, R e ((l.map (·.1)).count e) (σ e))
      (new : (K.life a.1).Shows (all a.1) (shows a.1) a.2 h (u.2 a.1).2 y ∧ R a.1 ((l.map (·.1)).count a.1 + 1) z) : Shown h u (l ++ [a]) (update v a y) ∧ ∀ e, R e (((l ++ [a]).map (·.1)).count e) (update σ a.1 z e) := by
    refine ⟨fun c m => ?_, fun e => ?_⟩
    · by_cases k : c = a; exacts [by subst k; rw [update_self]; exact new.1, by rw [update_of_ne k]; exact old.1 c (by simpa [k] using m)]
    by_cases k : e = a.1; exacts [by subst k; simpa using new.2, by simpa [k, Ne.symm k] using old.2 e]
  rw [show Twice.error D' .. = aboveError D shows bounds sizes moves once asks b (q + cost) by rw [long, add_comm _ cost, ← add_assoc]; rfl] at mid
  suffices k : ∀ limits, Below (above D (real x) x shows lists more) (behind (I := W.face.also D.Files) f (also (plainly (W.service x)) _) w l (fun _ => none) start (a _ (real (K := W) x) x)) limits 0 ∧
      Below (behind (I := W.face.also D.Files) f (also (feigning (K := W) x) _) w l (fun _ => none) start (a _ (feigned (K := W) x) K.blank)) (above D (feigned x) K.blank shows lists more) limits 0 from
    Eq.mp (congrArg _ ((zero_add _).trans (add_zero _))) (((k _).1.trans mid).trans (k _).2)
  refine fun _ => ⟨.of_along fun h => ⟨_, shifted (I := Ride.Linked Unit Report) (s := fun e => (K.life e).service (x e) _) (s' := fun e => (W.life e).service (x e) _) _ ((default : D.Files), (lawOf (more default)).support_nonempty.some.1) _ (fun e => Life.serves_batch (count e)) fun _ => Life.serves_part, fun _ _ => ?_⟩,
    .of_along fun h => ⟨_, shifted' (I := Ride.Linked Unit Report) (s := fun e => (K.life e).program _) (s' := fun e => (W.life e).program _) _ ((default : D.Files), (lawOf (more default)).support_nonempty.some.1) _ (by rintro _ (_ | _) _ <;> rfl) (by rintro _ _ _ ⟨-, _, -, rfl⟩; rfl) (fun e => Life.drafts_batch (count e)) fun _ => Life.drafts_part, fun _ _ => ?_⟩⟩
  · refine .of (Ride.run_bind ..) (first ..) (.both fun u m => .of (Ride.run_bind ..) (second ..) (.both fun t _ => .of
      ((Ride.run_bind ..).trans ((congrArg (PMF.bind · _) (each_sure ..)).trans ((PMF.pure_bind ..).trans (Ride.run_map ..)))) (Ride.run_bind ..) (.skip fun z v => ?_)))
    obtain ⟨who, k⟩ := ahead_keeps (c := also (plainly (W.service x)) D.Files) (R := fun l v σ => σ.2 = l.map (·.1) ∧ Shown h u l v ∧ ∀ e, Life.Serves ((l.map (·.1)).count e) ((real (K := K) x u.2).1 e) (σ.1 e)) up (by
      rintro _ v σ e new ⟨who, k⟩ y a
      obtain ⟨_, a', rfl⟩ := mem_map_run a; obtain ⟨y, a₀, rfl⟩ := mem_map_run a'
      exact ⟨(congrArg (· ++ _) who).trans (List.map_append (l₂ := [e])).symm, both (R := fun e k s => Life.Serves k ((real (K := K) x u.2).1 e) s) k (Life.served (less new) (k.2 _) a₀)⟩) l [] _ _ (fun e => (count e).ge) ⟨rfl, nofun, fun _ => ⟨nofun, [], rfl, rfl⟩⟩ z v
    exact .of rfl (read t m k.1 rfl _) (.maps fun _ _ => ⟨rfl, rfl, _, _, z.2.1, _, rfl, Prod.ext rfl (Prod.ext rfl (who.trans (List.append_nil _).symm)), k.2, rfl⟩)
  refine .of (first ..) (Ride.run_bind ..) (.both fun u m => .of (second ..) (Ride.run_bind ..) (.both fun t _ => .of (Ride.run_bind ..)
    ((Ride.run_bind ..).trans ((congrArg (PMF.bind · _) (each_sure ..)).trans ((PMF.pure_bind ..).trans (Ride.run_map ..)))) (.drop fun z v => ?_)))
  obtain ⟨⟨who, many⟩, k⟩ := ahead_keeps (c := also (feigning (K := W) x) D.Files) (R := fun l v σ => (σ.1.2 = l.map (·.1) ∧ σ.2.length = l.length) ∧ Shown h u l v ∧ ∀ e, Life.Drafts ((l.map (·.1)).count e) (σ.1.1 e) ((feigned (K := K) x u.2).1.1 e)) up (by
    rintro _ v σ e new ⟨⟨who, many⟩, k⟩ y a
    obtain ⟨_, a', rfl⟩ := mem_map_run a; obtain ⟨y, a₀, rfl⟩ := mem_map_run a'
    exact ⟨⟨(congrArg (· ++ _) who).trans (List.map_append (l₂ := [e])).symm, by simp [many]⟩, both (R := fun e k s => Life.Drafts k s ((feigned (K := K) x u.2).1.1 e)) k (Life.drafted (less new) (k.2 _) a₀)⟩) l [] _ _ (fun e => (count e).ge) ⟨⟨rfl, rfl⟩, nofun, fun _ => ⟨nofun, [], rfl, rfl⟩⟩ z v
  exact .of (read t m k.1 (funext fun y => List.findSome?_eq_none_iff.2 fun e _ => let ⟨_, _, a⟩ := (k.2 e).2; congrArg (·.2.1 y) a) _) rfl
    (.maps fun _ _ => ⟨rfl, rfl, _, _, z.2.1.1, _, z.2.2, _, rfl, Prod.ext rfl (Prod.ext (Prod.ext rfl (who.trans (List.append_nil _).symm)) (List.append_nil _).symm), many.trans (List.length_map _).symm, k.2, rfl⟩)
end FlashProve.Compiler.Joint.Tried
