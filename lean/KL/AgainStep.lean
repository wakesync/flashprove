-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/AgainStep.lean: the steps between the worlds of KL/AgainStage. After KL/KitsStep. -/
import KL.AgainStage
set_option autoImplicit false
set_option linter.ambiguousOpen false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
noncomputable section
open scoped ENNReal Classical
namespace FlashProve.Compiler.Kits.Twice
open VerifiableInference Ride Counted Star Prob HashCore HashCore.ZK
open RandomizedOracleAlgorithm (each)
attribute [-simp] evaluate_hash
open HashCore.Hide.Twin2.Addr (labLaw)
local notation "Bytes" => Compiler.Bytes
local notation "Pr" => VerifiableInference.Prob
open Again (Plan)
open Again.Plan (tried under)
variable {Report Tail X : Type} [Fintype Tail] [Nonempty Tail] {K : Kits Report Tail} {D : Plan K} {c : Star.Layer K.face} (φ : (∀ e, (K.life e).Begun) → c.State) (f : D.Files → X) {limits : Limits K.face.Mode} (run : Run (K.face.also X) limits)
variable {h : Hash} {ok : BitString → Prop} {labels : Set String}
variable (once : ℕ) (x : K.Secrets) (u : Fin K.k → List Bytes → Tail) (L : Key K.k → Digest) (L' : Key D.count → Digest)
def pointed := (grown D x u).bind fun w => later φ f run x u (points L) w (sampled L w.2.2) (fun j => (sampling w.2.2 j).first).Injective
def ends (w : Grown D) (ρ : Fin K.k → Digest) := Again.after φ f run x u (points L) (tosses L') (finish once x u L L' (fun j => cut (D.lists (tosses L') (D.tree j)) (w.2.2 j)) w.1.2 []) w.1.1 (digestBytes ∘ ρ)
def proved := (grown D x u).bind fun w => (each fun j => .query (sealing x u w.2.1 w.2.2 w.1.2 (points L) j) .done).bind (ends φ f run once x u L L' w)
variable (D) in
/-- A bound on the queries of all parties. -/
def total (asks b q : ℕ) : ℕ := q + b * asks + (K.n + K.k + D.count) * (10 * once + 10)
variable {φ f once} {bounds sizes moves asks T} (good : K.Good bounds sizes moves once asks) (tame : Tame φ T)
local notation "𝐐" => total D once T (VerifiableInference.Limits.batches limits) (VerifiableInference.Limits.queries limits)
local notation "𝐪" => VerifiableInference.Limits.queries limits + VerifiableInference.Limits.batches limits * T
include good
theorem own_quiet : D.own.QueryBound 0 := qb_each (c := 0) fun e => qb_each (c := 0) fun _ => (Life.quiet (good.life e)).1
theorem draws_quiet : (draws D).QueryBound 0 := qb_mono _ (ManyProofsKit.qb_bind (own_quiet good) fun _ => ManyProofsKit.qb_bind (qb_each fun _ => Twin2.drawList_quiet ..) fun _ =>
  qb_done (qb_each fun _ => Twin2.drawBytes_quiet _) _) le_rfl
theorem grown_asks : (grown D x u).QueryBound (0 + (K.n * once + K.k * once)) := ManyProofsKit.qb_bind (draws_quiet good) fun _ => ManyProofsKit.qb_bind (qb_each fun e => qb_mono _ (FewAlg.queryBound (few_strings _)) (good.life e).plain.2.1)
  fun _ => qb_done (qb_each fun j => FewAlg.queryBound (((plain good (K.maker j)).2.2.2 _ (.head _)).2.2 _)) _
theorem few_copied (S r ρ) (p : D.Tie) : Few (copied x S r ρ p) (once + 2) Any := step (Life.few_copied (good.life _) ..) (fun _ _ => step (a := 1) (P := Any) (by
  simp only [Committed.commitment, Committed.fileHashes, (plain good (p.1.1, p.2)).1.2.2.1, List.mapM_nil, pure_bind]; exact ⟨Nat.one_pos, fun _ => trivial⟩) (fun _ _ => done trivial) (by omega)) (by omega)
theorem closed_asks (z) (w : Grown D) : (closed x u z w).QueryBound (K.k * 1 + D.count * (once + 2)) := ManyProofsKit.qb_bind (asked_asks _) fun _ => qb_done (qb_each fun _ => FewAlg.queryBound (few_copied x good ..)) _
omit good in
theorem finish_asks (trees b extra told) : (finish once x u L L' trees b extra told).QueryBound (D.count * once) := by
  unfold finish; split; exacts [qb_done (qb_each fun _ => qb_mono _ (FewAlg.queryBound (few_lay' ..)) (‹Sound ..›.2.2.2 ..)) _, trivial]
omit good in
theorem closing_asks (trees told) : (closing once x u L L' trees told).QueryBound (K.k * 0 + D.count * once) := ManyProofsKit.qb_bind (qb_each fun _ => Twin2.drawBytes_quiet _) fun _ => finish_asks ..
theorem more_asks (told) : (more once x u L L' told).QueryBound (K.k * (0 + once) + (K.k * 0 + D.count * once)) :=
  ManyProofsKit.qb_bind (qb_each fun j => shown_asks good ..) fun _ => closing_asks ..
theorem only_copied (free : Free labels h ok) (S r ρ) (p : D.Tie) : Only h ok (copied x S r ρ p) := have k := plain good (p.1.1, p.2)
  Only.bind (x := (K.life p.1.1).copied ..) ((free.build (even_salted k.1.2.1 _) (k.2.2.2 _ (.tail _ (.head _))).1).bind ((free.tagged 21 _).bind (only_pure _))) ((free.commitment _ _).bind (only_pure _))
theorem aside (S z r) (p : D.Tie) : Aside (attempt x u S z r p).2 := (Aside.salted _ ((((good.life _).neat ..).choose_spec.2 _).2 false).2.1).1
theorem avoids_grown (free : Free labels h ok) : Avoids h ok (grown D x u) := (Avoids.quiet (draws_quiet good)).bind fun _ _ => (Avoids.each fun _ => .step (free.string _)).bind fun _ _ =>
  (Avoids.each fun j => have k := plain good (K.maker j); .step (free.build (even_salted k.1.1 _) (k.2.2.2 _ (.head _)).1)).map _
theorem avoids_closed (clear : Clear labels h ok) (z) (w : Grown D) : Avoids h ok (closed x u z w) := (Avoids.each fun _ => by exact ⟨clear.lets.use 1 (.head _) _, trivial⟩).bind fun _ _ => (Avoids.each fun _ => .step (only_copied x good clear.free _ _ _ _)).map _
include tame
omit good
theorem rest_asks (r S y es) : (Again.rest φ f run r S y es).QueryBound (𝐪) := qb_done (tame.bound ..) _
theorem rest_shift (free : Free labels h ok) (apart : ∀ e m, ((K.life e).Q m).label ∉ labels) {es' : Entries} (off : ∀ z ∈ es', ¬ ok z.1) (r S y es) :
    (Again.rest φ f run r S y es).run (hashWithValues (es'.lookup ·) h) = (Again.rest φ f run r S y (es ++ es')).run h := by simp only [Again.rest, Ride.run_map, tame.shift _ free apart off]
theorem ending_asks (z ρ d w es fine y) : (ending φ f run x u z ρ d w es fine y).QueryBound (𝐪) := by unfold ending; split; exacts [qb_done (rest_asks run tame ..) _, trivial]
include good
theorem later_asks (z w es fine) : (later φ f run x u z w es fine).QueryBound (K.k * 1 + D.count * (once + 2) + (D.count * (1 + once) + (𝐪))) := ManyProofsKit.qb_bind (closed_asks x u good ..) fun _ =>
  ManyProofsKit.qb_bind (qb_each fun _ => FewAlg.queryBound (step (few_chain ..) (fun _ _ => few_le (Life.few_attempts (good.life _) ..) (by omega)) (by omega))) fun _ => ending_asks run x u tame ..
theorem after_asks {more cost} (few : ∀ y, RandomizedOracleAlgorithm.QueryBound (more y) cost) (z τ r ρ) : (Again.after φ f run x u z τ more r ρ).QueryBound (K.n * once + (D.count * (2 * once + 2) + (cost + (𝐪)))) := by
  refine ManyProofsKit.qb_bind (qb_each fun e => qb_mono _ (FewAlg.queryBound (few_strings _)) (good.life e).plain.2.1) fun _ => ManyProofsKit.qb_bind (qb_each fun _ => FewAlg.queryBound (Life.few_thin (good.life _) ..)) fun _ => ?_
  split; swap; · trivial
  exact ManyProofsKit.qb_bind (few _) fun w => by cases w; exacts [trivial, qb_done (rest_asks run tame ..) _]
/-- **Points are drawn ahead.** -/
theorem pointed_le (E) : expect (labLaw (box K.k 1)) (fun L => Pr (pointed φ f run x u L) (Keyed.Gives E)) ≤ Pr ((grown D x u).bind fun w => (each fun j => (sampling w.2.2 j).made.asExperimentStep).bind fun y =>
    later φ f run x u (y · |>.2) w [] True) (Keyed.Gives E) + (K.k * 3 * (2 * 𝐐 + K.k * 3) : ℕ) * (1 / 2 ^ 256) := by
  have names j := good.labels (K.maker j).1 (K.maker j).2
  refine Kits.laid_ahead (labels := {l | ∃ j, (K.first j).sampleLabel = l}) (c := 2) ?_ (fun _ j => ⟨j, rfl⟩) ⟨grown_asks x u good, fun _ _ t => ?_, fun _ _ => later_asks run x u good tame .., by unfold total; linarith [Nat.zero_le (K.n * once), Nat.zero_le (K.k * once), Nat.zero_le (D.count * once)]⟩
    (fun _ => qb_mono _ (ManyProofsKit.qb_bind (grown_asks x u good) fun _ => later_asks run x u good tame ..) (by unfold total; linarith [Nat.zero_le (K.n * once), Nat.zero_le (K.k * once), Nat.zero_le (D.count * once)]))
    (fun _ _ k => avoids_grown x u good k.free) fun L h ok clear => ?_
  · rintro _ ⟨j, rfl⟩; exact (names j _ false (K.life (K.maker j).1).bare.first).imp (·.2.1) (·.1.2)
  · simp only [sampling, Strategy.run, Transcript.flush]; split
    exacts [⟨by omega, fun _ => trivial⟩, ⟨by omega, fun _ => ⟨by omega, fun _ => trivial⟩⟩]
  rw [pointed, Ride.run_bind, event_bind]
  refine expect_mono _ fun w => ?_
  by_cases one : (fun j => (sampling w.2.2 j).first).Injective; swap
  · simp only [later, ending, one, false_and, if_false, Ride.run_bind, RandomizedOracleAlgorithm.run, PMF.bind_const]; exact gives_none
  refine le_iSup₂_of_le (fun j => (([], points L j), [(cellInput (digestBytes (L (j, .inl 0))) (.coin 0), points L j), ((sampling w.2.2 j).first, L (j, .inl 0))])) ⟨one, fun j => ⟨[], [], fun _ _ => [], fun _ => trivial, ⟨by decide, fun _ _ => trivial⟩, le_rfl, (Twin2.Seals.digestIn_digestBytes _).symm, by rintro _ _ _ _ (_ | ⟨_, ⟨⟩⟩), rfl⟩⟩ (le_iInf fun off => le_of_eq (congrArg (eventProbability · _) ?_))
  have none := none_of off
  simp only [later, Ride.run_bind, (avoids_closed x u good clear ..).values none, each_sure, PMF.pure_bind, ending, one]
  refine congrArg _ (funext fun a => ?_)
  have same v := same_value (d := (proving x u w.2.1 w.2.2 w.1.2 (points L) w.1.1 a.1 a.2 (D.spot v)).made) (have m := good.labels (D.spot v).1.1 (D.spot v).2; have k := chain' (h := h) (clear.first _ _ (m _ false (K.life (D.spot v).1.1).bare.first).1.1
    fun ⟨j, e⟩ => (m _ _ (K.life _).bare.first).2.2.1 e.symm); k.1.bind (clear.free.run _ (aside x u good ..) _ _ _ k.2)) none
  simp only [same]
  split; swap; · rfl
  rw [Ride.run_map, Ride.run_map, rest_shift run tame clear.free (fun e m ⟨j, k⟩ => (names j e false m).2.2.2.2 k) off]; rfl
/-- **Proofs are laid along coins that are drawn ahead.** -/
theorem proved_le (E) : let N := D.count * (2 * (moves + 1) + 1)
    expect (labLaw (box D.count (moves + 1))) (fun L' => Pr (proved φ f run once x u L L') (Keyed.Gives E)) ≤ Pr (pointed φ f run x u L) (Keyed.Gives E) + (N * (2 * 𝐐 + N) : ℕ) * (1 / 2 ^ 256) := by
  have names (p : Fin K.n × Bool) := good.labels p.1 p.2
  refine (laid_ahead (lead := leads D) (fun _ => by simp only [leads, Equiv.apply_symm_apply]) (labels := {l | ∃ p, (K.at' p).label = l}) (pre := (grown D x u).bind fun w => (closed x u (points L) w).bind fun a => .done (w, a)) (job := fun w v => proving x u w.1.2.1 w.1.2.2 w.1.1.2 (points L) w.1.1.1 w.2.1 w.2.2 (D.spot v))
    (rest := fun w => ending φ f run x u (points L) w.2.1 w.2.2 w.1 (sampled L w.1.2.2) (fun j => (sampling w.1.2.2 j).first).Injective) (E := Keyed.Gives E) (Q := 𝐐) ?_ (fun _ v => ⟨_, rfl⟩)
    ⟨ManyProofsKit.qb_bind (grown_asks x u good) fun _ => qb_done (closed_asks x u good ..) _, fun _ _ _ => Life.few_attempts (good.life _) .., fun _ _ => ending_asks run x u tame .., by unfold total; linarith [Nat.zero_le (K.n * once), Nat.zero_le (K.k * once), Nat.zero_le (D.count * once)]⟩
    (fun _ => qb_mono _ (ManyProofsKit.qb_bind (grown_asks x u good) fun _ => ManyProofsKit.qb_bind (asked_asks _) fun _ => after_asks run x u good tame (finish_asks _ _ _ _ _ _ _) ..) (by unfold total; linarith [Nat.zero_le (K.n * once), Nat.zero_le (K.k * once), Nat.zero_le (D.count * once)]))
    (fun _ _ k => (avoids_grown x u good k.free).bind fun _ _ => (avoids_closed x u good k ..).map _) fun L' h ok clear => ?_).trans_eq (by simp only [pointed, later, Ride.assoc]; rfl)
  · rintro _ ⟨p, rfl⟩; exact (names p _ false (K.life p.1).bare.first).imp (·.1) (·.1.1)
  simp only [proved, Ride.run_bind, event_bind, expect_bind, grown_run, expect_map, asked_run, closed_run, expect_pure, RandomizedOracleAlgorithm.run, ends, after_run, finish_run, PMF.pure_bind]
  refine expect_mono _ fun ω => ?_
  split; swap; · exact gives_none
  split; swap; · exact gives_none
  rename_i kept sound
  generalize are : (fun v => DeterministicOracleAlgorithm.evaluate h (piece _ _ _ _ _ _ _ v)) = ys
  unfold packed; split; swap; · exact gives_none
  rename_i all
  refine le_iSup₂_of_le (fun v => ((((ys v).getD default).1, result x u (K.strings h) (points L) (tosses L') ω.1 (D.spot v)), ((ys v).getD default).2)) ⟨fun v v' => ?_, fun v => ?_⟩ (le_iInf fun off => le_of_eq (congrArg (eventProbability · _) ?_)); rotate_left 2
  · rw [ending, if_pos ⟨sound.1, fun _ => kept _⟩, Ride.run_map, rest_shift run tame clear.free (fun e m ⟨p, k⟩ => (names p e false m).2.2.2.1 k) off]
    simp only [Option.elim_some, List.append_nil, Equiv.apply_symm_apply]; rfl
  · have := sound.2.1 (D.spot v) (D.spot v')
    simp only [told, moved, tosses, Equiv.symm_apply_apply] at this
    exact ⟨this.1.trans D.spot.symm.injective.eq_iff.symm, fun a b => this.2 (D.spot.injective.ne a) (D.spot.symm.injective b)⟩
  obtain ⟨p, rfl⟩ := D.spot.symm.surjective v
  have made := (congrFun are _).trans (Option.getD_of_ne_none (Option.isSome_iff_ne_none.1 (all (D.spot.symm p))) default).symm
  have k := kept p
  let y := (K.life p.1.1).held p.2 (x _) (u (under p) (K.strings h p.1.1)) (tried ω.1 p).1 (K.strings h p.1.1) ⟨default, points L (under p), tosses L' p⟩
  obtain ⟨a, b, -⟩ := play_salted (tosses L' p) (given := [y.anchor, y.sealed]) rfl (y.attempts false).2 (half p.2 (tried ω.1 p).2 ⟨2, ·⟩) [] (sent := []) rfl
  have neat := (((good.life _).neat p.2 (x _) (u (under p) (K.strings h p.1.1)) (tried ω.1 p).1 (K.strings h p.1.1)).choose_spec.2 (digestBytes (points L (under p)))).1
  simp only [piece, Equiv.apply_symm_apply] at made ⊢
  refine ⟨[y.anchor, y.sealed], _, _, (Aside.salted default (aside x u good ..)).2, Strategy.regular_salted _ _ _ _ neat.regular, (congrArg _ a).trans_le (neat.short ..).1, b.symm, fun names places _ _ m => ⟨fun n => if_pos ?_, fun _ => rfl⟩, made⟩
  exact List.mem_flatMap.2 ⟨p, by simp, by rw [if_pos rfl]; exact (((good.life _).opened _ _ _ _ _ ⟨default, _, _⟩).2 k).2.2 _ (a ▸ m :) n⟩
/-- **Seals of nothing give the roots.** -/
theorem middle_le (E) : Pr (Again.middle φ f run x u (points L) (tosses L') (more once x u L L')) (Keyed.Gives E) ≤ Pr (proved φ f run once x u L L') (Keyed.Gives E) + (K.k * (𝐐 + K.k) : ℕ) * (1 / 2 ^ 256) := by
  let own := D.own
  let next r (ρ : Fin K.k → Digest) := Again.after φ f run x u (points L) (tosses L') (more once x u L L') r (digestBytes ∘ ρ)
  have free {h} : Free ∅ h Unsealed := unsealed
  have quiet : own.QueryBound 0 := own_quiet good
  have real := marks (ok := Unsealed) (x := fun w j => sealing x u w.2.1 w.2.2 w.1.2 (points L) j) (fun _ _ k => k _ _ rfl) (fun _ => avoids_grown x u good free) (rest := ends φ f run once x u L L') (mid := fun ρ => own.bind (next · ρ))
    (E := Keyed.Gives E) (E' := Keyed.Gives E) (c := 0) fun ρ h => by
      have trees (w : Fin K.k → ℕ → Bytes) := each_map (h := h) (h' := h) (f := fun j => drawList (K.first j).anchor.2.leaves 32) (g := fun j => shownTree (K.first j).anchor.2 (D.lists (tosses L') j) (w j))
        (fun j a => cut (D.lists (tosses L') j) (((K.first j).anchor.2.build fun place => (a place, w j place)).evaluate h)) fun j => (Ride.run_bind ..).trans (congrArg _ (funext fun _ => step_map ..))
      simp only [next, own, add_zero, Ride.run_bind, event_bind, grown_run, draws, expect_map, expect_bind, expect_pure, RandomizedOracleAlgorithm.run, after_run]
      refine expect_mono _ fun r => ?_
      split; swap; · exact gives_none
      rename_i kept
      simp only [more, closing, Ride.run_bind, trees, event_bind, expect_bind, expect_map, finish_run, expect_pure]
      refine expect_mono _ fun a => expect_mono _ fun b => ?_
      split; swap; · exact gives_none
      rename_i sound
      erw [if_pos sound.2.2.1]
      have root j d : digestIn ((told x u (K.strings h) (points L) h (tosses L') r (digestBytes ∘ ρ) d).2 (⟨(K.maker j).1, 0⟩, (K.maker j).2)).1 2 = ρ j :=
        (Twin2.Seals.digestIn_of _ _ _ rfl ((((good.life _).neat ..).choose_spec.2 _).2 false).1).trans (congrArg ρ (good.makes j))
      simp only [root]
      generalize are : flat (fun j => [(sealing x u (K.strings h) (fun j => (build x u (K.strings h) a (D.tree j)).evaluate h) (b ∘ D.tree) (points L) j, ρ j)]) = es
      have off : ∀ z ∈ es, ¬ Unsealed z.1 := fun z m k => by
        obtain ⟨l, m, n⟩ := List.mem_flatten.1 (are ▸ m :); obtain ⟨j, rfl⟩ := (List.mem_ofFn' ..).1 (List.mem_reverse.1 m)
        exact k _ _ (congrArg Prod.fst (List.mem_singleton.1 n))
      have none := none_of off
      have s : K.strings (hashWithValues (es.lookup ·) h) = K.strings h := funext fun _ => same_value (free.string _) none
      have t S d : told x u S (points L) (hashWithValues (es.lookup ·) h) (tosses L') r (digestBytes ∘ ρ) d = told x u S (points L) h (tosses L') r (digestBytes ∘ ρ) d :=
        Prod.ext rfl (funext fun _ => Prod.ext rfl (same_value (free.steps _ _ _ _ (aside x u good ..) _ _) none))
      have p trees told v := same_value (d := piece x u L L' trees (b ∘ D.tree) told v) (h := h) (free.lay _ _ _ _) none
      simp only [ends, after_run, s, t, same_value (only_copied x good free _ _ _ _) none, kept, implies_true, if_true, finish_run, PMF.pure_bind, p]
      erw [if_pos sound, are]
      unfold packed; split; swap; · exact gives_none
      erw [if_pos ‹_›]
      simp only [Option.elim_some, List.append_nil, rest_shift run tame free (fun _ _ => id) off]; rfl
  have toy h a : Only h Unsealed (nothing a) := have k d := chain' (h := h) (free.first (h := h) "" d ⟨by decide, nofun⟩ id)
    Only.bind (only_hash (free.leaf (h := h) _ _ _ (by decide))) ((k _).1.bind ((free.value (k _).2 _).bind (only_pure _)))
  have made := marks (ok := Unsealed) (pre := own.bind fun r => (each fun _ : Fin K.k => (drawBytes 32).bind fun a => (drawBytes 32).bind fun b => (nothing a).asExperimentStep.bind fun y => .done (b, y)).bind fun y => .done (r, y))
    (x := fun w j => bitsOfBytes (sealInput (w.2 j).1 (w.2 j).2)) (fun _ _ k => k _ _ rfl) (fun h => (Avoids.quiet quiet).bind fun _ _ => (Avoids.each fun _ => by exact fun _ _ => Avoids.map (.step (toy _ _)) _).map _)
      (rest := fun w => next w.1) (mid := fun ρ => own.bind (next · ρ))
    (E := (Keyed.Gives E)ᶜ) (E' := (Keyed.Gives E)ᶜ) (c := (K.k * (𝐐 + K.k) : ℕ) * (1 / 2 ^ 256)) fun ρ h => by
      simp only [Ride.run_bind, event_bind, expect_bind, expect_pure, RandomizedOracleAlgorithm.run]
      rw [← expect_const (own.run h) (_ * _), ← expect_add]
      refine expect_mono _ fun r => ?_
      generalize e : RandomizedOracleAlgorithm.run h (each _) = μ
      have fresh j (F : Set (Fin K.k → Bytes × Bytes)) (one : ∀ (o : Fin K.k → Bytes × Bytes) y s s', Function.update o j (s, y) ∈ F → Function.update o j (s', y) ∈ F → s.length = s'.length → s = s') : eventProbability μ F ≤ 1 / 2 ^ 256 := e ▸ one_of j fun o => by
        simp only [Ride.run_bind, Ride.run_step, PMF.pure_bind]
        exact bind_le_on fun a _ => (event_map' ..).trans_le (salt_fresh fun s v s' v' l l' => one _ _ _ _ v v' (l.trans l'.symm))
      have apart := pairs (μ := μ) (v := fun y j => bitsOfBytes (sealInput (y j).1 (y j).2)) fun i j n => fresh i _ fun o y s s' v v' => by
        simp only [Set.mem_ofPred_eq, Function.update_self, Function.update_of_ne n.symm] at v v'; exact seal_inj (v.trans v'.symm)
      refine (unmet (μ := μ) (v := fun y => ((flat fun j => [(bitsOfBytes (sealInput (y j).1 (y j).2), ρ j)]).lookup ·)) (δ := (List.finRange K.k).length * (1 / 2 ^ 256)) (fun z => le_trans (event_mono _ fun y _ m => by_contra fun n => m (lookup_none fun w k c => ?_))
        (union_le μ _ (fun j => {y | bitsOfBytes (sealInput (y j).1 (y j).2) = z}) fun j _ => fresh j _ fun o y s s' v v' => ?_)) _ _ 𝐐 (qb_mono _ (after_asks run x u good tame (more_asks x u L L' good) ..)
        (by unfold total; linarith [Nat.zero_le (K.n * once), Nat.zero_le (K.k * once), Nat.zero_le (D.count * once)]))).trans ?_
      · obtain ⟨l, k, k'⟩ := List.mem_flatten.1 k; obtain ⟨j, rfl⟩ := (List.mem_ofFn' ..).1 (List.mem_reverse.1 k)
        exact n ⟨j, List.mem_finRange j, (congrArg Prod.fst (List.mem_singleton.1 k')).symm.trans c⟩
      · simp only [Set.mem_ofPred_eq, Function.update_self] at v v'; exact seal_inj (v.trans v'.symm)
      refine (add_le_add (le_trans ?_ (add_le_add le_rfl apart)) le_rfl).trans_eq (by rw [add_assoc]; congr 1; simp; ring)
      rw [event_eq μ, ← expect_add]
      refine expect_mono _ fun y => ?_
      split; exacts [le_self_add, (event_le_one ..).trans (by rw [Set.indicator_of_mem (by assumption)]; exact le_add_self)]
  refine (flip (fun _ => prob_compl ..) (prob_compl ..) (made.trans_eq (congrArg (· + _) (MeasureTheory.lintegral_congr fun h => congrArg (eventProbability · _) ?_)))).trans (add_le_add (real.trans_eq (add_zero _)) le_rfl)
  simp only [Again.middle, Again.Plan.own, Ride.run_bind, PMF.bind_bind, RandomizedOracleAlgorithm.run, PMF.pure_bind, asked_run]
  refine congrArg _ (funext fun r => Eq.symm ((congrArg (PMF.bind · _) (each_map (h := h) (fun _ (y : Bytes × Bytes) => digestBytes (h (bitsOfBytes (sealInput y.1 y.2)))) fun _ => ?_)).trans (PMF.bind_map ..)))
  simp only [Ride.run_bind, Ride.run_step, PMF.pure_bind, PMF.map_bind, RandomizedOracleAlgorithm.run, PMF.pure_map]
  exact congrArg _ (funext fun _ => congrArg _ (funext fun _ => congrArg _ (evaluate_bind ..)))
end FlashProve.Compiler.Kits.Twice
