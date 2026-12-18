-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/KitsHop.lean: at coins that are fixed ahead, the copies change to their simulators one by one. -/
import KL.KitsToyRun
import KL.KitsTree
import KL.KitsCap
set_option autoImplicit false
set_option linter.ambiguousOpen false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
noncomputable section
open scoped ENNReal Classical
namespace FlashProve.Compiler.Kits
open VerifiableInference Ride Counted Star
open RandomizedOracleAlgorithm (each)
attribute [-simp] evaluate_hash
local notation "RA" => RandomizedOracleAlgorithm
open Function Prob
variable {Report Tail : Type} [Fintype Tail] [Nonempty Tail] {K : Kits Report Tail} (more : K.Told → RA (Option ((Fin K.n → Bool → Bytes) × Entries)))
abbrev wider (K : Kits Report Tail) : Interface := (Ride.Linked Unit Report).also (Fin K.k → Bytes × Bytes)
/-- It reads heads and moves off the files on empty anchors, and puts other proofs behind the heads. -/
def reading (p : Fin K.n → Commitment × K.wider.Published) : RA (K.face.Published × Entries × (Fin K.n → Bool → Bytes)) := (each fun e => (drawString (K.life e).pieces).asExperimentStep).bind fun s =>
  let f e := Fixed.fileOf (p e).2.1; let n e c := 66 + ((K.life e).part c).indexLength
  (more fun e => (s e, fun c => ((f e c).take 66, ((decode (α := Unit) (((f e c).drop (n e c)).drop 128)).getD ((), [])).2))).bind fun w =>
    let w := w.getD (fun _ _ => [], []); let W e c := (f e c).take (n e c) ++ w.1 e c
    .done (fun e => ((p e).1, (p e).2.1.map (reset (W e))), w.2, W)
def cover : Cover (K.wider.all fun e => Option (K.life e).T.Mode) K.face.Published := rewriting (I := Ride.Linked Unit Report) (reading more) (fun W e => resetFile (W e)) fun W e => Prod.map (reset (W e)) id
variable {more} {bounds sizes moves once asks} (good : K.Good bounds sizes moves once asks) {F : ∀ e, Fixed (K.life e)} {b : Bool} {tails : Fin K.k → List Bytes → Tail} {z : Fin K.k → Digest} {limits} (run : Run K.face limits)
include good in
theorem covered (same : ∀ e c, (F e).tails b c = tails (K.of e c) ∧ (F e).z c = z (K.of e c)) {c : Star.Layer K.face} {c' : Star.Layer (K.wider.all fun e => Option (K.life e).T.Mode)} {φ} {φ' : (∀ e, (K.life e).T.Randomness × Salts) → c'.State} {a : RA _}
    (first : ∀ h, a.run h = ((each fun _ => pair).bind fun ν => (each fun e => (F e).begin b (ν ∘ K.of e)).bind fun y => .done (default, fun e => ((y e).1, (y e).2.1, ν), φ' fun e => (y e).2.2)).run h) (none : ∀ r, c'.laid (φ' r) = fun _ => none)
    (along : ∀ h (y : ∀ e, (K.life e).Begun) (r : ∀ e, _) es u u', (∀ e, (F e).Tie h b (y e) (r e)) → ∃ R, Along (((topped c).world u).at h) ((((cover more).upon c').world u').at h) (fun b => limits.admits b.mode (b.members.map (·.1))) R ∧
      ∀ k q, R k q 0 (es, φ y) (((es, fun e c => ((y e).2.at c).weightsFile), []), φ' r)) (E) :
    VerifiableInference.Prob (middle φ run (fun e => (F e).secret b) tails z (fun e => (F e).τ) more) (Keyed.Gives E) ≤
      VerifiableInference.Prob ((((cover more).upon c').world ((cover more).begin c' a)).experiment run.scheduler run.adversary run.batchCount) E := le_of_le_of_eq (prob_le fun h => by
  have drop {μ : PMF (ServiceView K.face)} : Lift (PMF.pure Option.none) μ (fun _ o v => ∀ x ∈ o, x = v) 0 := PMF.bind_pure μ ▸ Lift.skip fun _ _ => .pure nofun
  suffices k : Lift _ _ (fun _ o v => ∀ x ∈ o, x = v) 0 by
    rw [event_eq, event_eq, Keyed.gives]
    refine k _ _ (fun o => ?_) fun _ o v r => ?_ <;> cases o
    exacts [zero_le, by dsimp only [Option.elim, Set.indicator]; split <;> simp, zero_le, r _ rfl ▸ le_self_add]
  let put (ν : Fin K.k → Bytes × Bytes) e (r : (K.life e).T.Randomness × Salts) := (r.1, written (ν (K.of e false)) (ν (K.of e true)) r.2)
  let sealed (x : Bytes × Bytes) := (hash (sealInput x.2 ((nothing x.1).evaluate h))).evaluate h
  refine .of ((Ride.run_bind ..).trans (congrArg _ (funext fun r => (Ride.run_bind ..).trans ((congrArg (PMF.bind · _) (each_map (h := h) (f := fun _ => pair) (fun _ => sealed) fun _ => ?_)).trans (PMF.bind_map ..)))))
    ((Ride.run_bind ..).trans ((congrArg (PMF.bind · _) ((Ride.run_bind ..).trans ((congrArg (PMF.bind · _) ((first h).trans ((Ride.run_bind ..).trans ((congrArg _ (funext fun ν => (Ride.run_map ..).trans ((congrArg _ (each_map (h := h) (f := fun e => (K.life e).honest.sample)
      (fun e r => (((F e).made h b (put ν e r) false).commitment, Life.Kept.files ([], (F e).made h b (put ν e r) false, (F e).made h b (put ν e r) true), put ν e r)) fun e => ?_)).trans (PMF.map_comp ..)))).trans (PMF.bind_comm ..))))).trans
      (PMF.bind_bind ..)))).trans (PMF.bind_bind ..))) (.both fun r m => .of rfl ((congrArg (PMF.bind · _) (PMF.bind_bind ..)).trans (PMF.bind_bind ..)) (.both fun ν m' => ?_))
  · simp only [pair, sealed, Ride.run_bind, run_step, RandomizedOracleAlgorithm.run, PMF.map_bind, PMF.pure_map]
    exact congrArg _ (funext fun _ => congrArg _ (funext fun _ => congrArg _ (evaluate_bind ..)))
  · refine (Ride.run_bind ..).trans (congrArg _ (funext fun r => (step_map ..).trans ?_)); rw [Fixed.shown_eq (good.life e)]; rfl
  let s e := (drawString (K.life e).pieces).evaluate h
  refine .of ((Ride.run_bind ..).trans ((congrArg (PMF.bind · _) (each_sure ..)).trans (PMF.pure_bind ..))) rfl ?_
  by_cases keeps : ∀ e, (F e).Keeps b (r e).1 (s e); swap
  · rw [dif_neg fun all => keeps fun e c => ?_]; · exact drop
    have := all e c
    cases c <;> simp only [cond, Life.thin, evaluate_bind, evaluate_pure, ← (same e _).1, ← (same e _).2] at this <;> exact by_contra fun no => by erw [if_neg no] at this; cases this
  have facts e c := ((F e).release_eq (good.life e) b c (r e) (s e) h (half c (put ν e (r e)).2) (written_half (ν ∘ K.of e) _ c).2.2
    (written_long (pair_long (mem_each m' _)) (pair_long (mem_each m' _)) (Fixed.long (good.life e) (mem_each m e)) c)).2 (keeps e)
  choose C tree head result l thin long index salts long' made using facts
  generalize ey : (fun e => DeterministicOracleAlgorithm.evaluate h _ : Fin K.n → List Bytes × (Bool → Option _)) = y
  obtain rfl : (fun e => (s e, fun c => some ((head e c, l e c), released _ (C e c) (tree e c) (head e c) (result e c)))) = y := Eq.symm (ey.symm.trans (funext fun e => by
    simp only [evaluate_bind, evaluate_pure]
    refine Prod.ext rfl (funext fun c => ?_)
    have := thin e c; erw [(written_half (ν ∘ K.of e) _ c).1, (written_half (ν ∘ K.of e) _ c).2.1, (same e c).1, (same e c).2] at this
    cases c <;> exact this))
  clear ey
  replace made e c : (F e).made h b (put ν e (r e)) c = _ := made e c
  have both e c : (head e c ++ (result e c).1).length = 66 + ((K.life e).part c).indexLength := by rw [List.length_append, long, index]
  have file e c : Fixed.fileOf (Life.Kept.files ([], (F e).made h b (put ν e (r e)) false, (F e).made h b (put ν e (r e)) true)) c = head e c ++ (result e c).1 ++ (salts e c ++ code ((), l e c)) := by rw [made, made]; cases c <;> rfl
  have short e c rest : (head e c ++ (result e c).1 ++ rest).take 66 = head e c := by rw [List.append_assoc, List.take_left' (long e c)]
  rw [dif_pos (by exact fun _ _ => rfl)]
  simp only [comp_def, PMF.pure_bind, none, values_none, show (cover more).start = fun y => (reading more y).bind fun z => .done (z.1, z.2, []) from rfl, reading, Ride.run_bind, each_sure, RandomizedOracleAlgorithm.run, PMF.bind_bind, Option.get_some, file, short, fun e c => List.take_left' (l₂ := salts e c ++ code ((), l e c)) (both e c), fun e c => List.drop_left' (l₂ := salts e c ++ code ((), l e c)) (both e c), fun e c => List.drop_left' (l₂ := code ((), l e c)) (long' e c), decode_code, Option.getD_some]
  simp only [made]
  erw [Ride.run_map, Ride.run_map, Ride.run_bind, each_sure, PMF.pure_bind, Ride.run_map, PMF.map_comp, PMF.map_comp, PMF.bind_map]
  refine .both fun w _ => ?_
  obtain _ | w := w; · exact drop
  let y e : (K.life e).Begun := (r e, s e, released ((K.life e).part false) (C e false) (tree e false) (head e false) (result e false) (w.1 e false), released ((K.life e).part true) (C e true) (tree e true) (head e true) (result e true) (w.1 e true))
  obtain ⟨R, u, v⟩ := along h y (fun e => put ν e (r e)) w.2 _ ((cover more).begin c' a) fun e => ⟨rfl, rfl, fun c => ⟨_, _, _, _, w.1 e c, _, both e c, by cases c <;> rfl, made e c⟩⟩
  have e : (fun e c => ((y e).2.at c).weightsFile) = fun e c => head e c ++ (result e c).1 ++ w.1 e c := funext₂ fun e c => by cases c <;> rfl
  rw [e] at v
  refine .of ((Ride.run_map ..).trans (congrArg _ (World.steps_at ..))) ((World.steps_at ..).trans (PMF.bind_pure _).symm) ((u.steps run.fits _ _ _ _ _ _ _ _ _ (run.bounded ..) (v ..)).bind ?_)
  rintro _ _ _ rfl; exact .pure fun _ k => (Option.some.inj k).symm) (add_zero _)
variable (K) in
def hopError (bounds : Fin K.n → HidingBounds) (sizes : ProverSizes) (moves once asks b q : ℕ) : ℝ≥0∞ := let Q := q + K.n * once + (K.n + b) * turn sizes once asks
  ∑ e, (hidingErrorWithLinks (bounds e) ⟨0, sizes.states + 2 * moves + 8, sizes.oracles + moves, sizes.slots, 16 * once + 64, sizes.batch⟩ 1 ⟨0, (K.life e).batches⟩ (K.life e).batches Q +
    (4 * sizes.slots * ((K.life e).batches * Q + b * b * (4 * sizes.slots)) : ℕ) * (1 / 2 ^ 256))
theorem hop {bounds sizes moves once asks} (good : K.Good bounds sizes moves once asks) {x : K.Secrets} (valid : ∀ e, (K.life e).bare.Valid (x e)) {tails tails' z τ}
    (alike : ∀ e c s, let A := K.life e; let j := K.of e c; A.seen c (x e) (tails j s) s (τ e c) = A.seen c A.bare.blank (tails' j s) s (τ e c) ∧
      A.answer c (x e) (tails j s) s (digestBytes (z j)) = A.answer c A.bare.blank (tails' j s) s (digestBytes (z j)))
    {more cost} (few : ∀ y, (more y).QueryBound cost) {b q p} (most : ∀ e, (K.life e).batches ≤ b) (run : Run K.face (Limits.all (fun e => (K.life e).node.takes) b q p)) (E) : let last := VerifiableInference.Prob (middle (feigned x) run K.blank tails' z τ more)
    VerifiableInference.Prob (middle (real x) run x tails z τ more) (Keyed.Gives E) ≤ last (Keyed.Gives E) + last {none} +
      (K.hopError bounds sizes moves once asks b (q + cost) + 2 * (b + 1) * ∑ e, (lost x tails z τ e + lost K.blank tails' z τ e)) := by
  intro last
  let F e : Fixed (K.life e) := ⟨x e, fun b c => bif b then tails' (K.of e c) else tails (K.of e c), z ∘ K.of e, τ e⟩
  have fine e := ((F e).nodeGood (good.life e) (valid e) (alike e)).some
  let draw : RA (Fin K.k → Bytes × Bytes) := each fun _ => pair
  have quiet : draw.QueryBound 0 := qb_each fun _ => pair_quiet
  let set e (ν : Fin K.k → Bytes × Bytes) (κ : Bool → Bytes × Bytes) := update (update ν (K.of e true) (κ true)) (K.of e false) (κ false)
  have back e ν κ : set e ν κ ∘ K.of e = κ := funext fun c => by cases c <;> simp [set, (good.two e).symm]
  have law e : lawOf draw = (lawOf pair).bind fun x => (lawOf pair).bind fun y => (lawOf draw).map (set e · fun c => bif c then y else x) := by
    have k j : lawOf draw = (lawOf pair).bind fun x => (lawOf draw).map (update · j x) := each_first j fun _ _ => rfl
    conv_lhs => rw [k (K.of e false), k (K.of e true)]
    simp only [PMF.map_bind, PMF.map_comp]; rfl
  let s e : Service (K.wider.moded (Option (K.life e).T.Mode)) := ((F e).node.service false).also fun _ => draw
  let P e : Program (K.wider.moded (Option (K.life e).T.Mode)) _ _ := (F e).node.program.also fun _ => draw
  let u e ν : RA (_ × _ × (s e).State) := ((F e).begin false (ν ∘ K.of e)).bind fun y => .done (y.1, y.2.1, [], none, y.2.2, [])
  let u' e ν : RA (_ × _ × (P e).State) := ((F e).begin true (ν ∘ K.of e)).bind fun y => .done (y.1, y.2.1, fun _ => none, [], (none, y.2.2), [])
  have asked e b κ : ((F e).begin b κ).QueryBound (turn sizes once asks) := Nat.zero_add (turn ..) ▸ ManyProofsKit.qb_bind (Life.quiet (good.life e)).1 fun _ => qb_done (Node.start_asks (fine e) ..) _
  have tells e : (F e).node.tells false = (K.life e).node.tells (x e) := funext fun | ⟨some _, _⟩ | ⟨none, _⟩ => rfl
  have all := shared (I := Ride.Linked Unit Report) (s := s) (P := P) (u := u) (u' := u') (b := b) (q := q + (K.n * once + cost)) (p := p) (admits := fun e => (K.life e).node.takes) (fun e => (K.life e).node.tells (x e)) (fun ν e => let k := Node.meet (fine e) false le_rfl b; { k with
      real := ⟨qb_done (qb_done (asked ..) _) _, k.real.2⟩
      made := ⟨qb_done (qb_done (asked ..) _) _, k.made.2⟩
      start h y m := by
        obtain ⟨_, v, rfl⟩ := mem_map_run m; obtain ⟨_, -, rfl⟩ := mem_map_run v
        exact ⟨rfl, fun k le => ⟨0, ⟨[], le_rfl, fun _ c => absurd rfl c⟩, by simp only [Node.shut, List.countP_nil]; nlinarith⟩⟩ }) quiet (set := fun e ν κ => set e ν (κ ∘ K.of e))
    (fun e => by
      refine (congrArg (PMF.bind · _) (law e)).trans (Eq.trans ?_ (law e).symm)
      simp only [PMF.bind_bind, PMF.bind_map, comp_def (PMF.map _), comp_def (fun _ => PMF.map _ _), back, PMF.bind_const]) (fun e ν κ => by simp only [u, u', back, and_self]) fun e => by
    have k := near_also (c := plainly ((F e).node.service false)) (tells e ▸ Node.capped rfl (Node.near (fine e) rfl (K.life e).batches (q + (K.n * once + cost) + (K.n + b) * turn sizes once asks) p) b)
      (more := fun y => draw.bind fun ν => .done (set e ν (Fixed.read (K.life e) y))) fun _ => qb_done quiet _
    have one h := run_quiet h (fun _ _ => false) _ quiet
    have start b h : ((F e).node.service b).start.run h = ((K.life e).honest.sample.run h).map fun r => let y := ((F e).honest.release (K.life e).bare.first b r).evaluate h; (y.1, y.2, [], none, r, []) :=
      (Ride.run_map ..).trans ((congrArg _ ((Ride.run_map ..).trans ((congrArg _ ((Ride.run_bind ..).trans (congrArg _ (funext fun _ => step_map ..)))).trans (PMF.map_comp ..)))).trans (PMF.map_comp ..))
    have left {σ : Type} b (g : _ → σ) h : (draw.bind (shows (I := Ride.Linked Unit Report) fun ν => ((F e).begin b (ν ∘ K.of e)).bind fun y => .done (y.1, y.2.1, g y.2.2))).run h =
        (lawOf draw).bind fun ν => (((F e).begin b (ν ∘ K.of e)).run h).map fun y => (y.1, (y.2.1, ν), g y.2.2) := by
      simp only [shows, Ride.run_bind, RandomizedOracleAlgorithm.run, PMF.bind_bind, PMF.pure_bind, one]; rfl
    have right {σ X : Type} {h} {a : RA (Commitment × List ProofFiles × σ)} {μ : PMF X} {f} (e' : a.run h = μ.map f) : (a.bind fun y => (draw.bind fun ν => .done (set e ν (Fixed.read (K.life e) y.2.1))).bind fun ν => .done (y.1, (y.2.1, ν), y.2.2)).run h =
        μ.bind fun r => (lawOf draw).map fun ν => ((f r).1, ((f r).2.1, set e ν (Fixed.read (K.life e) (f r).2.1)), (f r).2.2) := by
      simp only [e', Ride.run_bind, RandomizedOracleAlgorithm.run, PMF.bind_bind, PMF.pure_bind, PMF.bind_map, one]; rfl
    refine (((same_start _ (fun h => ?_) _).trans k).trans (same_start _ (fun h => ?_) _)).near
    · exact (left false (fun r => ([], none, r, [])) h).trans ((Fixed.begin_law (good.life e) (set e) (· ∘ K.of e) (back e) (law e) fun y ν => (y.1, (y.2.1, ν), ([], none, y.2.2, []))).trans (right (start false h)).symm)
    exact (right ((Ride.run_map ..).trans ((congrArg _ ((Node.start_blank (fine e)).trans ((congrArg _ (start true h)).trans (PMF.map_comp ..)))).trans (PMF.map_comp ..)))).trans
      ((Fixed.begin_law (good.life e) (set e) (· ∘ K.of e) (back e) (law e) fun y ν => (y.1, (y.2.1, ν), ((fun _ => none, [], (none, y.2.2), []), []))).symm.trans
        (Eq.symm ((Ride.run_map ..).trans ((congrArg _ (left true (fun r => (fun _ => none, [], (none, r), [])) h)).trans ((PMF.map_bind ..).trans (congrArg _ (funext fun _ => PMF.map_comp ..)))))))
  have mid := Cover.near (w := cover more) (c := plainly (together draw s fun e => shows (u e))) all.near (fun _ => qb_done (ManyProofsKit.qb_bind (qb_each fun e => FewAlg.queryBound (few_le (few_strings _) (good.life e).plain.2.1)) fun _ => qb_done (few _) _) _) run E
  have one := covered (more := more) good (F := F) (b := false) run (fun _ _ => ⟨rfl, rfl⟩) (φ := real x) (c' := plainly (together draw s fun e => shows (u e))) (φ' := fun r => (fun e => ([], none, r e, []), [])) (a := (together draw s fun e => shows (u e)).start)
    (fun h => (Ride.run_bind ..).trans (Eq.trans (congrArg _ (funext fun ν => (Ride.run_map ..).trans ((congrArg _ (each_map _ fun e => (Ride.run_map ..).trans ((congrArg _ (Ride.run_map ..)).trans (PMF.map_comp ..)))).trans ((PMF.map_comp ..).trans (Eq.symm (Ride.run_map ..)))))) (Ride.run_bind ..).symm))
    (fun _ => rfl) (fun h y r es _ _ tie => ⟨_, paired (I := Ride.Linked Unit Report) _ _ _ es (fun e => (F e).serves_batch (good.life e) (tie e)) fun e => (F e).serves_part, fun _ _ => ⟨_, _, _, rfl, rfl, fun _ => ⟨_, [], rfl, rfl⟩, rfl⟩⟩) E
  have two := covered (more := more) good (F := F) (b := true) run (fun _ _ => ⟨rfl, rfl⟩) (φ := feigned x) (c' := (programs draw P fun e => shows (u' e)).layer (leakOfAll fun e => (K.life e).node.tells (x e)))
    (φ' := fun r => ((fun e => (fun _ => none, [], (none, r e), []), []), [])) (a := (programs draw P fun e => shows (u' e)).begin _)
    (fun h => (congrArg (RandomizedOracleAlgorithm.run h) (Ride.assoc ..)).trans ((Ride.run_bind ..).trans (Eq.trans (congrArg _ (funext fun ν => (congrArg (RandomizedOracleAlgorithm.run h) (Ride.assoc ..)).trans ((Ride.run_map ..).trans
      ((congrArg _ (each_map _ fun e => (Ride.run_map ..).trans ((congrArg _ (Ride.run_map ..)).trans (PMF.map_comp ..)))).trans ((PMF.map_comp ..).trans (Eq.symm (Ride.run_map ..))))))) (Ride.run_bind ..).symm)))
    (fun _ => funext fun _ => List.findSome?_eq_none_iff.2 fun _ _ => rfl) (fun h y r es _ _ tie => ⟨_, paired' (I := Ride.Linked Unit Report) _ _ _ es _ (by rintro _ _ _ ⟨_, _, _, rfl, rfl⟩; rfl)
      (fun e σ σ' m l l' => (F e).drafts_batch (good.life e) (fine e) (tie e) σ σ' m l' l) fun e => (F e).drafts_part, fun _ _ => ⟨_, _, _, _, rfl, rfl, fun _ => ⟨_, _, [], rfl, rfl⟩, rfl⟩⟩) Eᶜ
  refine one.trans (mid.trans (add_le_add ?_ ?_))
  · refine (ENNReal.add_le_add_iff_right (ne_top_of_le_ne_top ENNReal.one_ne_top (le_of_le_of_eq le_add_self (prob_compl _ E)))).1 ((prob_compl _ E).trans_le (le_trans ?_ (add_le_add le_rfl two)))
    refine le_trans ?_ (add_le_add (prob_union _ _ _) le_rfl)
    refine (prob_compl _ (Keyed.Gives Eᶜ)).ge.trans ((add_comm ..).trans_le (add_le_add (prob_mono fun _ => event_mono _ fun o _ => ?_) le_rfl))
    obtain _ | v := o <;> simp [Keyed.Gives]
  rw [hopError, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun e _ => le_of_eq_of_le ?_ (add_le_add le_rfl (mul_le_mul_left (mul_le_mul_right (add_le_add (Nat.cast_le.2 (most e)) le_rfl) _) _))
  rw [show lost x tails z τ e = mean (K.life e).pieces ((F e).lost false) from rfl, show lost K.blank tails' z τ e = mean (K.life e).pieces ((F e).lost true) from rfl]
  generalize mean _ ((F e).lost false) + _ = ε
  have key (b x c d e f : ℝ≥0∞) : 2 * ((b + ((0 : ℕ) + 1)) * (x + ε) + c + d + e + f) = 2 * ((b + ((0 : ℕ) + 1)) * x + c + d + e + f) + 2 * (b + 1) * ε := by push_cast; ring
  rw [show q + (K.n * once + cost) = q + cost + K.n * once by omega, hidingErrorWithLinks, key]
  show 0 + (hidingErrorWithLinks (bounds e) ⟨0, _, _, _, _, _⟩ 1 ⟨0, _⟩ _ _ + _ + _ + 0) + _ = _
  generalize hidingErrorWithLinks .. = v, (1 / 2 ^ 256 : ℝ≥0∞) = u
  push_cast; ring
end FlashProve.Compiler.Kits
