-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/AgainHop.lean: at coins that are fixed ahead, copies with further tries change to their simulators. After KL/KitsHop. -/
import KL.AgainBetween
set_option autoImplicit false
set_option linter.ambiguousOpen false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
noncomputable section
open scoped ENNReal Classical
namespace FlashProve.Compiler.Again.Hop
open VerifiableInference Ride Counted Star Kits
open RandomizedOracleAlgorithm (each)
attribute [-simp] evaluate_hash
local notation "RA" => RandomizedOracleAlgorithm
open Function Prob Plan
variable {Report Tail X : Type} [Fintype Tail] [Nonempty Tail] {K : Kits Report Tail} {D : Plan K} {bounds sizes moves once asks} (good : D.Good bounds sizes moves once asks) (G : At D) (b : Bool)
  {c : Star.Layer K.face} (φ : (∀ e, (K.life e).Begun) → c.State) (f : D.Files → X) {limits : Limits K.face.Mode} (run : Run (K.face.also X) limits) (more : D.Told → RA (Option ((D.Tie → Bytes) × Entries)))
abbrev tryOf (e) (i : Fin (D.tries e)) : Fixed (K.life e) := try' (fixed G e) (fun i c => G.τ (⟨e, i⟩, c)) i.succ
def namesOf (p : List ProofFiles) (c : Bool) : Bytes := let f := p.headD CodeToy.Argument.noFiles; bif c then f.safeguardNames else f.names
def standing (s : Fin K.n → List Bytes) (ρ : ∀ e, Bool → Fin (D.tries e) → Pick (K.life e)) : RA (Steps D) := each fun e => each fun i => each fun j => let A := K.life e; let P := A.part (j != 0)
  fresh A.trees A.leaves (G.τ (⟨e, i.succ⟩, j != 0)) P.anchor.1 P.sealName (attempt (tryOf G e i) (j != 0) (s e) (ρ e (j != 0) i))
/-- It reads heads, moves and stand-ins off the files on empty anchors, makes the further tries from the stand-ins, and puts other proofs behind the heads. -/
def reread (p : Fin K.n → Commitment × K.wider.Published) : RA ((K.face.Published × X) × Entries × (Fin K.n → Bool → Bytes)) := (each fun e => (drawString (K.life e).pieces).asExperimentStep).bind fun s =>
  let file e := Fixed.fileOf (p e).2.1; let n e c := 66 + ((K.life e).part c).indexLength
  let d e c := (@decode (toys good G e).α (toys good G e).few (((file e c).drop (n e c)).drop 128)).getD (fun _ => Classical.arbitrary _, [])
  (standing G s fun e c => (d e c).1).bind fun L => let seen e i c := view (tryOf G e i) c (s e) ((d e c).1 i)
  let head (q : D.Tie) : Bytes := Fin.cases ((file q.1.1 q.2).take 66) (fun i => (seen q.1.1 i q.2).options ++ ((file q.1.1 q.2).take 66).drop 2) q.1.2
  (more (s, fun q => (head q, Fin.cases (d q.1.1 q.2).2 (fun i => L q.1.1 i (side q.2)) q.1.2))).bind fun w =>
    let w := w.getD (fun _ => [], []); let W e c := (file e c).take (n e c) ++ w.1 (⟨e, 0⟩, c)
    let weights e (i : Fin (D.tries e)) c := head (⟨e, i.succ⟩, c) ++ (seen e i c).index ++ w.1 (⟨e, i.succ⟩, c); let names e i c := (namesOf (p e).2.1 c).take 36 ++ (seen e i c).values.headD []
    .done ((fun e => ((p e).1, (p e).2.1.map (reset (W e))), f fun e i => [⟨weights e i false, names e i false, [], [], ((p e).2.1.headD CodeToy.Argument.noFiles).safeguardCommitment, weights e i true, names e i true⟩]), w.2, W)
abbrev plainCover (K : Kits Report Tail) := Kits.cover (K := K) fun _ => .done none
def cover' : Cover (K.wider.all fun e => Option (K.life e).T.Mode) (K.face.Published × X) := let w := plainCover K; ⟨w.State, fun y => (reread good G f more y).bind fun z => .done (z.1, z.2, []), w.top, w.next, w.file, w.part⟩
variable {more} in
theorem reread_asks {cost} (few : ∀ y, (more y).QueryBound cost) (y) : ((cover' good G f more).start y).QueryBound (K.n * once + (D.count * once + cost)) := by
  have k (s ρ) : (standing G s ρ).QueryBound (D.count * once) := by
    have one e i j : (fresh (K.life e).trees (K.life e).leaves (G.τ (⟨e, Fin.succ i⟩, j != 0)) ((K.life e).part (j != 0)).anchor.1 ((K.life e).part (j != 0)).sealName (attempt (tryOf G e i) ((j : Fin 2) != 0) (s e) (ρ e (j != 0) i))).QueryBound once :=
      fresh_asks _ _ _ (((good.kits.life e).neat ..).choose_spec.2 _).1.asks
    refine qb_mono _ ((under_all (Z := Unit) (q := 0) (c := fun e => D.tries e * (2 * once)) (ε := 0) (fun _ _ _ _ _ _ _ _ _ _ _ _ => le_self_add) fun e _ => have := qb_each fun i => qb_each (one e i); ⟨this, this⟩).2 ()).1 ?_
    rw [← Finset.sum_mul, count_eq]; nlinarith
  exact qb_done (ManyProofsKit.qb_bind (qb_each fun e => FewAlg.queryBound (few_le (few_strings _) (good.kits.life e).plain.2.1)) fun _ => ManyProofsKit.qb_bind (k ..) fun _ => qb_done (few _) _) _
theorem lost_eq (e) : lost (fun e => (fixed G e).secret b) (G.T b) G.z G.τ e = mean (K.life e).pieces ((toys good G e).lost b) := congrArg (mean _) (funext fun s => congrArg (eventProbability _) (Set.ext fun o => not_congr (keeps_iff (F := fixed G e) (υ := fun i c => G.τ (⟨e, i⟩, c)) (few := (good.retry e).few) (b := b) (o := o) (s := s)).symm))
omit good G b φ f run more in
theorem made_at {A : Life Report Tail} (F : Many A) {bounds} (good : A.Good bounds sizes moves once asks) (b c) (r : F.R × Salts) (h) (κ : Bool → Bytes × Bytes) (pairs : ∀ c, (κ c).1.length = 32 ∧ (κ c).2.length = 32) (long : ∀ i, (r.2 i).length = 32) :
    let s := (drawString A.pieces).evaluate h; let sealed := (sealing (κ c)).evaluate h; let y := F.secret b; let t := F.tails b c s; let o := (F.first r.1, r.2); let u := (A.copied c y o s).evaluate h
    let head := (A.tries c y t o.1 s (digestBytes (F.z c)) false).1 ++ sealed ++ u.2; let res := (A.result c y t s (F.z c) (F.τ c) o.1).1
    F.Keeps b r.1 s → head.length = 66 ∧ res.1.length = (A.part c).indexLength ∧ ∃ salts : Bytes, salts.length = 128 ∧ F.made h b (r.1, written (κ false) (κ true) r.2) c =
      released (A.part c) (((A.part c).commitment sealed).evaluate h) u.1 head res (salts ++ code (F.tell b c r.1 s, (steps (F.τ c) (A.part c).anchor.1 (A.part c).sealName (A.attempts c y t o s (F.z c) false).2 0 []).evaluate h)) := by
  intro s sealed y t o u head res keeps
  obtain ⟨_, _, _, result, _, thin, long', index, salts, long'', made⟩ := (F.release_eq good b c r s h (half c (written (κ false) (κ true) r.2)) (written_half κ _ c).2.2 (written_long (pairs _) (pairs _) long c)).2 keeps
  have e : sealed = (hash (Kits.sealInput (κ c).2 ((nothing (κ c).1).evaluate h))).evaluate h := evaluate_bind ..
  rw [(written_half κ _ c).1, (written_half κ _ c).2.1, ← e, thin_eq, thinWith_at] at thin
  obtain ⟨v, v'⟩ := Prod.mk.inj (Option.some.inj ((if_pos (keeps.1 c)).symm.trans thin)); obtain ⟨rfl, rfl⟩ := Prod.mk.inj v
  exact ⟨long', ((good.opened c _ _ _ s (F.coins c)).2 (keeps.1 c)).1, salts, long'', made.trans (congrFun v'.symm _)⟩
omit good G b in
theorem finish_some {r S} (Y : D.Tie → (Bytes × List Star.Step) × (Bytes → Release ℕ)) : finish φ f run more r S (fun v => some (Y (D.spot v))) = (more (S, fun p => (Y p).1)).bind fun w => w.elim (.done none) fun w =>
    (rest φ f run r S (fun p => (Y p).2 (w.1 p)) w.2).bind fun v => .done (some v) := by
  rw [finish, dif_pos (by exact fun _ => rfl)]; simp only [Option.get_some, Equiv.apply_symm_apply]
theorem covered' {c' : Star.Layer (K.wider.all fun e => Option (K.life e).T.Mode)} {φ' : Draws D → c'.State} {a : RA (Commitment × _ × c'.State)}
    (first : ∀ h, a.run h = ((each fun _ => Kits.pair).bind fun ν => (each fun e => (toys good G e).begin b (ν ∘ K.of e)).bind fun y => .done (default, fun e => ((y e).1, (y e).2.1, ν), φ' fun e => (y e).2.2)).run h) (none : ∀ r, c'.laid (φ' r) = fun _ => none)
    (along : ∀ h (y : ∀ e, (K.life e).Begun) (r : Draws D) es u u', (∀ e, (toys good G e).Tie h b (y e) (r e)) → ∃ R, Along (((topped c).world u).at h) ((((plainCover K).upon c').world u').at h) (fun b => limits.admits b.mode (b.members.map (·.1))) R ∧
      ∀ k q, R k q 0 (es, φ y) (((es, fun e c => ((y e).2.at c).weightsFile), []), φ' r)) (E) :
    VerifiableInference.Prob (between good G b φ f run more true) (Keyed.Gives E) ≤
      VerifiableInference.Prob ((((cover' good G f more).upon c').world ((cover' good G f more).begin c' a)).experiment run.scheduler run.adversary run.batchCount) E := le_of_le_of_eq (prob_le fun h => by
  have drop {μ : PMF (ServiceView (K.face.also X))} : Lift (PMF.pure Option.none) μ (fun _ o v => ∀ x ∈ o, x = v) 0 := PMF.bind_pure μ ▸ Lift.skip fun _ _ => .pure nofun
  suffices k : Lift _ _ (fun _ o v => ∀ x ∈ o, x = v) 0 by
    rw [event_eq, event_eq, Keyed.gives]
    refine k _ _ (fun o => ?_) fun _ o v r => ?_ <;> cases o
    exacts [zero_le, by dsimp only [Option.elim, Set.indicator]; split <;> simp, zero_le, r _ rfl ▸ le_self_add]
  let F := toys good G; let W := ((cover' good G f more).upon c').world ((cover' good G f more).begin c' a)
  have few' : ∀ e, Countable (F e).α := fun e => (F e).few
  let put (ν : Fin K.k → Bytes × Bytes) (r : Draws D) : Draws D := fun e => ((r e).1, written (ν (K.of e false)) (ν (K.of e true)) (r e).2)
  let shown ν r : Fin K.n → Commitment × K.wider.Published := fun e => (((F e).made h b (put ν r e) false).commitment, Life.Kept.files ([], (F e).made h b (put ν r e) false, (F e).made h b (put ν r e) true), ν)
  have start : a.run h = ((each fun e => (F e).honest.sample).run h).bind fun r => ((each fun _ => Kits.pair).run h).map fun ν => (default, shown ν r, φ' (put ν r)) := by
    have one ν : (each fun e => (F e).begin b (ν ∘ K.of e)).run h = ((each fun e => (F e).honest.sample).run h).map fun r e => ((shown ν r e).1, (shown ν r e).2.1, put ν r e) :=
      each_map (f := fun e => (F e).honest.sample) (fun e (r : (F e).R × Salts) => let r : (F e).R × Salts := (r.1, written (ν (K.of e false)) (ν (K.of e true)) r.2); (((F e).made h b r false).commitment, Life.Kept.files ([], (F e).made h b r false, (F e).made h b r true), r)) fun e => by
        refine (Ride.run_bind ..).trans (congrArg _ (funext fun r => (step_map ..).trans ?_)); rw [Many.shown_eq (good.kits.life e)]; rfl
    rw [first, Ride.run_bind]
    exact (congrArg _ (funext fun ν => (Ride.run_map ..).trans ((congrArg _ (one ν)).trans (PMF.map_comp ..)))).trans (PMF.bind_comm ..)
  have right : (W.experiment run.scheduler run.adversary run.batchCount).run h = ((each fun e => (F e).honest.sample).run h).bind fun r => ((each fun _ => Kits.pair).run h).bind fun ν => ((reread good G f more (shown ν r)).run h).bind fun y =>
      (W.steps run.scheduler (run.adversary default y.1) run.batchCount { commitment := default, published := y.1 } ((y.2, []), φ' (put ν r))).run h := by
    refine (Ride.run_bind ..).trans ((congrArg (PMF.bind · _) ((Ride.run_bind ..).trans (congrArg (PMF.bind · _) start))).trans ?_)
    simp only [PMF.bind_bind, PMF.bind_map, comp_def, none, values_none, Ride.run_bind, RandomizedOracleAlgorithm.run, PMF.pure_bind, show (cover' good G f more).start = fun y => (reread good G f more y).bind fun z => .done (z.1, z.2, []) from rfl]
    refine congrArg _ (funext fun r => congrArg _ (funext fun ν => ?_))
    erw [Ride.run_map, Ride.run_map, PMF.map_comp, PMF.bind_map]; rfl
  refine .of ((Ride.run_bind ..).trans ((congrArg (PMF.bind · _) (ahead_at good G h)).trans ((PMF.bind_bind ..).trans (congrArg _ (funext fun r => PMF.bind_map ..))))) right (.both fun r m => .both fun ν m' => ?_)
  let s e := (drawString (K.life e).pieces).evaluate h; let w : Ahead D := (r, ν, s); let sealed j := (sealing (ν j)).evaluate h
  by_cases keeps : All good G b w; swap
  · exact .of ((Ride.run_bind ..).trans ((congrArg _ (funext fun _ => behind_none good G b φ f run more h keeps _)).trans (PMF.bind_const ..))) rfl drop
  let g e i := D.graft e ((r e).1 0) ((r e).1 i); let y e := (fixed G e).secret b
  let u e c := ((K.life e).copied c (y e) (g e 0, (r e).2) (s e)).evaluate h; let C e c := (((K.life e).part c).commitment (sealed (K.of e c))).evaluate h
  let head (p : D.Tie) := ((K.life p.1.1).tries p.2 (y p.1.1) (G.T b (under p) (s p.1.1)) (g p.1.1 p.1.2) (s p.1.1) (digestBytes (G.z (under p))) false).1 ++ sealed (under p) ++ (u p.1.1 p.2).2
  let res (p : D.Tie) := ((K.life p.1.1).result p.2 (y p.1.1) (G.T b (under p) (s p.1.1)) (s p.1.1) (G.z (under p)) (G.τ p) (g p.1.1 p.1.2)).1
  let l e c := (steps (G.τ (⟨e, 0⟩, c)) ((K.life e).part c).anchor.1 ((K.life e).part c).sealName ((K.life e).attempts c (y e) (G.T b (K.of e c) (s e)) (g e 0, (r e).2) (s e) (G.z (K.of e c)) false).2 0 []).evaluate h
  have kept (p : D.Tie) : Kept (try' (fixed G p.1.1) (fun i c => G.τ (⟨p.1.1, i⟩, c)) p.1.2) p.2 (s p.1.1) (b, g p.1.1 p.1.2) := keeps_iff.1 (keeps _) ..
  have all L p : (made G b w L sealed p).evaluate h = some ((head p, Fin.cases (l p.1.1 p.2) (fun i => L p.1.1 i (side p.2)) p.1.2), released ((K.life p.1.1).part p.2) (C p.1.1 p.2) (u p.1.1 p.2).1 (head p) (res p)) := by
    rw [made, thinWith_at]; dsimp only; rw [copied_eq (good.retry p.1.1) p.2 _ ((r p.1.1).1 0) _ ((r p.1.1).1 0) (r p.1.1).2 (r p.1.1).2 _ fun _ => rfl]
    refine (if_pos (kept p)).trans (congrArg (fun v => some ((_, v), _)) ?_)
    obtain ⟨⟨e, i⟩, c⟩ := p; exact Fin.cases rfl (fun _ => rfl) i
  have two (p : D.Tie) : ((K.life p.1.1).tries p.2 (y p.1.1) (G.T b (under p) (s p.1.1)) (g p.1.1 p.1.2) (s p.1.1) (digestBytes (G.z (under p))) false).1.length = 2 := ((((good.kits.life _).neat ..).choose_spec.2 _).2 false).1
  have facts e c : (head (⟨e, 0⟩, c)).length = 66 ∧ (res (⟨e, 0⟩, c)).1.length = ((K.life e).part c).indexLength ∧ ∃ salts : Bytes, salts.length = 128 ∧
      (F e).made h b (put ν r e) c = released ((K.life e).part c) (C e c) (u e c).1 (head (⟨e, 0⟩, c)) (res (⟨e, 0⟩, c)) (salts ++ code ((F e).tell b c (r e).1 (s e), l e c)) := by
    exact made_at (F e) (good.kits.life e) b c (r e) h (ν ∘ K.of e) (fun _ => pair_long (mem_each m' _)) (Many.long (qb_each (c := 0) fun _ => (good.kits.life e).small.draws.1) (mem_each m e)) (keeps e)
  choose long index salts long' made' using facts
  have both e c : (head (⟨e, 0⟩, c) ++ (res (⟨e, 0⟩, c)).1).length = 66 + ((K.life e).part c).indexLength := by rw [List.length_append, long, index]
  have file e c : Fixed.fileOf (shown ν r e).2.1 c = head (⟨e, 0⟩, c) ++ (res (⟨e, 0⟩, c)).1 ++ (salts e c ++ code ((F e).tell b c (r e).1 (s e), l e c)) := by dsimp only [shown]; rw [made', made']; cases c <;> rfl
  have names e c : (namesOf (shown ν r e).2.1 c).take 36 = littleEndian 4 1 ++ (u e c).1.root := by
    have root : (u e c).1.root.length = 32 := by simp only [u, Life.copied, evaluate_bind, evaluate_pure]; exact TreeShape.length_root ..
    refine Eq.trans (congrArg _ (?_ : _ = littleEndian 4 1 ++ (u e c).1.root ++ (res (⟨e, 0⟩, c)).2 1)) (List.take_left' (by simp [root, littleEndian]))
    dsimp only [shown]; rw [made', made']; cases c <;> rfl
  have short e c rest : (head (⟨e, 0⟩, c) ++ (res (⟨e, 0⟩, c)).1 ++ rest).take 66 = head (⟨e, 0⟩, c) := by rw [List.append_assoc, List.take_left' (long e c)]
  have seen e (i : Fin (D.tries e)) c : let v := view (tryOf G e i) c (s e) ((F e).tell b c (r e).1 (s e) i); let p : D.Tie := (⟨e, i.succ⟩, c)
      v.options ++ (head (⟨e, 0⟩, c)).drop 2 = head p ∧ v.index = (res p).1 ∧ v.values.headD [] = (res p).2 1 := by
    intro v p
    rw [show v = _ from (standIn_ok (kept p)).2]
    refine ⟨?_, rfl, ?_⟩
    · simp only [head, List.append_assoc, List.drop_left' (two (⟨e, 0⟩, c))]; rfl
    show (List.map _ (List.range' 1 ((K.life e).part c).copies)).headD [] = _
    rw [((good.kits.life e).plain.2.2.2 c).1.2.2.2]; rfl
  have stand : further good G b true w = standing G s fun e c => (F e).tell b c (r e).1 (s e) := by simp only [further, pairs, dif_pos keeps, Option.elim]; rfl
  simp only [comp_def, Ride.run_bind, behind_at, reread, each_sure, PMF.pure_bind, PMF.bind_bind, file, short, names, fun e c => List.take_left' (l₂ := salts e c ++ code ((F e).tell b c (r e).1 (s e), l e c)) (both e c),
    fun e c => List.drop_left' (l₂ := salts e c ++ code ((F e).tell b c (r e).1 (s e), l e c)) (both e c), fun e c => List.drop_left' (l₂ := code ((F e).tell b c (r e).1 (s e), l e c)) (long' e c), decode_code, Option.getD_some]
  refine .of (congrArg (fun x => (RandomizedOracleAlgorithm.run h x).bind _) stand) rfl (.both fun L _ => .of (congrArg (fun y => (finish φ f run more _ s y).run h) (funext fun v => all L _)) rfl ?_)
  rw [finish_some φ f run more (fun p => ((head p, Fin.cases (l p.1.1 p.2) (fun i => L p.1.1 i (side p.2)) p.1.2), released ((K.life p.1.1).part p.2) (C p.1.1 p.2) (u p.1.1 p.2).1 (head p) (res p))), Ride.run_bind]
  have told : (fun q : D.Tie => (Fin.cases (head (⟨q.1.1, 0⟩, q.2)) (fun i => (view (tryOf G q.1.1 i) q.2 (s q.1.1) ((F q.1.1).tell b q.2 (r q.1.1).1 (s q.1.1) i)).options ++ (head (⟨q.1.1, 0⟩, q.2)).drop 2) q.1.2 : Bytes)) = head :=
    funext fun ⟨⟨e, i⟩, c⟩ => Fin.cases rfl (fun i => (seen e i c).1) i
  refine .of rfl (congrArg (PMF.bind · _) (congrArg (fun H : D.Tie → Bytes => (more (s, fun q => (H q, Fin.cases (l q.1.1 q.2) (fun i => L q.1.1 i (side q.2)) q.1.2))).run h) told)) (.both fun v _ => ?_)
  obtain _ | v := v; · exact drop
  let made₁ (p : D.Tie) := released ((K.life p.1.1).part p.2) (C p.1.1 p.2) (u p.1.1 p.2).1 (head p) (res p) (v.1 p)
  let z e : (K.life e).Begun := (((r e).1 0, (r e).2), s e, made₁ (⟨e, 0⟩, false), made₁ (⟨e, 0⟩, true))
  let files := f fun e i => Life.Kept.files (s e, made₁ (⟨e, i.succ⟩, false), made₁ (⟨e, i.succ⟩, true))
  obtain ⟨R, k, k'⟩ := along h z (put ν r) v.2 _ ((plainCover K).begin c' a) fun e => ⟨((good.retry e).keeps _).1, rfl, fun c => ⟨_, _, _, _, v.1 (⟨e, 0⟩, c), _, both e c, by cases c <;> rfl, made' e c⟩⟩
  have e : (fun e c => ((z e).2.at c).weightsFile) = fun e c => head (⟨e, 0⟩, c) ++ (res (⟨e, 0⟩, c)).1 ++ v.1 (⟨e, 0⟩, c) := funext₂ fun e c => by cases c <;> rfl
  rw [e] at k'
  let p e := ((z e).2.2.1.commitment, (z e).2.files); let given := Sealed.given run files
  have steps := Sealed.steps (W := (((plainCover K).upon c').world ((plainCover K).begin c' a)).at h) (W' := W.at h) id rfl (fun _ _ => (PMF.map_id _).symm) (fun _ _ => (PMF.map_id _).symm) (fun _ _ _ => (PMF.map_id _).symm) run.scheduler files
    (run.adversary default (p, files)) run.batchCount { commitment := default, published := p } (((v.2, fun e c => head (⟨e, 0⟩, c) ++ (res (⟨e, 0⟩, c)).1 ++ v.1 (⟨e, 0⟩, c)), []), φ' (put ν r))
  refine .of ((Ride.run_map ..).trans ((congrArg _ ((Ride.run_map ..).trans (congrArg _ (World.steps_at ..)))).trans (PMF.map_comp ..))) (Eq.trans ?_ steps) ((k.steps given.fits _ _ _ _ _ _ _ _ _ (given.bounded ..) (k' ..)).bind ?_)
  · have a e i c := (seen e i c).1; have a' e i c := (seen e i c).2.1; have a'' e i c := (seen e i c).2.2
    simp only [s] at a a' a''
    simp only [RandomizedOracleAlgorithm.run, PMF.pure_bind, Option.getD_some, Fin.cases_succ, s, a, a', a'', shown, made']
    exact World.steps_at ..
  rintro _ _ _ rfl; exact .pure fun _ k => (Option.some.inj k).symm) (add_zero _)
omit good G b φ f run more in
def _root_.FlashProve.Compiler.Again.hopError (D : Plan K) (bounds : Fin K.n → HidingBounds) (sizes : ProverSizes) (moves once asks b q : ℕ) : ℝ≥0∞ := K.hopError bounds sizes moves once asks b (q + D.count * once) + 2 * swapping D sizes moves once asks b q
omit G b φ f run more
include good in
theorem _root_.FlashProve.Compiler.Again.hop {x : K.Secrets} (valid : ∀ e, (K.life e).bare.Valid (x e)) {tails tails' z τ}
    (alike : ∀ (p : D.Tie) s, let A := K.life p.1.1; let j := under p; A.seen p.2 (x _) (tails j s) s (τ p) = A.seen p.2 A.bare.blank (tails' j s) s (τ p) ∧
      A.answer p.2 (x _) (tails j s) s (digestBytes (z j)) = A.answer p.2 A.bare.blank (tails' j s) s (digestBytes (z j)))
    {more cost} (few : ∀ y, (more y).QueryBound cost) {b q p} (most : ∀ e, (K.life e).batches ≤ b) (f : D.Files → X) (run : Run (K.face.also X) (Limits.all (fun e => (K.life e).node.takes) b q p)) (E) :
    let last := VerifiableInference.Prob (middle (feigned x) f run K.blank tails' z τ more)
    VerifiableInference.Prob (middle (real x) f run x tails z τ more) (Keyed.Gives E) ≤ last (Keyed.Gives E) + last {none} +
      (hopError D bounds sizes moves once asks b (q + cost) + 2 * (b + 1) * ∑ e, (lost x tails z τ e + lost K.blank tails' z τ e)) := by
  intro last
  let G : At D := ⟨x, fun b => bif b then tails' else tails, z, τ⟩; let F := toys good G
  have neat e : (F e).Fine (bounds e) := fine (good.kits.life e) (good.retry e) fun i c => alike (⟨e, i⟩, c)
  have fine e := ((F e).nodeGood (good.kits.life e) (valid e) (neat e)).some
  let draw : RA (Fin K.k → Bytes × Bytes) := each fun _ => pair
  have quiet : draw.QueryBound 0 := qb_each fun _ => pair_quiet
  let set e (ν : Fin K.k → Bytes × Bytes) (κ : Bool → Bytes × Bytes) := update (update ν (K.of e true) (κ true)) (K.of e false) (κ false)
  have back e ν κ : set e ν κ ∘ K.of e = κ := funext fun c => by cases c <;> simp [set, (good.kits.two e).symm]
  have law e : lawOf draw = (lawOf pair).bind fun x => (lawOf pair).bind fun y => (lawOf draw).map (set e · fun c => bif c then y else x) := by
    have k j : lawOf draw = (lawOf pair).bind fun x => (lawOf draw).map (update · j x) := each_first j fun _ _ => rfl
    conv_lhs => rw [k (K.of e false), k (K.of e true)]
    simp only [PMF.map_bind, PMF.map_comp]; rfl
  let s e : Service (K.wider.moded (Option (K.life e).T.Mode)) := ((F e).node.service false).also fun _ => draw
  let P e : Program (K.wider.moded (Option (K.life e).T.Mode)) _ _ := (F e).node.program.also fun _ => draw
  let u e ν : RA (_ × _ × (s e).State) := ((F e).begin false (ν ∘ K.of e)).bind fun y => .done (y.1, y.2.1, [], none, y.2.2, [])
  let u' e ν : RA (_ × _ × (P e).State) := ((F e).begin true (ν ∘ K.of e)).bind fun y => .done (y.1, y.2.1, fun _ => none, [], (none, y.2.2), [])
  have asked e b κ : ((F e).begin b κ).QueryBound (turn sizes once asks) := Nat.zero_add (turn ..) ▸ ManyProofsKit.qb_bind (Many.quiet (neat e).quiet) fun _ => qb_done (Node.start_asks (fine e) ..) _
  have tells e : (F e).node.tells false = (K.life e).node.tells (x e) := funext fun | ⟨some _, _⟩ | ⟨none, _⟩ => rfl
  have all := shared (I := Ride.Linked Unit Report) (s := s) (P := P) (u := u) (u' := u') (b := b) (q := q + (K.n * once + (D.count * once + cost))) (p := p) (admits := fun e => (K.life e).node.takes) (fun e => (K.life e).node.tells (x e)) (fun ν e => let k := Node.meet (fine e) false le_rfl b; { k with
      real := ⟨qb_done (qb_done (asked ..) _) _, k.real.2⟩
      made := ⟨qb_done (qb_done (asked ..) _) _, k.made.2⟩
      start h y m := by
        obtain ⟨_, v, rfl⟩ := mem_map_run m; obtain ⟨_, -, rfl⟩ := mem_map_run v
        exact ⟨rfl, fun k le => ⟨0, ⟨[], le_rfl, fun _ c => absurd rfl c⟩, by simp only [Node.shut, List.countP_nil]; nlinarith⟩⟩ }) quiet (set := fun e ν κ => set e ν (κ ∘ K.of e))
    (fun e => by
      refine (congrArg (PMF.bind · _) (law e)).trans (Eq.trans ?_ (law e).symm)
      simp only [PMF.bind_bind, PMF.bind_map, comp_def (PMF.map _), comp_def (fun _ => PMF.map _ _), back, PMF.bind_const]) (fun e ν κ => by simp only [u, u', back, and_self]) fun e => by
    have k := near_also (c := plainly ((F e).node.service false)) (tells e ▸ Node.capped rfl (Node.near (fine e) rfl (K.life e).batches (q + (K.n * once + (D.count * once + cost)) + (K.n + b) * turn sizes once asks) p) b)
      (more := fun y => draw.bind fun ν => .done (set e ν (Fixed.read (K.life e) y))) fun _ => qb_done quiet _
    have one h := run_quiet h (fun _ _ => false) _ quiet
    have start b h : ((F e).node.service b).start.run h = ((F e).honest.sample.run h).map fun r => let y := ((F e).honest.release (K.life e).bare.first b r).evaluate h; (y.1, y.2, [], none, r, []) :=
      (Ride.run_map ..).trans ((congrArg _ ((Ride.run_map ..).trans ((congrArg _ ((Ride.run_bind ..).trans (congrArg _ (funext fun _ => step_map ..)))).trans (PMF.map_comp ..)))).trans (PMF.map_comp ..))
    have left {σ : Type} b (g : _ → σ) h : (draw.bind (shows (I := Ride.Linked Unit Report) fun ν => ((F e).begin b (ν ∘ K.of e)).bind fun y => .done (y.1, y.2.1, g y.2.2))).run h =
        (lawOf draw).bind fun ν => (((F e).begin b (ν ∘ K.of e)).run h).map fun y => (y.1, (y.2.1, ν), g y.2.2) := by
      simp only [shows, Ride.run_bind, RandomizedOracleAlgorithm.run, PMF.bind_bind, PMF.pure_bind, one]; rfl
    have right {σ X : Type} {h} {a : RA (Commitment × List ProofFiles × σ)} {μ : PMF X} {f} (e' : a.run h = μ.map f) : (a.bind fun y => (draw.bind fun ν => .done (set e ν (Fixed.read (K.life e) y.2.1))).bind fun ν => .done (y.1, (y.2.1, ν), y.2.2)).run h =
        μ.bind fun r => (lawOf draw).map fun ν => ((f r).1, ((f r).2.1, set e ν (Fixed.read (K.life e) (f r).2.1)), (f r).2.2) := by
      simp only [e', Ride.run_bind, RandomizedOracleAlgorithm.run, PMF.bind_bind, PMF.pure_bind, PMF.bind_map, one]; rfl
    refine (((same_start _ (fun h => ?_) _).trans k).trans (same_start _ (fun h => ?_) _)).near
    · exact (left false (fun r => ([], none, r, [])) h).trans ((Many.begin_law (good.kits.life e) (neat e).quiet (set e) (· ∘ K.of e) (back e) (law e) fun y ν => (y.1, (y.2.1, ν), ([], none, y.2.2, []))).trans (right (start false h)).symm)
    exact (right ((Ride.run_map ..).trans ((congrArg _ ((Node.start_blank (fine e)).trans ((congrArg _ (start true h)).trans (PMF.map_comp ..)))).trans (PMF.map_comp ..)))).trans
      ((Many.begin_law (good.kits.life e) (neat e).quiet (set e) (· ∘ K.of e) (back e) (law e) fun y ν => (y.1, (y.2.1, ν), ((fun _ => none, [], (none, y.2.2), []), []))).symm.trans
        (Eq.symm ((Ride.run_map ..).trans ((congrArg _ (left true (fun r => (fun _ => none, [], (none, r), [])) h)).trans ((PMF.map_bind ..).trans (congrArg _ (funext fun _ => PMF.map_comp ..)))))))
  have mid := Cover.near (w := cover' good G f more) (c := plainly (together draw s fun e => shows (u e))) all.near (reread_asks good G f few) run E
  have one := covered' good G false (real x) f run more (c' := plainly (together draw s fun e => shows (u e))) (φ' := fun r => (fun e => ([], none, r e, []), [])) (a := (together draw s fun e => shows (u e)).start)
    (fun h => (Ride.run_bind ..).trans (Eq.trans (congrArg _ (funext fun ν => (Ride.run_map ..).trans ((congrArg _ (each_map _ fun e => (Ride.run_map ..).trans ((congrArg _ (Ride.run_map ..)).trans (PMF.map_comp ..)))).trans ((PMF.map_comp ..).trans (Eq.symm (Ride.run_map ..)))))) (Ride.run_bind ..).symm))
    (fun _ => rfl) (fun h y r es _ _ tie => ⟨_, paired (I := Ride.Linked Unit Report) _ _ _ es (fun e => (F e).serves_batch (good.kits.life e) (tie e)) fun e => (F e).serves_part, fun _ _ => ⟨_, _, _, rfl, rfl, fun _ => ⟨_, [], rfl, rfl⟩, rfl⟩⟩) E
  have two := covered' good G true (feigned x) f run more (c' := (programs draw P fun e => shows (u' e)).layer (leakOfAll fun e => (K.life e).node.tells (x e)))
    (φ' := fun r => ((fun e => (fun _ => none, [], (none, r e), []), []), [])) (a := (programs draw P fun e => shows (u' e)).begin _)
    (fun h => (congrArg (RandomizedOracleAlgorithm.run h) (Ride.assoc ..)).trans ((Ride.run_bind ..).trans (Eq.trans (congrArg _ (funext fun ν => (congrArg (RandomizedOracleAlgorithm.run h) (Ride.assoc ..)).trans ((Ride.run_map ..).trans
      ((congrArg _ (each_map _ fun e => (Ride.run_map ..).trans ((congrArg _ (Ride.run_map ..)).trans (PMF.map_comp ..)))).trans ((PMF.map_comp ..).trans (Eq.symm (Ride.run_map ..))))))) (Ride.run_bind ..).symm)))
    (fun _ => funext fun _ => List.findSome?_eq_none_iff.2 fun _ _ => rfl) (fun h y r es _ _ tie => ⟨_, paired' (I := Ride.Linked Unit Report) _ _ _ es _ (by rintro _ _ _ ⟨_, _, _, rfl, rfl⟩; rfl)
      (fun e σ σ' m l l' => (F e).drafts_batch (good.kits.life e) (fine e) (tie e) σ σ' m l' l) fun e => (F e).drafts_part, fun _ _ => ⟨_, _, _, _, rfl, rfl, fun _ => ⟨_, _, [], rfl, rfl⟩, rfl⟩⟩) Eᶜ
  replace one := (swapped good G false f run (tame_real good.kits x) few _).trans (add_le_add one le_rfl)
  replace two := (swapped good G true f run (tame_feigned good.kits x) few _).trans (add_le_add two le_rfl)
  generalize ε' : swapping D sizes moves once asks _ _ = δ at one two
  have order (u v w y : ℝ≥0∞) : u + y + (v + w) + y = u + (v + 2 * y + w) := by ring
  rw [hopError, show swapping D sizes moves once asks b (q + cost) = δ from ε', ← order]
  refine one.trans (add_le_add (mid.trans (add_le_add ?_ ?_)) le_rfl)
  · refine (ENNReal.add_le_add_iff_right (ne_top_of_le_ne_top ENNReal.one_ne_top (le_of_le_of_eq le_add_self (prob_compl _ E)))).1 ((prob_compl _ E).trans_le (le_trans ?_ ((add_le_add le_rfl two).trans_eq ((add_assoc ..).symm.trans (add_right_comm ..)))))
    refine le_trans ?_ (add_le_add (prob_union _ _ _) le_rfl)
    refine (prob_compl _ (Keyed.Gives Eᶜ)).ge.trans ((add_comm ..).trans_le (add_le_add (prob_mono fun _ => event_mono _ fun o _ => ?_) le_rfl))
    obtain _ | v := o <;> simp [Keyed.Gives]
  rw [Kits.hopError, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun e _ => le_of_eq_of_le ?_ (add_le_add le_rfl (mul_le_mul_left (mul_le_mul_right (add_le_add (Nat.cast_le.2 (most e)) le_rfl) _) _))
  rw [show lost x tails z τ e = _ from lost_eq good G false e, show lost K.blank tails' z τ e = _ from lost_eq good G true e]
  generalize mean _ ((F e).lost false) + _ = ε
  have key (b x c d e f : ℝ≥0∞) : 2 * ((b + ((0 : ℕ) + 1)) * (x + ε) + c + d + e + f) = 2 * ((b + ((0 : ℕ) + 1)) * x + c + d + e + f) + 2 * (b + 1) * ε := by push_cast; ring
  rw [show q + (K.n * once + (D.count * once + cost)) = q + cost + D.count * once + K.n * once by omega, hidingErrorWithLinks, key]
  show 0 + (hidingErrorWithLinks (bounds e) ⟨0, _, _, _, _, _⟩ 1 ⟨0, _⟩ _ _ + _ + _ + 0) + _ = _
  generalize hidingErrorWithLinks .. = v, (1 / 2 ^ 256 : ℝ≥0∞) = u
  push_cast; ring
end FlashProve.Compiler.Again.Hop
