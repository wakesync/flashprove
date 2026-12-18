-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalJoinServes.lean: sites that join on the way are served in every run. -/
import KL.FinalJoinWalk
import KL.FinalJoinAcross
noncomputable section
namespace KL.Final.Joining.Proof
open KL.Klv KL.Bridge KL.Ends KL.Paths FlashProve FlashProve.Compiler VerifiableInference HashCore.F128 Function
open scoped ENNReal Classical
variable {J : Joining} {x : J.Secrets} {h : Hash} {model : Unit → Indexed Tag}
theorem turns_tagged (c : J.Mode → ClientRequest → ClientRequest) (v : ServiceView J.interfaceAsRun) : joined (v.onRequests c).batches = joined v.batches ∧ (∀ t, joined ((v.onRequests c).batches.take t) = joined (v.batches.take t)) ∧
    ∀ i y, (own v i y).onRequests (fun m => c (.inl ⟨i, m⟩)) = own (v.onRequests c) i y := by
  have all (l : List (VerifiableInference.Shown J.interfaceAsRun)) : joined ({ v with batches := l }.onRequests c).batches = joined l := by
    simp only [ServiceView.onRequests, joined, List.filterMap_map]; exact List.filterMap_congr fun | ⟨.inr _, .inr (some _), _⟩, _ | ⟨.inr _, .inr none, _⟩, _ | ⟨.inr _, .inl _, _⟩, _ | ⟨.inl _, _, _⟩, _ => rfl
  have some t : joined ((v.onRequests c).batches.take t) = joined (v.batches.take t) := (congrArg joined List.map_take.symm).trans (all _)
  refine ⟨all _, some, fun i y => ?_⟩
  have e : ownTurns (v.onRequests c).batches i = (ownTurns v.batches i).map (Option.map fun s => (s.1, s.2.1, s.2.2.map fun o => (c (.inl ⟨i, s.1⟩) o.1, o.2))) := by
    refine List.ext_getElem (by simp [ownTurns, ServiceView.onRequests]) fun t a _ => ?_
    simp only [ownTurns, List.getElem_mapIdx, List.getElem_map, some]; split; swap; · rfl
    simp only [ServiceView.onRequests, List.getElem_map]; generalize v.batches[t]'_ = b
    obtain ⟨⟨j, m⟩ | _, f | _, p⟩ := b <;> try rfl
    by_cases r : j = i; · subst r; simp only [ownTurn, dif_pos, Option.map_some]
    simp only [ownTurn, dif_neg r, Option.map_none]
  simp only [own, e, List.getElem?_map, ← List.map_take, List.countP_map, List.filterMap_map, Function.comp_def, Option.isSome_map]
  simp only [ServiceView.onRequests, List.map_filterMap, id, ServiceView.mk.injEq, true_and, and_true]
  exact List.filterMap_congr fun a _ => by cases (ownTurns v.batches i)[a.1]? <;> simp
theorem parts_eq {α β A P : Type} (T : List (Option α)) (f : α → β) (parts : List (ℕ × A × Option P)) (g : ℕ → Option P → Option P) (k : α → P → P) (e : ∀ t s p, T[t]?.join = some s → g t p = p.map (k s)) :
    ((parts.map fun a => (a.1, a.2.1, g a.1 a.2.2)).filterMap fun a => if (T.map (Option.map f))[a.1]?.join.isSome then some (((T.map (Option.map f)).take a.1).countP (·.isSome), a.2) else none) =
    (parts.filterMap fun a => if T[a.1]?.join.isSome then some ((T.take a.1).countP (·.isSome), a.2) else none).map fun a => (a.1, a.2.1, (T.filterMap id)[a.1]?.bind fun y => a.2.2.map (k y)) := by
  rw [List.filterMap_map, List.map_filterMap]; refine List.filterMap_congr fun a _ => ?_
  simp only [Function.comp_def, List.getElem?_map, ← List.map_take, List.countP_map, Option.isSome_map]
  cases r : T[a.1]? with | none => rfl | some s => ?_
  obtain _ | s := s; · rfl
  simp only [Option.map_some, Option.join_some, Option.isSome_some, if_true, at_count (congrArg Option.join r), e _ s _ (congrArg Option.join r), Option.bind_some]
theorem Walked.own {u : ServiceView J.taggedFace} {v : ServiceView J.interfaceAsRun} {σ} (k : Walked x h model u.batches v.batches σ)
    (parts : v.parts = u.parts.map fun a => (a.1, a.2.1, v.batches[a.1]?.bind fun b => a.2.2.map (J.front.part b.2.1))) {i y} (m : (seat h i, y) ∈ u.batches.filterMap (yard x model).joining) :
    own v i (y.1, (adding h model i).shows y.2 (known h model i y)) = (adding h model i).view h ((yard x model).own u (seat h i) y) := by
  have e := (k.turns i y (.inl m)).1
  unfold Joining.own Recast.view Yard.own; dsimp only; rw [parts]; congr 1
  · rw [e]; exact List.filterMap_map.trans (Eq.symm List.map_filterMap)
  rw [e]; refine parts_eq _ _ u.parts (fun t p => v.batches[t]?.bind fun b => p.map (J.front.part b.2.1)) _ fun t s p r => ?_
  have at' : (ownTurns v.batches i)[t]?.join = some ((adding h model i).shown h (known h model i y) s) := by
    rw [e]; exact (congrArg Option.join List.getElem?_map).trans (by erw [Option.join_eq_some_iff.1 r]; rfl)
  rw [ownTurns, List.getElem?_mapIdx] at at'; generalize v.batches[t]? = o at at' ⊢; obtain _ | b := o; · cases at'
  obtain ⟨⟨j, m⟩ | _, f | _, p⟩ := b <;> simp only [Option.map_some, Option.join_some, ownTurn, ite_self] at at' <;> try cases at'
  split at at'; swap; · cases at'
  split at at'; swap; · cases at'
  obtain rfl : f = _ := congrArg (·.2.1) (Option.some.inj at')
  generalize ((adding h model i).shown h (known h model i y) s).2.1 = f; obtain _ | _ | _ := f <;> rfl
variable (formed : J.Formed)
include formed
omit formed in
theorem makes_alike {A B : Guarded p128} {round total round' total'} (a : A.Vouched round total) (b : B.Vouched round' total') (F : A.FormedOnce) (G : B.FormedOnce) (g) (k : ∀ s, (A.halfAt g s).SameOnce (B.halfAt g s)) (frames frames' : Bool → Bytes) (e : frames g = frames' g) (h) :
    A.hasIndex g = B.hasIndex g ∧ (A.makeOne frames g).evaluate h = (B.makeOne frames' g).evaluate h := by
  obtain ⟨⟨near, -, rows⟩, -⟩ := Guarded.keys_at a b F G g k
  have has : A.hasIndex g = B.hasIndex g := congrArg Option.isSome near
  refine ⟨has, ?_⟩
  unfold Guarded.makeOne; rw [← has, ← e]; split; swap; · rfl
  rename_i u
  have one : (A.stack g).OneIndex (B.stack g) := ⟨by simp only [Programs.onceSizes, near], rows u, by have := (k []).pt; cases g <;> exact this⟩
  have f := F.1 g u; have f' := G.1 g (has.symm.trans u)
  rw [System.indexer_eq, System.indexer_eq, one.job f f', System.indexed, System.indexed, one.job f f', (f.onceAt _).1, (f'.onceAt _).1]
  simp only [System.onceWord, domLeaf, one.1, one.2.1, one.2.2]
theorem alike (h) : (∀ i, let made := (J.sets i).outer.make.evaluate h; let model := J.making.evaluate h
    (fun c => bif c then guardAt h i else model ()) = made ∧ bytes i (J.indexes.tags model ()) (tagOf i (guardAt h i)) = (J.sets i).stamped (J.sets i).own made) ∧ ∀ i, tagOf i (guardAt h i) = tagOf (J.keeper (J.ward i)) (guardAt h (J.keeper (J.ward i))) := by
  have a i := (Final.Proof.checked ((J.sets i).accepted 0)).1; have F i := ((formed i).1.2 0).1.2.1
  have part i c : (J.sets i).outer.make.evaluate h c = (J.makeOne i c).evaluate h := by
    have e : (J.sets i).outer.make.evaluate h = fun c => (J.makeOne i c).evaluate h := (evaluate_bind ..).trans ((evaluate_bind ..).trans (funext fun g => by cases g <;> rfl))
    exact congrFun e c
  refine ⟨fun i => ?_, fun i => ?_⟩
  · have s := Guarded.makes_same (a i) (a J.first) (F i) (F _) (sameModel formed i) ((J.sets i).setup 0).onceFrame ((J.sets J.first).setup 0).onceFrame (congrArg (·.indexFrame) ((formed i).2.1 false).1) h
    have e : J.making.evaluate h () = (J.sets i).outer.make.evaluate h false := by rw [part]; erw [s.2]; simp only [making, evaluate_bind, evaluate_pure]; rfl
    exact ⟨funext fun | false => e | true => rfl, congrArg (Rooms.Seal.stamped _) (funext fun | false => if_congr (iff_of_eq (congrArg (· = true) s.1.symm)) (congrArg (·.tag.1) e) rfl | true => rfl)⟩
  let k := J.keeper (J.ward i); obtain ⟨half, kinds⟩ := (formed i).2.1 true
  replace half : (J.site i).papers.guard = (J.site k).papers.guard := half
  have same := sameGuard formed i
  have s := makes_alike (a i) (a k) (F i) (F k) true (fun s => ⟨congrArg (fun h : Half => (h.code, h.longer, h.rows, h.tail, ([] : List ℕ))) half, congrArg (fun h : Half => (h.part, h.ties.at, (h.tries true).at, h.bound, h.frame)) half, Eq.refl Word.point,
    Final.Proof.unfed_eq (formed i).2.2.2.2 (formed k).2.2.2.2 half, fun l s => by have := @same.draws l s; cases l <;> exact @this⟩) ((J.sets i).setup 0).onceFrame ((J.sets k).setup 0).onceFrame (congrArg (·.indexFrame) half) h
  exact if_congr (iff_of_eq (congrArg (· = true) s.1)) (congrArg (·.tag.1) ((part i true).trans (s.2.trans (part k true).symm))) rfl
omit formed in
theorem fits_iff (same : ∀ i, tagOf i (guardAt h i) = tagOf (J.keeper (J.ward i)) (guardAt h (J.keeper (J.ward i)))) (l : List J.Name) : (yard x model).Fits (l.map (seat h)) ↔ J.Fits l := by
  let φ (g : J.Ward) : J.Ward × Bytes := (g, tagOf (J.keeper g) (guardAt h (J.keeper g)))
  have inj : Injective φ := fun _ _ e => congrArg Prod.fst e
  have ward i : (yard x model).ward (seat h i) = φ (J.ward i) := Prod.ext rfl (same i)
  have born : ((l.map (seat h)).map (yard x model).ward).dedup = ((l.map J.ward).dedup).map φ := by
    erw [List.map_map, show (yard x model).ward ∘ seat h = φ ∘ J.ward from funext ward, ← List.map_map]; exact @List.dedup_map_of_injective _ _ _ (fun _ _ => Classical.propDecidable _) _ inj _
  refine and_congr (List.nodup_map_iff fun _ _ e => congrArg Prod.fst e) (and_congr ⟨fun k side => ?_, fun k side => ?_⟩ (by dsimp only; erw [born, List.length_map, List.map_map]; rfl))
  · have := k (side.map φ); dsimp only at this ⊢; erw [List.filter_map, List.length_map, List.map_map] at this
    have e : ((fun i => decide (∀ g ∈ side.map φ, (yard x model).ward i = g)) ∘ seat h) = fun i => decide (∀ g ∈ side, J.ward i = g) := funext fun i => decide_eq_decide.2 (by erw [ward]; cases side; exacts [by simp, ⟨fun k g m => by cases m; exact inj (k _ rfl), fun k g m => by cases m; exact congrArg φ (k _ rfl)⟩])
    erw [e] at this; cases side <;> exact this
  dsimp only; erw [List.filter_map, List.length_map, List.map_map]
  have := k (side.map (·.1)); dsimp only at this
  have sub {p q : J.Name → Bool} (k : ∀ i, p i → q i) : (l.filter p).Sublist (l.filter q) := List.monotone_filter_right _ k
  refine ⟨(sub ?_).length_le.trans this.1, (((sub ?_).map _).sum_le_sum fun _ _ => Nat.zero_le _).trans this.2⟩ <;>
    exact fun i a => decide_eq_true fun g m => by obtain ⟨g, u, rfl⟩ := Option.map_eq_some_iff.1 m; exact congrArg Prod.fst (of_decide_eq_true a g u)
theorem picked (h σ m l) (y : plainTakes x m l) : taggedTakes x ((J.front.call σ m).evaluate h).1 l := by
  have all {α : Type} {R : α → Prop} : ∀ c : DeterministicOracleAlgorithm α, c.asExperimentStep.Always R → R (c.evaluate h) := fun c => by
    induction c with | done => exact id | query _ _ ih => exact fun r => ih _ (r _)
  exact (all _ (called x (fun i => (formed i).1) σ m)).1 l y
omit formed in
variable (x) in
abbrev ServedAt (model : Unit → Indexed Tag) (h : Hash) (v : ServiceView J.taggedFace) : Prop := let Y := yard x model
    (Y.JoinsWithin v ∧ Y.Fits (Y.members v.batches)) ∧ ∃ (id : Commitment) (ids : J.Ward × Bytes → Commitment), ∀ shown ∈ v.batches, ∀ z ∈ Y.joining shown, let own := Y.own v z.1 z.2; let S := staff z.1.1
      ((SearchesFind h → (S.tagged.best.named ((J.sets z.1.1).namesTagged (bytes z.1.1 (J.indexes.tags model ()) z.1.2))).Shows S.links S.someTagged S.blank (fun _ => True) (2 ^ 26) (x.at z.1.1) (J.site z.1.1).budget h own) ∧ Keyed.Lies own) ∧
      z.2.1 = id ∧ z.2.2.map (·.safeguardCommitment) = [ids (J.ward z.1.1, z.1.2)]
set_option maxHeartbeats 1600000 in
theorem servesAt (hands : ∀ tag, (campAt x tag).Hands) (model : Unit → Indexed Tag) (b p) : HoldsInEveryRun (provers x (J.indexes.tags model ())) ⟨taggedTakes x, b, 0, p⟩ (ServedAt x model) := by
  have k := Camp.Hands.serves (B := campAt x (J.indexes.tags model ())) (admits := fun _ _ _ => True) (adm := fittingAt x _ x) (x := (x.1, fun g => x.2 g.1)) (steadyAt formed x _ · |>.1) (firmAt formed x _ le_rfl) (hands _) (lendsAt formed x _) (fun _ _ _ y => y.met)
    (fun i => (staff i.1).links) (fun i => (staff i.1).someTagged) (fun i => (staff i.1).blank) (b' := b) (q := 0) (a := p)
  erw [show (yard x model).taking (fittingAt x _ x) = taggedTakes x from funext fun | .inl ⟨_, some _⟩ | .inl ⟨_, none⟩ | .inr _ => rfl] at k
  exact k
omit formed in
theorem begins {kinds} {rooms : Rooms kinds} (b : rooms.Seal) (u h c p) : ((((rooms.sealingUnder b).stamped (rooms.indexingUnder b) rooms.named ℕ u).start c p).evaluate h).1.2.2 = (rooms.indexingUnder b).run.evaluate h := by
  simp only [Sealing.stamped, Sealing.recast, evaluate_bind, evaluate_pure]
omit formed in
theorem opens_own {kinds} {rooms : Rooms kinds} (staff : rooms.Staff) (t) {w s h c c'} (k : (staff.tagged.best.named (rooms.namesTagged (rooms.own.stamped t))).Opens staff.someTagged (w, s) (endRule.on h) c c') : Final.Provider.Opens (setup := rooms.setup 0) s w h (c, c') := by
  have e (files : PublicFiles) (bytes : Final.Seal) (t s w cs) : (files.sealed (bytes.stamped t)).Opens s w h cs ↔ (files.sealed bytes).Opens s w h cs := by obtain ⟨_, _, _ | _⟩ := files <;> rfl
  have k' : (rooms.sealed (rooms.own.stamped t) 0).Opens s w h (c, c') := Rooms.Proof.opens_under staff _ k
  exact (e (rooms.setup 0) (rooms.setup 0).own _ _ _ _).1 k'
set_option maxHeartbeats 800000 in
theorem servedOf {hash} {view : ServiceView J.interface} {u : ServiceView (J.taggedFace.also (Unit → Indexed Tag))} {σ} (finds : SearchesFind (endRule.on hash)) (m : u.published.2 ∈ (J.making.asExperimentStep.run (endRule.on hash)).support)
    (inner : ServedAt x u.published.2 (endRule.on hash) u.without) (walk : J.front.Walk (endRule.on hash) ⟨u.published.2, fun _ => none, u.published.2 ()⟩ u.batches (ServiceView.onRequests (I := J.interfaceAsRun) (scores x).tag (asRun view)).batches σ)
    (parts : let v := ServiceView.onRequests (I := J.interfaceAsRun) (scores x).tag (asRun view); v.parts = u.parts.map fun a => (a.1, a.2.1, v.batches[a.1]?.bind fun b => a.2.2.map (J.front.part b.2.1)))
    (back : ∀ shown ∈ view.batches, shown.2.1.1.map (fun m => ⟨m.1, (J.member _).standsFor m.2⟩) id = shown.1) : Served x hash view := by
  have f i := (formed i).1
  obtain ⟨⟨within, fits⟩, id, ids, each⟩ := inner
  rw [Ride.run_step, PMF.mem_support_pure_iff] at m
  let h := endRule.on hash; obtain ⟨made, same⟩ := alike formed h
  obtain ⟨k, -⟩ := walked (x := x) (model := u.published.2) walk (fun v e t s a => by have := within t s (e ▸ a); dsimp only at this ⊢; erw [e]; exact this) fits.1
  obtain ⟨e₁, e₂, e₃⟩ := turns_tagged (scores x).tag (asRun view)
  have turn t b (at' : (asRun view).batches[t]? = some b) := k.each t _ (List.getElem?_map.trans (congrArg _ at'))
  have of y (m : y ∈ joined (asRun view).batches) : ∃ z, (seat h y.1, z) ∈ u.batches.filterMap (yard x u.published.2).joining ∧ y.2 = (z.1, (adding h u.published.2 y.1).shows z.2 (known h u.published.2 y.1 z)) := by
    rw [← e₁, k.joins] at m; obtain ⟨z, a, rfl⟩ := List.mem_map.1 m; exact ⟨z.2, (k.seats z a) ▸ a, rfl⟩
  have guards (i : J.Name) (z : Commitment × List ProofFiles) : ((adding h u.published.2 i).shows z.2 (known h u.published.2 i z)).map (·.safeguardCommitment) = z.2.map (·.safeguardCommitment) := by
    refine List.map_map.trans (List.map_congr_left fun f _ => ?_)
    dsimp only [Function.comp]; unfold newly; split <;> rfl
  refine ⟨fun t i f p at' => ?_, fun t m f p at' => ?_, fun y a => ?_, back⟩
  · obtain ⟨y, a, b⟩ := turn t _ at'; rw [e₂] at b; exact ⟨y, a, b.trans ((iff_of_eq (congrArg _ (List.map_append (l₂ := [i])).symm)).trans (fits_iff same _))⟩
  · have := turn t _ at'; rw [e₂] at this; exact this
  obtain ⟨z, here, e⟩ := of y a; obtain ⟨s, c, d⟩ := List.mem_filterMap.1 here
  obtain ⟨⟨shows, lies⟩, one, ward⟩ := each s c _ d
  refine ⟨?_, fun y' a' => ?_⟩; swap
  · obtain ⟨z', here', e'⟩ := of y' a'; obtain ⟨s', c', d'⟩ := List.mem_filterMap.1 here'; obtain ⟨-, one', ward'⟩ := each s' c' _ d'
    rw [e, e', guards, guards]; refine ⟨one.trans one'.symm, fun w => ward.trans (Eq.trans ?_ ward'.symm)⟩
    exact congrArg (fun g => [ids g]) (Prod.ext w (((same _).trans (by rw [w])).trans (same _).symm))
  obtain ⟨i, _⟩ := y; dsimp only at e here; subst e
  let u₀ := u.published.2; let S := staff i; let b := bytes i (J.indexes.tags u.published.2 ()) (tagOf i (guardAt h i))
  refine (J.site i).provider.asRunBy (Opened := (S.tagged.best.named ((J.sets i).namesTagged b)).Opens S.someTagged (x.at i) h) (fun _ _ o => opens_own S _ o) ?_
  erw [e₃, Walked.own (u := u.without) k parts here]
  have tags : ∀ s ∈ ((yard x u.published.2).own u.without (seat h i) z).batches, ∀ m ∈ s.1, Sealing.Tagged ((J.sets i).indexingUnder b) (J.sets i).named h m := fun s r => by
    obtain ⟨_, r, rfl⟩ := List.mem_filterMap.1 r; obtain ⟨_ | m, e⟩ := (k.turns i z (.inl here)).2 s r <;> rw [e] <;> intro _ u; · cases u
    have started : (known h u₀ i z).1.2.2 = ((J.sets i).indexingUnder b).run.evaluate h := begins b _ h z.1 z.2
    obtain rfl := Option.some.inj u; exact congrArg (fun k => (((J.sets i).indexingUnder b).at k m).tag) started
  have key := Sealing.serves (T := S.tagged.dressedTypes) (honest := Cards.Rooms.sideUnder S.tagged S.someTagged S.blank ((J.sets i).namesTagged b)) (later := Cards.Rooms.renewalsUnder S.tagged S.links S.someTagged S.blank ((J.sets i).namesTagged b)) (x := x.at i)
    (relation := S.troupe.relation (x.at i).1) (right := S.troupe.right (x.at i)) (slots := fun m => (S.troupe.room m.1).slots) (Rooms.Keyed.Proof.linkedUnder b S _ _) (Rooms.Keyed.Proof.honestAll b (f i).1 _) (fun _ => ⟨rfl, rfl, rfl⟩) tags (shows finds)
  refine Outer.serves ?_ (shows finds).choose_spec.2.2.1 lies key
  have := Rooms.bridged (f i) h; dsimp only at this; rw [← (made i).2, ← (made i).1, ← m] at this; exact this
set_option maxHeartbeats 800000 in
/-- **Statement 4, where searches find.** -/
theorem found [Lifetime] : HoldsInEveryRun (unruled x) J.limits fun h view => SearchesFind h → ∀ hash, endRule.on hash = h → Served x hash view := by
  have inner (model : Unit → Indexed Tag) b p := servesAt formed (fun tag => (handsAt x tag formed).2) model b p
  have added := Front.holds (w := J.front) (outer := ⟨plainTakes x, Lifetime.turns, 2 ^ 64, 2 ^ 64⟩) (fun h σ m l y => picked formed h σ m l y) fun b p => Sealed.holds (first := J.making.asExperimentStep) (inner · b p)
  have all := Routing.holds (I := J.interfaceAsRun) (route := route x) (admits := J.limits.admits) (back := Sum.map (fun m => ⟨m.1, (J.member _).standsFor m.2⟩) id) (keeps x)
    (HoldsInEveryRun.onRequests (I := J.interfaceAsRun) (change := (scores x).tag) added fun _ _ => id)
  rintro run _ view seen finds hash rfl
  obtain ⟨⟨u, ⟨m, k⟩, -, ⟨σ, walk⟩, parts⟩, back⟩ := all run _ view seen
  exact servedOf formed finds m k walk parts back
end KL.Final.Joining.Proof
