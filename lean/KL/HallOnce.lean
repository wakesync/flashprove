-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/HallOnce.lean: a hall whose one-time proofs hash fixed tags, before any openings are added. After KL/FinalKeyedHall. -/
import KL.HallOnceSites
set_option linter.unusedSectionVars false
noncomputable section
namespace KL.Final
open KL.Klv KL.Bridge KL.Bond KL.Cards KL.Paths HashCore.F128 FlashProve FlashProve.Compiler FlashProve.Compiler.Ahead VerifiableInference Counted
open scoped ENNReal Classical
open Compiler.Joint
namespace Hall
namespace Once
open _root_.KL.Final.Joined
open Halls.Proof (Started blanks unnarrowed named)
variable {G : Floor} {J : Hall G} (t : Fin J.n → Stamps) {x : J.Secrets} [formed : J.Formed] {standIn : J.Secrets}
set_option maxHeartbeats 800000 in
theorem movesReal {H : Hall G} [H.Formed] (t : Fin H.n → Stamps) (x) {standIn : H.Secrets} (room : H.HasRoom) (quiet : standIn.Quiet) : let φ σ := movedCourt σ (Prod.map (movedOwn σ ∘ ·) (Prod.map (movedPost σ ∘ ·) _root_.id)); let s := bare t x standIn
    (∀ σ h h', Turned σ h h' → ∃ m, Compiler.Joint.Follows h h' (Star.plainly s) (movedBatch (Report := ℕ) σ) (movedPart σ) m ∧ ∀ ω, (bareFrom t x standIn ω).run h' = ((bareFrom t x standIn ω).run h).map fun y => (y.1, φ σ y.2.1, m y.2.2)) ∧
    (∀ ω, (bareFrom t x standIn ω).QueryBound (2 ^ 73)) ∧ ∀ σ, (∀ m r, (s.batch σ m r).QueryBound (3 * 2 ^ 53)) ∧ ∀ n a, (s.part σ n a).QueryBound 0 := by
  obtain ⟨nodes, -, files⟩ := alone t x room quiet
  let T := sites t x standIn; let S := onSites T (nstar H t) H.memberOf
  have stock := Compiler.Joint.noAlone; have stock' := Compiler.Joint.noGood
  have shaped i : Shaped (T.node i) := let ⟨_, _, ⟨g⟩⟩ := nodes i; Troupe.shaped g
  have few : T.m ≤ 16 ∧ T.n ≤ 2 ^ 16 := ⟨room.few.1.1, room.few.2.1⟩
  refine ⟨fun σ h h' z => ?_, fun ω => Ride.qb_mono _ (startFrom_asks (fun μ => (from_asks (S := T) files μ).1 _ fun i => let ⟨_, _, g⟩ := nodes i; ⟨_, _, _, g⟩) stock' ..) (by dsimp only; omega), fun σ => ?_⟩
  · have made (y : H.Secrets) := z.files (T := S) shaped (fun j => (Ridden.formed (Joined.each (H.joined (H.maker j)))).1 _) (fun e => (Ridden.formed (Joined.each (H.joined e))).2 ((H.joined e).blank, fun _ _ => 0, fun _ _ => 0)) ⟨y.own, (y.nhands t).y, (y.nhands t).data⟩
    have a := Turned.service (S := T) (more := (nstar H t).files (x.nhands t)) x.own z (made x) shaped
    exact ⟨_, court_follows _ a.1 _, z.startFrom stock a.2 _ _⟩
  replace nodes i : ∃ V g b z o, z.slots ≤ 2 ^ 24 ∧ Nonempty (((T.node i).narrow V g).Good b z o (2 ^ 53 + 2 ^ 48)) := let ⟨_, _, k⟩ := nodes i; ⟨_, _, _, _, _, le_rfl, k⟩
  have each : ∀ w σ, let s := member Entry.Judge.Pairs (bareSeats t x standIn) (fun j => (noNode j).service j.elim0) w; (∀ m r, (s.batch σ m r).QueryBound (3 * 2 ^ 53)) ∧ ∀ n a, (s.part σ n a).QueryBound 0 := fun
    | .first, σ => (turn_asks (S := T) (more := (nstar H t).files (x.nhands t)) (sizes := ⟨0, 0, 0, _, 0, 0⟩) nodes σ).imp_left fun u _ _ => Ride.qb_mono _ (u _ _) (by norm_num)
    | .board, _ => ⟨fun _ _ => trivial, fun _ _ => trivial⟩
  exact ⟨fun _ _ => qb_done ((each ..).1 ..) _, fun n _ => by simp only [court, Service.also, Service.all]; cases σ.2[n]?; exacts [trivial, qb_done ((each ..).2 ..) _]⟩
omit formed in
theorem movedAt {F : Fleet p128} {blank x admits b s m o n} (good : (F.narrowed blank x admits).Good b s m o n) {X} {more : _ → RandomizedOracleAlgorithm X} {φ : X → X} (first) {σ h h'} (z : Turned σ h h') (made : ∀ r, (more r).run h' = ((more r).run h).map φ) :
    let P := Compiler.Joint.program (F.sites blank) first more; let u := Compiler.Joint.programFrom (F.sites blank) first more
    ∃ m, Moves h h' P (movedBatch (Report := ℕ) σ) (movedPart σ) m ∧ ∀ μ, (u μ).run h' = ((u μ).run h).map (Prod.map _root_.id (Prod.map (Prod.map (movedOwn σ ∘ ·) φ) m)) ∧ ∀ y ∈ ((u μ).run h).support, P.laid y.2.2 = fun _ => none := by
  refine unnarrowed (S := F.sites blank) (V := fun i => (· = x i)) (a := admits) (V' := fun e => (· = (F.carry blank e).2.1 (x _))) (a' := fun e m => admits _ ((F.carry blank e).1.symm m)) (first := first) (more := more) (fun P u => ∃ m, Moves h h' P (movedBatch (Report := ℕ) σ) (movedPart σ) m ∧ ∀ μ, (u μ).run h' = ((u μ).run h).map (Prod.map _root_.id (Prod.map (Prod.map (movedOwn σ ∘ ·) φ) m)) ∧ ∀ y ∈ ((u μ).run h).support, P.laid y.2.2 = fun _ => none) ?_
  have k := Turned.program (S := F.narrowed blank x admits) (more := more) first z made good fun e => Troupe.laid _ (good.life e)
  exact ⟨_, k⟩
set_option maxHeartbeats 800000 in
attribute [local instance] Lifetime.shortest in
theorem movesMade {H : Hall G} [H.Formed] (t : Fin H.n → Stamps) {standIn : H.Secrets} (room : H.HasRoom) (quiet : standIn.Quiet) (k' : Tied standIn) (told σ h h') (z : Turned σ h h') : let φ := movedCourt σ (Prod.map (movedOwn σ ∘ ·) (Prod.map (movedPost σ ∘ ·) _root_.id))
    ∃ m, Compiler.Joint.Follows h h' ((program t standIn).layer told) (movedBatch (Report := ℕ) σ) (movedPart σ) (Prod.map m _root_.id) ∧ ∀ ω, ((programFrom t standIn ω).run h' = ((programFrom t standIn ω).run h).map fun y => (y.1, φ y.2.1, m y.2.2)) ∧
      ∀ y ∈ ((programFrom t standIn ω).run h).support, (program t standIn).laid y.2.2 = fun _ => none := by
  obtain ⟨⟨_, ⟨good⟩⟩, nodes, -⟩ := raw t room quiet k' k'
  let T := sites t standIn standIn; let S := onSites T (nstar H t) H.memberOf
  have stock := Compiler.Joint.noAlone; have stock' := Compiler.Joint.noGood
  have shaped i : Shaped (T.node i) := let ⟨_, _, ⟨g⟩⟩ := nodes i; Troupe.shaped g
  have made (y : H.Secrets) := z.files (T := S) shaped (fun j => (Ridden.formed (Joined.each (H.joined (H.maker j)))).1 _) (fun e => (Ridden.formed (Joined.each (H.joined e))).2 ((H.joined e).blank, fun _ _ => 0, fun _ _ => 0)) ⟨y.own, (y.nhands t).y, (y.nhands t).data⟩
  obtain ⟨m, b⟩ := movedAt (F := nfleet H t) (more := (nstar H t).files (standIn.nhands t)) good ((nfleet H t).firsts standIn.own) z (made standIn)
  exact ⟨_, courtProgram_follows (P := seatsProgram t standIn) _ b.1 _, fun ω => ⟨z.startFrom (Z := fun w => (memberProgram _ (seatsProgram t standIn) noNode w).State) stock (fun μ => (b.2 μ).1) _ _ _, courtProgram_bare (P := seatsProgram t standIn) _ (b.2 _).2⟩⟩
set_option maxHeartbeats 800000 in
theorem starts_eq (x : J.Secrets) (h) : (tagged t x).start.run h = (G.first.bind (startFrom t x)).run h ∧ (program t x).start.run h = (G.first.bind (programFrom t x)).run h :=
  have k := Compiler.Joint.noAlone
  ⟨court_from k _ ((Ride.assoc ..).trans (congrArg _ (funext fun _ => Ride.assoc ..))) _, courtProgram_from (P := seatsProgram t x) k _ (masters t x.own ▸ program_from ((nfleet J t).sites x.own) ..)⟩
set_option maxHeartbeats 800000 in
theorem both_eq (x standIn : J.Secrets) : (⟨tagged t x, startFrom t x⟩ : Started J.tcourt G.Drawn) = ⟨bare t x standIn, bareFrom t x standIn⟩ := by
  let o j := (noNode j).service j.elim0; let b i := (J.seat i).blank (J.tables i)
  let all (z : Started J.tseated _) : Started J.tcourt G.Drawn := ⟨court _ Compiler.Joint.noStock (member _ z.1 o) Compiler.Joint.noRoot, courtFrom _ Compiler.Joint.noStock z.1 o z.2 Compiler.Joint.noRoot⟩
  have own : (⟨seats t x, seatsFrom t x⟩ : Started J.tseated _) = ⟨Compiler.Joint.service ((nfleet J t).sites b) ((nstar J t).files (x.nhands t)) x.own, serviceFrom ((nfleet J t).sites b) ((nstar J t).files (x.nhands t)) x.own⟩ :=
    congrArg (fun d => (⟨(Kits.together (I := Ride.Linked Unit ℕ) d (fun i => ((J.seat i).stampedNode (J.tables i) (t i)).service (x.own i)) (outset t x)).also fun σ => (nstar J t).files (x.nhands t) fun i => (σ.1 i).2.2.1, seatsFrom t x⟩ : Started J.tseated _)) (masters t b).symm
  exact congrArg all (own.trans (blanks (ready t) b standIn.own ..))
/-- Each twin or bond passes on its member's first file, which is as written. -/
def Held (h : Hash) (y : J.tseated.Published) : Prop := ∀ e, let own := y.1 (J.memberOf e); ∃ f, own.2 = [f] ∧ f.weights.head? = some 0 ∧ (J.tie e).HeldAt (t (J.memberOf e)) h (Star.filed (J.guard e) own.1 f (y.2.1 (J.rootOf e)) (y.2.2 e))
def Begun (h : Hash) (y : J.tseated.Published) : Prop := Held t h y ∧ ∃ id : Fin G.masters → Commitment, ∀ i, (y.1 i).1 = id (J.master i false) ∧ (y.1 i).2.map (·.safeguardCommitment) = [id (J.master i true)]
set_option maxHeartbeats 800000 in
/-- Each seat shows what its provers make, on files that pass. -/
def Shown (x : J.Secrets) (hash : Hash) (view : ServiceView J.tcourt) : Prop := (∃ own, ServiceView.only (I := J.face) view.without 0 = posted (I := J.tseated) Sum.inl own ∧
  (∀ i, let s := J.seat i; (s.stampedTroupe (J.tables i) (t i)).Shows (s.plans.links s.papers.pair) s.someTagged (s.blank (J.tables i)) (fun _ => True) (2 ^ 26) (x.own i) s.budget (endRule.on hash) (ServiceView.only (I := Ride.Linked Unit ℕ) own.without i) ∧
    KL.Keyed.Lies (ServiceView.only (I := Ride.Linked Unit ℕ) own.without i)) ∧ Begun t (endRule.on hash) own.published)
set_option maxHeartbeats 1600000 in
theorem found [Lifetime] {x : J.Secrets} (renews : J.Renews) (k : Tied x) : HoldsInEveryRun (tagged t x) (inner t x x (2 ^ 64)) fun h view => SearchesFind h → ∀ hash, endRule.on hash = h → Shown t x hash view := by
  have each i := Seat.foundStamped (J.tables i) (x.own i) (t i) (formed.1 i) Lifetime.turns (2 ^ 64) (2 ^ 64)
  let ids (y : Fin J.n → Commitment × List ProofFiles) := ∃ id : Fin G.masters → Commitment, ∀ i, (y i).1 = id (J.master i false) ∧ (y i).2.map (·.safeguardCommitment) = [id (J.master i true)]
  have begins h μ (d : μ ∈ (G.draw.run h).support) (y : ∀ i, _) (m : ∀ i, y i ∈ ((outset t x i μ).run h).support) : (∀ i, y i ∈ ((((J.seat i).stampedNode (J.tables i) (t i)).service (x.own i)).start.run h).support) ∧ ids fun i => ((y i).1, (y i).2.1) := by
    rw [← masters (J := J) t fun i : Fin J.n => (J.seat i).blank (J.tables i)] at d
    exact Fleet.begins _ (ready t) (tied t k) h μ d y m
  have first := holds_also (more := fun state => (nstar J t).files (x.nhands t) fun i => (state.1 i).2.2.1)
    (Q := fun h _ y => ∀ hash, endRule.on hash = h → Held t h y)
    (Kits.holds_after (I := Ride.Linked Unit ℕ) (M := fun i => Option (J.seat i).Tagged) (s := fun i => ((J.seat i).stampedNode (J.tables i) (t i)).service (x.own i)) (draw := G.draw) (Q := ids) (a := outset t x)
      (holds_together (I := Ride.Linked Unit ℕ) (M := fun i => Option (J.seat i).Tagged) each) begins) (by
      rintro _ a m hash rfl
      replace m : a ∈ (((Service.all (I := Ride.Linked Unit ℕ) fun i => ((J.seat i).stampedNode (J.tables i) (t i)).service (x.own i)).also fun state => (nstar J t).files (x.nhands t) fun i => (state.1 i).2.2.1).start.run (endRule.on hash)).support := by
        obtain ⟨_, u, v⟩ := Ride.mem_bind m; obtain ⟨μ, d, u'⟩ := Ride.mem_bind u; obtain ⟨y, u₀, rfl⟩ := Ride.mem_map_run u'
        exact into_bind (into_bind (Kits.into_each (begins _ μ d y (Star.mem_each u₀)).1) ((PMF.mem_support_pure_iff ..).2 rfl)) v
      intro e
      obtain ⟨f, b, c⟩ := Star.begins_pass (x.nhands t) J.guard (Q := fun e y => (J.tie e).HeldAt (t (J.memberOf e)) (endRule.on hash) y) (fun i => rfl) (fun _ _ => trivial) _
        (fun e => (J.tie e).heldStamped (t _) _ (J.same e) (x.tied _) (x.tied _) (congrArg x.rows (J.makes _).symm) hash _ ((J.joined e).blank, fun _ _ => 0, fun _ _ => 0)) _ m e
      obtain ⟨_, b', c'⟩ := Star.begins_pass (x.nhands t) (fun _ => false) (Q := fun _ y => y.2.1.weights.head? = some 0) (fun i => rfl) (fun _ _ => trivial) _ (fun e r _ _ _ _ _ => Seat.markedStamped _ _ _ _ r _) _ m e
      cases b.symm.trans b'; exact ⟨f, b, c', c⟩)
  let P : ∀ w, Hash → ServiceView (J.face.moded (J.TTurn w)) → Prop
    | .first => fun hash view => ∃ own, view = posted (I := J.tseated) Sum.inl own ∧ (∀ i, let s := J.seat i; (s.stampedTroupe (J.tables i) (t i)).Shows (s.plans.links s.papers.pair) s.someTagged (s.blank (J.tables i)) (fun _ => True) (2 ^ 26) (x.own i) s.budget (endRule.on hash) (ServiceView.only (I := Ride.Linked Unit ℕ) own.without i) ∧ KL.Keyed.Lies (ServiceView.only (I := Ride.Linked Unit ℕ) own.without i)) ∧ Begun t (endRule.on hash) own.published | .board => fun _ _ => True
  have each : ∀ w, HoldsInEveryRun (member _ (seats t x) (fun j => (noNode j).service j.elim0) w) ⟨takesAt t x x w, Lifetime.turns, 2 ^ 64, 2 ^ 64⟩ fun h view => SearchesFind h → ∀ hash, endRule.on hash = h → P w hash view := fun
    | .first => fun run h view seen finds hash e => (holds_showing _ first run h view seen).imp fun own => .imp_right fun k => ⟨fun i => ⟨e ▸ (k.1.1 i).1 finds, (k.1.1 i).2⟩, e ▸ k.2 hash e, k.1.2⟩
    | .board => fun _ _ _ _ _ _ _ => trivial
  have := holds_also (more := fun _ => posts Compiler.Joint.noStock Compiler.Joint.noRoot) (Q := fun _ _ _ => True)
    (holds_together (I := J.face) (M := fun i => J.TTurn (who i)) fun i => each (who i)) fun _ _ _ => trivial
  exact fun run h view seen finds hash e => (this run h view seen).1 0 finds hash e
omit formed in
open Ride Star HashCore HashCore.ZK Kits in
theorem avoidsFrom {h ok} (k : Shy h ok) {Tail X n} [Fintype Tail] [Nonempty Tail] {S : Sites ℕ Tail} (node : ∀ i, Shaped (S.node i)) {more : _ → RandomizedOracleAlgorithm X} (files : ∀ r, Avoids h ok (more r)) (x) {K : Fin n → Stock} (a : ∀ j, Alone (K j))
    {O : Fin 0 → Type} (o : ∀ j, Service (Ride.Linked (O j) ℕ)) (Note y ω) : Avoids h ok (courtFrom Note K (service S more x) o (serviceFrom S more x) y ω) :=
  ((Avoids.each fun i => k.outset (node i) ..).bind fun _ _ => (files _).map _).bind fun _ _ => (Avoids.each fun j => Avoids.step (d := (K j).release (y j) (ω.2 j))
    (have v := k.release (part := (K j).part.salted) [] (((K j).committer (y j) (ω.2 j).1).salted (ω.2 j).2) (a j).2.1 (a j).2.2.1 fun _ _ _ => ((a j).2.2.2 ..).salted _; v.1.bind ((only_side (v.2 1)).bind (only_pure _)))).map _
set_option maxHeartbeats 800000 in
/-- It asks neither for samples nor IDs of indexes. -/
theorem timid (x) {standIn : J.Secrets} (room : J.HasRoom) (quiet : standIn.Quiet) : Timid (bare t x standIn) ∧ ∀ h ok, Shy h ok → ∀ ω, Star.Avoids h ok (bareFrom t x standIn ω) := by
  obtain ⟨nodes, -, -⟩ := alone t x room quiet
  let T := sites t x standIn; let S := onSites T (nstar J t) J.memberOf
  have stock := Compiler.Joint.noAlone
  have shaped i : Shaped (T.node i) := let ⟨_, _, ⟨g⟩⟩ := nodes i; Troupe.shaped g
  have files h ok (k : Shy h ok) r : Star.Avoids h ok ((nstar J t).files (x.nhands t) r) := k.roots (T := S) shaped (fun j => (Ridden.formed (Joined.each (J.joined (J.maker j)))).1 _)
    (fun e => (Ridden.formed (Joined.each (J.joined e))).2 ((J.joined e).blank, fun _ _ => 0, fun _ _ => 0)) ⟨x.own, (x.nhands t).y, (x.nhands t).data⟩ r
  exact ⟨timid_court (timid_sites (S := T) shaped files _) (fun j => j.elim0) stock _, fun h ok k ω => avoidsFrom k (S := T) shaped (files h ok k) _ stock _ _ _ _⟩
end Once
end Hall
end KL.Final
