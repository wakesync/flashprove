-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/RootShownRing.lean: services on common masters hide beside roots that are made from given draws. After KL/GlueRing and KL/GlueBands. -/
import KL.RootShownLay
import KL.GlueBands
set_option linter.unusedSectionVars false
set_option linter.ambiguousOpen false
noncomputable section
open scoped ENNReal Classical
namespace FlashProve.Compiler
open VerifiableInference Ride Counted Star Kits
open RandomizedOracleAlgorithm (each)
/-- **Draws for a root**: a program of few hash calls, none of a transcript's form, whose salts have their lengths. -/
structure Star.Drawing {α : Type} (draw : RandomizedOracleAlgorithm (α × Salts)) : Prop where
  few : draw.QueryBound (2 ^ 43)
  aside : ∀ h, Avoids h (¬ HasUse [2, 3, 8, 12] ·) draw
  full : ∀ h, ∀ d ∈ (draw.run h).support, d.2.Full 32
/-- As Stock.make, from these draws. -/
def Star.Stock.from (K : Stock) (y : K.Root) (draw : RandomizedOracleAlgorithm (K.Drawn × Salts)) : RandomizedOracleAlgorithm (K.Drawn × Posted × Side) :=
  draw.bind fun d => (K.release y d).asExperimentStep.bind fun a => .done (d.1, a)
theorem Star.Avoids.more {α h} {ok ok' : BitString → Prop} (le : ∀ y, ok y → ok' y) : ∀ {a : RandomizedOracleAlgorithm α}, Avoids h ok a → Avoids h ok' a
  | .done _, _ => trivial
  | .query .., u => ⟨le _ u.1, u.2.more le⟩
  | .sample .., u => fun i => (u i).more le
theorem Star.Stock.mem_from {K : Stock} {y draw h a} (m : a ∈ ((K.from y draw).run h).support) : ∃ d ∈ (draw.run h).support, a = (d.1, (K.release y d).evaluate h) := by
  obtain ⟨d, u, v⟩ := mem_bind m; obtain ⟨_, w, rfl⟩ := mem_map_run v
  rw [Ride.run_step, PMF.mem_support_pure_iff] at w
  exact ⟨d, u, w ▸ rfl⟩
theorem Star.Stock.from_few {K : Stock} {room abort once} (good : K.Good room abort once) (y) {draw} (k : Drawing draw) : (K.from y draw).QueryBound (2 ^ 43 + (once.start + 2)) :=
  ManyProofsKit.qb_bind k.few fun d => qb_done (FewAlg.queryBound (good.asks _ d.1 d.2).2) _
/-- With one secret there is nothing to hide, at any number of places. -/
def Star.Stock.Good.open {K : Stock} {room abort once} (good : K.Good room abort once) (one : ∀ y, y = K.blank) (more : ℕ) : K.Good more abort once :=
  { good with
    offline c := (lawOf K.draw).map fun d => ((K.committer K.blank d).held [] c).offline c.tosses
    hides y c _ _ := by
      obtain rfl := one y
      rw [PMF.map_comp]
      exact KL.dominated_seeds (PMF.map_id _) fun _ _ => rfl }
theorem Star.begins_on {Report : Type} {S : Star Report} (z : S.Secrets) {draw : ∀ _, _} (k : ∀ j, Drawing (draw j)) (front : Fin S.k → Bool) (one : ∀ i, (S.node i).first.model.copies = 1) (h) {Q : Fin S.k → Commitment × ProofFiles × Bytes → Prop}
    (all : ∀ e, let A := S.node (S.nodeOf e); let K := S.stock (S.stockOf e); let B := S.bond e; ∀ r ∈ (A.honest.sample.run h).support, ∀ (d : K.Drawn × Salts) (o : B.Tape × Salts), d.2.Full 32 → o.2.Full 40 →
      let both := (released A.honest (z.x _) r).evaluate h; let a := (A.sides (z.x _) r).evaluate h; let b := (K.release (z.y _) d).evaluate h
      Q e (filed (front e) both.1.commitment (shownBy both) b.1 ((B.make (z.data e r d.1) o a.1 (B.order b.2 a.2)).evaluate h))) :
    ((together S.node z.x).also fun σ => let r i := (σ.1 i).2.2.1; (each fun i => ((S.node i).sides (z.x i) (r i)).asExperimentStep).bind (Joint.Lay.Given.filesBy z (fun j => (S.stock j).from (z.y j) (draw j)) r)).Begins h
      fun _ y => ∀ e, ∃ f, (y.1 (S.nodeOf e)).2 = [f] ∧ Q e (filed (front e) (y.1 (S.nodeOf e)).1 f (y.2.1 (S.stockOf e)) (y.2.2 e)) := fun _ m e => by
  obtain ⟨_, u, v⟩ := mem_bind m; obtain ⟨_, v₁, rfl⟩ := mem_map_run v; obtain ⟨a, u₁, rfl⟩ := mem_map_run u
  obtain ⟨s, x, v₂⟩ := mem_bind v₁; obtain ⟨roots, y, v₃⟩ := mem_bind v₂; obtain ⟨made, w, rfl⟩ := mem_map_run v₃
  have step {α : Type} {d : DeterministicOracleAlgorithm α} {y} (m : y ∈ (d.asExperimentStep.run h).support) : y = d.evaluate h := by rwa [Ride.run_step, PMF.mem_support_pure_iff] at m
  obtain ⟨_, d, ea⟩ := mem_map_run (mem_each u₁ (S.nodeOf e)); obtain ⟨_, d₁, rfl⟩ := mem_map_run d; obtain ⟨r, drawn, d₂⟩ := mem_bind d₁; obtain ⟨_, d₃, rfl⟩ := mem_map_run d₂
  obtain ⟨t, full, eb⟩ := Stock.mem_from (mem_each y (S.stockOf e))
  obtain ⟨o, full', w₁⟩ := mem_bind (mem_each w e)
  have es := step (mem_each x (S.nodeOf e)); cases step d₃
  have := all e r drawn t o ((k _).full h t full) (KL.salts_full (x := CodeToy.uniform _) (fun _ => trivial) full')
  dsimp only at es ⊢
  rw [step w₁]; dsimp only; rw [es, eb, ea]
  simp only [Strategies.release, one, evaluate_bind, evaluate_pure]
  exact ⟨_, rfl, this⟩
namespace Joint
open Lay.Given
variable {Report Tail : Type} [Fintype Tail] [Nonempty Tail] {S : Sites Report Tail} {T : Star Report} {nodeOf : Fin T.k → Fin S.m}
theorem aside_from {U : Star Report} {first room abort guess once M asks} (good : Good U first room abort guess once M asks) (y : ∀ j, (U.stock j).Root) {draw : ∀ _, _} (k : ∀ j, Drawing (draw j)) : Lay.Given.Aside fun j => (U.stock j).from (y j) (draw j) := by
  refine ⟨fun h ok lets use first j => (((k j).aside h).more use).bind fun d _ => (Avoids.step (Stock.only_release lets (good.stock j) (first j) _ d)).map _, fun h j a m => ?_⟩
  obtain ⟨d, -, rfl⟩ := Stock.mem_from m
  simp only [Stock.release, sideOf, Committed.release, evaluate_bind, evaluate_pure, Compiler.hash, List.length_append, length_digestBytes]
variable (side : Sides S) (z : (onSites S T nodeOf).Secrets) (mk : ∀ j, RandomizedOracleAlgorithm ((T.stock j).Drawn × Posted × Side))
def filesOn (r : Draws (onSites S T nodeOf)) := (each fun i => (side i (r i)).asExperimentStep).bind (Lay.Given.filesBy z mk r)
def ReadyOn (abort : ℝ≥0∞) : Prop := ∀ e h, ∀ r ∈ (lawOf (S.node (nodeOf e)).honest.sample).support, ∀ b ∈ ((mk (T.stockOf e)).run h).support,
    let B := T.bond e; let a := (side _ r).evaluate h; let side := B.order b.2.2 a.2; let D := z.data e r b.1
    (∀ τ, B.Fits τ a.1 side D) ∧ ∑' t, PMF.uniformOfFintype B.Tape t * (B.attempts D t a.1 (side false).data (side true).data false).2.dropped ≤ abort
variable {side z mk} {c : Star.Layer S.face} {φ : (∀ e, (S.life e).Begun) → c.State} {first : ∀ e, (S.life e).types.Randomness → (S.node (S.site e)).T.Randomness} {y : S.Secrets}
theorem readyOn {abort} (k : SidedBy side first y) (r : ReadyOn side z mk abort) : Lay.Given.ReadyBy (pre T nodeOf first φ y) mk z abort := fun e h w m b u => by
  obtain ⟨w, v, m⟩ := mem_bind m; obtain ⟨s, m', rfl⟩ := mem_map_run m
  rw [each_sure, PMF.mem_support_pure_iff] at m'; subst m'
  have := r e h _ (k h w v _).1 b u
  dsimp only at this ⊢; rw [(k h w v _).2] at this; exact this
theorem servedOn (k : SidedBy side first y) (h) : (extended φ y (filesOn side z mk ∘ draws S first)).start.run h = (Lay.Given.servedBy (pre T nodeOf first φ y) mk z).start.run h := by
  refine (Ride.run_bind ..).trans (Eq.trans (bind_on fun w m => ?_) ((congrArg (RandomizedOracleAlgorithm.run h) (Ride.assoc ..)).trans (Ride.run_bind ..)).symm)
  simp only [Function.comp, filesOn, Ride.assoc, Ride.run_bind h _ (each _), each_sure, PMF.pure_bind, ← (k h w m _).2]
  exact (Ride.run_bind ..).trans ((congrArg (PMF.bind · _) (each_sure ..)).trans (PMF.pure_bind ..))
theorem lastOn {shows : Fin S.m → ℕ} (zero : ∀ i, S.number (S.find i 0) = 0) (some : ∀ e, shows (nodeOf e) ≠ 0) (M L) : lastBy (S := onSites S T nodeOf) M L mk (pre T nodeOf first φ y) =
    above φ y (fun e => if S.number e = 0 then shows (S.site e) else 0) (listsAt (nodeOf := nodeOf) ((onSites S T nodeOf).coins L)) fun s => moreBy (S := onSites S T nodeOf) M L mk fun i => s (S.find i 0) := by
  have e (s s' : (onSites S T nodeOf).Sides) (k : ∀ e, s (nodeOf e) = s' (nodeOf e)) : moreBy (S := onSites S T nodeOf) M L mk s = moreBy (S := onSites S T nodeOf) M L mk s' := by unfold moreBy Star.after; simp only [sideAt, k]
  simp only [lastBy, above, pre, Ride.assoc, listsAt, zero, if_true, (S.find _ 0).2]
  exact congrArg _ (congrArg _ (funext fun _ => congrArg _ (funext fun _ => congrArg (RandomizedOracleAlgorithm.bind · _) (e _ _ fun e => (if_neg (some e)).symm))))
theorem ring_on {z' x side'} (L : S.Lives x y) {bounds sizes moves once asks} (good : S.Good bounds sizes moves once asks) {room abort guess once' M asks' extra}
    (roots : Good (onSites S T nodeOf) (First S.toKits) room abort guess once' M asks') (made : Lay.Given.Aside (S := onSites S T nodeOf) mk) (cheap : ∀ j, (mk j).QueryBound (extra + (once'.start + 2)))
    (k : SidedBy side L.first y) (k' : SidedBy side' L.first S.blank) (r : ReadyOn side z mk abort) (r' : ReadyOn side' z' mk abort)
    {shows : Fin S.m → ℕ} (some : ∀ e, shows (nodeOf e) ≠ 0) (first : ∀ e g, S.number e = 0 → (S.node (S.site e)).shape g = ((S.life e).part g).copy.2 ∧ ∀ τ, ((onSites S T nodeOf).atNode τ (S.site e) g).flatten.toFinset.card ≤ shows (S.site e) * (bounds e).opens) {b q p ε}
    (near : let shows e := if S.number e = 0 then shows (S.site e) else 0; ∀ lists (more : _ → RandomizedOracleAlgorithm ((onSites S T nodeOf).Files × Entries)), (∀ e g, ∀ place ∈ (lists e g).flatten, place < ((S.life e).part g).copy.2.leaves) → (∀ e g, (lists e g).flatten.toFinset.card ≤ shows e * (bounds e).opens) →
      (∀ s, (more s).QueryBound (T.m * (extra + (once'.start + 2)) + T.k * (asks' + (M * 2 ^ 41 + 5)))) → Below (above (real y) y shows lists more) (above (feigned y) S.blank shows lists more) (Limits.all (fun e => (S.life e).node.takes) b q p) ε) :
    Below (service S (filesOn side z mk) x).world ((program S L.first (filesOn side' z' mk)).world (leakOfAll fun i => (S.node i).tells (x i))) (Limits.all (fun i => (S.node i).takes) b q p)
      (ε + 2 * bondError (onSites S T nodeOf) M abort guess once' asks' (S.n * (9 * once + 18) + T.m * extra) (turn sizes once asks) b q) := by
  have zero i := L.counts i 0 (Nat.zero_le _)
  have begun {c : Star.Layer S.face} {a : RandomizedOracleAlgorithm (Pre (onSites S T nodeOf) c)} {n} (u : a.QueryBound n) : Lay.Given.Begun (S := onSites S T nodeOf) mk a (n + T.m * extra + T.m * (once'.start + 2)) :=
    ⟨made, qb_mono _ (ManyProofsKit.qb_bind u fun _ => qb_done (qb_each cheap) _) (by rw [Nat.add_assoc, ← Nat.mul_add])⟩
  have := ((same_start _ (servedOn (φ := real y) k) _).trans (Lay.Given.bonds_below roots (tame_real good) (tame_feigned good y) (begun (tame_real good).few.1) (begun (tame_feigned good y).few.1) (readyOn k r) (readyOn k' r')
    (limits := Limits.all (fun e => (S.life e).node.takes) b q p) fun L => by
    rw [lastOn zero some, lastOn zero some]
    refine near _ _ (fun e g => ?_) (fun e g => ?_) fun _ => Lay.Given.more_bound roots cheap .. <;> simp only [listsAt] <;> split
    exacts [(first e g ‹_›).1 ▸ lists_inside roots _ _ _, nofun, (first e g ‹_›).2 _, Nat.zero_le _])).trans (same_start _ (fun h => (servedOn (φ := feigned y) k' h).symm) _)
  rw [zero_add, add_zero] at this
  exact sites_below L this
end Joint
end FlashProve.Compiler
namespace KL
open Finset Function HashCore.F128 FlashProve FlashProve.Compiler VerifiableInference Counted Compiler.Joint Ride Kits
open RandomizedOracleAlgorithm (each)
theorem Ridden.madeFrom {p X R} [Big p] {D : Ridden p X R} {Shared certs tails ε moves asks} (f : D.Each Shared certs tails ε moves asks) (blank x h) {draw} (k : Star.Drawing draw) : ∀ b ∈ (((D.stock blank).from x draw).run h).support,
    Shows b.2.2 (D.name, ⟨(D.A.codeAt true).n, 16 * D.A.rows⟩, D.word x b.1) ∧ D.A.CpIndex (D.root x) (D.A.tailOf D.plans b.1 1) b.2.2.data.1 := fun b m => by
  obtain ⟨_, f⟩ := f x
  obtain ⟨d, u, rfl⟩ := Star.Stock.mem_from m
  simp only [Star.Stock.release, evaluate_bind, evaluate_pure]
  exact System.shows f.side.1 f.side.2.1 f.side.2.2.1 (f.side.2.2.2.1 ()) _ _ h _ (k.full h d u) ⟨rfl, rfl, rfl, fun _ _ _ => rfl⟩
namespace Final
variable {n m k : ℕ} (memberOf : Fin k → Fin n) (rootOf : Fin k → Fin m) (cut : Fin k → List ℕ)
/-- As strapFiles, with these programs for the roots. -/
def strapsOn {R : Fin n → Type} (E : ∀ e, Ridden p128 Unit (R (memberOf e))) (side : ∀ i, R i → DeterministicOracleAlgorithm Star.Seen) {a b : Fin m → ℕ}
    (root : ∀ j, RandomizedOracleAlgorithm (Tape p128 (a j) (b j) × Star.Posted × Star.Side)) (r : ∀ i, R i) : RandomizedOracleAlgorithm ((Fin m → Star.Posted) × (Fin k → List Bytes)) :=
  (each fun i => (side i (r i)).asExperimentStep).bind fun sides => (each root).bind fun roots =>
  (each fun e => let B := (E e).bond ((), r _); let a := sides (memberOf e); let b := roots (rootOf e)
    B.own.bind fun o => (B.make ((), r _, Tied.retape (cut e) b.1) o a.1 (B.order b.2.2 a.2)).asExperimentStep).bind fun made => .done (fun j => (roots j).2.1, made)
set_option maxHeartbeats 1600000 in
theorem straps_on [Lifetime] {N} {S : Kits.Sites ℕ (Slot p128 N)} {x y} (L : S.Lives x y) {bounds : _ → HidingBounds} (good : S.Good bounds ⟨2 * 2 ^ 24 + 1, 2 ^ 26 + 2, 2 ^ 24, 2 ^ 24, 2 ^ 48, 2 ^ 51⟩ (2 ^ 26) (2 ^ 48) (2 ^ 53))
    (memberOf : Fin k → Fin S.m) (most : S.n ≤ 2 ^ 16 ∧ m ≤ 32 ∧ k ≤ 32) (wide : m ≤ 32 * S.n) (small : ∀ e, (bounds e).abort ≤ 1 / 2 ^ 180 ∧ (bounds e).guess ≤ 1 / 2 ^ 381 ∧ (S.life e).batches ≤ 2 ^ 15)
    (valid : ∀ e, (S.life e).bare.Valid (y e)) (tied : S.Tied y) (matched : S.Matched y) {shows : Fin S.m → ℕ} (room : ∀ e, (S.life e).batches + shows (S.site e) ≤ (bounds e).serves)
    (rare : ∑ e, (if S.number e = 0 then shows (S.site e) else 0) ≤ 2 ^ 10) (some : ∀ e, shows (memberOf e) ≠ 0) (shape : ∀ e g, S.number e = 0 → (S.node (S.site e)).shape g = ((S.life e).part g).copy.2)
    {side : Bool → Sides S} (sided : SidedBy (side true) L.first y ∧ SidedBy (side false) L.first S.blank)
    {E : Bool → ∀ e, Ridden p128 Unit (S.node (memberOf e)).T.Randomness} (pair : ∀ e, ∃ D : Ridden p128 Bool _, ∀ b, D.only b = E b e)
    {R : Fin m → Type} {F : ∀ j, Ridden p128 Unit (R j)} (fits : ∀ j, ∃ Shared certs tails, (F j).Each Shared certs tails (1 / 2 ^ 180) (2 ^ 25) (2 ^ 53 + 2 ^ 48)) {draw : ∀ _, _} (drawing : ∀ j, Star.Drawing (draw j))
    {Shared : Bool → ∀ e, List Bytes → (S.node (memberOf e)).T.Randomness → ℕ × Iop.Size × (ℕ → Bytes) → Bytes → Prop} (straps : ∀ e, ∃ certs tails, ∀ b, Strap (E b e) (F (rootOf e)) (cut e) (Shared b e) certs tails)
    (shown : ∀ b e h, ∀ r ∈ (lawOf (S.node (memberOf e)).honest.sample).support, let a := ((side b _ r).evaluate h); let g := (E false e).front; ∃ w, Shared b e a.1 r w (a.2 g).data.1 ∧ Shows (a.2 g) w)
    (facts : ∀ e, let D := E false e; (D.B.guess D.H ≤ 1 / 2 ^ 381 ∧ D.B.toils false 32) ∧ ∀ u, let B := D.bond u; (∀ c, (B.copy c).2 = B.order (F (rootOf e)).rider.part.copy.2 (S.node (memberOf e)).shape c) ∧
      ∀ y, B.Begins y → ¬ First S.toKits y ∧ ∀ j, ¬ Star.Begins (F j).rider.part y)
    (atCopies : ∀ u g, S.number u = 0 → ∑ e with memberOf e = S.site u ∧ (E false e).front = g, (E false e).H.opens ≤ shows (S.site u) * (bounds u).opens) (q) (le : q ≤ Lifetime.turns * 2 ^ 56) :
    let files b := strapsOn memberOf rootOf cut (E b) (side b) fun j => ((F j).stock ()).from () (draw j)
    Star.Below (service S (files true) x).world ((program S L.first (files false)).world (leakOfAll fun i => (S.node i).tells (x i))) (.all (fun i => (S.node i).takes) Lifetime.turns q (2 ^ 64))
      (S.n * Lifetime.turns / 2 ^ (if q ≤ Lifetime.turns * 2 ^ 50 then 156 else 154) + Lifetime.turns / 2 ^ 157) := by
  choose D same using pair
  obtain rfl : (fun b e => (D e).only b) = E := funext₂ fun b e => same e b
  choose certs tails straps using straps
  have each e : (D e).Each (Shared · e) (certs e) (tails e) _ _ _ := fun b => (straps e b).fits
  choose _ _ _ fits using fits
  let any e : Bool × _ := (false, (lawOf (S.node (memberOf e)).honest.sample).support_nonempty.some)
  let T : Compiler.Star ℕ := ⟨S.m, m, k, S.node, fun j => (F j).stock (), fun e => (D e).bond (any e), memberOf, rootOf⟩
  let U := onSites S T memberOf; let at' b : U.Secrets := ⟨x, fun _ => (), fun e r d => (b, r, Tied.retape (cut e) d)⟩
  have few e τ c : ((U.bond e).lists τ c).flatten.toFinset.card ≤ (D e).H.opens := Ridden.few_lists (each e) (any e) τ c
  let roots : Compiler.Joint.Good U (First S.toKits) _ _ _ _ _ _ := ⟨fun j => (Ridden.stockGood (fits j) ()).open (fun _ => rfl) _, fun e => Ridden.bondGood (each e) (any e) (facts e).1.1 (facts e).1.2,
    fun e => ((facts e).2 ((), (any e).2)).1, fun τ j => card_lists _ _ _ fun e => few e _ _, fun e => ((facts e).2 ((), (any e).2)).2, First.form⟩
  have ready b : ReadyOn (side b) (at' b) (fun j => ((F j).stock ()).from () (draw j)) (1 / 2 ^ 180) := fun e h r drawn a made => let ⟨w, u⟩ := shown b e h r drawn
    Ridden.ready (w := w) (each e) (any e) _ _ _ _ ((straps e b).carried _ _ (Ridden.madeFrom (fits _) _ _ h (drawing _) a made)) u
  have := ring_on (z := at' true) (z' := at' false) L good roots (aside_from roots _ drawing) (fun j => Star.Stock.from_few (roots.stock j) _ (drawing j)) sided.1 sided.2 (ready true) (ready false) some (fun e g zero => ⟨shape e g zero, fun τ => (card_lists _ _ _ fun e => few e _ g).trans (atCopies e g zero)⟩)
    (b := Lifetime.turns) (q := q) (p := 2 ^ 64) fun lists more inner few cheap => above_hides good most.1 small valid tied matched (fun e => le_trans (add_le_add le_rfl (by split; exacts [le_rfl, Nat.zero_le _])) (room e)) rare inner few cheap
      (c := if q ≤ Lifetime.turns * 2 ^ 50 then 71 else 252) (by change q + (m * (2 ^ 43 + (2 ^ 53 + 2 ^ 48 + 2)) + k * _) ≤ _ ∧ _ ∨ q + (m * (2 ^ 43 + (2 ^ 53 + 2 ^ 48 + 2)) + k * _) ≤ _ ∧ _; split <;> omega) _
  refine fun run E => (this run E).trans (add_le_add le_rfl ((add_le_add le_rfl (mul_le_mul_right (bondError_le (n := S.n) most.2.1 most.2.2 most.1 (show S.n * _ + m * _ ≤ _ by omega) (by norm_num [Kits.turn]) le) 2)).trans ?_))
  have sum {n a b : ℝ≥0∞} (u : a + 2 * (Lifetime.turns / 2 ^ 159) ≤ Lifetime.turns / b) (v : (1 / 2 ^ 249 + 2 * (Lifetime.turns / 2 ^ 160) : ℝ≥0∞) ≤ Lifetime.turns / 2 ^ 157) : n * a + 1 / 2 ^ 249 + 2 * (n * Lifetime.turns / 2 ^ 159 + Lifetime.turns / 2 ^ 160) ≤ n * Lifetime.turns / b + Lifetime.turns / 2 ^ 157 :=
    le_of_eq_of_le (by rw [mul_div_assoc n]; ring) (add_le_add ((mul_le_mul_right u n).trans_eq (mul_div_assoc ..).symm) v)
  refine sum ?_ ?_ <;> (try split_ifs) <;> over_turns
end Final
namespace Fleet.Bands
variable {F : Fleet p128} {X : Type} {B : F.Bands X} {admits : ∀ i, (F.C i).Mode → List ClientRequest → Prop} {y : Fin F.m → X} (first : ∀ i, (F.C i).Mode) (blank : F.Secrets) (ready : B.Ready)
variable (k : B.Tied y) (k' : B.Tied B.blanks) (size : ∀ i c, ((F.C i).S.plansOf (F.C i).H c).size ≤ F.size)
  (room : ∀ j, ∑ i, ∑ c with F.base i c = j, ((F.C i).points false c + (F.budget i).links * (F.C i).points true c) + 2 ≤ ((F.C (F.owner j).1).stamp (F.owner j).2).reach)
  (met : ∀ i, (B i).Met (admits i)) (work : ∀ i r c, effort (((F.C i).room r).online c) ≤ 2 ^ 53)
  (serves : ∀ i, (F.budget i).batches ≤ (F.C i).H.serves ∧ (F.budget i).batches ≤ 2 ^ 15) (only : ∀ i c, ∀ q ∈ ((F.C i).S.plansOf (F.C i).H c).viewOnce.answers, q.2.1 = given → q.1 = givenAns)
  {places shows : Fin F.m → ℕ} (wide : ∀ i, let H := (F.C i).H; H.opens ≤ places i ∧ places i * ((F.budget i).batches + shows i) ≤ H.opens * H.serves)
include ready k' size met work serves only wide k room
set_option maxHeartbeats 400000 in
theorem ringed_on [Lifetime] (valid : ∀ i, (B i).Valid (y i)) {m n : ℕ} (most : (F.m ≤ 16 ∧ ∑ i, ((F.budget i).links + 1) ≤ 2 ^ 16) ∧ m ≤ 32 ∧ n ≤ 32) (memberOf : Fin n → Fin F.m) (rootOf : Fin n → Fin m) (used : Fin m → Fin n) (cut : Fin n → List ℕ)
    (some : ∀ i, shows i ≤ 64 ∧ ∀ e, memberOf e = i → shows i ≠ 0) {E : Bool → ∀ e, Ridden p128 Unit ((F.C (memberOf e)).S.Both (F.C _).H × Salts)} (pair : ∀ e, ∃ D : Ridden p128 Bool _, ∀ b, D.only b = E b e)
    {R : Fin m → Type} {G : ∀ j, Ridden p128 Unit (R j)} (fits : ∀ j, ∃ Shared certs tails, (G j).Each Shared certs tails (1 / 2 ^ 180) (2 ^ 25) (2 ^ 53 + 2 ^ 48)) {draw : ∀ _, _} (drawing : ∀ j, Star.Drawing (draw j))
    (straps : ∀ e, ∃ certs tails, ∀ b, let i := memberOf e; let z := bif b then y i else (B i).blank
      Final.Strap (E b e) (G (rootOf e)) (cut e) (fun s r => Spun.Shares (F.C i).S (F.C i).H ((B i).W z) (E false e).front ((B i).secret z) s r.1) certs tails)
    (facts : ∀ e, let D := E false e; (D.B.guess D.H ≤ 1 / 2 ^ 381 ∧ D.B.toils false 32) ∧ ∀ u, let A := D.bond u; (∀ c, (A.copy c).2 = A.order (G (rootOf e)).rider.part.copy.2 (F.C (memberOf e)).copyShape c) ∧
      ∀ y, A.Begins y → ¬ First B.standing.toKits y ∧ ∀ j, ¬ Star.Begins (G j).rider.part y)
    (atCopies : ∀ i g, ∑ e with memberOf e = i ∧ (E false e).front = g, (E false e).H.opens ≤ shows i * places i) (q) (le : q ≤ Lifetime.turns * 2 ^ 56) :
    let T := (B.fleet y first).narrowed blank (B.secrets y) admits; let files E side := Final.strapsOn (R := fun i => (F.C i).S.Both (F.C i).H × Salts) memberOf rootOf cut E side fun j => ((G j).stock ()).from () (draw j)
    Star.Below (I := F.face.also ((Fin m → Star.Posted) × (Fin n → List Bytes))) (service T (files (E true) ((B.fleet y first).sides blank (B.secrets y))) (B.secrets y)).world
      (Star.Program.world (I := F.face.also _) (program B.standing (fun e => (B.carry e).2.2) (files (E false) ((B.fleet B.blanks F.first).sides (B.secrets B.blanks) (B.secrets B.blanks)))) (leakOfAll fun i => (T.node i).tells (B.secrets y i)))
      (.all (fun i => (T.node i).takes) Lifetime.turns q (2 ^ 64)) ((∑ i, ((F.budget i).links + 1) : ℕ) * Lifetime.turns / 2 ^ (if q ≤ Lifetime.turns * 2 ^ 50 then 156 else 154) + Lifetime.turns / 2 ^ 157) := by
  intro T files
  obtain ⟨_, ⟨good⟩⟩ := eased (y := y) first blank ready k' size met work serves only wide
  let S := B.sites admits y first blank; let L := lived admits y first blank ready
  let side (b : Bool) i (r : (F.C i).S.Both (F.C i).H × Salts) := bif b then (B.fleet y first).sides blank (B.secrets y) i r else (B.fleet B.blanks F.first).sides (B.secrets B.blanks) (B.secrets B.blanks) i r
  have shape i : (S.node i).shape = (F.C i).copyShape := by funext c; cases c <;> rfl
  have rare : ∑ e, (if S.number e = 0 then shows (S.site e) else 0) ≤ 2 ^ 10 := ((F.split.sum_comp fun u => if u.2.1 = 0 then shows u.1 else 0).trans (Fintype.sum_sigma _)).trans_le
    ((Finset.sum_le_card_nsmul _ _ 64 fun i _ => by rw [Fin.sum_univ_succ]; simpa using (some i).1).trans (by rw [Finset.card_fin]; exact Nat.mul_le_mul_right 64 most.1.1))
  have some' : m ≤ 32 * S.n := (Nat.eq_zero_or_pos m).elim (·.trans_le (Nat.zero_le _)) fun u => most.2.1.trans (Nat.le_mul_of_pos_right _ (S.find (memberOf (used ⟨0, u⟩)) 0).1.pos)
  have blanks : (fun e => B.blanks (F.split e).1) = S.blank := funext fun e => (form admits y first blank e false).2.1.2.symm
  have := Final.straps_on rootOf cut L good memberOf ⟨most.1.2, most.2⟩ some' (fun e => ⟨le_rfl, le_rfl, (L.each e).1.trans_le (serves _).2⟩) (fun e => (congrFun (Troupe.Band.lives_marks ..).2.1 _).mpr (valid _))
    (tied admits y first blank ready k) (matched admits first blank ready k k' size room) (shows := shows) (fun e => add_le_add (L.each e).1.le le_rfl) rare (fun e => (some _).2 e rfl)
    (fun e g zero => ((B _).lives_sides F.size (F.L _) (F.K _) (F.first _) (admits _) (2 ^ 26) ((ready y).steady _).1.1.one.base.1.passes (F.budget _) ((F.split e).2.1 != 0) (bne_eq_false_iff_eq.2 zero) (y _) (first _) (blank _)).1 g)
    (side := side) ⟨sided first blank ready y first blank, Eq.mp (congrArg (SidedBy (S := S) _ L.first) blanks) (sided first blank ready B.blanks F.first _)⟩ (E := E) pair fits drawing straps
    (fun | true, e, h, r, u => shown first blank ready y first blank _ h r u _ | false, e, h, r, u => shown first blank ready B.blanks F.first _ _ h r u _)
    (fun e => by rw [shape]; exact facts e) (fun u g _ => atCopies _ g) q le
  rw [← service_also first blank ready, ← program_also B admits y first blank]
  exact this
end Fleet.Bands
end KL
