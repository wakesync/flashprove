-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/OnceRoster.lean: guarded systems whose one-time programs may have a seal too are members of one family. After KL/PathsRoster. -/
import KL.PathsRoster
import KL.OnceFormed
set_option linter.unusedSectionVars false
noncomputable section
namespace KL
open Function FlashProve FlashProve.Compiler VerifiableInference AnyFiles
open scoped ENNReal NNRat Classical
variable {p : ℕ} [Big p]
namespace System
theorem SameOnce.keyed {A B : System p} (k : SameOnce A B) (a : A.accepts) (b : B.accepts) : A.onceRounds = B.onceRounds ∧ A.onceRows = B.onceRows ∧ A.onceSizes = B.onceSizes ∧ ∀ s, A.proofNear (A.offline s) = B.proofNear (B.offline s) := by
  have ran {A : System p} (a : A.accepts) (s) : ∃ y, run (A.cfg false) (A.offline s).moves (A.start false) = some y := let ⟨y, e, _⟩ := (Option.any_eq_true _ _).1 (of_decide_eq_true (tie_ok a false s)).1; ⟨y, e⟩
  have lay (s) : A.layoutOf false (A.offline s).moves = B.layoutOf false (B.offline s).moves := congrArg (·.proof false s) (k.eq a b).2.1
  replace a := ran a; replace b := ran b
  have draws := k.draws false
  obtain ⟨st, sz, sn, rows, ix, near⟩ : A.onceSteps = B.onceSteps ∧ A.onceSizes = B.onceSizes ∧ A.seen false A.onceData = B.seen false B.onceData ∧ A.rows = B.rows ∧ (∀ s, A.index (A.offline s) = B.index (B.offline s)) ∧
      ∀ s, A.proofNear (A.offline s) = B.proofNear (B.offline s) := by
    obtain ⟨⟨⟩, ⟨⟩, rfl⟩ := A; obtain ⟨⟨⟩, ⟨⟩, ⟨⟩⟩ := B; obtain ⟨⟨⟩, ⟨⟩, ⟨⟩, ⟨⟩, -⟩ := k
    exact ⟨funext fun s => opsOf_certs (a s).choose_spec (b s).choose_spec, rfl, rfl, rfl, fun _ => rfl, fun s => funext₃ fun _ _ _ => congrFun₂ ((runs_alike (a s).choose_spec (b s).choose_spec).2.2 (draws s)) _ _⟩
  refine ⟨funext₂ fun x o => ?_, by rw [onceRows, onceRows, Programs.onceDefined, Programs.onceDefined, st, sn], sz, near⟩
  have f s σ : A.onceFrom x s σ = B.onceFrom x s σ := by
    rw [onceFrom, onceFrom, ← st, ← sz, ← lay, ← ix]
    cases q : Public.keyed _ _ _ (A.onceSteps s); · rfl
    rw [Option.elim_some, Option.elim_some, Ops.verifier_ground (G' := B.toGround) (Public.keyed_made q ▸ opsOf_made (draws s))]
  simp only [onceRounds, f, sn, rows]
/-- The seal has the tag's sample and the true answers. -/
def TakesSeal (A : System p) (tag sealed : Bytes) : Prop := tag.drop 32 = (sealed.drop 32).take 32 ∧ sealed.length = 64 + 32 * A.onceSizes.2.2 ∧
  readLeaf [1, A.onceSizes.2.2 - 1] (sealed.drop 64) = A.onceAnswers (readLeaf [1] ((sealed.drop 32).take 32))
def PartedOnce (A : System p) (word : Oracle) (sample : Bytes) : Prop := ∀ q ∈ A.once.near, Public.Near A.pt (oracleLeaf A.onceSizes.1 A.onceSizes.2.2 word - A.onceWord) (readLeaf [1] sample) q.1 q.2
/-- The one-time proof under a seal, which refuses at other answers. -/
def onceUnder (A : System p) (tag sealed options : Bytes) : Rounds ℕ Bytes := if A.TakesSeal tag sealed then A.onceRounds sealed options else .reject
theorem SameOnce.under {A B : System p} (k : SameOnce A B) (a : A.accepts) (b : B.accepts) : A.onceUnder = B.onceUnder ∧ A.PartedOnce = B.PartedOnce := by
  obtain ⟨x, y, z, -⟩ := k.keyed a b
  have w : A.once = B.once := congrArg (·.1) k.texts
  have t : A.TakesSeal = B.TakesSeal := by funext _ _; simp only [TakesSeal, onceAnswers, y, z]
  exact ⟨by funext _ _ _; simp only [System.onceUnder, t, x], by funext _ _; simp only [PartedOnce, onceWord, domLeaf, y, z, w, k.pt]⟩
/-- once_all under a seal, at any word that is near. -/
theorem once_near {J : Type} [Nonempty J] {A : System p} {B : J → System p} (F : A.FormedOnce) (same : ∀ j, SameOnce A (B j)) (yes : A.accepts) (far : Certified A.toGround A.certs)
    (one : ∀ j, (B j).once.book.OneSetting (B j).toGround (B j).onceData ∧ (B j).Formats) {tag sealed z} (points : A.points = readLeaf [1] (tag.drop 32)) (holds : z.length = A.onceSizes.1) (near : A.PartedOnce z ((sealed.drop 32).take 32))
    (o) {word root point} (lr : root.length = 32) (lp : point.length = 32) (answer other) (apart : outsideF A.pt (oracleLeaf A.code.n A.rows word) (samplePoints p point) A.rows A.code) {claim : Bytes → Prop}
    (h : ∀ index, let w := A.load word (readLeaf [1, A.rows - 1] answer) (samplePoints p point) false; (∀ j, (B j).Format w) → A.Fixes index other w → claim index) :
    (A.onceUnder tag sealed o).Enforces claim ([(given, word), (dom, [root ++ (point ++ answer)])] ++ [(indexWord, z)]) (A.schemeLayout.credit A.errors.model false o) := by
  unfold System.onceUnder; split; swap; · trivial
  rename_i takes
  unfold onceRounds; split; swap; · trivial
  have a : ((root ++ (point ++ answer)).drop 32).take 32 = point := by rw [List.drop_left' lr, List.take_left' lp]
  have b : (root ++ (point ++ answer)).drop 64 = answer := by rw [← List.append_assoc, List.drop_left' (by simp [lr, lp])]
  intro found e
  obtain rfl : [[root ++ (point ++ answer)]] = found := Option.some.inj e
  simp only [List.flatten_cons, List.flatten_nil, List.append_nil, a, b]
  have true' := takes.2.2.trans (congrArg A.onceAnswers ((congrArg _ takes.1.symm).trans points.symm))
  refine F.enforces true' holds _ _ _ (by simp) ?_
  let C : System p := { A with Format w := ∀ j, (B j).Format w, Mode := Empty, describe := nofun, batchData := nofun, inputs := nofun, claim := nofun }
  have once j : (B j).once = A.once := (congrArg (·.1) (same j).texts).symm
  refine (Iop.Proof.enforces_congr _ (other := dom) ?_ (Iop.Proof.lookup_seal _ _ _ _)).2 ?_
  · unfold proofNear; exact verifier_avoids _ _ _ _ _ _ _ ⟨List.mem_cons_self, show dom ∉ [given] by decide⟩
  rw [((SameOnce.keyed (A := A) (B := C) ⟨rfl, rfl, rfl, rfl, fun _ _ _ _ _ _ _ _ _ => rfl⟩ yes yes).2.2.2 _)]
  exact Programs.FormedOnce.once_enforces (S := C) F yes far ⟨setting_all (G := C.toGround) (E := fun j => (B j).toGround) (same · |>.pt) (fun _ => .rfl) fun j => by have := (one j).1; rwa [once, ← (same j).data] at this, nofun⟩
    ⟨fun σ k R m r j => (one j).2 σ (by rw [once, ← (same j).data]; exact k) R (once j ▸ m) ((holds_all (G := C.toGround) (E := fun j => (B j).toGround) (same · |>.pt) fun _ => .rfl).1 r j), nofun⟩
    true' holds (fun q m => by have := near q m; rwa [← takes.1, ← points] at this) _ answer other apart h
theorem under_regular {A : System p} (F : A.FormedOnce) {round : ℝ≥0∞} (count : ∀ s, ∀ e ∈ (A.credited false (A.offline s).moves).map up, e ≤ round) (tag sealed o) :
    (A.onceUnder tag sealed o).Regular round (A.schemeLayout.credit A.errors.model false o) 0 0 := by
  unfold System.onceUnder onceRounds; split; swap; · trivial
  split; swap; · trivial
  refine ⟨List.nodup_singleton _, fun found => ?_⟩
  rw [if_neg Bool.false_ne_true]
  obtain ⟨-, v, q, a, b⟩ := F.calm sealed (Iop.isSecond o) _
  dsimp only; rw [q, A.credit_once]
  exact a.regular (A.low _ _) (count _)
end System
namespace Guarded
/-- The one-time side of model or safeguard at a string. -/
def halfAt (A : Guarded p) : Bool → List Bytes → System p | false, _ => A.model | true, s => (A.at s).safe.masked
variable {I : Type} (S : I → Guarded p) (m : ∀ i, (S i).Mode) (wide : I → List Token → List Token → Option (ℕ → Leaves (ZMod p))) (z : I → Option Stamp) (Knows : I → HashCore.Game.Log → Prop)
  (y : I → Bool → Option Stamp) (Sees : I → Bool → HashCore.Game.Log → Prop)
def roundsBy (A : List Bytes → System p) (t : Option Stamp) (direct : List Bytes → Bytes → Rounds ℕ Bytes) : List Bytes → Bytes → Rounds ℕ Bytes := t.elim direct fun t s => (A s).onceUnder t.tag t.sealed
/-- **A system with seals** for its batch and for its one-time programs. -/
def sealedOnce (i : I) : AnyFiles.Member ℕ (System.Outcome p) ℕ := let M := stamped S m wide z Knows i
  { M with
    model := { M.model with rounds := roundsBy ((S i).halfAt false) (y i false) M.model.rounds }
    guard := { M.guard with rounds := roundsBy ((S i).halfAt true) (y i true) M.guard.rounds }
    onceKey b := (y i b).map fun t => ⟨indexWord, indexShape ((S i).stack b).onceSizes.1 ((S i).stack b).onceSizes.2.2, t.frame, t.tag.take 32, t.sealed, up (1 / 2 ^ 140)⟩
    OnceParts b σ := (half S i σ b).PartedOnce, OnceKnows := Sees i }
/-- **The part of these seals**: the form, the tag in first bytes and points, and one index for a frame. -/
structure OnceStamps (more : Bytes → List HashCore.Dig) (Known : I → AnyFiles.Step → HashCore.Game.Log → Prop) : Prop where
  formed : ∀ i b, ∀ t ∈ y i b, ((S i).stack b).FormedOnce ∧ ((S i).stack b).points = readLeaf [1] (t.tag.drop 32) ∧
    ∀ l r, r.length = 66 → HashCore.Dig.ofBytes (t.tag.take 32) ∈ HashCore.Game.places (places more) (firstInput (label (some (b, some l))) (((S i).stack b).bound ++ ((S i).stack b).frame ++ r))
  knows : ∀ i b H, Known i (some (b, some false)) H → Sees i b H
  early : ∀ i b, ∀ t ∈ y i b, ∀ r d L H, HashCore.Game.Good (places more) H → r.length = 32 → (firstInput "sample3" (r ++ t.frame), d) :: L <:+ H → Sees i b H → Sees i b ((firstInput "sample3" (r ++ t.frame), d) :: L)
  tags : ∀ i j b l L, HashCore.Game.Good (places more) L → Known i (some (b, some l)) L → Known j (some (b, some l)) L →
    ((S i).stack b).bound ++ ((S i).stack b).frame = ((S j).stack b).bound ++ ((S j).stack b).frame → (y i b).map (·.tag) = (y j b).map (·.tag)
  parts : ∀ i j b b' L, HashCore.Game.Good (places more) L → Sees i b L → Sees j b' L → ∀ t ∈ y i b, ∀ t' ∈ y j b', t.frame = t'.frame →
    (((S i).stack b).once.near, (S i).pt) = (((S j).stack b').once.near, (S j).pt) ∧ ∀ σ, (half S i σ b).onceRows = (half S j σ b').onceRows
  apart : ∀ i j b L, HashCore.Game.Good (places more) L → Sees i b L → Knows j L → ∀ t ∈ y i b, ∀ t' ∈ z j, t.frame ≠ t'.frame
variable {S m wide z Knows y Sees} {more Known} {round total : ℚ≥0} (T : ServiceTypes) (proof : T.Package → ProofFiles) (c : ∀ i, (S i).Vouched round total) (k : Alike S m wide more Known) (s : Stamps S m z Knows more Known)
  (o : OnceStamps S z Knows y Sees more Known)
theorem side_once (i σ b) : let A := half S i σ b; let L := lay A.schemeLayout b; let K := (sealedOnce S m wide z Knows y Sees i).onceKey b
    (sealedOnce S m wide z Knows y Sees i).side σ b = ⟨AnyFiles.bare { ((raw A b).dress L).salted with rounds _ := (y i b).elim (((raw A b).dress L).rounds []) fun t => A.onceUnder t.tag t.sealed } [],
      ⟨L.linkLabel, fun _ => (raw A b).rounds L true []⟩, (raw A b).Separates, (member S m wide i).tied σ b, rootOf K, fun w => ∀ k ∈ K, A.PartedOnce w k.sample⟩ := by
  have : (sealedOnce S m wide z Knows y Sees i).side σ b = let d := (member S m wide i).side σ b; let K := (sealedOnce S m wide z Knows y Sees i).onceKey b
      { d with part := { d.part with rounds _ := (y i b).elim (d.part.rounds []) fun t => (half S i σ b).onceUnder t.tag t.sealed }, key := rootOf K, granted := fun w => ∀ k ∈ K, (half S i σ b).PartedOnce w k.sample } := by
    cases b <;> simp only [AnyFiles.Member.side, sealedOnce, roundsBy] <;> cases y i _ <;> rfl
  rw [this, side_eq]; rfl
include c o in
theorem side_under (i σ b fine) : let A := half S i σ b; let L := lay A.schemeLayout b
    ∃ est, ((sealedOnce S m wide z Knows y Sees i).side σ b).Sound (up round) fine (L.credit A.errors.model false, L.credit A.errors.model true, est) := by
  intro A L
  obtain ⟨est, r, r', sound⟩ := side_sound (m := m) (wide := wide) i σ c b fine
  rw [side_eq] at r r' sound; rw [side_once]; unfold sealedOnce; dsimp only
  cases e : y i b with
  | none => exact ⟨est, r, r', fun ok a q u v w => ⟨fun _ _ _ => (sound ok a q u v w).1 [] nofun nofun, (sound ok a q u v w).2⟩⟩
  | some t =>
    obtain ⟨F, pts, -⟩ := o.formed i b t e
    replace F : A.FormedOnce := by cases b <;> exact F
    replace pts : A.points = readLeaf [1] (t.tag.drop 32) := by cases b <;> exact pts
    have : Nonempty (Twin S i σ b) := ⟨⟨i, itself ..⟩⟩
    have yes := (half_ok i σ c b).1
    have g : (raw A b).Regular L (up round) A.errors.model := raw_regular A b (by have := (Pair.bounded_round (c i).count.1).2.1 b; cases b <;> exact this)
    have credit l : L.credit A.errors.model l = A.schemeLayout.credit A.errors.model l := by cases b <;> rfl
    have reg u : (A.onceUnder t.tag t.sealed u).Regular (up round) (L.credit A.errors.model false u) 0 0 := by
      rw [credit]; exact System.under_regular F (by have := (Pair.bounded_round (c i).count.1).2.1 b false; cases b <;> exact this) ..
    refine ⟨fun a => ∀ j : Twin S i σ b, (half S j σ b).Format (loaded A ((a.headD []).take 32) ((a.headD []).drop 32) a.tail),
      ⟨r.1, r.2.1, fun _ => reg, r.2.2.2⟩, r', fun _ word point _ lp apart => ?_⟩
    have tied answer (copies : ℕ → Oracle) index (format : ∀ j : Twin S i σ b, (half S j σ b).Format (loaded A point answer word)) (fixes : A.Fixes index (copies 1) (loaded A point answer word)) :
        ((raw A b).dress L).tiesClaim ((member S m wide i).tied σ b) (sampled (point ++ answer) word) copies index := by
      rintro - n _ a z - j
      obtain rfl : n = 1 := le_antisymm z a
      have e := j.2.eq yes.1 (half_ok j.1 σ c b).1.1
      simp only [sampled, List.headD_cons, List.take_left' lp, List.drop_left' lp, List.tail_cons]
      rw [loaded, ← e.2.2.1, ← e.2.2.2, ← show A.rows = (half S j σ b).rows from congrArg (·.2.2.1) j.2.sizes]; exact ⟨format j, fixes⟩
    refine ⟨fun w holds near u root answer copies lr _ _ => ?_, fun u root answer copies lr _ _ => ?_⟩
    · show (A.onceUnder t.tag t.sealed u).Enforces _ ([((raw A b).word.1, word), (L.sealName, [root ++ (point ++ answer)])] ++ [(indexWord, w)]) (L.credit A.errors.model false u)
      rw [credit, show L.sealName = dom by cases b <;> rfl, show (raw A b).word.1 = given by cases b <;> rfl]
      refine System.once_near F (fun j : Twin S i σ b => j.2) yes.1 yes.2 (fun j => (half_ok j.1 σ c b).2) pts (by have := (holds _ rfl).1; cases b <;> exact this) (near _ rfl) u lr lp answer (copies 1) apart fun index a f => ⟨?_, tied _ _ _ a f⟩
      simp only [sampled, List.headD_cons, List.take_left' lp, List.drop_left' lp, List.tail_cons]; exact a
    · refine (Iop.Proof.enforces_rounds (linking := true) g.sealName.1 g.sealName.2 (g.cells _ _) lr lp A.errors.model).2 ?_
      refine System.once_all (fun j : Twin S i σ b => j.2) yes.1 yes.2 (fun j => (half_ok j.1 σ c b).2) true _ answer (copies 1) apart fun index _ f l n v a x q format => tied _ _ _ ?_ f l n v a x q
      simpa only [sampled, List.headD_cons, List.take_left' lp, List.drop_left' lp, List.tail_cons] using format
theorem onceErrs (i b) : (sealedOnce S m wide z Knows y Sees i).errs b ≤ up (1 / 2 ^ 140) := by
  rcases b with _ | b <;> simp only [AnyFiles.Member.errs, AnyFiles.Member.keyAt, sealedOnce, stamped]
  exacts [by cases z i; exacts [zero_le, le_rfl], by cases y i b; exacts [zero_le, le_rfl]]
theorem sampling_le (i) : (sealedOnce S m wide z Knows y Sees i).sampling ≤ up (3 / 2 ^ 140) :=
  (add_le_add (onceErrs i _) (add_le_add (onceErrs i _) (onceErrs i _))).trans_eq (by rw [← up_add, ← up_add]; congr 1; ring)
include c k s T proof in
theorem top_stamped {fine : Prop} (i σ) (told : fine → ∀ F, let A := strungAt S i σ; ∀ f ∈ A.index.sure ++ A.index.far, f.Says { A.toGround with Format := F } (A.batchData (m i)) 0) :
    ((stamped S m wide z Knows i).top σ).Sound (up round) fine fun o => ((S i).batchLayout (Iop.isSecond o)).credit ((S i).chances.online o) := by
  cases e : z i with
  | some t => exact top_sound c k s i σ told e
  | none =>
    have : (stamped S m wide z Knows i).top σ = (member S m wide i).top σ := by unfold AnyFiles.Member.top stamped; simp only [e]; congr 1; exact funext fun _ => propext ⟨fun _ => nofun, fun _ => nofun⟩
    exact this ▸ top_plain i σ T proof c k told
include c k o in
theorem once_of {fine all} (R : Roster (stamped S m wide z Knows) (up round) all fine more Known)
    (top : ∀ i σ, ((stamped S m wide z Knows i).top σ).Sound (up round) (fine σ) fun o => ((S i).batchLayout (Iop.isSecond o)).credit ((S i).chances.online o)) (small : 1 / 2 ^ 140 ≤ round) :
    Roster (sealedOnce S m wide z Knows y Sees) (up round) (up (total + 3 / 2 ^ 140)) fine more Known :=
  have sizes i σ b : (half S i σ b).onceSizes = ((S i).stack b).onceSizes := by cases b <;> rfl
  { labels i σ b := by have := R.labels i σ b; cases b <;> exact ⟨fun l => by have := this.1 l; cases l <;> exact this, this.2⟩
    pieces := R.pieces, slots := R.slots, words := R.words, joins := R.joins, tops := R.tops, keys := R.keys, parts := R.parts
    samples i σ b := by have := R.samples i σ b; cases b <;> exact this
    points i j σ b := by have := R.points i j σ b; cases b <;> exact this
    early i σ u e L H good a b := R.early i σ u e L H good a (by
      obtain ⟨r, b⟩ := b; rcases u with _ | ⟨_ | _, _ | _⟩; exacts [⟨r, b⟩, ⟨r, b⟩, ⟨r, b.1, b.2.1, nofun⟩, ⟨r, b⟩, ⟨r, b.1, b.2.1, nofun⟩])
    sound i σ := by
      choose est sound using fun b => side_under (m := m) (wide := wide) (z := z) (Knows := Knows) c o i σ b (fine σ)
      refine ⟨_, _, sound, top i σ, ?_⟩
      rw [up_add]; exact add_le_add (priced c i) (sampling_le i)
    sides i j σ b l L good u v e x x' := by
      have d := R.sides i j σ b l L good u v (by cases b <;> exact e) nofun nofun
      replace d : (member S m wide i).side σ b = (member S m wide j).side σ b := by cases b <;> exact d
      have tied : (member S m wide i).tied σ b = (member S m wide j).tied σ b := by have := congrArg (·.tied) d; cases b <;> exact this
      have q := (k.once i j σ b l L good u v (by cases b <;> exact e))
      have w := q.under (half_ok i σ c b).1.1 (half_ok j σ c b).1.1
      have sz := (q.keyed (half_ok i σ c b).1.1 (half_ok j σ c b).1.1).2.2.1; rw [sizes, sizes] at sz
      have tag := o.tags i j b l L good u v (by cases b <;> exact e)
      have r := q.eq (half_ok i σ c b).1.1 (half_ok j σ c b).1.1
      have zs := q.sizes; simp only [Prod.mk.injEq] at zs
      have rw' : raw (half S i σ b) b = raw (half S j σ b) b := by simp only [raw, System.scheme, Programs.codeAt, r.1, q.pt, zs]
      rw [side_once, side_once, rw', r.2.1, tied, w.1, w.2]
      simp only [sealedOnce] at x x' ⊢
      cases f : y i b <;> cases g : y j b <;> simp only [f, g, Option.map_none, Option.map_some, reduceCtorEq, Option.some.injEq, Option.mem_def, forall_eq'] at tag x x' ⊢
      rename_i t t'
      obtain ⟨-, d, n, id, a, a'⟩ := x; obtain ⟨-, d', n', id', b, b'⟩ := x'
      obtain rfl : n = n' := (HashCore.Dig.ofBytes_bytes n).symm.trans ((congrArg _ (id.trans (tag ▸ id'.symm))).trans (HashCore.Dig.ofBytes_bytes n'))
      obtain rfl : d = d' := (HashCore.Dig.ofBytes_bytes d).symm.trans ((congrArg _ (List.append_inj' (tagged_inj (by omega) (good.inj a' b')) (by simp [HashCore.Dig.length_bytes])).2).trans (HashCore.Dig.ofBytes_bytes d'))
      have same : t.sealed = t'.sealed := tagged_inj (by omega) (good.inj a b)
      simp only [rootOf, Option.map_some, Option.elim_some, Key.root, Key.sample, sz, same, tag]
    onceKeys i b u a := by
      obtain ⟨t, e, rfl⟩ := Option.map_eq_some_iff.1 a
      obtain ⟨F, -, place⟩ := o.formed i b t e
      exact ⟨⟨⟨8 * _, by show 16 * _ = _; ring⟩, up_mono small, fun σ _ _ => Programs.FormedOnce.near (S := half S i σ b) (by cases b <;> exact F) _⟩, fun σ l r n => by have := place l r n; cases b <;> exact this, o.knows i b, o.early i b t e⟩
    onceParts i j b u L good v w x a x' a' f := by
      obtain ⟨t, e, rfl⟩ := Option.map_eq_some_iff.1 a
      rcases u with _ | b' <;> obtain ⟨t', e', rfl⟩ := Option.map_eq_some_iff.1 a'
      · exact (o.apart i j b L good v w t e t' e' f).elim
      obtain ⟨q, rows⟩ := o.parts i j b b' L good v w t e t' e' f; simp only [Prod.mk.injEq] at q
      have sz : ((S i).stack b).onceSizes = ((S j).stack b').onceSizes := by simp only [Programs.onceSizes, q.1]
      refine ⟨by simp only [sz], rfl, funext₃ fun σ _ _ => ?_⟩
      show (half S i σ b).PartedOnce .. = (half S j σ b').PartedOnce ..
      simp only [System.PartedOnce, System.onceWord, domLeaf, rows, sizes, sz, show (half S i σ b).once.near = (half S j σ b').once.near by cases b <;> cases b' <;> exact q.1,
        show (half S i σ b).pt = (half S j σ b').pt by cases b <;> cases b' <;> exact q.2] }
include c k s o T proof in
/-- **One family, with all seals.** -/
theorem once_roster {fine} (told : ∀ i σ, fine σ → ∀ F, let A := strungAt S i σ; ∀ f ∈ A.index.sure ++ A.index.far, f.Says { A.toGround with Format := F } (A.batchData (m i)) 0) (small : 1 / 2 ^ 140 ≤ round) :
    Roster (sealedOnce S m wide z Knows y Sees) (up round) (up (total + 3 / 2 ^ 140)) fine more Known :=
  once_of c k o (stamped_roster T proof c k s told small) (fun i σ => top_stamped T proof c k s i σ (told i σ)) small
omit o in
include c k T proof in
/-- **The same where no batch has a seal.** -/
theorem plain_roster (o : OnceStamps S (fun _ => none) Knows y Sees more Known) {fine} (told : ∀ i σ, fine σ → ∀ F, let A := strungAt S i σ; ∀ f ∈ A.index.sure ++ A.index.far, f.Says { A.toGround with Format := F } (A.batchData (m i)) 0)
    (small : 1 / 2 ^ 140 ≤ round) : Roster (sealedOnce S m wide (fun _ => none) Knows y Sees) (up round) (up (total + 3 / 2 ^ 140)) fine more Known :=
  have R := roster T proof c k told
  have same i σ : (stamped S m wide (fun _ => none) Knows i).top σ = (member S m wide i).top σ := by unfold AnyFiles.Member.top stamped; simp only []; congr 1; exact funext fun _ => propext ⟨fun _ => nofun, fun _ => nofun⟩
  once_of c k o (all := up total)
    { labels := R.labels, pieces := R.pieces, slots := R.slots, words := R.words, samples := R.samples, joins := R.joins, sides := R.sides, points := R.points, early := R.early
      sound i σ := same i σ ▸ R.sound i σ, tops i j σ L g u v x y w a b := (same i σ).trans ((R.tops i j σ L g u v x y w a b).trans (same j σ).symm), keys := fun _ => nofun, parts := fun _ _ _ _ _ _ => nofun }
    (fun i σ => same i σ ▸ top_plain i σ T proof c k (told i σ)) small
end Guarded
end KL
