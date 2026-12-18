-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalAnyRoots.lean: told commitments over any setups, where the prover picks the files of setups, twins and bonds after any queries. -/
import KL.FinalAny
import KL.BondMain
namespace KL.Final
open KL.Klv KL.Main KL.Bridge KL.Bond FlashProve FlashProve.Compiler VerifiableInference HashCore.F128
open scoped ENNReal Classical
noncomputable section
/-- A bond (for the safeguard) or a twin (for the weights) that the program takes beside a setup, with any bytes in the places that hold digests. -/
structure Bonded (guard : Bool) where
  plan : Picked
  root : Bond.Root
  texts : Sources
  read : papers texts = .ok (root.papers, true)
  accepted : let T := plan.setup.schedules; (root.ahead T plan.setup.layout guard ()).isSome ∧ Listed.listed (root.on T guard) root.proofs ∧ hashed guard texts T root
  statement : Option StatementLanguage.Statement
  stated : ∃ pin tokens, plan.setup.Read pin plan.texts plan.statement tokens ∧ statement ∈ Bond.statement plan.statement tokens plan.setup.schedules plan.setup.layout
  (frame oneTime batch : Bytes)
  alone : guard = false → ("root: rows alone".toUTF8.toList <+: frame ↔ root.alone)
  speaks : guard → ", states ".toUTF8.toList <:+: frame → statement.isSome
  /-- A bond's own texts list the claims that the safeguard's rows carry. -/
  carries : guard → root.papers.index.carried = plan.setup.schedules.index.carried
namespace Bonded
variable {guard : Bool} (bond : Bonded guard)
def half : Half := { bond.root.half guard with frame := bond.frame, bound := bond.oneTime }
def schedules : Papers := let T := bond.plan.files.schedules
  { bond.root.on T guard with model := if guard then bond.half else T.model, guard := if guard then T.guard else bond.half, describe := bond.batch
                              indexFrame := if guard then T.indexFrame else bond.root.papers.indexFrame }
/-- What the root's frame names by its last digest. -/
def layout : Bytes := let T := bond.plan.setup.schedules; let Y := bond.plan.setup.layout; if guard then reading (bond.root.texts T) (bond.root.laid Y) true else bond.root.bytes T Y
/-- A root names no text. -/
def said (_ : Bonded guard) : Option String := none
def tie : Test := do
  let plan ← bond.plan.tie
  let first ← [(!guard).toNat, 2].mapM (Tie.firstDigest bond.texts bond.schedules)
  let layout ← Compiler.hash bond.layout
  let said ← bond.said.toList.mapM fun x => Compiler.hash (tagged 9 x.toUTF8.toList)
  pure (plan && decide (((bond.oneTime.length = 192 ∧ bond.batch.length = 128) ∧ [bond.oneTime, bond.batch, bond.frame].map Tie.ending = (first ++ [layout]).map Bridge.hex) ∧ ∀ x ∈ said, Tie.statedIn bond.frame = Bridge.hex x))
abbrev kernel : Guarded p128 := bond.schedules.guarded (bond.root.meaning bond.plan.setup.schedules guard)
def bitCheck : BitCheck := (compileBitCheckLinked (bond.kernel.relinked bond.plan.setup.kernel.bareKinds id ()) false).underRule endRule
end Bonded
/-- **The check** of a setup's commitment against the told one: they are equal, or a bond with its files passes. -/
def comparesAny (guard : Bool) (told own : Commitment) : Option (Bonded guard × Bond.Given) → Test
  | none => pure (told = own)
  | some (bond, given) => do pure ((← bond.tie) && (← Bond.passes bond.bitCheck (order guard (told, own)) given))
abbrev Stacks : Type := Half → Bytes → Option String → Option Rows
/-- The rows under a told commitment, for the stack, the layout and the text that the queries show under it. -/
def rowsUnder (commitment : Commitment) (log : QueryLog) : Option Stacks := some fun stack layout text =>
  if Tie.Beneath stack.frame layout commitment log ∧ ∀ x ∈ text, Tie.Spells log (Tie.statedIn stack.frame) (tagged 9 x.toUTF8.toList) then rowsOf stack commitment log else none
/-- The secret is that of the told rows: they are its own, or those of a root that a bond carries to a setup with the same layout and part of the statement. -/
def OfTheTold (guard : Bool) (told : Stacks) (picked : Picked) (secret : Rows) : Prop := let T := picked.files.schedules; let own := reading T picked.files.layout guard
  (∃ rows ∈ told (Tie.halfAt T guard) own none, secret = clip (if guard then T.pair.bare else T.model.shape) rows) ∨
  ∃ bond : Bonded guard, let plan := bond.plan.setup; (reading plan.schedules plan.layout guard = own ∧ (guard → bond.plan.part = picked.part)) ∧
    ∃ rows ∈ told bond.half bond.layout bond.said, if guard then bond.root.Guards plan.schedules plan.layout rows secret else bond.root.Weighs plan.schedules plan.layout rows secret
def errorOfABond (queries : ℕ) : ℝ≥0∞ := queries / 2 ^ 128 + 73 / 2 ^ 125 + 4 * collisionError (queries + 2 ^ 49) + setupError

namespace Proof
open HashCore HashCore.Game in
theorem still : Stable rowsUnder rowsUnder (collisionErrorAt 52) := by
  intro α β told a b m n ha hb
  let mark (x : α) := (digOfDigest (told x).1).bytes ++ (digOfDigest (told x).2).bytes
  have cut h r ys (e : Reach h (stages a fun x => Bond.marked (told x) (b x)) [] r ys) : ∃ xs, Reach h a [] r.1 xs ∧ Reach h (b r.1) (bitsOfBytes (mark r.1) :: xs) r.2.1 ys ∧
      preimage r.2.2.1 = preAt (logOf h xs) ∧ preimage r.2.2.2 = preAt (logOf h ys) := by
    obtain ⟨x, xs, e1, e⟩ := reach_bind e
    obtain ⟨y, zs, e2, rfl, rfl⟩ := reach_bind e
    obtain ⟨e1, l1⟩ := reach_log e1; obtain ⟨e2, l2⟩ := reach_log e2
    exact ⟨xs, e1, e2, by rw [← preimage_eq, l1]; simp, by rw [← preimage_eq, l2, l1]; simp⟩
  let X := AnyFiles.places Tie.spelled
  refine (fair_prob_le (X := X) (k := max 5 52) (N := m + n + 1) (fun x => (List.length_append ..).trans_le (add_le_add le_rfl (Tie.spelled_few x))) (Φ := fun _ _ => 0) (Ψ := fun _ _ => 0) (B := 0) (fun _ _ => ⟨fun _ _ => 0, fun _ _ => le_rfl, fun _ => le_rfl⟩)
    (fun _ L => by induction L <;> simp_all [sumL]) ∅ (fun h r ys e => ?_) fun h r ys e bad _ good => (bad ?_).elim).trans (by rw [collisionAt_eq]; simp)
  · obtain ⟨xs, e1, e2, -⟩ := cut h r ys e
    have := (e1.bound ha).2; have := (e2.bound (hb _)).2
    simp only [List.length_cons, List.length_nil] at *; omega
  obtain ⟨xs, -, e2, l1, l2⟩ := cut h r ys e
  have s := suffix_logOf (h := h) (reach_suffix e2)
  rw [logOf_bytes] at s; have s' := (suffix_push _ _ _).trans s
  have one (c : Commitment) (pl : digOfDigest c ∈ Game.places X (mark r.1)) : rowsUnder c r.2.2.1 = rowsUnder c r.2.2.2 := by
    have same : pre (digOfDigest c) (logOf h ys) = pre (digOfDigest c) (logOf h xs) := by
      rw [good.pre_stable s (seen_place ((of_logOf xs).mem_push _) pl)]
      have k := good.mono s
      unfold push at k ⊢; split; rfl
      rename_i n; rw [if_neg n] at k
      rw [pre, if_neg fun z : fn h _ = _ => k.2.1 (Finset.mem_union_left _ (List.mem_toFinset.2 (by rw [← z] at pl; exact pl))), Option.or_none]
    refine congrArg some (funext₃ fun P x t => ?_)
    have spelt {y u x} (e : pre (digOfDigest c) (logOf h xs) = some y) (m : Tie.unhex u ∈ Tie.spelled y) : Tie.Spells r.2.2.1 u x ↔ Tie.Spells r.2.2.2 u x := exists_congr fun d => and_congr_right fun q => by
      obtain ⟨d, rfl⟩ : ∃ u : Dig, u.bytes = d := ⟨_, bytes_ofBytes q.1⟩
      rw [q.2, show Tie.unhex (Bridge.hex d.bytes) = d from Tie.bytes_inj' (Tie.hex_inj (Classical.epsilon_spec (p := fun u : Dig => Bridge.hex u.bytes = _) ⟨d, rfl⟩))] at m
      rw [l1, l2, Tie.number_bytes, Tie.number_bytes, good.pre_stable s' (seen_place (pre_some e) (extra_mem (List.mem_append_right _ m)))]
    simp only [Tie.Beneath, l1, l2, ofBits_digest, preAt_toNat, same, and_assoc]
    refine if_ctx_congr (and_congr_right fun ⟨root, l, e⟩ => and_congr (spelt e (((Tie.marked (k := none) (a := [])).2.1 l).2 (.head _))) (forall₂_congr fun _ _ => spelt e (by simp [Tie.spelled, unH_tagged, l]))) (fun ⟨⟨root, l, e⟩, _⟩ => ?_) fun _ => rfl
    · have any {F} (x : Oracle → Option F) : (P.committed false).extractor x c r.2.2.1 = (P.committed false).extractor x c r.2.2.2 := ?_
      · exact any _
      rw [Committed.extractor, Committed.extractor, l1, l2, ofBits_digest, preAt_toNat, preAt_toNat, same, e]; refine congrArg x ?_
      have := openAt_stable (part := P.committed false) good s' (seen_place (pre_some e) (extra_mem (AnyFiles.last_mem (n := P.frame.length) (o := 32) (by decide) (by simp [unH_tagged, l])))) trivial
      simp only [digestAt_eq, preAt_toNat]
      exact this.symm
  exact ⟨one _ (both_places _ _).1, one _ (both_places _ _).2.1⟩
variable {g : Bool}
abbrev Root (b : Bonded g) (H : HashCore.Game.Log) : Prop := Tie.Names H b.layout (Tie.ending b.frame)
def Knows (b : Bonded g) (k : AnyFiles.Step) (H : HashCore.Game.Log) : Prop := let plan := Tie.Known b.plan.texts b.plan.files.schedules b.plan.files.layout
  (b.oneTime.length = 192 ∧ b.batch.length = 128) ∧ match k with
  | none => Tie.First b.texts b.schedules H 2 ∧ plan (some (g, none)) H ∧ Root b H ∧ (g → Tie.Indexed b.plan.files.schedules H)
  | some (s, l) => if s = g then plan k H else Root b H ∧ (l.isSome → Tie.First b.texts b.schedules H s.toNat)
variable (b : Bonded g)
theorem bonded : b.kernel.Vouched (1 / 2 ^ 128) perCheck ∧ b.kernel.calls ≤ 2 ^ 48 ∧ b.root.fits b.plan.setup.schedules b.plan.setup.layout g := by
  have c := Root.vouched (owed b.plan.setup) b.accepted.1
  have v := c.1.renamed b.schedules.model.bound b.schedules.guard.bound b.schedules.model.frame b.schedules.guard.frame fun _ => b.batch
  exact ⟨by cases g <;> exact v, by cases g <;> exact c.2.1, c.2.2⟩
theorem reels : (tapesAt b.schedules (!g).toNat).eraseDups.length ≤ 25 ∧ (tapesAt b.schedules 2).eraseDups.length ≤ 25 := by
  have := (of_decide_eq_true (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 b.accepted.2.2).1).1).1; have := (of_decide_eq_true (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 b.accepted.2.2).1).2).1
  cases g <;> exact ⟨‹_›, ‹_›⟩
theorem knows {h H} (logged : Logged h H (Compiler.asks h b.tie)) (yes : b.tie.evaluate h = true) : (∀ k, Knows b k H) ∧ (Logged h H (Compiler.asks h b.plan.tie) ∧ b.plan.tie.evaluate h = true) ∧
    ∀ x ∈ b.said, Tie.Names H (tagged 9 x.toUTF8.toList) (Tie.statedIn b.frame) := by
  simp only [Bonded.tie, evaluate_bind, evaluate_pure, evaluate_mapM, evaluate_hash', asks_bind, asks_mapM, asks_hash, asks_pure, logged_append, logged_cons, Bool.and_eq_true, decide_eq_true_eq, List.map_cons, List.map_nil,
    List.cons_append, List.nil_append, List.cons.injEq, List.flatMap_cons, List.forall_mem_map] at logged yes
  have said x (m : x ∈ b.said) : Tie.Names H _ _ := have m := Option.mem_toList.2 m; ⟨_, logged.2.2.2.1 _ (List.mem_flatMap.2 ⟨x, m, .head _⟩), yes.2.2 x m⟩
  replace yes := And.intro yes.1 yes.2.1
  have plan := (Tie.opens logged.1 yes.1).1; have root : Root b H := ⟨_, logged.2.2.1, yes.2.2.2.2.1⟩
  refine ⟨fun k => ⟨yes.2.1, ?_⟩, ⟨logged.1, yes.1⟩, said⟩
  rcases k with _ | ⟨s, l⟩; · exact ⟨Tie.first_logged logged.2.1.2.1 yes.2.2.2.1, plan _, root, fun _ => (plan none).2.2.2⟩
  dsimp only; split; · exact plan _
  obtain rfl : s = !g := Bool.eq_not_iff.2 ‹_›
  exact ⟨root, fun _ => Tie.first_logged logged.2.1.1 (by cases g <;> exact yes.2.2.1)⟩
theorem rootSizes {b b' : Bonded g} {H} (good : HashCore.Game.Good (AnyFiles.places Tie.spelled) H) (x : Root b H) (y : Root b' H) (e : b.frame = b'.frame) : (b.half.code, b.half.rows, b.half.tail) = (b'.half.code, b'.half.rows, b'.half.tail) := by
  have form (b : Bonded g) : ∃ (Y : Layout) (n : ℕ) (x : Bytes), b.layout = Y.bytes (if g then .guard else .weight) b.half.code b.half.rows b.half.tail n ++ x := by
    cases g; swap; · exact ⟨_, _, _, rfl⟩
    show ∃ _ _ _, ite _ _ _ = _; split; exacts [⟨_, _, [], (List.append_nil _).symm⟩, ⟨_, _, _, rfl⟩]
  obtain ⟨_, _, _, u⟩ := form b; obtain ⟨_, _, _, v⟩ := form b'
  obtain ⟨⟨c, r, t, -⟩, -⟩ := Layout.bytes_apart (u.symm.trans ((x.one good (by rw [e]; exact y)).trans v)); rw [c, r, t]
theorem bondsAlike : Guarded.Alike (Bonded.kernel (guard := g)) (fun _ => ()) (fun b => b.kernel.inputs ()) Tie.spelled Knows where
  wider b := ⟨(bonded b).1.distance.2.2.1 (), fun _ _ _ => id⟩
  early b σ k e l _ good s := by
    rintro ⟨r, a⟩ ⟨z, u⟩; obtain ⟨y, d⟩ := e
    have top {x} (e : y = x) : (x, d) ∈ (y, d) :: l := e ▸ .head _
    refine ⟨z, ?_⟩
    rcases k with _ | ⟨t, q⟩
    · have ⟨⟨_, _, l1, m1⟩, _, _, l2, m2⟩ : (∃ c, AnyFiles.Framed ((y, d) :: l) (Tie.halfAt b.plan.files.schedules g).frame c) ∧ ∃ c, AnyFiles.Framed ((y, d) :: l) b.frame c := by
        cases g; exacts [⟨⟨_, a.2.2.1⟩, _, a.2.2.2.1⟩, ⟨⟨_, a.2.2.2.1⟩, _, a.2.2.1⟩]
      have f := u.1.early good s (Tie.sizes (reels b).2) (top a.2.1) ((Tie.marked (b := [])).1 z.2 rfl)
      exact ⟨f, ⟨u.2.1.1, u.2.1.2.early good s m1 ((Tie.marked (k := none) (a := [])).2.1 l1).2⟩,
        u.2.2.1.early good s m2 (((Tie.marked (k := none) (a := [])).2.1 l2).2 (.head _)), fun q => (u.2.2.2 q).early good s f (by cases q; rfl)⟩
    dsimp only at u ⊢; split_ifs at u ⊢ with w
    · subst w; cases t <;> cases q <;> exact Tie.Known.early good s (taken _).2.1 ⟨r, a.1, rfl⟩ (top (by first | exact a.2 | exact a.2.1)) u
    obtain rfl : t = !g := Bool.eq_not_iff.2 w
    rcases q with _ | q
    · exact ⟨u.1.early good s (top (x := firstInput (AnyFiles.label (some (!g, none))) (r ++ b.frame)) (by cases g <;> exact a.2)) (((Tie.marked (a := [])).2.1 a.1).1 (.head _)), nofun⟩
    · have m := top (x := firstInput (AnyFiles.label (some (!g, some q))) (b.oneTime ++ b.frame ++ r)) (by cases g <;> exact a.2.1); have k := (Tie.marked (k := some (!g, some q)) (b := b.frame)).2.2 z.1 a.1
      exact ⟨u.1.early good s m (k.2 (.head _)), fun _ => (u.2 rfl).early good s (Tie.sizes (reels b).1) m (by cases g <;> exact k.1 nofun)⟩
  once i j σ t _ _ good u v := by
    intro _ _ e
    let H (i : Bonded g) := Tie.halfAt i.schedules t
    have more (i : Bonded g) := (of_decide_eq_true (Bool.and_eq_true_iff.1 i.accepted.2.2).2).2.2
    have free (i : Bonded g) : CommitKey.Unfed i.schedules := by
      cases g; exacts [fun _ _ => by rw [show i.schedules.index.made = [] from congrArg (·.made) ((more i).2 rfl)]; rfl, unfed i.plan.setup]
    have ⟨h, d⟩ : H i = H j ∧ drawnKinds i.schedules.kinds (Bridge.movesOf (H i)) = drawnKinds j.schedules.kinds (Bridge.movesOf (H i)) := by
      have a := u.2; have b := v.2; dsimp only at a b; split_ifs at a b with w
      · subst w; obtain ⟨h, d⟩ := sameHalf good a b (by cases t <;> exact e)
        cases t; swap; · exact ⟨h, d⟩
        exact ⟨h, (more i).1.trans (d.trans (by rw [h, show H i = H j from h]; exact (more j).1.symm))⟩
      obtain rfl : t = !g := Bool.eq_not_iff.2 w
      obtain ⟨x, y⟩ := List.append_inj (show i.oneTime ++ i.frame = j.oneTime ++ j.frame by cases g <;> exact e) (u.1.1.trans v.1.1.symm)
      have k := (a.2 rfl).one good (b.2 rfl) (by cases g <;> exact x); have z := rootSizes good a.1 b.1 y
      have h : H i = H j := by
        have := congrArg (fun h : Half => { h with frame := j.frame, bound := j.oneTime }) (half_eq i.read j.read (!g) k.1 (by cases g <;> exact k.2.2.2) (by cases g <;> exact k.2.2.1) (by cases g <;> exact z))
        refine .trans ?_ (this.trans (by cases g <;> rfl)); rw [← x, ← y]; cases g <;> rfl
      exact ⟨h, .trans (by cases g <;> exact k.2.1) (congrArg (drawnKinds _ <| Bridge.movesOf ·) h.symm)⟩
    have draws l s : Draws i.kernel.toGround j.kernel.toGround _ := draws_eq d (tries_mem _ l s) rfl rfl
    have sizes := congrArg (fun h : Half => (h.code, h.longer, h.rows, h.tail, ([] : List ℕ))) h; have texts := congrArg (fun h : Half => (h.part, h.ties.at, (h.tries true).at, h.bound, h.frame)) h
    have data := congrArg (fun h : Half => h.data.leaves h.part) h
    cases t
    · exact ⟨sizes, texts, Eq.refl Word.point, data, fun l s => by have := @draws l s; cases l <;> exact @this⟩
    · exact ⟨sizes, texts, Eq.refl Word.point, unfed_eq (free i) (free j) h, fun l s => by have := @draws l s; cases l <;> exact @this⟩
  point i j σ t _ good u v := by
    intro _ _ e
    have a := u.2; have b := v.2; dsimp only at a b; split_ifs at a b with w
    · subst w; have := a.2.one good b.2 (by cases t <;> exact e); simp only [Prod.mk.injEq] at this
      cases t <;> exact ⟨this.1, this.2.1, Eq.refl Word.point⟩
    obtain rfl : t = !g := Bool.eq_not_iff.2 w
    have := rootSizes good a.1 b.1 (by cases g <;> exact e); simp only [Prod.mk.injEq] at this
    cases g <;> exact ⟨this.1, this.2.1, Eq.refl Word.point⟩
  batch i j σ _ good u v x y z := by
    have more (i : Bonded g) := (of_decide_eq_true (Bool.and_eq_true_iff.1 i.accepted.2.2).2).2
    have k := u.2.1.one good v.2.1 x
    have e := batch_eq i.read j.read k.1 (by cases g <;> exact k.2.2.1)
    have c := ((more i).1.symm.trans (by simp only [copyCodes, k.1 _ (.head _), k.1 _ (.tail _ (.tail _ (.head _)))])).trans (more j).1
    have own : (Tie.halfAt i.plan.files.schedules g).frame = (Tie.halfAt j.plan.files.schedules g).frame := by cases g; exacts [y, z]
    have f := u.2.2.1.2.one good v.2.2.1.2 own; have r := rootSizes good u.2.2.2.1 v.2.2.2.1 (by cases g; exacts [z, y])
    simp only [Prod.mk.injEq, Option.some.injEq] at f r c
    let U := i.schedules; let V := j.schedules
    have ⟨index, fed⟩ : U.index = V.index ∧ i.kernel.feed (i.kernel.index.pieces.map (σ · |>.bytes)) = j.kernel.feed (j.kernel.index.pieces.map (σ · |>.bytes)) := by
      have same := congrArg (·.index) e
      cases g
      · refine ⟨congrArg (fun I : Index => { I with carried := [], spare := 0 }) same.symm, ?_⟩
        unfold Guarded.feed; rw [show i.kernel.index.made = [] from congrArg (·.made) ((more i).2.2 rfl), show j.kernel.index.made = [] from congrArg (·.made) ((more j).2.2 rfl)]; rfl
      have f := (u.2.2.2.2 rfl).one good (v.2.2.2.2 rfl) (List.cons.inj (List.cons.inj k.2.2.2).2).1
      refine ⟨?_, feeds_eq f rfl rfl _⟩
      have q := f; have s := (asked_inj (Layout.bytes_apart (Tie.Names.one good u.2.2.1.2 (by rw [own]; exact v.2.2.1.2))).2).2; simp only [indexHead, Prod.mk.injEq] at q
      show Index.mk .. = Index.mk ..; rw [q.1.1, q.1.2.1, show i.plan.files.schedules.index.carried = j.plan.files.schedules.index.carried from (i.carries rfl).symm.trans ((congrArg (·.carried) same).symm.trans (j.carries rfl)), s, same]
    replace e : V = { U with model := V.model, guard := V.guard, certs := V.certs, kinds := V.kinds, describe := V.describe, index := V.index, states := V.states, indexFrame := V.indexFrame } := by
      have := congrArg (fun W : Papers => { W with model := V.model, guard := V.guard, kinds := V.kinds, describe := V.describe, index := V.index, indexFrame := V.indexFrame }) e; cases g <;> exact this
    refine ⟨Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (congrArg (fun T : Papers => (T.slots, T.classes, T.verdicts, T.told, T.maskShape, T.cards)) e).symm))),
      Prod.ext (congrArg (·.part) e).symm (Prod.ext (congrArg (·.moves.at) e).symm (Prod.ext (congrArg (·.pair.mute) e).symm index)), Eq.refl Word.point, by cases g <;> exact c,
      ⟨(congr fed (congrArg (fun T : Papers => T.data.leaves T.part) e).symm :), fun a b w q => (congrArg (fun T : Papers => T.terms.inputs T.own a b) e).symm.trans q, (congrArg (fun T : Papers => T.terms.unveil T.own) e).symm⟩, fun second => ?_⟩
    iterate 4 cases g <;> first | exact f.2.1 | exact f.2.2 | exact r.2.1 | exact r.2.2
    refine draws_eq (k.2.1.trans (congrArg (drawnKinds _) (show programsOf V 2 = programsOf U 2 by rw [e]; rfl))) ?_ rfl rfl
    show U.moves.at second ∈ U.moves.1 :: U.moves.2.toList
    rcases U.moves with ⟨_, _ | _⟩ <;> cases second <;> simp [Tries.at]
theorem tie_few : Few b.tie 176 Any := Counted.step (Tie.tie_few (taken _).2.1) (fun _ _ => Counted.step (few_mapM (List.forall_mem_cons.2 ⟨Tie.first_few (reels b).1, List.forall_mem_singleton.2 (Tie.first_few (reels b).2)⟩))
  (fun _ _ => Counted.step (few_hash _) (fun _ _ => Counted.step (few_mapM fun _ _ => few_hash _) (fun _ _ => Counted.done trivial) (by cases b.said <;> simp)) (by simp)) (by simp)) (by simp)
theorem granted (σ) (fine : Fine σ) (F) : let S := b.kernel.at (b.kernel.index.pieces.map (σ · |>.bytes)); ∀ f ∈ S.index.sure ++ S.index.far, f.Says { S.toGround with Format := F } (S.batchData ()) 0 := by
  obtain ⟨h, good, k⟩ := fine; have c := (bonded b).1
  obtain ⟨_, yes⟩ := Option.isSome_iff_exists.1 b.accepted.1; replace yes := before_ok yes
  have g' : grants (b.root.on b.plan.setup.schedules g) := (Bool.and_eq_true_iff.1 yes.2.2.2.2).2
  refine List.forall_mem_append.2 ⟨Guarded.fed (S := { b.kernel with Format := F }) c.passes (fun m => ⟨fun _ => by cases g <;> exact grants_ok _ g' rfl _ _ (blank_plain _ _), (c.granted m).2⟩) _ (), fun f q => ?_⟩
  rw [List.map_congr_left fun x q => k x ((Guarded.pieces_ok c.passes).2.2 x q), ← evaluate_mapM]
  cases g <;> exact Listed.far_ok ⟨F, ⊤, ⊤, ⊤⟩ yes.2.2.2.1 b.accepted.2.1 good f q _
/-- Both frames and layouts are under the commitments, and the rows there are equal by the bond's pairs. -/
def Shown (c c' : Commitment) (log : QueryLog) : Prop := let P := b.schedules; let ids := order g (c, c'); let T := b.plan.files.schedules
  ((Tie.Beneath b.frame b.layout ids.1 log ∧ ∀ x ∈ b.said, Tie.Spells log (Tie.statedIn b.frame) (tagged 9 x.toUTF8.toList)) ∧ Tie.Under T b.plan.files.layout b.plan.part g ids.2 log) ∧ ∃ x ∈ Bond.rowsOf P.model c log, ∃ y ∈ Bond.rowsOf P.guard c' log, Equal b.root.pairs x (clip P.pair.bare y)
end Proof
/-- The told rows, the root's frame, its layout and its text are one. -/
theorem toldRows_areOne {commitment log stack stack' layout layout' text text'} : ∀ told ∈ rowsUnder commitment log, ∀ rows ∈ told stack layout text, ∀ rows' ∈ told stack' layout' text', stack.frame = stack'.frame ∧ layout = layout' ∧
    (∀ x ∈ text, ∀ y ∈ text', x = y) ∧ clip stack.shape rows = rows ∧ (stack.code = stack'.code ∧ stack.rows = stack'.rows ∧ stack.tail = stack'.tail → rows = rows') := by
  rintro _ ⟨⟩ _ a _ b; obtain ⟨u, a⟩ := Option.ite_none_right_eq_some.1 a; obtain ⟨v, b⟩ := Option.ite_none_right_eq_some.1 b; have e := u.1.one v.1
  refine ⟨e.1, e.2, fun x p y q => ?_, rows_clip a, fun k => Option.mem_unique (Cards.Rooted.rows_same e.1 k.1 k.2.1 k.2.2 ▸ a) b⟩
  have := tagged_inj (by omega) ((u.2 x p).one (e.1 ▸ v.2 y q)); rw [Tie.toList_eq, Tie.toList_eq] at this
  exact String.toByteArray_inj.1 (Quick.Run.L_inj this)
/-- **The told names fix what is claimed**, unless the weights' root names rows alone: all files with secrets of the told rows have the same tensors, and with one ending they agree on each request that they take, and on whole verdicts (long requests: with marks). -/
theorem toldRows_oneClaim (one other : Picked) {commitment log} : ∀ told ∈ rowsUnder commitment log, (∀ stack layout text, (told stack layout text).isSome → ¬"root: rows alone".toUTF8.toList <+: stack.frame) →
    ∀ (weights : one.files.Weights) (weights' : other.files.Weights), OfTheTold false told one weights.1 → OfTheTold false told other weights'.1 →
    weights.tensors = weights'.tensors ∧ (one.files.ending = other.files.ending → ∀ prompt output, one.files.WellFormed prompt output ∧ other.files.WellFormed prompt output → (one.files.ValidOutput weights prompt output ↔ other.files.ValidOutput weights' prompt output) ∧
      ∀ commitment' log', ∀ told' ∈ rowsUnder commitment' log', ∀ (safeguard : one.files.Safeguard) (safeguard' : other.files.Safeguard), OfTheTold true told' one safeguard.1 → OfTheTold true told' other safeguard'.1 →
        one.files.schedules.terms.marked ∨ one.files.longest = other.files.longest → one.files.IsWholeVerdict weights safeguard = other.files.IsWholeVerdict weights' safeguard') := by
  intro told m named w v a b
  have seen (p : Picked) {w} (a : OfTheTold false told p w) : let Y := p.setup.layout; ∃ (h : Half) (L : Layout) (n : ℕ) (t : _), ∃ r ∈ told h (L.bytes .weight h.code h.rows h.tail n ++ drawing p.setup.schedules.terms.toManner Y.lineup) t,
      Y.laid.length = L.laid.length ∧ Y.branch w = L.branch r ∧ Y.at .weight w w = L.at .weight r r := by
    obtain ⟨r, k, e⟩ | ⟨b, ⟨e, -⟩, r, k, s⟩ := a
    · cases e.trans (toldRows_areOne _ m _ k _ k).2.2.2.1; exact ⟨_, _, _, _, _, k, rfl, rfl, rfl⟩
    have n : ¬b.root.alone := fun z => named _ _ _ (Option.isSome_iff_exists.2 ⟨r, k⟩) ((b.alone rfl).2 z)
    replace s := Cards.Rooted.whole s n
    obtain ⟨⟨-, -, -, -, o, word⟩, u⟩ := Layout.bytes_apart e; simp only [Bool.false_eq_true, if_false] at o word u
    have br : p.setup.layout.branch w = b.plan.setup.layout.branch w := by rw [Layout.branch, Layout.branch, word trivial]; rfl
    rw [show b.layout = _ from if_neg n] at k
    exact ⟨_, b.root.layout, _, _, r, (congrArg (told _ · _) (congrArg _ u.symm)).trans k, .trans (show p.files.layout.laid.length = _ by simpa [Layout.only] using congrArg List.length o.symm) s.3, br.trans s.4, .trans (by rw [Layout.at, Layout.at, br]; exact (tensors_only o ..).symm) s.5⟩
  obtain ⟨_, L, _, _, _, k, n, br, wt⟩ := seen _ a; obtain ⟨_, L', _, _, _, k', n', br', wt'⟩ := seen _ b
  have e := toldRows_areOne _ m _ k _ k'; obtain ⟨⟨c, r, t, -, o, word⟩, u⟩ := Layout.bytes_apart e.2.1; cases e.2.2.2.2 ⟨c, r, t⟩
  have same {z} : L.branch (p := p128) z = L'.branch z := by rw [Layout.branch, word rfl]; rfl
  replace br := br.trans (same.trans br'.symm)
  replace wt := wt.trans (.trans (by rw [Layout.at, Layout.at, same]; exact tensors_only o ..) wt'.symm)
  refine ⟨wt, fun ending x y taken => (Proof.tensorsFix one.setup other.setup u (n.trans (.trans (by simpa [Layout.only] using congrArg List.length o) n'.symm)) w v br
    wt x y taken ending).imp_right fun all _ _ told m s t a b z => ?_⟩
  have seen (p : Picked) {s} (a : OfTheTold true told p s) : ∃ (h : Half) (L : Layout) (n spare : ℕ) (t : _), ∃ r ∈ told h (L.bytes .guard h.code h.rows h.tail n ++ Bridge.asked p.setup.schedules.terms.toManner spare) t,
      ∀ d, tensors .guard (p.setup.layout.laid.getD d []) s = tensors .guard (L.laid.getD d []) (clip [h.code.len - h.tail - 1, h.rows - spare - 1] r) := by
    obtain ⟨r, k, rfl⟩ | ⟨b, ⟨e, -⟩, r, k, g⟩ := a; · exact ⟨_, _, _, _, _, r, k, fun _ => rfl⟩
    obtain ⟨⟨-, -, -, -, o, -⟩, u⟩ := Layout.bytes_apart e; simp only [if_true] at o u
    refine ⟨_, (b.root.laid b.plan.setup.layout).toLayout, _, 0, _, r, (congrArg (told _ · _) (congrArg (_ ++ Bridge.asked · 0) (asked_inj u).1.symm)).trans k, fun d => ?_⟩
    exact ((tensors_only o ..).symm.trans ((g.2.2 d).trans (tensors_only (Cards.Rooted.only_laid g.2.1).2 ..).symm)).trans (congrArg _ (toldRows_areOne _ m _ k _ k).2.2.2.1.symm)
  obtain ⟨_, _, _, _, _, _, k, st⟩ := seen _ a; obtain ⟨_, _, _, _, _, _, k', st'⟩ := seen _ b
  have e := toldRows_areOne _ m _ k _ k'; obtain ⟨⟨c, r, t, -, o, -⟩, u⟩ := Layout.bytes_apart e.2.1; cases e.2.2.2.2 ⟨c, r, t⟩
  refine all (asked_inj u).1 z s _ ((st _).trans (.trans ?_ (st' _).symm))
  rw [c, r, t, (asked_inj u).2, br]; exact tensors_only o ..
/-- With their own bytes the files that klo takes are among these, and under BLAKE2b the check is klo's. -/
theorem anyBond_atTheProgram (setup : Setup) {pin texts statement tokens} (read : setup.Read pin texts statement tokens) (guard) (root : Bond.Root) {texts'} (read' : papers texts' = .ok (root.papers, true))
    (taken : ∃ said ∈ Bond.statement statement tokens setup.schedules setup.layout, Speaks guard root said ∧ Listed.listed (root.on setup.schedules guard) root.proofs ∧ hashed guard texts' setup.schedules root)
    (carries : guard → root.papers.index.carried = setup.schedules.index.carried) {told own given}
    (yes : (compares setup (some root) guard told own given).evaluate blake2b = true) :
    ∃ bond : Bonded guard, bond.plan.files = setup.toPublicFiles ∧ bond.root = root ∧ bond.half = root.half guard ∧ (comparesAny guard told own (some (bond, given))).evaluate blake2b = true := by
  let T := setup.schedules
  obtain ⟨said, stated, speaks, taken⟩ := taken
  obtain ⟨plan, files, rfl, ⟨rfl, rfl⟩, tie⟩ := anyFiles_atTheProgram setup read
  replace yes : (Bond.passes (root.bitCheck T plan.setup.layout guard plan.setup.kernel.bareKinds id) (order guard (told, own)) given).evaluate blake2b = true := yes
  have ok : (root.ahead T plan.setup.layout guard ()).isSome := by
    by_contra n; simp only [Bond.passes, BitCheck.underRule, if_neg (show ¬(before ..).isSome = true from n)] at yes; cases yes
  let b : Bonded guard := ⟨plan, root, texts', read', ⟨ok, taken⟩, said, ⟨_, _, read, stated⟩, (root.half guard).frame, (root.half guard).bound, root.papers.describe, by rintro rfl; exact decide_eq_true_iff.symm,
    by rintro rfl z; exact (speaks rfl z).elim, carries⟩
  have e : b.schedules = { root.on T guard with indexFrame := if guard then T.indexFrame else root.papers.indexFrame } := by unfold Bonded.schedules; rw [files]; cases guard <;> rfl
  have k := Bool.and_eq_true_iff.1 taken.2; have l := (of_decide_eq_true k.2).1; have fits := (Proof.bonded b).2.2
  refine ⟨b, files, rfl, rfl, ?_⟩
  simp only [comparesAny, Bonded.tie, e, evaluate_bind, evaluate_pure, evaluate_mapM, Bool.and_eq_true, decide_eq_true_eq, List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.cons.injEq, Tie.hex_blake, List.forall_mem_map]
  refine ⟨⟨tie, ⟨by cases guard <;> exact l, .trans (by cases guard <;> rfl) (Tie.first_blake (Bool.and_eq_true_iff.1 k.1).1), .trans (by cases guard <;> rfl) (Tie.first_blake (Bool.and_eq_true_iff.1 k.1).2), ?_, trivial⟩, fun x m => ?_⟩, ?_⟩
  · cases guard; exacts [(of_decide_eq_true (of_decide_eq_true fits).1).1, (of_decide_eq_true (of_decide_eq_true fits).1.1).2 true]
  · cases m
  · simp only [Bond.passes, BitCheck.underRule, if_pos (show (before ..).isSome = true from ok), Proof.trying_check] at yes
    have (P : Papers) (e : P = { root.on T guard with indexFrame := if guard then T.indexFrame else root.papers.indexFrame }) : (Bond.passes ((compileBitCheckLinked ((P.guarded (root.meaning T guard)).relinked plan.setup.kernel.bareKinds id ()) false).underRule endRule) (order guard (told, own)) given).evaluate blake2b = true := by subst e; exact yes
    exact this _ e
/-- For a twin, klo's yes is all that it takes. -/
theorem anyTwin_atTheProgram (setup : Setup) {pin texts statement tokens} (read : setup.Read pin texts statement tokens) (root : Bond.Root) {texts'} (read' : papers texts' = .ok (root.papers, true))
    (taken : ∃ said ∈ Bond.statement statement tokens setup.schedules setup.layout, Speaks false root said ∧ Listed.listed (root.on setup.schedules false) root.proofs ∧ hashed false texts' setup.schedules root) {told own given}
    (yes : (compares setup (some root) false told own given).evaluate blake2b = true) :
    ∃ files : Bonded false, files.plan.files = setup.toPublicFiles ∧ files.root = root ∧ files.half = root.half false ∧ (comparesAny false told own (some (files, given))).evaluate blake2b = true :=
  anyBond_atTheProgram setup read false root read' taken nofun yes
end
end KL.Final
