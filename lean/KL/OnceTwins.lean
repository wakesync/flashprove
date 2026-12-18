-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/OnceTwins.lean: the twins of kept kits under keys are one family, and their game after the honest indexers. After KL/KeyedRootTwins and KL/KeyedRootTied. -/
import KL.KeyedRootTied
import KL.FinalRootOnce
import KL.OnceTight
noncomputable section
namespace KL
open FlashProve FlashProve.Compiler VerifiableInference Paths KL.Final KL.Klv KL.Bond HashCore.F128
open scoped ENNReal Classical
namespace AnyFiles
open HashCore.Game
variable {N O V I : Type} [DecidableEq N] {M : I → AnyFiles.Member N O V} {round total fine more Known H h}
theorem sample_inj {a b : Bytes} (e : firstInput "sample3" a = firstInput "sample3" b) : a = b := List.append_cancel_left (tagged_inj (by omega) e)
theorem unkeyed {g} {frame root : Bytes} (long : root.length = 32) (no : ¬ ∃ i s k, k ∈ (M i).keyAt s ∧ k.frame = frame) : ((Compiler.asks h (sampleOf frame root)).map ((family M round fine more Known).weight g H)).sum ≤ 0 := by
  let Z := family M round fine more Known
  have first : Z.weight g H (firstInput "sample3" (root ++ frame)) = 0 := le_antisymm (iSup₂_le fun τ e => ?_) zero_le
  · simp only [sampleOf, asks_bind, asks_chain, List.map_append, List.sum_append, Cell.value, asks_hash, List.map_singleton, List.sum_singleton]
    refine (congrArg₂ (· + ·) first ?_).trans_le (add_zero _).le
    simpa using Z.weight_silent g H (qs := [_]) (List.forall_mem_singleton.2 (by rw [use_tagged (by omega)]; omega))
  have u : use (site τ) = 2 := e.2 ▸ use_firstInput ..
  have n : name (site τ) = 0 := by rw [e.2]; show name (chainIn (littleEndian 32 0) _ _) = 0; rw [zero_bytes]; exact name_chainIn ..
  have s : Z.start g τ = ⟨Unit, fun _ => True, .reject, [], []⟩ := by
    refine (dif_neg ?_).trans (dif_neg fun ⟨⟨i, s, k⟩, m, _, r, l, x⟩ => no ⟨i, s, k, m, (List.append_inj (sample_inj (x.symm.trans e.2)) (l.trans long.symm)).2⟩)
    rintro ⟨⟨j, k'⟩, ⟨_, a⟩, -⟩
    rcases k' with _ | ⟨_, _ | _⟩; exacts [label_ne (e.2.symm.trans a.2.1), label_ne (e.2.symm.trans a.2), label_ne (e.2.symm.trans a.2.1)]
  rw [Family.price, Family.job, if_neg (by omega)]
  split; swap; · exact le_rfl
  obtain _ | ⟨x, L⟩ := τ; · simp [Family.born, birth]
  rw [Family.born, birth, if_pos (show use x.1 = 2 from u), if_pos (show name x.1 = 0 from n), s, Option.bind_some, n, Family.due, if_pos rfl]
  dsimp only; split; exacts [(add_zero _).le, le_rfl]
/-- The sample at any frame costs no more than a key's error. -/
theorem Roster.sample_le (R : Roster M round total fine more fun _ _ _ => True) {e} (all : ∀ i s, ∀ k ∈ (M i).keyAt s, k.error ≤ e) (good : HashCore.Game.Good (places more) H) (bad : ¬ (family M round fine more fun _ _ _ => True).Clean (short (fn h)) H)
    {frame root : Bytes} (long : root.length = 32) (lg : Logged h H (Compiler.asks h (sampleOf frame root))) : ((Compiler.asks h (sampleOf frame root)).map ((family M round fine more fun _ _ _ => True).weight (short (fn h)) H)).sum ≤ e := by
  by_cases some : ∃ i s k, k ∈ (M i).keyAt s ∧ k.frame = frame; swap; · exact (unkeyed long some).trans zero_le
  obtain ⟨i, s, k, m, rfl⟩ := some; exact (R.sample_costs good bad m long lg).trans (all i s k m)
end AnyFiles
namespace Final.Sets.UnderRoot.Proof
variable {last : ℕ} {kinds : Fin (last + 1) → ℕ → Bool} {sets : ∀ kit, Rooms (kinds kit)} {under : UnderRoot sets}
/-- A twin holds the weights' one-time program of its room. -/
theorem stackAt {setup : Setup} {root : Bond.Root} (taken : TakesRoot setup root) (formed : setup.FormedOnce) (shaped : TwinFormed setup root) : let A := (rootKernel setup root).stack false; let B := Guarded.stack setup.kernel false
    A.once.near = B.once.near ∧ A.bound = B.bound ∧ (A.once.near.isSome → A.onceRows = B.onceRows) := by
  have ran {A : System p128} (a : A.accepts) (s) : ∃ y, run (A.cfg false) (A.offline s).moves (A.start false) = some y := let ⟨y, e, _⟩ := (Option.any_eq_true _ _).1 (of_decide_eq_true (System.tie_ok a false s)).1; ⟨y, e⟩
  have a := ran (Guarded.sides (Root.vouched (Final.Proof.owed setup) taken).1.passes).1 false; have b := ran (Guarded.sides (Final.Proof.checked setup.accepted).1.passes).1 false
  have F := shaped.1.1 false; have G := formed.2.1.1 false
  clear taken formed shaped; revert a b F G
  obtain ⟨⟨_, _, _ | _⟩, _⟩ := setup <;> exact fun a b F G => ⟨rfl, rfl, fun has => (G has).rows_eq (F has) (congrArg Public.front (opsOf_certs a.choose_spec b.choose_spec)) fun _ _ => rfl⟩
abbrev frames (under : UnderRoot sets) (kit : Fin (last + 1)) (_ : Bool) : Bytes := (under.setup kit).onceFrame false
theorem onceKin (kept : Sets.Kept sets) (formed : AllFormedOnce sets) (twins : under.TwinsFormed) : ∃ fronts, Guarded.OnceKin under.kernel (fun kit => (under.setup kit).indexFrame) (frames under) fronts := by
  obtain ⟨fronts, K⟩ := (Once.Proof.kin kept formed).once
  have s i := stackAt (under.taken i) ((formed.2.1 i).2 (under.room i)).1 (twins i)
  have has i : (under.kernel i).hasIndex false = (under.setup i).kernel.hasIndex false := congrArg Option.isSome (s i).1
  have only {i b} (u : (under.kernel i).hasIndex b) : b = false := by cases b; exacts [rfl, ((twins i).2 u).elim]
  refine ⟨fronts, fun i => (twins i).1, fun i j b => ?_, fun i b u => ?_, fun i j b b' u v e => ?_, fun i j b u => ?_⟩
  · cases b; · exact (has i).trans ((K.has ⟨i, under.room i⟩ ⟨j, under.room j⟩ false).trans (has j).symm)
    exact (Bool.eq_false_iff.2 (twins i).2).trans (Bool.eq_false_iff.2 (twins j).2).symm
  · obtain rfl := only u; exact (congrArg List.length (s i).2.1).trans (K.long ⟨i, under.room i⟩ false (has i ▸ u))
  · obtain rfl := only u; obtain rfl := only v
    have k := K.index ⟨i, under.room i⟩ ⟨j, under.room j⟩ false false (has i ▸ u) (has j ▸ v) e
    exact ⟨Prod.ext ((s i).1.trans ((congrArg (·.1) k.1).trans (s j).1.symm)) (Eq.refl Word.point), ((s i).2.2 u).trans (k.2.trans ((s j).2.2 v).symm)⟩
  · obtain rfl := only u; exact K.apart ⟨i, under.room i⟩ ⟨j, under.room j⟩ false (has i ▸ u)
abbrev onceMember (under : UnderRoot sets) := Guarded.underOnce under.kernel (fun _ => ()) (fun kit => (under.kernel kit).inputs ()) (frames under)
/-- **The twins are one family**, under any tags and seals. -/
theorem onceRoster (read : under.Kept) {fronts} (K : Guarded.OnceKin under.kernel (fun kit => (under.setup kit).indexFrame) (frames under) fronts) :
    AnyFiles.Roster (onceMember under) (up (1 / 2 ^ 128)) (up (perCheck + 3 / 2 ^ 140)) Final.Proof.Fine (Guarded.allPlace 0 fronts) fun _ _ _ => True := by
  refine Guarded.underOnce_roster (bitCheckTypes Unit Unit Unit Unit) (fun _ => CodeToy.Argument.noFiles) (vouched · |>.1) K (alike read) (fun i σ ⟨h, good, k⟩ F => ?_) (by rw [← NNRat.cast_le (K := ℚ)]; norm_num)
  obtain ⟨_, _, read, -⟩ := read; have c := (vouched (under := under) i).1
  obtain ⟨_, yes⟩ := Option.isSome_iff_exists.1 (under.taken i); replace yes := before_ok yes
  have g : grants (under.papers i) := (Bool.and_eq_true_iff.1 yes.2.2.2.2).2
  refine List.forall_mem_append.2 ⟨Guarded.fed (S := { under.kernel i with Format := F }) c.passes (fun m => ⟨fun _ => grants_ok _ g rfl _ _ (blank_plain _ _), (c.granted m).2⟩) _ (), fun f q => ?_⟩
  unfold Guarded.strungAt
  rw [List.map_congr_left fun x q => k x ((Guarded.pieces_ok c.passes).2.2 x q), ← evaluate_mapM]
  exact Listed.far_ok ⟨F, ⊤, ⊤, ⊤⟩ yes.2.2.2.1 (read i).2.2.1 good f q _
theorem batch_at (twins : under.TwinsFormed) (kit) (t : Tag × Bytes) (h cs x y) : let S := under.kernel kit
    Check.at h ((onceMember under (kit, fun _ => t)).batch cs x y) = Check.at h (Paths.batchOnce (S.relinked (under.setup kit).kernel.bareKinds id ()) (S.takeOnce (fun _ => frames under kit false) false) (fun z => (S.onceKey false z, none)) cs (x, y) t) := by
  refine (Guarded.underOnce_batch (under.setup kit).kernel.bareKinds id h kit (fun _ => t) (G := (twins kit).1) cs x y).trans ?_
  have u : (under.kernel kit).takeOnce (frames under kit) true t = pure () := if_neg (twins kit).2
  have v : (under.kernel kit).onceKey true t = none := if_neg (twins kit).2
  simp only [Paths.batchOnce, u, v, bind_pure_unit]; rfl
end Final.Sets.UnderRoot.Proof
namespace Keyed.Rooted.Proof
open Keyed.Proof Keyed.Proof.OneGame Keyed.Proof.Sound
/-- A batch that client and bit check pass, in the terms of the game. -/
theorem passedOnce {N O : Type} [DecidableEq N] {m : AnyFiles.Member N O ℕ} {h} {c : Commitment × Commitment} {p o} {files : ProofFiles} {links} {evidence : List Bytes} (same : files.safeguardCommitment = c.2)
    (checked : (Check.at h (m.client c.1 p o (files, links))).isSome) (read : ((m.unveil c (files, links) evidence).evaluate h (number ((files.client.drop 1).take 4))).isSome) :
    let said := (memberAnswer m c (.inr ⟨(), p, o, files, links, evidence⟩)).evaluate h
    ((p, true) ∈ said.1 ∧ files.safeguardCommitment = c.2) ∧ (((said.2.take evidence.length).mapM id : Option _).bind (·.lookup (number ((files.client.drop 1).take 4)))).isSome := by
  obtain ⟨d, d'⟩ := c; obtain rfl : files.safeguardCommitment = d' := same
  rw [AnyFiles.Member.client, Check.at_bind] at checked
  simp only [memberAnswer]
  refine ⟨⟨(thenAll_yes h (.head _)).2 checked, trivial⟩, ?_⟩
  rw [← OwnSlot.padded_read]
  rw [AnyFiles.Member.unveil, evaluate_bind, evaluate_pure] at read
  obtain ⟨v, read⟩ := Option.isSome_iff_exists.1 read; obtain ⟨all, read, at'⟩ := Option.bind_eq_some_iff.1 read
  replace read : Check.at h (m.batch (d, files.safeguardCommitment) files links >>= m.protocol.bitCheckRest evidence) = some all := read
  simp only [Protocol.bitCheckRest, Check.at_bind, Check.at_guard, Check.at_pure, Option.bind_eq_some_iff, Option.ite_none_right_eq_some, Option.some.injEq] at read
  obtain ⟨b, batch, _, reads, _, ⟨perm, -⟩, rfl⟩ := read
  have long : evidence.length ≤ m.slots := by rw [← at_length reads, ← List.length_range (n := m.slots), ← perm.length_eq, List.length_map]
  refine Option.isSome_iff_exists.2 ⟨v, Option.bind_eq_some_iff.2 ⟨_, Option.bind_eq_some_iff.2 ⟨b, batch, ?_⟩, at'⟩⟩
  rw [Protocol.readSome, Check.at_bind, Check.at_guard, if_pos long]; exact reads
theorem summedOnce {extra total : ℚ≥0} (le : extra + total ≤ perCheck + 99 / 2 ^ 140) {q n fields : ℕ} (few : n ≤ q + 2 ^ 55) :
    q * up (1 / 2 ^ 128) + (up extra + (4 * up (1 / 2 ^ 128) + up total + 3 * (1 / 2 ^ 256))) + setupError + collisionErrorAt fields n + 1 / 2 ^ 250 ≤ rest q + collisionErrorAt fields (q + 2 ^ 55) := by
  have small : (extra + (4 / 2 ^ 128 + total + 3 / 2 ^ 256) : ℚ≥0) ≤ 47 / 2 ^ 125 := by
    rw [← NNRat.cast_le (K := ℚ)] at le ⊢; push_cast at le ⊢; linarith [show (4 / 2 ^ 128 + ((perCheck : ℚ≥0) + 99 / 2 ^ 140) + 3 / 2 ^ 256 : ℚ) ≤ 47 / 2 ^ 125 by norm_num]
  rw [rest, add_right_comm _ (1 / 2 ^ 250) setupError, add_right_comm _ (collisionErrorAt fields n)]
  generalize q + 2 ^ 55 = m at few
  gcongr ?_ + ?_ + _ + _ + ?_
  · simp [up, div_eq_mul_inv]
  · exact le_of_eq_of_le (by simp [up, div_eq_mul_inv]) ((up_mono small).trans_eq (by simp [up, div_eq_mul_inv]))
  · unfold collisionErrorAt; gcongr
variable {last : ℕ} {kinds : Fin (last + 1) → ℕ → Bool} {sets : ∀ kit, Rooms (kinds kit)} {under : Sets.UnderRoot sets}
/-- **The twins under keys**, after indexers that make up to 32 indexes of batches and the one-time indexes of up to 32 setups. If one passes, the rows under the kit's digest and under the root are equal by its pairs. -/
theorem twinGameOnce (kept : Sets.Kept sets) (formed : Sets.AllFormedOnce sets) (read : under.Kept) (twins : under.TwinsFormed) {C : Type} (root : C → Commitment) (own : C → Fin (last + 1) → Commitment)
    {J P : Type} {f : J → Setup} (forms : ∀ j, (f j).FormedOnce) {made : List (Final.Keyed.Proof.Seat f)} (few : made.length ≤ 32) {once : List J} (few' : once.length ≤ 32) {pre : DeterministicOracleAlgorithm P} (short : FewAlg pre (2 ^ 54 + 2 ^ 47) Any)
    (runs : ∀ h, Compiler.asks h pre = (made.flatMap fun m => Compiler.asks h ((f m.1).sealing.make m.2)) ++ once.flatMap fun j => Compiler.asks h (f j).outer.make) :
    GameOn pre (fun (c : C) (x : Fin (last + 1) × Bond.Given × Tag × Bytes) => under.checkOnce x.1 (root c) (own c x.1) x.2)
      (fun c log x yes => yes = true ∧ ¬∃ w ∈ rowsOf (under.setup x.1).schedules.model (own c x.1) log, ∃ r ∈ rowsOfRoot (under.root x.1) (root c) log, Equal (under.root x.1).pairs w r)
      fun q => rest q + collisionErrorAt (10 + 1 + (last - 6)) (q + 2 ^ 55) := by
  have c := Sets.UnderRoot.Proof.vouched (under := under)
  obtain ⟨fronts, K⟩ := Sets.UnderRoot.Proof.onceKin kept formed twins
  have R := Sets.UnderRoot.Proof.onceRoster read K
  have B q := Guarded.underOnce_brief (m := fun _ => ()) (wide := fun kit => (under.kernel kit).inputs ()) (c · |>.1) K (c · |>.2) q
  have g := memberGame (fun c : C => root c :: List.ofFn (own c)) (t := last - 6) (fun _ => by rw [List.length_cons, List.length_ofFn]; omega) short R (fun _ _ _ => trivial)
    (fun c q => (own c q.1, root c)) (fun c q => ⟨.tail _ (List.mem_ofFn.2 ⟨_, rfl⟩), .head _⟩) Final.Proof.rare (fields := 1) (Q := Final.Once.Proof.asked) (fun _ => le_rfl)
    (fun q _ _ _ => few_le ((B q).few ..) (by have := (c q.1).2; unfold Final.Once.Proof.asked; omega))
    (fun q d file => have := (c q.1).2; ⟨few_le ((B q).lone d file).1 (by unfold Final.Once.Proof.asked; omega), few_le ((B q).lone d file).2 (by unfold Final.Once.Proof.asked; omega)⟩)
    (fun _ _ => ⟨⟨1, [], le_rfl, le_rfl, rfl⟩, 1, [], le_rfl, le_rfl, rfl⟩) (Keyed.Beside.Proof.found (S := Guarded.taggedBy under.kernel) (m := fun _ => ()) (wide := fun q => (under.kernel q.1).inputs ()) fun q => (c q.1).1.onceTagged _)
    (extra := up (96 / 2 ^ 140)) fun h H good bad logged => by
      have one {frame r} := R.sample_le (e := up (1 / 2 ^ 140)) (fun i s k m => by
        rcases s with _ | b; exacts [(nomatch m), by obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.1 m; exact le_rfl]) good bad (frame := frame) (root := r)
      rw [runs, logged_append] at logged; rw [runs, List.map_append, List.sum_append, List.map_flatMap, List.flatMap_def, List.sum_flatten, List.map_map, List.map_flatMap, List.flatMap_def, List.sum_flatten, List.map_map]
      refine (add_le_add (List.sum_le_card_nsmul _ (up (1 / 2 ^ 140)) (List.forall_mem_map.2 fun m mm => Final.Keyed.Proof.paysIndex (forms _).1 _ (fun _ => Family.weight_silent _ _ H) (fun _ => one) fun y hy => logged.1 y (List.mem_flatMap.2 ⟨m, mm, hy⟩)))
        (List.sum_le_card_nsmul _ (up (1 / 2 ^ 140) + up (1 / 2 ^ 140)) (List.forall_mem_map.2 fun j mm => Final.Once.Proof.paysOnce (forms j).2.1 _ (fun _ => Family.weight_silent _ _ H) (fun _ _ _ => one) fun y hy => logged.2 y (List.mem_flatMap.2 ⟨j, mm, hy⟩)))).trans ?_
      rw [List.length_map, List.length_map, nsmul_eq_mul, nsmul_eq_mul, show up (96 / 2 ^ 140) = 32 * up (1 / 2 ^ 140) + 32 * (up (1 / 2 ^ 140) + up (1 / 2 ^ 140)) by simp [up, div_eq_mul_inv]; ring]
      gcongr; exacts [mod_cast few, mod_cast few']
  refine ((GameOn.ruled g).worse (fun x => ((x.1, fun _ => x.2.2), .inr ⟨(), x.2.1.1, x.2.1.2.1, x.2.1.2.2.1.1, x.2.1.2.2.1.2, x.2.1.2.2.2⟩)) ?_).more fun q => summedOnce (le_of_eq (by ring)) (by unfold Final.Once.Proof.asked; omega)
  rintro h c log ⟨kit, ⟨p, o, ⟨files, links⟩, evidence⟩, t⟩ ⟨yes, no⟩
  replace yes : (Bond.passes ((under.root kit).bitCheckOnce (under.setup kit).schedules (under.setup kit).layout false (under.setup kit).kernel.bareKinds id) (own c kit, root c) (p, o, ((files, links), t), evidence)).evaluate h = true := yes
  unfold Root.bitCheckOnce at yes; rw [show ((under.root kit).ahead (under.setup kit).schedules (under.setup kit).layout false ()).isSome = true from under.taken kit] at yes
  simp only [Bond.passes, BitCheck.underRule, Paths.bitCheckOnce, if_true, through_evaluate_bind, evaluate_underRule, evaluate_bind, evaluate_pure, DeterministicOracleAlgorithm.evaluate, Bool.and_eq_true, decide_eq_true_eq] at yes
  obtain ⟨⟨checked, same⟩, read⟩ := yes
  have k := Sets.UnderRoot.Proof.batch_at twins kit t (endRule.on h)
  obtain ⟨said, read⟩ := passedOnce (m := Sets.UnderRoot.Proof.onceMember under (kit, fun _ => t)) (h := endRule.on h) (c := (own c kit, root c)) (p := p) (o := o) (links := links) (evidence := evidence) same
    (by rw [AnyFiles.Member.client, Check.at_bind, k, same]; exact (congrArg Option.isSome (Check.at_bind ..)).symm.trans checked)
    (by rw [AnyFiles.Member.unveil, evaluate_bind, evaluate_pure]; refine .trans (congrArg (fun x : Option _ => (x.bind _).isSome) ?_) read
        exact (Check.at_bind ..).trans ((congrArg (Option.bind · _) ((congrArg _ (AnyFiles.Member.batch_client ..)).symm.trans (k ..))).trans (Check.at_bind ..).symm))
  rw [evaluate_underRule]
  refine ⟨said, fun ⟨w, a, s, b, _, right⟩ => no ?_⟩
  obtain ⟨v, z⟩ := Option.isSome_iff_exists.1 read
  exact equal (p := p) (o := o) (v := v) w a s b (right v z)
end Keyed.Rooted.Proof
end KL
