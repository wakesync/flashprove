-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/KeyedGRootGame.lean: the game on digests under a root, from the game over the kits and that over the twins, both at the later time, and a change of what is read under the pinned digests. After KL/KeyedOnceRootSound. -/
import KL.KeyedGRootSystem
import KL.KeyedGOwnGame
import KL.KeyedGSteady
import KL.KeyedOnceRootSound
set_option linter.unusedSectionVars false
noncomputable section
namespace KL.Keyed
open FlashProve FlashProve.Compiler VerifiableInference Paths Counted
open Keyed.Proof Keyed.Proof.OneGame Keyed.Proof.Sound
open scoped ENNReal Classical
local notation "Det" => DeterministicOracleAlgorithm
namespace Kits.Root
variable {K : Kits} {R : K.Root} {Y : K.Outers} {compare : Twinned Y} {takes} {rows : Commitment → QueryLog → Option R.Rows} {e : ∀ kit, Commitment → QueryLog → Option (K.Weights kit)} {e' : ∀ kit, Commitment → QueryLog → Option (K.Safeguard kit)}
  {Valid : ∀ kit, Y.Mode kit → R.Rows → List Token → List Token → Prop} {IsVerdict : ∀ kit, Y.Mode kit → R.Rows → K.Safeguard kit → List Token → List Token → ℕ → Prop}
/-- All but the safeguard's file need the twin. -/
def needsTwin {kit} : Y.Brought kit → Prop | .inl (_, true, _) => False | _ => True
theorem wrong_iff (h kit c log tie) (x : Y.Brought kit) : R.WrongAt compare takes rows e' Valid IsVerdict h kit c log tie x ↔ (needsTwin x → (compare kit c.1 tie.1 tie.2).evaluate h = true) ∧
    lost (fun _ => rows c.1) (e' kit) (fun m => Valid kit m.1.1) (fun m => IsVerdict kit m.1.1) (tie.1, c.2) log ((Outers.asked x).map (·.2) id) ((Y.answer takes kit (tie.1, c.2) (Outers.asked x)).evaluate h) := by
  have k := Outers.wrong_iff (takes := takes) (e := fun _ _ _ => none) (e' := fun _ _ _ => none) (Valid := fun _ _ _ _ _ => True) (IsVerdict := fun _ _ _ _ _ _ _ => True) h kit (tie.1, c.2) log x
  obtain ⟨seals, _ | _, file⟩ | ⟨p, o, ⟨m, sealed, files, links⟩, y⟩ := x
  · exact and_congr (true_imp_iff).symm (and_congr_left' ((and_iff_left rfl).symm.trans (k.trans (and_iff_left rfl))))
  · exact (and_congr_left' ((and_iff_left rfl).symm.trans (k.trans (and_iff_left rfl)))).trans (and_iff_right False.elim).symm
  have two := OwnSlot.padded_read (protocol := (Indexed.paired (K.modes kit) (Y.place kit)).at m) (check := (Y.outer kit).batch (tie.1, files.safeguardCommitment) (m, sealed, files, links)) (textOnly := false) (ps := [p]) (o := o) (files := files)
    (evidence := y) h (number ((files.client.drop 1).take 4))
  refine and_congr (true_imp_iff).symm ((and_congr_left' ((and_iff_left nofun).symm.trans (k.trans (and_iff_left nofun)))).trans (and_congr_right fun same => ?_))
  have read : Outers.readAt h (tie.1, c.2) ((m, sealed, files, links) : (Y.outer kit).Proof) y = _ := .trans (by rw [Outers.readAt, Outer.readSome, Own.Proof.blind, Check.at_bind, ← show files.safeguardCommitment = c.2 from same.2]; rfl) two
  rw [read]; rfl
/-- **The game on digests**, from three games. -/
theorem onDigests {P : Type} {pre : Det P} {w} (short : FewAlg pre w Any) {Valid' IsVerdict'} {Paired : ∀ kit, R.Rows → K.Weights kit → Prop} {ε ε' δ} {told}
    (game : Y.GameAt takes e e' Valid' IsVerdict' K.under (logged pre) ε)
    (twins : GameOn (logged pre) (fun (c : Commitment × Commitment) (x : K.Kit × Bond.Given × Y.Tag × Bytes) => (compare x.1 c.1 c.2 x.2).underRule endRule) (fun c log x yes => yes = true ∧ ¬∀ w ∈ e x.1 c.2 log, ∃ r ∈ rows c.1 log, Paired x.1 r w) ε')
    (still : Steady told (fun (c : K.Told) log => (rows c.1 log, fun kit => e' kit (c.2 (K.guardOf kit)) log)) δ)
    (valid : ∀ kit m r w p o, Paired kit r w → Valid' kit m w p o → Valid kit m.1.1 r p o) (right : ∀ kit m r w s p o v, Paired kit r w → IsVerdict' kit m w s p o v → IsVerdict kit m.1.1 r s p o v) :
    OnDigests pre (fun h (c : K.Told) log (x : Σ kit, Tie Y × Y.Brought kit) => R.WrongAt compare takes rows e' Valid IsVerdict h x.1 (K.under c x.1) log x.2.1 x.2.2) fun q => ε (q + 1) + ε' (q + 1) + δ (w + q) := by
  have g := GameOn.late short (answer := fun (c : K.Told) (x : Σ kit, Tie Y × Y.Brought kit) => ((compare x.1 c.1 x.2.1.1 x.2.1.2).underRule endRule).bind fun a => ((Y.answer takes x.1 (x.2.1.1, (K.under c x.1).2) (Outers.asked x.2.2)).underRule endRule).bind fun b => .done (a, b))
    (bad := fun c log x r => (needsTwin x.2.2 → r.1 = true) ∧ lost (fun _ => rows c.1) (e' x.1) (fun m => Valid x.1 m.1.1) (fun m => IsVerdict x.1 m.1.1) (x.2.1.1, (K.under c x.1).2) log ((Outers.asked x.2.2).map (·.2) id) r.2)
    game twins still (fun c x => (x.2.1.1, c.2)) (fun _ x _ => ⟨x.1, Outers.asked x.2.2⟩) (fun c x => (c.1, x.2.1.1)) (fun _ x => (x.1, x.2.1.2)) ?_
  · intro a b C St A committer prover few few' name sent
    have k := GameOn.rare g few few' name sent
    simp only [through_evaluate_bind, evaluate_underRule, DeterministicOracleAlgorithm.evaluate] at k
    simp only [wrong_iff]
    exact k
  rintro h c log ⟨kit, tie, x⟩ log' same ⟨yes, no⟩ tied
  simp only [through_evaluate_bind, DeterministicOracleAlgorithm.evaluate] at yes no
  obtain ⟨u, v⟩ := Prod.mk.inj same; replace v := congrFun v kit
  replace tied need := not_not.1 (not_and.1 tied (yes need))
  dsimp only [Kits.under] at no u v tied ⊢
  generalize DeterministicOracleAlgorithm.evaluate h _ = said at no ⊢
  obtain ⟨seals, _ | _, file⟩ | x := x
  · refine ⟨no.1, Option.eq_none_iff_forall_not_mem.2 fun w found => ?_⟩
    obtain ⟨r, m, -⟩ := tied trivial w found
    cases (u.trans m).symm.trans no.2
  · exact ⟨no.1, v.symm.trans no.2⟩
  refine ⟨no.1, fun ⟨w, a, s, b, x, y⟩ => ?_⟩
  obtain ⟨r, m, paired⟩ := tied trivial w a
  exact no.2 ⟨r, u.trans m, s, v.trans b, valid _ _ _ _ _ _ paired x, fun z k => right _ _ _ _ _ _ _ _ paired (y z k)⟩
end Kits.Root
namespace Beside
open KL.Final KL.Klv
variable {J : Final.Beside} [Lifetime] (formed : Sets.AllFormedOnce J.sets)
include formed
/-- As gameOnce, after any first step that asks what the indexers ask. -/
theorem gameAfter (kept : Sets.Kept J.sets) {C : Type} (told : C → List Commitment) {t : ℕ} (count : ∀ c, (told c).length ≤ 8 + t) (under : C → (tagged J).Kit → Commitment × Commitment) (among : ∀ c i, (under c i).1 ∈ told c ∧ (under c i).2 ∈ told c)
    {P : Type} {pre : Det P} (short : FewAlg pre (2 ^ 54 + 2 ^ 47) Any) {made : List (Final.Keyed.Proof.Seat (Sets.Keyed.Proof.each J.sets))} {once : List (Σ kit, (J.sets kit).Room)} (few : made.length ≤ 32) (few' : once.length ≤ 32)
    (runs : ∀ h, Compiler.asks h pre = (made.flatMap fun m => Compiler.asks h ((Sets.Keyed.Proof.each J.sets m.1).sealing.make m.2)) ++ once.flatMap fun j => Compiler.asks h (Sets.Keyed.Proof.each J.sets j).outer.make) :
    (outers J).GameAt (onceTakes J) (J.sets · |>.extractor) (J.sets · |>.safeguardExtractor) (fun kit m w => ((J.sets kit).setup m.1.1.1).ValidOutput (Rooms.Weights.at w m.1.1.1))
      (fun kit m w s => ((J.sets kit).setup m.1.1.1).IsVerdict (Rooms.Weights.at w m.1.1.1) (Rooms.Safeguard.at s m.1.1.1)) under pre
      fun q => Rooted.Proof.rest q + collisionErrorAt (10 + 1 + t) (q + 2 ^ 55) := by
  let f := Sets.Keyed.Proof.each J.sets; have kin := Sets.Once.Proof.kin kept formed
  have c (m : Final.Keyed.Proof.Seat f) := Final.Proof.checked (f m.1).accepted
  obtain ⟨wide, front, fronts, e, R⟩ := Final.Once.Proof.roster kin fun j => (Final.Proof.checked (f j).accepted).1.count.1
  obtain ⟨_, K⟩ := kin.seats
  let some' (j) : Final.Keyed.Proof.Seat f := ⟨j, (Final.Proof.facts (f j)).2.1.some⟩
  have g := memberGame told count short R (fun _ _ _ => trivial) (fun c q => under c q.1.1.1.1) (fun c _ => among c _) Final.Proof.rare (fields := 1) (Q := Final.Once.Proof.asked) (fun _ => le_rfl)
    (fun q _ _ _ => (Final.Once.Proof.brief kin q).few ..) (fun q d file => ⟨few_le ((Final.Once.Proof.brief kin q).lone d file).1 (by norm_num), few_le ((Final.Once.Proof.brief kin q).lone d file).2 (by norm_num)⟩)
    (fun _ _ => ⟨⟨1, [], le_rfl, le_rfl, rfl⟩, 1, [], le_rfl, le_rfl, rfl⟩)
    (Keyed.Beside.Proof.found (S := fun q : (Final.Keyed.Proof.Seat f × Guarded.Seals) × Tag × Bytes => (Guarded.taggedBy (fun m : Final.Keyed.Proof.Seat f => (f m.1).kernel) q.1).tagged front) (m := fun q => (q.1.1.2, q.2.1)) (wide := (wide ·.1.1))
      fun q => ((c q.1.1).1.onceTagged _).pointed (kin.formed _).free (kin.formed _).none)
    (extra := up (96 / 2 ^ 140)) fun h H good bad logged => by
      have one {frame r} := R.sample_le (e := up (1 / 2 ^ 140)) (fun i s k m => by rcases s with _ | b; exacts [by cases m; exact le_rfl, by obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.1 m; exact le_rfl]) good bad (frame := frame) (root := r)
      rw [runs, logged_append] at logged; rw [runs, List.map_append, List.sum_append, List.map_flatMap, List.flatMap_def, List.sum_flatten, List.map_map, List.map_flatMap, List.flatMap_def, List.sum_flatten, List.map_map]
      refine (add_le_add (List.sum_le_card_nsmul _ (up (1 / 2 ^ 140)) (List.forall_mem_map.2 fun m mm => Final.Keyed.Proof.paysIndex (kin.formed _) _ (fun _ => Family.weight_silent _ _ H) (fun _ => one) fun y hy => logged.1 y (List.mem_flatMap.2 ⟨m, mm, hy⟩)))
        (List.sum_le_card_nsmul _ (up (1 / 2 ^ 140) + up (1 / 2 ^ 140)) (List.forall_mem_map.2 fun j mm => Final.Once.Proof.paysOnce (K.formed (some' j)) _ (fun _ => Family.weight_silent _ _ H) (fun _ _ _ => one) fun y hy => logged.2 y (List.mem_flatMap.2 ⟨j, mm, hy⟩)))).trans ?_
      rw [List.length_map, List.length_map, nsmul_eq_mul, nsmul_eq_mul, show up (96 / 2 ^ 140) = 32 * up (1 / 2 ^ 140) + 32 * (up (1 / 2 ^ 140) + up (1 / 2 ^ 140)) by simp [up, div_eq_mul_inv]; ring]
      gcongr; exacts [mod_cast few, mod_cast few']
  refine ((GameOn.ruled g).worse (fun x => x.2.elim (fun y => (((some' ⟨x.1, 0⟩, fun b => ((y.1 b).tag, (y.1 b).sealed)), someTag, []), .inl y.2))
    fun y => (Final.Once.Proof.seat f ⟨⟨x.1, y.mode.1.1.1⟩, (y.mode.1.1.2, y.mode.1.2), y.mode.2, y.files, y.links⟩, .inr { y with mode := () })) ?_).more fun q => Rooted.Proof.summedOnce (le_of_eq (by ring)) (by unfold Final.Once.Proof.asked; omega)
  rintro h d log ⟨kit, ⟨seals, b, file⟩ | ⟨⟨⟨⟨room, places⟩, tag⟩, sealed⟩, p, o, files, links, evidence⟩⟩ <;> simp only [evaluate_underRule] <;> generalize HashRule.on endRule h = h
  · obtain rfl := e ⟨kit, 0⟩
    have yes {x : Check Unit} {y : Check Unit} (m : ([], true) ∈ (((x >>= fun _ => y).run >>= fun r => pure ([([], r.isSome)], []) : Det Said).evaluate h).1) : Check.at h x = some () ∧ Check.at h y = some () := by
      rw [evaluate_bind, evaluate_pure] at m
      exact (Option.bind_eq_some_iff.1 ((Check.at_bind ..).symm.trans (isSome_unit.1 (congrArg Prod.snd (List.mem_singleton.1 m)).symm))).choose_spec
    have back {S : Type} {K'} {part : Committed ℕ S} {pieces c} (k : Check.at h (AnyFiles.perhapsBy K' part pieces c (some file)) = some ()) : ([], true) ∈ ((aloneBy K' part pieces c file).evaluate h).1 := by
      obtain ⟨_, a, -⟩ := Option.bind_eq_some_iff.1 ((Check.at_bind ..).symm.trans k)
      rw [aloneBy, evaluate_bind, evaluate_pure]; exact List.mem_singleton.2 (congrArg _ (congrArg Option.isSome a).symm)
    obtain ⟨_, u, -, v⟩ := Guarded.model_at (S := fun m : Final.Keyed.Proof.Seat f => (f m.1).kernel) (m := (·.2)) (wide := wide) (frame := fun m => (f m.1).indexFrame) (frames := fun m => (f m.1).onceFrame) h (some' ⟨kit, 0⟩) (fun b => ((seals b).tag, (seals b).sealed)) someTag [] (G := K.formed _)
    obtain ⟨_, u', -, v'⟩ := Guarded.guard_at (S := fun m : Final.Keyed.Proof.Seat f => (f m.1).kernel) (m := (·.2)) (wide := wide) (frame := fun m => (f m.1).indexFrame) (frames := fun m => (f m.1).onceFrame) h (some' ⟨kit, 0⟩) (fun b => ((seals b).tag, (seals b).sealed)) someTag [] (G := K.formed _)
    cases b <;> rintro ⟨m, no⟩ <;> obtain ⟨took, passes⟩ := yes m <;> obtain ⟨t, t'⟩ := (Option.bind_eq_some_iff.1 ((Check.at_bind ..).symm.trans took)).choose_spec
    exacts [⟨back (Final.Once.Proof.perhaps_of u t v passes), no⟩, ⟨back (Final.Once.Proof.perhaps_of u' t' v' passes), no⟩]
  obtain rfl := e ⟨kit, room⟩
  have k := Final.Once.Proof.batch_at kin (wide := wide) h ((under d kit).1, files.safeguardCommitment) ⟨⟨kit, room⟩, (places, tag), sealed, files, links⟩
  have k' := congrArg (Check.at h) (Rooms.Once.Proof.batch_eq (J.sets kit) (formed.2.1 kit) ((under d kit).1, files.safeguardCommitment) ((⟨room, places⟩, tag), sealed, files, links))
  let M := Guarded.underAll (fun m : Final.Keyed.Proof.Seat f => (f m.1).kernel) (·.2) wide (f ⟨kit, room⟩).schedules.describe.length (fun m => (f m.1).indexFrame) (fun m => (f m.1).onceFrame) (Final.Once.Proof.seat f ⟨⟨kit, room⟩, (places, tag), sealed, files, links⟩)
  have same : ((outers J).answer (onceTakes J) kit (under d kit) (.inr ⟨((⟨room, places⟩, tag), sealed), p, o, files, links, evidence⟩)).evaluate h = (memberAnswer M (under d kit) (.inr ⟨(), p, o, files, links, evidence⟩)).evaluate h :=
    (thenAll_evaluate h).trans (.trans (congrArg (Option.elim · _ _) (k'.trans k.symm)) (thenAll_evaluate (protocol := M.protocol.toProtocol) h).symm)
  intro lost; rw [same] at lost
  exact And.imp_right (mt (Keyed.Beside.Proof.inRoom (J.sets kit) room places)) lost
end Beside
namespace Tree
open KL.Final KL.Klv KL.Bond KL.Bridge Beside
variable {T : Tree}
theorem Proof.halves {I C : Type} (half : I → Half) (at' : List ℕ) (placed : ∀ i, (half i).frame.length ∈ at') (told : C → List Commitment) {t} (brief : ∀ c, (told c).length ≤ 8 + t) (under : C → I → Commitment) (among : ∀ c i, under c i ∈ told c) :
    Steady told (fun c log i => Bond.rowsOf (half i) (under c i) log) (collisionErrorAt (at'.length + t)) := OneGame.steady (fun i => (half i).committed false) _ (fun _ => trivial) at' placed told brief under among
/-- What is read under the root's digest and under those of the safeguards. -/
theorem Proof.steady : Steady (fun c : (tagged T.beside).Told => c.1 :: List.ofFn c.2) (fun c log => (T.extractor c.1 log, fun kit => (T.beside.sets kit).safeguardExtractor (c.2 (T.guardOf kit)) log)) (collisionErrorAt (T.last + 2 + (T.guards - 7))) := by
  let half : Option (Fin (T.last + 1)) → Half := fun i => i.elim T.papers.papers.guard fun kit => ((T.beside.sets kit).setup 0).schedules.guard
  have g := halves half ((half none).frame.length :: List.ofFn fun kit => (half (some kit)).frame.length) (fun | none => .head _ | some kit => .tail _ (List.mem_ofFn.2 ⟨kit, rfl⟩)) (fun c : (tagged T.beside).Told => c.1 :: List.ofFn c.2) (t := T.guards - 7)
    (fun _ => by rw [List.length_cons, List.length_ofFn]; show T.guards + 1 ≤ _; omega) (fun c i => i.elim c.1 fun kit => c.2 (T.guardOf kit)) (fun c => fun | none => .head _ | some kit => .tail _ (List.mem_ofFn.2 ⟨_, rfl⟩))
  rw [List.length_cons, List.length_ofFn] at g
  refine g.map (fun c l l' same => Prod.ext ?_ (funext fun kit => Final.Proof.steady _ (congrFun same (some kit)))) fun q => le_rfl
  have k : rowsOfRoot T.papers c.1 l = rowsOfRoot T.papers c.1 l' := congrFun same none
  simp only [extractor, rootExtractor, k]
variable [Lifetime] {Key : Type} (rooms : ∑ kit, ((T.beside.sets kit).last + 1) ≤ 32) (formed : Sets.AllFormedOnce T.beside.sets) (one : Sets.OneFrame T.beside.sets)
  (twins : T.under.Kept) (shaped : T.under.TwinsFormed) (kept : Sets.Kept T.beside.sets) (few : 2 * (T.last + 1) + T.guards ≤ 35)
include rooms formed one twins shaped kept few
/-- **The game on digests under a root.** -/
theorem onDigests (room : Key → Σ kit, (T.beside.sets kit).Room) :
    OnDigests (Once.both (index T.beside room) (outers T.beside).make) T.WrongOnDigests fun q => 2 * indexedError (q + 1) + 2 * collisionError (q + 2 ^ 55) := by
  obtain ⟨⟨short, -⟩, made, once, ⟨a, b⟩, runs⟩ := Beside.Proof.indexingOnce rooms formed room
  have runs' h := (logged_asks h _).trans (runs h)
  have game := gameAfter formed kept (fun c : (tagged T.beside).Told => c.1 :: List.ofFn c.2) (t := T.guards - 7) (fun _ => by rw [List.length_cons, List.length_ofFn]; show T.guards + 1 ≤ _; omega) (tagged T.beside).under
    (fun c _ => ⟨.head _, .tail _ (List.mem_ofFn.2 ⟨_, rfl⟩)⟩) (logged_few short) a b runs'
  have twin' := Rooted.Proof.twinGameOnce kept formed twins shaped (C := Commitment × Commitment) (·.1) (fun c _ => c.2) (f := Sets.Keyed.Proof.each T.beside.sets) (fun m => ((formed.2.1 m.1).2 m.2).1) a b (logged_few short) runs'
  have k := Kits.Root.onDigests (R := T.rooted) (Y := outers T.beside) (compare := T.under.twinOnce) (rows := T.extractor) (Paired := fun kit rows w => T.under.Of kit rows.1.1 w)
    (Valid := fun kit places rows prompt output => ∀ w, T.under.Of kit rows.1.1 w → ((T.beside.sets kit).setup places.1).ValidOutput (Rooms.Weights.at w places.1) prompt output)
    (IsVerdict := fun kit places rows s prompt output v => ∀ w, T.under.Of kit rows.1.1 w → ((T.beside.sets kit).setup places.1).IsVerdict (Rooms.Weights.at w places.1) (Rooms.Safeguard.at s places.1) prompt output v)
    short game (twin'.worse id fun h c log ⟨kit, _⟩ => And.imp (fun yes => (T.under.twinOnce_eq ..).trans ((evaluate_underRule ..).symm.trans yes)) (mt ?_)) Proof.steady
    (fun kit m r w p o of valid w' of' => (congrFun₂ (Proof.sameUnder of of' m.1.1.1).1 ..).mp valid) fun kit m r w s p o v of right w' of' => (congrFun (congrFun₃ (Proof.sameUnder of of' m.1.1.1).2 ..) _).mp right
  · refine fun a b C St A committer prover x y name sent => (k a b C St A committer prover x y name sent).imp_right (·.trans (add_le_add (Rooted.Proof.twice (show max 5 (10 + 1 + (T.guards - 7)) + max 5 (10 + 1 + (T.last - 6)) ≤ 42 by have := Proof.masters (T := T); omega)) ?_))
    have := Proof.masters (T := T)
    have le : 2 ^ 54 + 2 ^ 47 + (a + b) ≤ a + b + 2 ^ 55 := by omega
    generalize 2 ^ 54 + 2 ^ 47 + (a + b) = n, a + b + 2 ^ 55 = m at le
    rw [← FlashProve.Final.collisionAsForOneProof (le_refl 5), collisionErrorAt, collisionErrorAt, ← mul_div_assoc, ← mul_assoc]; gcongr
    exact_mod_cast (show max 5 (T.last + 2 + (T.guards - 7)) + 11 ≤ 2 * 16 by omega)
  rintro ⟨x, mx, r, mr, equal⟩ w found
  obtain ⟨_, m, e⟩ := (Rooms.Proof.rows (T.beside.sets kit) (T.under.room kit)).1 _ _ w found
  cases Option.mem_unique mx m
  replace equal : Equal (T.under.root kit).pairs w.1 r := (congrArg (Equal _ · r) (e.trans (rows_clip mx))).mpr equal
  obtain ⟨all, rfl⟩ := Sets.spread one kit w
  have k := Proof.asMaker (T := T) kit
  replace mr : r ∈ rowsOfRoot T.papers c.1 log := (congrArg (Bond.rowsOf · c.1 log) k.1).symm.trans mr
  let rows : RootRows T.papers := ⟨r, rows_clip mr⟩
  have paired : ∃ weights : T.beside.Weights, Bond.Equal T.papers.pairs (weights.1 0).1 rows.1 := ⟨all, k.2 ▸ all.2 kit ▸ equal⟩
  exact ⟨⟨rows, paired⟩, Option.bind_eq_some_iff.2 ⟨rows, rootExtractor_iff.2 mr, dif_pos paired⟩, ofTheRoot_ofEqual (T.under.taken kit) equal⟩
end Tree
end KL.Keyed
