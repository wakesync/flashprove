-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/KeyedRootTwins.lean: the twins of kits under one root are members of one family, if klo read them and their digests don't collide. After KL/FinalAnyRoots (bondsAlike) and KL/SetsApart. -/
import KL.FinalRootKits
import KL.FinalAnyRoots
import KL.FinalTwinGroup
noncomputable section
namespace KL.Final.Sets.UnderRoot
open KL.Klv KL.Main KL.Bridge KL.Bond FlashProve FlashProve.Compiler VerifiableInference HashCore.F128
open scoped ENNReal Classical
variable {last : ℕ} {kinds : Fin (last + 1) → ℕ → Bool} {sets : ∀ kit, Rooms (kinds kit)} (under : UnderRoot sets)
/-- The room on whose files a kit's twin is checked, and the texts of the twin's batch. -/
abbrev setup (kit : Fin (last + 1)) : Setup := (sets kit).setup (under.room kit)
abbrev papers (kit : Fin (last + 1)) : Papers := (under.root kit).on (under.setup kit).schedules false
abbrev kernel (kit) := rootKernel (under.setup kit) (under.root kit)
/-- All that is hashed to tie the programs of a room and its twin to first bytes and frames. -/
def digested (kit : Fin (last + 1)) (texts texts' : Sources) : List Bytes :=
  Tie.digested texts (under.setup kit).schedules (under.setup kit).layout ++ [1, 2].flatMap (Compiler.asks blake2b <| Tie.firstDigest texts' (under.papers kit) ·)
/-- klo read the room and its twin from these texts, and its tests of matrices and programs pass. -/
def Read (kit : Fin (last + 1)) (texts texts' : Sources) : Prop := (∃ pin statement tokens, (under.setup kit).Read pin texts statement tokens) ∧ Main.papers texts' = .ok ((under.root kit).papers, true) ∧
  Listed.listed (under.papers kit) (under.root kit).proofs ∧ hashed false texts' (under.setup kit).schedules (under.root kit)
/-- klo read each twin from texts, and no two of the files, tapes, layouts and indices that it hashed collide under BLAKE2b. -/
def Kept : Prop := ∃ texts texts' : Fin (last + 1) → Sources, (∀ kit, under.Read kit (texts kit) (texts' kit)) ∧ Set.InjOn hexDigest {x | ∃ kit, x ∈ under.digested kit (texts kit) (texts' kit)}
variable {under}
namespace Proof
theorem vouched (kit) : (under.kernel kit).Vouched (1 / 2 ^ 128) perCheck ∧ (under.kernel kit).calls ≤ 2 ^ 48 := let c := Root.vouched (Final.Proof.owed _) (under.taken kit); ⟨c.1, c.2.1⟩
theorem sizes (i j) : let half i := (under.root i).papers.guard; ((half i).code, (half i).rows, (half i).tail) = ((half j).code, (half j).rows, (half j).tail) := by
  have one := under.oneRoot i j
  have e := one.2 ((of_decide_eq_true (Final.Proof.framed (under.taken i))).1.symm.trans (one.1 ▸ (of_decide_eq_true (Final.Proof.framed (under.taken j))).1))
  simp only [Bond.Root.bytes, show (under.root i).alone = (under.root j).alone by rw [Bond.Root.alone, one.1]; rfl] at e; split at e
  · obtain ⟨c, r, t, -⟩ := Layout.bytes_inj e; exact Prod.ext c (Prod.ext r t)
  · obtain ⟨⟨c, r, t, -⟩, -⟩ := Layout.bytes_apart e; exact Prod.ext c (Prod.ext r t)
theorem alike (kept : under.Kept) : Guarded.Alike under.kernel (fun _ => ()) (fun kit => (under.kernel kit).inputs ()) (fun _ => []) fun _ _ _ => True := by
  obtain ⟨texts, texts', read, apart⟩ := kept
  choose plan read listed hashed using read; choose _ _ _ plan using plan
  let all := (List.finRange _).flatMap fun i => under.digested i (texts i) (texts' i); let K : HashCore.Game.Log := all.map fun x => (x, HashCore.Game.fn blake2b x)
  have inj x y d (u : (x, d) ∈ K) (v : (y, d) ∈ K) : x = y := by
    obtain ⟨_, a, ⟨⟩⟩ := List.mem_map.1 u; obtain ⟨_, b, e⟩ := List.mem_map.1 v; obtain ⟨rfl, z⟩ := Prod.mk.inj e
    simp only [all, List.mem_flatMap, List.mem_finRange, true_and] at a b
    exact apart a b (by rw [← Tie.hex_blake, ← Tie.hex_blake, evaluate_hash', evaluate_hash', z])
  have mem i x (m : x ∈ under.digested i (texts i) (texts' i)) : (x, HashCore.Game.fn blake2b x) ∈ K := List.mem_map_of_mem (List.mem_flatMap.2 ⟨i, List.mem_finRange _, m⟩)
  let f i : Final.Proof.Sourced := let T := (under.setup i).schedules; let a := plan i
    ⟨under.setup i, texts i, (under.setup i).meaning, ⟨a.read.1, Final.Proof.first a, a.kind⟩, Final.Proof.unfed _, T.model.frame, T.guard.frame, T.model.bound, T.guard.bound, T.describe, T.states, T.indexFrame, none⟩
  have known i k : Tie.Known (texts i) (under.setup i).schedules (under.setup i).layout k K :=
    Tie.known (Final.Proof.first (plan i)) (Final.Proof.tie _) (plan i).named (fun x u => mem i x (List.mem_append_left _ u)) k
  have tied i := Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 (hashed i)).1
  have first i : Tie.First (texts' i) (under.papers i) K 1 ∧ Tie.First (texts' i) (under.papers i) K 2 :=
    ⟨Tie.first_logged (fun y m => mem i y (List.mem_append_right _ (List.mem_flatMap.2 ⟨1, by simp, m⟩))) (Tie.first_blake (tied i).1),
      Tie.first_logged (fun y m => mem i y (List.mem_append_right _ (List.mem_flatMap.2 ⟨2, by simp, m⟩))) (Tie.first_blake (tied i).2)⟩
  have more i := of_decide_eq_true (Bool.and_eq_true_iff.1 (hashed i)).2
  have bare i : (under.papers i).index.made = [] := congrArg (·.made) ((more i).2.2.2 rfl)
  refine ⟨fun b => ⟨(vouched b).1.distance.2.2.1 (), fun _ _ _ => id⟩, fun _ _ _ _ _ _ _ _ _ => id, fun i j σ t l _ _ _ _ => ?_, fun i j σ t _ _ _ _ => ?_, fun i j σ _ _ _ _ x y z => ?_⟩
  · intro _ _ e
    let H i := Tie.halfAt (under.papers i) t
    have free i : CommitKey.Unfed (under.papers i) := fun _ _ => by rw [bare]; rfl
    have ⟨h, d⟩ : H i = H j ∧ drawnKinds (under.papers i).kinds (Bridge.movesOf (H i)) = drawnKinds (under.papers j).kinds (Bridge.movesOf (H i)) := by
      cases t
      · obtain ⟨h, d⟩ := Final.Proof.oneHalf inj (i := f i) (j := f j) (known i (some (false, some l))) (known j _) e
        exact ⟨h, (more i).2.2.1.trans (d.trans (by rw [h, show H i = H j from h]; exact (more j).2.2.1.symm))⟩
      obtain ⟨x, y⟩ := List.append_inj (show (H i).bound ++ (H i).frame = (H j).bound ++ (H j).frame from e) ((more i).1.1.trans (more j).1.1.symm)
      have k := (first i).1.only inj (first j).1 x
      have h : H i = H j := by
        have := congrArg (fun h : Half => { h with frame := (H j).frame, bound := (H j).bound }) (half_eq (read i) (read j) true k.1 k.2.2.2 k.2.2.1 (sizes i j))
        refine .trans ?_ (this.trans rfl); rw [← x, ← y]; rfl
      exact ⟨h, .trans k.2.1 (congrArg (drawnKinds _ <| Bridge.movesOf ·) h.symm)⟩
    have draws l s : Draws (under.kernel i).toGround (under.kernel j).toGround _ := draws_eq d (tries_mem _ l s) rfl rfl
    have sizes := congrArg (fun h : Half => (h.code, h.longer, h.rows, h.tail, ([] : List ℕ))) h; have texts := congrArg (fun h : Half => (h.part, h.ties.at, (h.tries true).at, h.bound, h.frame)) h
    have data := congrArg (fun h : Half => h.data.leaves h.part) h
    cases t
    · exact ⟨sizes, texts, Eq.refl Word.point, data, fun l s => by have := @draws l s; cases l <;> exact @this⟩
    · exact ⟨sizes, texts, Eq.refl Word.point, Final.Proof.unfed_eq (free i) (free j) h, fun l s => by have := @draws l s; cases l <;> exact @this⟩
  · intro _ _ e
    cases t
    · have := (known i (some (false, none))).2.only inj (known j (some (false, none))).2 e; simp only [Prod.mk.injEq] at this
      exact ⟨this.1, this.2.1, Eq.refl Word.point⟩
    have := sizes (under := under) i j; simp only [Prod.mk.injEq] at this
    exact ⟨this.1, this.2.1, Eq.refl Word.point⟩
  have k := (first i).2.only inj (first j).2 x
  have e := batch_eq (read i) (read j) k.1 k.2.2.1
  have c := ((more i).2.1.symm.trans (by simp only [copyCodes, k.1 _ (.head _), k.1 _ (.tail _ (.tail _ (.head _)))])).trans (more j).2.1
  have f := (known i (some (false, none))).2.only inj (known j (some (false, none))).2 y; have r := sizes (under := under) i j
  simp only [Prod.mk.injEq, Option.some.injEq] at f r c
  let U := under.papers i; let V := under.papers j
  have index : U.index = V.index := congrArg (fun I : Index => { I with carried := [], spare := 0 }) (congrArg (·.index) e).symm
  have fed : (under.kernel i).feed ((under.kernel i).index.pieces.map (σ · |>.bytes)) = (under.kernel j).feed ((under.kernel j).index.pieces.map (σ · |>.bytes)) := by
    unfold Guarded.feed; rw [show (under.kernel i).index.made = [] from bare i, show (under.kernel j).index.made = [] from bare j]; rfl
  replace e : V = { U with model := V.model, guard := V.guard, certs := V.certs, kinds := V.kinds, describe := V.describe, index := V.index, states := V.states, indexFrame := V.indexFrame } :=
    congrArg (fun W : Papers => { W with model := V.model, guard := V.guard, kinds := V.kinds, describe := V.describe, index := V.index, indexFrame := V.indexFrame }) e
  refine ⟨Prod.ext f.2.1 (Prod.ext f.2.2 (Prod.ext r.2.1 (Prod.ext r.2.2 (congrArg (fun T : Papers => (T.slots, T.classes, T.verdicts, T.told, T.maskShape, T.cards)) e).symm))),
    Prod.ext (congrArg (·.part) e).symm (Prod.ext (congrArg (·.moves.at) e).symm (Prod.ext (congrArg (·.pair.mute) e).symm index)), Eq.refl Word.point, c,
    ⟨(congr fed (congrArg (fun T : Papers => T.data.leaves T.part) e).symm :), fun a b w q => (congrArg (fun T : Papers => T.terms.inputs T.own a b) e).symm.trans q, (congrArg (fun T : Papers => T.terms.unveil T.own) e).symm⟩, fun second => ?_⟩
  refine draws_eq (k.2.1.trans (congrArg (drawnKinds _) (show programsOf V 2 = programsOf U 2 by rw [e]; rfl))) ?_ rfl rfl
  show U.moves.at second ∈ U.moves.1 :: U.moves.2.toList
  rcases U.moves with ⟨_, _ | _⟩ <;> cases second <;> simp [Tries.at]
abbrev member (under : UnderRoot sets) := Guarded.member under.kernel (fun _ => ()) fun kit => (under.kernel kit).inputs ()
end Proof
end KL.Final.Sets.UnderRoot
