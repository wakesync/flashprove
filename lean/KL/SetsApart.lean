-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/SetsApart.lean: files that are fixed ahead, and whose digests don't collide, are members of one family. After KL/AnyTie (one) and KL/FinalAny (sameHalf, chairs). -/
import KL.FinalAny
namespace KL.Bridge.Tie
open Klv Main FlashProve FlashProve.Compiler VerifiableInference AnyFiles
open Quick.Run (L)
variable {src src' : Sources} {T T' : Papers} {laid laid' : Setup} {H : HashCore.Game.Log}
/-- All that is hashed to tie programs to first bytes and frames. -/
def digested (src : Sources) (T : Papers) (laid : Setup) : List Bytes := (List.range 3).flatMap (Compiler.asks blake2b <| firstDigest src T ·) ++ ([reading T laid false, reading T laid true, indexBytes T] ++ (dataOf T).map L)
theorem known (a : firstTied src T) (b : tied T laid) (c : indexTied T) (logged : Logged blake2b H (digested src T laid)) (k) : Known src T laid k H := by
  simp only [firstTied, List.all_eq_true, decide_eq_true_eq, Bool.and_eq_true] at a
  have first (part) (lt : part ∈ List.range 3) : First src T H part := first_logged (fun y m => logged y (List.mem_append_left _ (List.mem_flatMap.2 ⟨part, lt, m⟩))) (first_blake (a.1 part lt))
  have names {x} (m : x ∈ [reading T laid false, reading T laid true, indexBytes T]) : Names H x (hexDigest x) := ⟨_, logged x (List.mem_append_right _ (List.mem_append_left _ m)), by rw [← hex_blake, evaluate_hash']⟩
  have each (g) : Laid T laid H g := by unfold Laid; exact (show ending (halfAt T g).frame = _ from (of_decide_eq_true b).2 g) ▸ names (by cases g <;> simp)
  have index : Indexed T H := by
    rw [Indexed, show (indexNames T.indexFrame).eraseDups = _ from tied_names c]; split; exacts [rfl, ⟨_, rfl, digests (dataOf T), names (x := indexBytes T) (by simp)⟩]
  refine ⟨a.2.1, ?_⟩
  rcases k with _ | ⟨g, _ | _⟩; exacts [⟨first 2 (by decide), each, index⟩, each g, ⟨first _ (by cases g <;> decide), each g⟩]
/-- Where these digests don't collide, nor do those of an index and its data. -/
theorem index_apart {all : Set Bytes} (apart : Set.InjOn hexDigest all) (a : ∀ x ∈ digested src T laid, x ∈ all) (b : ∀ x ∈ digested src' T' laid', x ∈ all) :
    (hexDigest (indexBytes T) = hexDigest (indexBytes T') → indexBytes T = indexBytes T') ∧ (digests (dataOf T) = digests (dataOf T') → dataOf T = dataOf T') := by
  refine ⟨apart (a _ (by simp [digested])) (b _ (by simp [digested])), fun e => ?_⟩
  have plain l : digests l = l.map fun a => L (Hash.blake false a) := by simp only [digests, List.map_map, Function.comp_def, Task.spawn]
  rw [plain, plain] at e
  refine List.ext_getElem (by simpa using congrArg List.length e) fun n u v => Quick.Run.L_inj (apart (a _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_map_of_mem (List.getElem_mem u)))))
    (b _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_map_of_mem (List.getElem_mem v))))) ?_)
  have := congrArg (·[n]?) e
  simp only [List.getElem?_map, List.getElem?_eq_getElem u, List.getElem?_eq_getElem v, Option.map_some, Option.some.injEq] at this
  have back (x : ByteArray) : (L x).toByteArray = x := Quick.Run.L_inj (Quick.Run.L_toByteArray _)
  rw [hexDigest, hexDigest, back, back, this]
variable (inj : ∀ x y d, (x, d) ∈ H → (y, d) ∈ H → x = y)
include inj
theorem Names.only {x y u} : Names H x u → Names H y u → x = y := fun ⟨_, m, e⟩ ⟨_, m', e'⟩ => inj _ _ _ m (bytes_inj' (hex_inj (e.symm.trans e')) ▸ m')
theorem First.only {part} (a : First src T H part) (b : First src' T' H part) (e : hashedFirst T part = hashedFirst T' part) :
    (∀ r ∈ rolesOf part, src r = src' r) ∧ drawnKinds T.kinds (programsOf T part) = drawnKinds T'.kinds (programsOf T' part) ∧ tapesAt T part = tapesAt T' part ∧ keyedAt T part = keyedAt T' part := by
  obtain ⟨_, _, f, t, a⟩ := a; obtain ⟨_, _, f', t', b⟩ := b
  have q := code_inj (a.only inj (e ▸ b)); simp only [Prod.mk.injEq, (List.map_injective_iff.2 fun _ _ => bytes_inj').eq_iff] at q
  obtain ⟨⟨p, rfl⟩, k, n, rfl⟩ := q
  have one {l l' : List ByteArray} {d} (u : List.Forall₂ (fun x d => (x, d) ∈ H) (l.map L) d) (v : List.Forall₂ (fun x d => (x, d) ∈ H) (l'.map L) d) : l = l' :=
    List.map_injective_iff.2 (fun _ _ => Quick.Run.L_inj) (Relator.LeftUnique.forall₂ (R := fun x d => (x, d) ∈ H) (fun _ _ _ a b => inj _ _ _ a b) u v)
  exact ⟨List.map_inj_left.1 (present_inj p (one f f')), k, places_inj n.1 (one t t'), n.2⟩
theorem Laid.only {g} (a : Laid T laid H g) (b : Laid T' laid' H g) (e : (halfAt T g).frame = (halfAt T' g).frame) :
    ((halfAt T g).code, (halfAt T g).rows, (halfAt T g).tail) = ((halfAt T' g).code, (halfAt T' g).rows, (halfAt T' g).tail) := by
  obtain ⟨⟨c, r, t, -⟩, -⟩ := Layout.bytes_apart (Names.only inj a (show Names H (reading T' laid' g) _ by rw [e]; exact b)); exact Prod.ext c (Prod.ext r t)
theorem Indexed.only (u : Indexed T H) (v : Indexed T' H) (e : T.indexFrame = T'.indexFrame) : indexHead T = indexHead T' := by
  rw [Indexed, e] at u; rw [Indexed] at v
  split_ifs at u v with x y
  · exact (head_eq (a := _) (b := _) (indexBytes_none x y)).1
  · obtain ⟨_, v, -⟩ := v; cases u.symm.trans v
  · obtain ⟨_, u, -⟩ := u; cases v.symm.trans u
  · obtain ⟨_, p, _, u⟩ := u; obtain ⟨_, q, _, v⟩ := v; cases p.symm.trans q; exact (head_eq (u.only inj v)).1
end KL.Bridge.Tie
namespace KL.Final.Proof
open KL.Klv KL.Main KL.Bridge FlashProve FlashProve.Compiler VerifiableInference HashCore.F128
variable {K : HashCore.Game.Log} (inj : ∀ x y d, (x, d) ∈ K → (y, d) ∈ K → x = y)
include inj
theorem oneHalf {i j : Sourced} {g l} (u : Tie.Known i.texts i.files.schedules i.files.layout (some (g, some l)) K) (v : Tie.Known j.texts j.files.schedules j.files.layout (some (g, some l)) K) :
    let H (i : Sourced) := Tie.halfAt i.files.schedules g; (H i).bound ++ (H i).frame = (H j).bound ++ (H j).frame → H i = H j ∧
      drawnKinds i.files.schedules.kinds (Bridge.movesOf (H i)) = drawnKinds j.files.schedules.kinds (Bridge.movesOf (H i)) := by
  intro H e
  have l := u.1.trans v.1.symm; simp only [List.range, List.range.loop, List.map_cons, List.cons.injEq] at l
  obtain ⟨x, y⟩ := List.append_inj e (by cases g; exacts [l.1, l.2.1])
  have f := u.2.2.only inj v.2.2 y; have k := u.2.1.only inj v.2.1 (by cases g <;> exact x)
  have h : H i = H j := by
    have := congrArg (fun h : Half => { h with frame := (H j).frame, bound := (H j).bound, indexFrame := (H j).indexFrame }) (half_same i.taken.1 j.taken.1 g k.1 (by cases g <;> exact k.2.2.1) (by cases g <;> exact f))
    refine .trans ?_ (this.trans (by cases g <;> rfl)); rw [← x, ← y, ← show (H i).indexFrame = (H j).indexFrame from keyed_once g k.2.2.2]; cases g <;> rfl
  exact ⟨h, .trans (by cases g <;> exact k.2.1) (congrArg (drawnKinds _ <| Bridge.movesOf ·) h.symm)⟩
theorem fixedChairs : Guarded.Alike (fun i : Chair => i.1.kernel) (·.2) wide (fun _ => []) fun i _ _ => ∀ k, Tie.Known i.1.texts i.1.files.schedules i.1.files.layout k K where
  wider := chairs.1
  early _ _ _ _ _ _ _ _ _ := id
  once i j σ g l _ _ u v := by
    replace u := u (some (g, some l)); replace v := v (some (g, some l))
    intro _ _ e
    obtain ⟨h, d⟩ := oneHalf inj u v (by cases g <;> exact e)
    have draws l s : Draws i.1.files.kernel.toGround j.1.files.kernel.toGround _ := draws_eq d (tries_mem _ l s) rfl rfl
    have sizes := congrArg (fun h : Half => (h.code, h.longer, h.rows, h.tail, ([] : List ℕ))) h; have texts := congrArg (fun h : Half => (h.part, h.ties.at, (h.tries true).at, h.bound, h.frame)) h
    have data := congrArg (fun h : Half => h.data.leaves h.part) h
    cases g
    · exact ⟨sizes, texts, Eq.refl Word.point, data, fun l s => by have := @draws l s; cases l <;> exact @this⟩
    · exact ⟨sizes, texts, Eq.refl Word.point, unfed_eq i.1.unfed j.1.unfed h, fun l s => by have := @draws l s; cases l <;> exact @this⟩
  point i j σ g _ _ u v := by
    replace u := u (some (g, none)); replace v := v (some (g, none))
    intro _ _ e
    have := u.2.only inj v.2 (by cases g <;> exact e); simp only [Prod.mk.injEq] at this
    cases g <;> exact ⟨this.1, this.2.1, Eq.refl Word.point⟩
  batch i j σ _ _ u v x y z := by
    replace u := u none; replace v := v none
    let T := seated i.1.files.schedules i.1.files.shared (seats _ i.2); let U := i.1.files.schedules; let V := j.1.files.schedules
    have a := at_seats _ i.2; have b := at_seats _ j.2
    have l := u.1.trans v.1.symm; simp only [List.range, List.range.loop, List.map_cons, List.cons.injEq] at l
    obtain ⟨x, s⟩ := List.append_inj (a.1.symm.trans (x.trans b.1)) l.2.2.1
    have k := u.2.1.only inj v.2.1 x
    have n : U.indexFrame = V.indexFrame := (List.cons.inj (List.cons.inj k.2.2.2).2).1
    have e : V = { U with model := V.model, guard := V.guard, certs := V.certs, kinds := V.kinds } :=
      (congrArg (fun W : Papers => { W with model := V.model, guard := V.guard, describe := V.describe, states := V.states, indexFrame := V.indexFrame }) (batch_eq i.1.taken.1 j.1.taken.1 k.1 k.2.2.1)).trans
        (by rw [← show U.describe = V.describe from x, ← show U.states = V.states from (List.cons.inj k.2.2.2).1, ← n]; rfl)
    have c := (i.1.taken.2.2.symm.trans (by simp only [copyCodes, k.1 _ (.head _), k.1 _ (.tail _ (.tail _ (.head _)))])).trans j.1.taken.2.2
    have f := (u.2.2.1 false).only inj (v.2.2.1 false) y; have g := (u.2.2.1 true).only inj (v.2.2.1 true) z; simp only [Prod.mk.injEq] at f g
    have t : seated V j.1.files.shared (seats _ j.2) = { T with model := V.model, guard := V.guard, certs := V.certs, kinds := V.kinds } := by
      rw [← Quick.Run.L_inj s, show j.1.files.shared = i.1.files.shared from j.1.read.2.2.trans ((congrArg (!·.lists.isEmpty) e).trans i.1.read.2.2.symm), e]; unfold T seated; cases i.1.files.shared <;> rfl
    rw [t] at b
    refine ⟨Prod.ext f.2.1 (Prod.ext f.2.2 (Prod.ext g.2.1 (Prod.ext g.2.2 (congrArg (fun T : Papers => (T.slots, T.classes, T.verdicts, T.told, T.maskShape, T.cards)) e).symm))),
      (congrArg (fun T : Papers => (T.part, T.moves.at, T.pair.mute, T.index)) e).symm, Eq.refl Word.point, ⟨Option.some.inj (Prod.mk.inj c).1, Option.some.inj (Prod.mk.inj c).2⟩,
      ⟨(congr (feeds_eq (u.2.2.2.only inj v.2.2.2 n) (G := i.1.files.kernel.toGround) (G' := j.1.files.kernel.toGround) rfl rfl (σ · |>.bytes)) (a.2.1.trans b.2.1.symm) :), fun u v w q => ?_, a.2.2.2.trans b.2.2.2.symm⟩, fun second => ?_⟩
    · replace q : w ∈ wide j u v := q; rw [wide, t] at q; exact q
    · refine draws_eq (k.2.1.trans (congrArg (drawnKinds _) (show programsOf V 2 = programsOf U 2 by rw [e]; rfl))) ?_ rfl rfl
      show U.moves.at second ∈ U.moves.1 :: U.moves.2.toList
      rcases U.moves with ⟨_, _ | _⟩ <;> cases second <;> simp [Tries.at]
theorem fixedAlike {I : Type} (f : I → Chair) (known : ∀ i k, Tie.Known (f i).1.texts (f i).1.files.schedules (f i).1.files.layout k K) : Guarded.Alike (fun i => (f i).1.kernel) (f · |>.2) (wide <| f ·) (fun _ => []) fun _ _ _ => True :=
  have c := fixedChairs inj
  ⟨(c.1 <| f ·), fun _ _ _ _ _ _ _ _ _ => id, fun i j σ b l L g _ _ => by have := c.3 (f i) (f j) σ b l L g (known i) (known j); cases b <;> exact this,
    fun i j σ b L g _ _ => by have := c.4 (f i) (f j) σ b L g (known i) (known j); cases b <;> exact this, fun i j σ L g _ _ => c.5 (f i) (f j) σ L g (known i) (known j)⟩
end KL.Final.Proof
