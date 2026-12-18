-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/OnceAnyTie.lean: the digests that tie one-time programs to the frames of their indexes, asked of the hash function of the game. After KL/AnyTie. -/
import KL.AnyTie
import KL.PathsForm
namespace KL.Bridge.Tie
open Klv Main FlashProve FlashProve.Compiler VerifiableInference AnyFiles
open Quick.Run (L)
open HashCore.Game (seen_place extra_mem unH fn)
open HashCore (Dig)
variable (src : Sources) (T : Papers) (laid : Setup) (text whole model : Option String) (x : Half)
/-- onceBytes, at given digests of its data, and the digest with those of its data asked too. -/
def onceText (data : List Bytes) : Bytes := code ((onceHead x).1, (onceHead x).2.1, (onceHead x).2.2, data)
def onceDigest : DeterministicOracleAlgorithm Bytes := do Compiler.hash (onceText x (← ((onceData x).map L).mapM Compiler.hash))
def onceTest : DeterministicOracleAlgorithm Bool := if x.part.near.isSome then do pure (decide ((indexNames x.indexFrame).eraseDups = [hex (← onceDigest x)])) else pure (decide (x.indexFrame = []))
/-- **The tie of a verifier that holds no index**: deepTie, and the test of onceTied on digests. -/
def onceTie : DeterministicOracleAlgorithm Bool := do pure ((← deepTie src T laid text whole model) && ((← onceTest T.model) && (← onceTest T.guard)))
/-- What onceTied bounds. -/
def Brief : Prop := (onceData x).length ≤ 16 ∧ (tapesIn x.data).eraseDups.length ≤ 8
variable {src T laid text whole model x}
theorem brief_of (a : onceTied x) : Brief x := ⟨(List.length_map _).trans_le (of_decide_eq_true a).2.1, (of_decide_eq_true a).2.2⟩
theorem once_blake (a : onceTied x) : (onceTest x).evaluate blake2b = true := by
  unfold onceTest; split <;> rename_i has
  · simp only [onceDigest, evaluate_bind, evaluate_pure, evaluate_mapM, all_blake, hex_blake]; exact decide_eq_true (once_names a has).1
  · exact decide_eq_true (once_none a has)
theorem onceTie_blake (a : (deepTie src T laid text whole model).evaluate blake2b = true) (c : indexTied T) : (onceTie src T laid text whole model).evaluate blake2b = true := by
  have u := once_blake (x := T.model) (tied_once c false); have v := once_blake (x := T.guard) (tied_once c true)
  simp only [onceTie, evaluate_bind, evaluate_pure, a, u, v, Bool.and_self]
theorem onceDigest_few (few : Brief x) : Few (onceDigest x) 17 Any := have := few.1
  Counted.step (few_mapM fun _ _ => few_hash _) (fun _ _ => few_le (few_hash _) (by rw [List.length_map]; omega)) (by rw [List.length_map]; omega)
theorem onceTest_few (few : Brief x) : Few (onceTest x) 17 Any := by
  unfold onceTest; split; exacts [Counted.step (onceDigest_few few) (fun _ _ => Counted.done trivial) le_rfl, Counted.done trivial]
theorem first_brief {g : Bool} (few : Brief (halfAt T g)) : Few (firstDigest src T g.toNat) 17 Any :=
  have b : (tapesAt T g.toNat).eraseDups.length ≤ 8 := by cases g <;> exact few.2
  have a := (sizes (src := src) (b.trans (by decide))).1; have c : (reelsAt T g.toNat).length ≤ 8 := by simpa [reelsAt] using b
  Counted.step (few_mapM fun _ _ => few_hash _) (fun _ _ => Counted.step (few_mapM fun _ _ => few_hash _) (fun _ _ => few_le (few_hash _) (by omega)) (by omega)) (by omega)
/-- It asks no more than the count for deepTie allows. -/
theorem onceTie_few (tapes : (tapesAt T 2).eraseDups.length ≤ 25) (data : (dataOf T).length ≤ 32) (few : ∀ g, Brief (halfAt T g)) : Few (onceTie src T laid text whole model) 138 Any :=
  have first : Few ((List.range 3).mapM (firstDigest src T)) 65 Any := by
    have cons {a l m n} (x : Few (firstDigest src T a) m Any) (y : Few (List.mapM (firstDigest src T) l) n Any) : Few (List.mapM (firstDigest src T) (a :: l)) (m + n) Any := by
      rw [List.mapM_cons]; exact Counted.step x (fun _ _ => Counted.step y (fun _ _ => Counted.done trivial) (by omega)) (by omega)
    exact cons (first_brief (few false)) (cons (first_brief (few true)) (cons (batch_few tapes) (n := 0) (by rw [List.mapM_nil]; exact Counted.done trivial)))
  have deep : Few (deepTie src T laid text whole model) 104 Any := Counted.step first
    (fun _ _ => Counted.step (few_mapM fun _ _ => few_hash _) (fun _ _ => Counted.step (index_few data) (fun _ _ => Counted.step (few_mapM fun _ _ => few_hash _) (fun _ _ => Counted.step (few_mapM fun _ _ => few_hash _) (fun _ _ => Counted.step (few_mapM fun _ _ => few_hash _) (fun _ _ => Counted.done trivial)
      (by rcases text with _ | _ <;> rcases whole with _ | _ <;> rcases model with _ | _ <;> simp)) (by rcases text with _ | _ <;> rcases whole with _ | _ <;> simp)) (by cases text <;> simp)) (by simp)) (by simp)) (by omega)
  Counted.step deep (fun _ _ => Counted.step (onceTest_few (few false)) (fun _ _ => Counted.step (onceTest_few (few true)) (fun _ _ => Counted.done trivial) (by omega)) (by omega)) (by omega)
noncomputable section
open scoped Classical
local notation "Log" => HashCore.Game.Log
/-- The log holds the text and the data of the program's index, if it has one. -/
def Sees (x : Half) (H : Log) : Prop := x.part.near.isSome → ∃ u, (indexNames x.indexFrame).eraseDups = [u] ∧
  ∃ data : List Dig, List.Forall₂ (fun a d => (a, d) ∈ H) ((onceData x).map L) data ∧ Names H (onceText x (data.map (·.bytes))) u
variable {H τ : Log} {x' : Half}
theorem test_logged {h} (logged : Logged h H (Compiler.asks h (onceTest x))) (yes : (onceTest x).evaluate h = true) : Sees x H := fun has => by
  rw [onceTest, if_pos has] at logged yes
  simp only [onceDigest, evaluate_bind, evaluate_pure, evaluate_mapM, evaluate_hash', asks_bind, asks_mapM, asks_hash, List.flatMap_singleton', logged_append, decide_eq_true_eq] at logged yes
  refine ⟨_, yes, _, List.forall₂_map_right_iff.2 (List.forall₂_same.2 logged.1.1), ?_⟩
  simp only [List.map_map, Function.comp_def] at logged ⊢; exact ⟨_, logged.1.2 _ (.head _), rfl⟩
theorem onceOpens {h} (logged : Logged h H (Compiler.asks h (onceTie src T laid text whole model))) (yes : (onceTie src T laid text whole model).evaluate h = true) :
    (Logged h H (Compiler.asks h (deepTie src T laid text whole model)) ∧ (deepTie src T laid text whole model).evaluate h = true) ∧ ∀ g, Sees (halfAt T g) H := by
  simp only [onceTie, evaluate_bind, evaluate_pure, asks_bind, logged_append, Bool.and_eq_true] at logged yes
  exact ⟨⟨logged.1, yes.1⟩, fun | false => test_logged logged.2.1 yes.2.1 | true => test_logged logged.2.2.1 yes.2.2⟩
theorem onceUnder {g c log} (t : Told spelled (onceTie src T laid text whole model) (halfAt T g).frame c log) : Under T laid text g c log (bif g then none else model) :=
  under' t fun a b => (deepOpens (onceOpens a b).1.1 (onceOpens a b).1.2).1
theorem once_id {k : AnyFiles.Step} {a id r : Bytes} (n : k ≠ none) (l : a.length = 192) (l' : id.length = 32) : Dig.ofBytes id ∈ spelled (firstInput (label k) (a ++ id ++ r)) := by
  have e := first_inj (Classical.epsilon_spec (p := fun q : AnyFiles.Step × Bytes => firstInput (label k) (a ++ id ++ r) = firstInput (label q.1) q.2) ⟨(k, _), rfl⟩)
  rw [spelled, leading, if_neg fun ⟨_, z⟩ => label_ne z.symm, ← e.2, ← e.1, if_neg n, List.append_assoc a, List.drop_left' l, List.take_left' l']; exact .head _
variable (good : HashCore.Game.Good (places spelled) H)
include good
/-- **One frame, one index with its data**, and never a batch's. -/
theorem Sees.one (u : Sees x H) (v : Sees x' H) (has : x.part.near.isSome ∧ x'.part.near.isSome) (e : x.indexFrame = x'.indexFrame) : onceBytes x = onceBytes x' ∧ onceData x = onceData x' := by
  obtain ⟨_, p, _, a, u⟩ := u has.1; obtain ⟨_, q, _, b, v⟩ := v has.2; cases p.symm.trans (e ▸ q)
  have k := code_inj (u.one good v); simp only [Prod.mk.injEq] at k
  cases (List.map_injective_iff.2 fun _ _ => bytes_inj') k.2.2.2
  have z : onceData x = onceData x' := List.map_injective_iff.2 (fun _ _ => Quick.Run.L_inj) (Relator.LeftUnique.forall₂ (R := fun x d => (x, d) ∈ H) (fun _ _ _ a b => good.inj a b) a b)
  exact ⟨by simp only [onceBytes, k.1, k.2.1, k.2.2.1, z], z⟩
theorem Sees.apart (u : Sees x H) (has : x.part.near.isSome) (v : Deep T H) : x.indexFrame ≠ T.indexFrame := fun e => by
  obtain ⟨_, p, _, -, u⟩ := u has; rw [Deep, ← e, p] at v; split at v; · cases v
  obtain ⟨_, q, _, -, v⟩ := v; cases q
  have k := code_inj (u.one good v); simp only [Prod.mk.injEq, onceHead, indexHead] at k
  have b := k.1.2.2; rw [kindsOf, ← k.1.2.1] at b; cases b
variable (s : τ <:+ H)
include s
theorem Sees.within (few : Brief x) (a : Sees x H) (k : ∀ u, (indexNames x.indexFrame).eraseDups = [u] → ∃ y d, (y, d) ∈ τ ∧ unhex u ∈ spelled y) : Sees x τ := fun has => by
  obtain ⟨u, e, data, f, a⟩ := a has; obtain ⟨_, _, z, k⟩ := k u e
  replace a := a.early good s z k
  refine ⟨u, e, data, List.forall₂_iff_get.2 ⟨f.length_eq, fun i p q => ?_⟩, a⟩
  obtain ⟨_, z, -⟩ := a
  refine good.mem_of_seen s (f.get p q) (seen_place z (extra_mem (List.mem_append_right _ (List.mem_append_right _ (.tail _ ?_)))))
  rw [coded, if_neg, ← code_inj (Classical.epsilon_spec (p := fun q : IndexForm => onceText x _ = code q) ⟨_, rfl⟩), List.map_map, List.take_of_length_le (by have := f.length_eq; have := few.1; simp at *; omega)]
  · exact List.mem_map.2 ⟨_, List.get_mem .., Dig.ofBytes_bytes _⟩
  rintro ⟨q, e, ne⟩
  obtain ⟨y, m, le⟩ := parting (labels := [([111, 110, 99, 101], 0)]) (bits := q.1.1) ((List.append_assoc ..).symm.trans (e.trans (List.append_assoc ..))) ne
  cases m; exact absurd le (by decide)
/-- What the final log knows of the index, it knew at the proof's first step, and at the sample under the index's frame. -/
theorem Sees.early {g} (few : Brief (halfAt T g)) (a : Sees (halfAt T g) H) : (First src T τ g.toNat → Sees (halfAt T g) τ) ∧
    ∀ r d, r.length = 32 → (firstInput "sample3" (r ++ (halfAt T g).indexFrame), d) ∈ τ → Sees (halfAt T g) τ := by
  have head {f : Bytes} {u} (e : (indexNames f).eraseDups = [u]) : (indexNames f).headD [] = u := by
    revert e; cases indexNames f; exacts [nofun, fun e => by rw [List.eraseDups_cons] at e; exact (List.cons.inj e).1]
  refine ⟨fun ⟨_, _, _, _, _, z, _⟩ => a.within good s few fun u e => ⟨_, _, z, List.mem_append_right _ ?_⟩, fun r d l m => a.within good s few fun u e => ⟨_, _, m, ?_⟩⟩
  · rw [← code_inj (Classical.epsilon_spec (p := fun q : FirstForm => firstText .. = code q) ⟨_, rfl⟩)]
    have ne : (halfAt T g).indexFrame ≠ [] := fun n => by rw [n, show indexNames [] = [] by decide +kernel] at e; cases e
    have : (keyedAt T g.toNat).getLastD [] = (halfAt T g).indexFrame := by cases g <;> simp_all [keyedAt, halfAt]
    dsimp only; rw [this, head e]; exact .head _
  · have z := Classical.epsilon_spec (p := fun y => firstInput "sample3" (r ++ (halfAt T g).indexFrame) = firstInput "sample3" y) ⟨_, rfl⟩
    rw [spelled, leading, if_pos ⟨_, rfl⟩, ← first_same z, List.drop_left' l, head e]; exact .head _
/-- Known.early at the first step of a one-time proof or link with a tag in its first bytes. -/
theorem Known.tagged (few : ∀ part < 3, (tapesAt T part).eraseDups.length ≤ 25) {g l} {tag r : Bytes} {d} (lr : r.length = 66)
    (m : (firstInput (label (some (g, some l))) ((halfAt T g).bound ++ tag ++ (halfAt T g).frame ++ r), d) ∈ τ) (a : Known src T laid (some (g, some l)) H) : Known src T laid (some (g, some l)) τ := by
  have n := a.1; simp only [List.range, List.range.loop, List.map_cons, hashedFirst, List.cons.injEq] at n
  have b := (marked (k := some (g, some l)) (b := tag ++ (halfAt T g).frame)).2.2 (show (halfAt T g).bound.length = 192 by cases g; exacts [n.1, n.2.1]) lr
  rw [← List.append_assoc] at b
  have long : 64 ≤ (halfAt T g).frame.length := by
    obtain ⟨_, -, e⟩ := a.2.2; have := (congrArg List.length e).trans (hex_length _); rw [ending, List.length_drop] at this; omega
  have e : marks (tag ++ (halfAt T g).frame) = marks (halfAt T g).frame := by
    rw [marks, marks, ending, ending, List.length_append, List.drop_append, List.drop_of_length_le (by omega), List.nil_append]; congr 3; omega
  exact ⟨a.1, a.2.1.early good s (sizes (few _ (by cases g <;> decide))) m (by cases g <;> exact b.1 nofun), a.2.2.early good s m (e ▸ b.2)⟩
end
end KL.Bridge.Tie
