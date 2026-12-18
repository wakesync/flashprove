-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/LaterGives.lean: the game with files shown later gives the game in which clients collude from the start. Cf. VCV-io (Copyright (c) 2024 Devon Tuma; Copyright (c) 2026 Quang Dao; Apache-2.0) for a part. -/
import KL.LaterStep
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace FlashProve.Compiler.Later
open VerifiableInference Posting
local notation "Batch" => VerifiableInference.Batch
variable {I : Interface} [Inhabited I.Package] {N B C Out : Type} (S : ServiceSimulator I.later N (B ⊕ Option (ClientRequest × C)))
def package (p : Option I.later.Part) : I.Package := (p.bind (·.getRight?)).elim default (·.2)
def opens (k : ℕ) : List (ClientRequest × ℕ × C) → S.State → PMF (List I.Package × S.State)
  | [], σ => PMF.pure ([], σ)
  | u :: l, σ => (S.part σ k (.inr u.2.1) (.inr (some (u.1, u.2.2)))).bind fun x => (opens k l x.2).map fun y => (package x.1 :: y.1, y.2)
/-- It shows the files of colluding clients right after their batch. -/
def atOnce : ServiceSimulator I (N × List (ℕ × C)) B where
  State := ℕ × S.State
  start count := (S.start count).map fun x => (x.1, x.2.1, 0, x.2.2)
  query σ y := (S.query σ.2 y).map fun x => (x.1, σ.1, x.2)
  batch σ mode requests told := (S.batch σ.2 mode [] told.1).bind fun x => (opens S σ.1 (requests.zip told.2) x.2.2).map fun y => (x.1, (y.1.getD · default), σ.1 + 1, y.2)
  part σ k a told := (S.part σ.2 k (.inl a) (.inl told)).map fun x => (x.1.bind (·.getLeft?), σ.1, x.2)
def marked {M : Type} (b : Batch M) := b.members.zipIdx.filter (·.1.2)
def asking (k : ℕ) : List ℕ → (List I.Package → Posting.Tree I.later Out) → Posting.Tree I.later Out
  | [], f => f []
  | i :: l, f => .askPart k (.inr i) fun p => asking k l fun y => f (package p :: y)
variable (sched : ServiceView I → Option (Batch I.Mode))
def early : Adversary I → ℕ → ServiceView I → ℕ → Posting.Tree I.later (ServiceView I)
  | .stop, _, v, _ | .nextBatch _, 0, v, _ => .stop v
  | .query x next, n, v, k => .query x fun d => early (next d) n { v with queryLog := v.queryLog ++ [(x, d)] } k
  | .sample b next, n, v, k => .sample b fun d => early (next d) n { v with randomSamples := v.randomSamples ++ [d.val] } k
  | .nextBatch next, n + 1, v, k => (sched v).elim (.stop v) fun b => .nextBatch v b fun y => asking k ((marked b).map (·.2)) fun got =>
    let s : Shown I := (b.mode, y.2.1, b.corrupted.zipIdx.map fun m => (m.1, got.getD m.2 default)); early (next s) n { v with batches := v.batches ++ [s] } (k + 1)
  | .askPart i a next, n, v, k => .askPart i (.inl a) fun p => early (next (p.bind (·.getLeft?))) n { v with parts := v.parts ++ [(i, a, p.bind (·.getLeft?))] } k
variable {S sched}
theorem asking_ok {P k q p} : ∀ (l) (f : _ → Posting.Tree I.later Out), (∀ y, (f y).Batches P ∧ (f y).erase.Bounded q p (k + 1)) → (asking k l f).Batches P ∧ (asking k l f).erase.Bounded q (p + l.length) (k + 1)
  | [], _, u => u _
  | _ :: l, _, u => ⟨fun _ => (asking_ok l _ fun _ => u _).1, Nat.succ_pos _, k.lt_succ_self, fun _ => (asking_ok l _ fun _ => u _).2⟩
theorem early_ok {P most} (fits : ∀ v, ∀ b ∈ sched v, P b ∧ b.members.length ≤ most) : ∀ (D : Adversary I) n v k q p, D.Bounded q p k → (early sched D n v k).Batches P ∧ (early sched D n v k).erase.Bounded q (p + n * most) k
  | .stop, _, _, _, _, _, _ | .nextBatch _, 0, _, _, _, _, _ => ⟨trivial, trivial⟩
  | .query _ next, _, _, _, _, _, b => ⟨fun d => (early_ok fits (next d) _ _ _ _ _ (b.2 d)).1, b.1, fun d => (early_ok fits (next d) _ _ _ _ _ (b.2 d)).2⟩
  | .sample _ next, _, _, _, _, _, b => ⟨fun d => (early_ok fits (next d) _ _ _ _ _ (b d)).1, fun d => (early_ok fits (next d) _ _ _ _ _ (b d)).2⟩
  | .askPart _ _ next, _, _, _, _, _, b => ⟨fun d => (early_ok fits (next _) _ _ _ _ _ (b.2.2 _)).1, Nat.add_pos_left b.1 _, b.2.1, fun d => (early_ok fits (next _) _ _ _ _ _ (b.2.2 _)).2.mono le_rfl (by have := b.1; omega)⟩
  | .nextBatch next, n + 1, v, _, _, _, b => by
    rw [early]
    cases e : sched v; · exact ⟨trivial, trivial⟩
    rename_i x
    have few : ((marked x).map (·.2)).length ≤ most := by rw [List.length_map]; exact (List.length_filter_le ..).trans (List.length_zipIdx.trans_le (fits _ _ e).2)
    exact ⟨⟨(fits _ _ e).1, fun _ => (asking_ok _ _ fun _ => early_ok fits (next _) _ _ _ _ _ (b _)).1⟩, fun _ => (asking_ok _ _ fun _ => early_ok fits (next _) _ _ _ _ _ (b _)).2.mono le_rfl (by rw [Nat.succ_mul]; omega)⟩
theorem early_real (s : Service I) : ∀ (D : Adversary I) n v σ (held : Held I), (early sched D n v held.length).out s.later.world n (σ, held) = s.world.steps sched D n v σ
  | .stop, _, _, _, _ | .nextBatch _, 0, _, _, _ => rfl
  | .query x next, _, _, _, _ => congrArg (RandomizedOracleAlgorithm.query x) (funext fun d => early_real s (next d) ..)
  | .sample b next, _, _, _, _ => congrArg (RandomizedOracleAlgorithm.sample b) (funext fun d => early_real s (next d) ..)
  | .askPart _ _ next, _, _, _, _ => (Ride.assoc ..).trans (congrArg (RandomizedOracleAlgorithm.bind _) (funext fun | (none, _) | (some _, _) => early_real s (next _) ..))
  | .nextBatch next, n + 1, v, σ, held => by
    have ask k σ : ∀ l (f : _ → Posting.Tree I.later (ServiceView I)), (asking k l f).out s.later.world n σ = (f (l.map fun i => package ((look σ.2 (k, i)).map .inr))).out s.later.world n σ := fun l => by
      induction l with
      | nil => exact fun _ => rfl
      | cons i l ih => exact fun _ => ih _
    rw [early, World.steps]
    obtain _ | b := sched v; · rfl
    refine ((Ride.assoc ..).trans (Ride.assoc ..)).trans (Eq.trans (congrArg _ (funext fun y => (ask ..).trans ?_)) (Ride.assoc ..).symm)
    have e : (b.corrupted.zipIdx.map fun m => (m.1, (((marked b).map (·.2)).map fun i => package ((look (held ++ [(b.members.map (·.1)).zipIdx.map fun r => (r.1, y.2.1 r.2)]) (held.length, i)).map .inr)).getD m.2 default)) =
        (marked b).map fun m => (m.1.1, y.2.1 m.2) := by
      rw [Ride.corrupted_eq b y.2.1, List.map_map, List.map_congr_left (g := fun m => y.2.1 m.2) fun m u => by simp [look, package, List.mem_zipIdx_iff_getElem?.1 (List.mem_filter.1 u).1]]
      refine List.ext_getElem (by simp [marked]) fun j u w => ?_
      rw [List.length_map] at w; simp [marked] at w ⊢; simp [w]
    dsimp only; rw [e, ← List.length_singleton (a := (b.members.map (·.1)).zipIdx.map fun r => (r.1, y.2.1 r.2)), ← List.length_append]
    exact early_real s (next _) ..
variable {now : Batch I.Mode → N} {bitCheck : Batch I.Mode → B} {own : Batch I.Mode → ClientRequest → C} {c : ℕ}
theorem early_ideal : ∀ (D : Adversary I) n v σ (bs : List (Batch I.Mode)), (early sched D n v bs.length).out (S.byAsk.world (fun b => PMF.pure (now b, b.toldAt bitCheck own)) c) n (σ, bs.map (·.toldAt bitCheck own)) =
    ((atOnce S).world (fun b => PMF.pure ((now b, (marked b).map fun m => (m.2, own b m.1.1)), bitCheck b)) c).steps sched D n v ((bs.length, σ), bs.map bitCheck)
  | .stop, _, _, _, _ | .nextBatch _, 0, _, _, _ => rfl
  | .query x next, _, _, _, _ => (PMF.bind_map ..).trans (Eq.symm ((PMF.bind_map ..).trans ((PMF.bind_map ..).trans (congrArg _ (funext fun _ => (early_ideal (next _) ..).symm)))))
  | .sample _ next, _, _, _, _ => congrArg (PMF.bind _) (funext fun _ => early_ideal (next _) ..)
  | .askPart k a next, _, _, _, bs => by
    rw [early, Tree.out, World.steps]
    cases e : bs[k]?
    · erw [part_none (by rw [List.getElem?_map, e]; rfl), part_none (by rw [List.getElem?_map, e]; rfl), pure_then, pure_then]; exact early_ideal (next _) ..
    · erw [part_some (by rw [List.getElem?_map, e]; rfl), part_some (by rw [List.getElem?_map, e]; rfl)]
      exact (PMF.bind_map ..).trans (Eq.symm ((PMF.bind_map ..).trans ((PMF.bind_map ..).trans (congrArg _ (funext fun _ => (early_ideal (next _) ..).symm)))))
  | .nextBatch next, n + 1, v, σ, bs => by
    rw [early, World.steps]
    obtain _ | b := sched v; · rfl
    let W := S.byAsk.world (fun b => PMF.pure (now b, b.toldAt bitCheck own)) c; let kept : List (I.later.Ask → _) := bs.map (·.toldAt bitCheck own) ++ [b.toldAt bitCheck own]
    have ask : ∀ l ⊆ marked b, ∀ σ (f : _ → Posting.Tree I.later (ServiceView I)), (asking bs.length (l.map (·.2)) f).out W n (σ, kept) = (opens S bs.length (l.map fun m => (m.1.1, m.2, own b m.1.1)) σ).bind fun y => (f y.1).out W n (y.2, kept) := fun l => by
      induction l with
      | nil => exact fun _ _ _ => Eq.symm (PMF.pure_bind ..)
      | cons m l ih =>
        intro u σ f
        have e : b.toldAt bitCheck own (.inr m.2 : I.later.Ask) = .inr (some (m.1.1, own b m.1.1)) := by rw [VerifiableInference.Batch.toldAt, List.mem_zipIdx_iff_getElem?.1 (List.mem_filter.1 (u (.head _))).1]; rfl
        erw [List.map_cons, asking, Tree.out, part_some (t := b.toldAt bitCheck own) (by simp [kept]), List.map_cons, opens, ← e]
        exact (PMF.bind_map ..).trans (Eq.symm ((PMF.bind_bind ..).trans (congrArg _ (funext fun x => (PMF.bind_map ..).trans (ih (fun _ a => u (.tail _ a)) x.2 fun y => f (package x.1 :: y)).symm))))
    have zip : b.corrupted.zip ((marked b).map fun m => (m.2, own b m.1.1)) = (marked b).map fun m => (m.1.1, m.2, own b m.1.1) := by rw [Ride.corrupted_eq b id, List.map_map]; exact List.zip_map'
    erw [Option.elim_some, Tree.out, batch_eq rfl]; dsimp only; erw [batch_eq rfl]
    refine (PMF.bind_map ..).trans (Eq.symm ((PMF.bind_map ..).trans ((PMF.bind_bind ..).trans (congrArg _ (funext fun x => (PMF.bind_map ..).trans (Eq.symm ((ask _ (List.Subset.refl _) _ _).trans ?_)))))))
    rw [← zip]
    refine congrArg _ (funext fun y => ?_)
    have := fun s v => early_ideal (next s) n v y.2 (bs ++ [b])
    rw [List.length_append, List.map_append, List.map_append] at this
    exact this _ _
/-- **The later game gives that of 5**, where the simulator is told numbers and leaks of the colluding clients with the batch; their showings count among the asks. -/
theorem givesAtOnce {s : Service I} {limits : Limits I.Mode} {ε parts most} (zk : ZeroKnowledgeLater S s now bitCheck own limits ε) (few : ∀ m l, limits.admits m l → l.length ≤ most) (room : parts + limits.batches * most ≤ limits.parts) :
    ZeroKnowledgeBy ((atOnce S).extend (Star.same I).remembering) s (fun b => PMF.pure ((now b, (marked b).map fun m => (m.2, own b m.1.1)), bitCheck b)) { limits with parts } ε := Star.remembered fun run => by
  let root c p := early run.scheduler (run.adversary c p) run.batchCount { commitment := c, published := p } 0
  have ok c p := early_ok (P := fun b => limits.admits b.mode (b.members.map (·.1))) (fun v b m => ⟨run.fits v b m, List.length_map _ ▸ few _ _ (run.fits v b m)⟩) _ run.batchCount { commitment := c, published := p } _ _ _ (run.bounded c p)
  have near := near_map (back (I := I.later) root) (zk ⟨scheduler root, fun c p => (root c p).erase, run.batchCount, fun v b m => Tree.replay_batch _ (ok _ _).1 _ _ _ _ b m,
    fun c p => (ok c p).2.mono le_rfl ((Nat.add_le_add_left (Nat.mul_le_mul_right _ run.few) _).trans room), run.few⟩).1
  refine (congrArg₂ (statisticalDistance <| VerifiableInference.Prob ·) (Eq.symm ?_) (congrArg eventProbability (Eq.symm ?_))).trans_le near
  · exact (Extending.experiment_back s.later.world root _).trans ((Ride.assoc ..).trans (congrArg (RandomizedOracleAlgorithm.bind _) (funext fun y => early_real s _ _ _ _ [])))
  · exact (Extending.experiment_back (S.byAsk.world _ run.batchCount) root _).trans ((PMF.bind_map ..).trans (Eq.symm ((PMF.bind_map ..).trans ((PMF.bind_map ..).trans (congrArg _ (funext fun y => (early_ideal _ _ _ _ []).symm))))))
end FlashProve.Compiler.Later
