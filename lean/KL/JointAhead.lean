-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/JointAhead.lean: a party that calls some batches first, and passes all turns on. -/
import KL.Joint
set_option autoImplicit false
set_option linter.ambiguousOpen false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
noncomputable section
open scoped ENNReal Classical
namespace FlashProve.Compiler.Joint
open VerifiableInference Ride Star Kits Function Posting Extending
local notation "RA" => RandomizedOracleAlgorithm
local notation "Batch" => VerifiableInference.Batch
section
variable {I : Interface} {M P ι Out : Type} [DecidableEq ι] (f : ι → I.Mode)
def ahead (c : Star.Layer I) : List ι → (ι → I.BatchFile) → c.State → RA ((ι → I.BatchFile) × c.State)
  | [], v, σ => .done (v, σ)
  | e :: l, v, σ => (c.batch σ ⟨f e, []⟩).bind fun y => ahead c l (update v e y.1.2.1) y.2
def firsts (rest : (ι → I.BatchFile) → Posting.Tree I Out) : List ι → (ι → I.BatchFile) → Posting.Tree I Out
  | [], v => rest v
  | e :: l, v => .nextBatch (rest v).first ⟨f e, []⟩ fun z => firsts rest l (update v e z.2.1)
variable {f} {rest : (ι → I.BatchFile) → Posting.Tree I Out} {c : Star.Layer I}
theorem firsts_out (a k) : ∀ l v σ, (firsts f rest l v).out (c.world a) (k + l.length) σ = (ahead f c l v σ).bind fun z => (rest z.1).out (c.world a) k z.2
  | [], _, _ => rfl
  | _ :: l, _, _ => Eq.symm ((Ride.assoc ..).trans (congrArg _ (funext fun _ => (firsts_out a k l ..).symm)))
theorem firsts_ok {ok q p} (fit : ∀ e, ok ⟨f e, []⟩) : ∀ l v s, (∀ v, (rest v).Batches ok ∧ (rest v).erase.Bounded q p (s + List.length l)) → (firsts f rest l v).Batches ok ∧ (firsts f rest l v).erase.Bounded q p s
  | [], v, _, u => u v
  | _ :: l, _, s, u => have ih v := firsts_ok fit l v (s + 1) (Nat.add_right_comm s _ 1 ▸ u); ⟨⟨fit _, fun _ => (ih _).1⟩, fun _ => (ih _).2⟩
theorem ahead_keeps {h} {R : List ι → (ι → I.BatchFile) → c.State → Prop} {Q : List ι → Prop} (up : ∀ a b, Q (a ++ b) → Q a) (step : ∀ l v σ e, Q (l ++ [e]) → R l v σ → ∀ y ∈ ((c.batch σ ⟨f e, []⟩).run h).support, R (l ++ [e]) (update v e y.1.2.1) y.2) :
    ∀ l l₀ v σ, Q (l₀ ++ l) → R l₀ v σ → ∀ z ∈ ((ahead f c l v σ).run h).support, R (l₀ ++ l) z.1 z.2
  | [], _, _, _, _, r, _, m => by cases (PMF.mem_support_pure_iff ..).1 m; rwa [List.append_nil]
  | e :: l, l₀, _, _, d, r, z, m => by
    obtain ⟨y, u, m⟩ := mem_bind m
    rw [List.append_cons] at d ⊢
    exact ahead_keeps up step l _ _ _ d (step _ _ _ e (up _ _ d) r y u) z m
variable (f c) (w : Wrap I M P) (l : List ι) (v : ι → I.BatchFile) (start : I.Published → (ι → I.BatchFile) → RA (P × w.State))
def behind (a : RA (Commitment × I.Published × c.State)) : World RA w.face := (w.on c).world (a.bind fun s => (ahead f c l v s.2.2).bind fun z => ((start s.2.1 z.1).withValues (c.laid z.2)).bind fun y => .done (s.1, y.1, y.2, z.2))
variable {f c w l v start}
/-- As Wrap.near. -/
theorem behind_near {seen : w.State → ℕ → ℕ} (more : ∀ σ m s, seen (w.next σ m) (s + 1) = seen σ s + (w.pass σ m).isLeft.toNat) (low : ∀ σ s, ∀ j < s, ∀ i ∈ w.place σ j, i < seen σ s)
    {c' : Star.Layer I} {a a' b q p cost ε} {admits : I.Mode → List ClientRequest → Prop} {admits'} (near : (c.world a).Near (c'.world a') ⟨admits, b + l.length, q + cost, p⟩ ε) (few : ∀ y z, (start y z).QueryBound cost)
    (zero : ∀ σ, seen σ 0 = 0 + l.length) (fits : (∀ e, admits (f e) []) ∧ ∀ σ m m' r, w.pass σ m = .inl m' → admits' m r → admits m' r) : Below (behind f c w l v start a) (behind f c' w l v start a') ⟨admits', b, q, p⟩ ε := fun run E => by
  let rest x y z := lift (start y z) fun r => w.tree run.scheduler (run.adversary x r.1) run.batchCount { commitment := x, published := r.1 } r.2
  have out (c : Star.Layer I) a : (a.bind fun s => (firsts f (rest s.1 s.2.1) l v).out (c.world a) (run.batchCount + l.length) s.2.2) = (behind f c w l v start a).experiment run.scheduler run.adversary run.batchCount :=
    (congrArg _ (funext fun s => (firsts_out ..).trans (Eq.symm ((Ride.assoc ..).trans (congrArg _ (funext fun z => (Ride.assoc ..).trans (Eq.symm ((lift_out ..).trans (congrArg _ (funext fun r => w.tree_out c _ a _ _ _ _ _ _ _ le_rfl)))))))))).trans (Ride.assoc ..).symm
  rw [← out, ← out]
  refine tree_near near (fun x y => firsts f (rest x y) l v) (Nat.add_le_add_right run.few _) (fun x y => firsts_ok fits.1 _ _ _ fun z => ?_) E
  have u r v σ := zero σ ▸ Wrap.tree_ok more low (ok := fun b : Batch I.Mode => admits b.mode (b.members.map Prod.fst)) (fun v b m σ _ e => fits.2 _ _ _ _ e (run.fits v b m)) _ run.batchCount v σ _ _ _ (run.bounded x r)
  exact ⟨lift_batches (fun _ => (u ..).1) _, lift_bounded (fun _ => (u ..).2) _ _ (few ..)⟩
end
variable {I : Interface} {n : ℕ} {M M' : Fin n → Type} {X A B D D' : Type} (g : ∀ i, M i → M' i) (x : X) (old : List (Fin n))
/-- It lays answers, renames modes and counts turns behind the old ones. -/
def passing : Wrap (I.all M') (Σ i, M i) ((I.all M).Published × X) := ⟨Entries, none, fun _ p _ => .done ((p, x), []), id, fun σ y => σ.lookup y, fun _ m => .inl ⟨m.1, g _ m.2⟩, fun σ _ => σ, fun _ t => some (t + old.length)⟩
theorem later (who : List (Fin n)) (t) : (old ++ who)[t + old.length]? = who[t]? ∧ ∀ i, ((old ++ who).take (t + old.length)).count i = (who.take t).count i + old.count i := by
  refine ⟨by simp [List.getElem?_append_right], fun i => ?_⟩
  rw [List.take_append, List.take_of_length_le (by simp), List.count_append, Nat.add_sub_cancel, Nat.add_comm]
variable {h : Hash} {ok} {d : RA D} {d' : RA D'}
theorem shifted {s : ∀ i, Service (I.moded (M i))} {s' : ∀ i, Service (I.moded (M' i))} {R : ∀ i, (s i).State → (s' i).State → Prop}
    (batch : ∀ i σ σ' m r, R i σ σ' → Lift (((s i).batch σ m r).run h) (((s' i).batch σ' (g i m) r).run h) (fun c y y' => y.1 = y'.1 ∧ y.2.1 = y'.2.1 ∧ R i y.2.2 y'.2.2 ∧ c = 0) 0)
    (part : ∀ i σ σ' t a, R i σ σ' → Lift (((s i).part σ t a).run h) (((s' i).part σ' (t + old.count i) a).run h) (fun c y y' => y.1 = y'.1 ∧ R i y.2 y'.2 ∧ c = 0) 0) {a a' u u'} :
    Along (((laid (plainly (together d s a)) X).world u).at h) ((((passing g x old).on (plainly (together d' s' a'))).world u').at h) ok
      fun _ _ c v v' => ∃ es σ σ' who, v = (es, σ, who) ∧ v' = (es, σ', old ++ who) ∧ (∀ i, R i (σ i) (σ' i)) ∧ c = 0 := by
  refine ⟨fun _ => rfl, ?_, ?_, ?_⟩
  · rintro _ _ _ _ _ y ⟨es, σ, σ', who, rfl, rfl, r, rfl⟩
    simp only [World.at, Layer.world, run_ask]
    exact .pure ⟨rfl, _, _, _, _, rfl, rfl, r, rfl⟩
  · rintro _ _ _ _ _ y - ⟨es, σ, σ', who, rfl, rfl, r, rfl⟩
    simp only [World.at, Layer.world, topped, Wrap.on, passing, Sum.elim_inl, plainly, Kits.together, Service.world, Service.all, bind, pure, Ride.run_map, PMF.map_comp]
    refine (batch _ _ _ _ _ (r _)).bind ?_
    rintro _ ⟨_, _, _⟩ ⟨_, _, _⟩ ⟨p, q, k, rfl⟩; cases q; cases p
    exact .pure ⟨rfl, _, _, _, _, rfl, congrArg (es, _, ·) (List.append_assoc ..), keep₂ r k, rfl⟩
  rintro _ _ _ _ _ t y ⟨es, σ, σ', who, rfl, rfl, r, rfl⟩
  simp only [World.at, Layer.world, topped, Wrap.on, passing, Option.elim_some, plainly, Kits.together, Service.all, later]
  generalize who[t]? = o
  obtain _ | i := o; · exact .pure ⟨rfl, _, _, _, _, rfl, rfl, r, rfl⟩
  simp only [Option.elim, Ride.run_map, PMF.map_comp]
  refine (part _ _ _ _ _ (r _)).bind ?_
  rintro _ ⟨_, _⟩ ⟨_, _⟩ ⟨rfl, k, rfl⟩
  exact .pure ⟨rfl, _, _, _, _, rfl, rfl, keep₂ r k, rfl⟩
theorem shifted' {s : ∀ i, Program (I.moded (M i)) A B} {s' : ∀ i, Program (I.moded (M' i)) A B} {R : ∀ i, (s' i).State → (s i).State → Prop} {told : ∀ i, Batch (M i) → A × B} {told' : ∀ i, Batch (M' i) → A × B}
    (same : ∀ i m l, told' i ⟨g i m, l⟩ = told i ⟨m, l⟩) (lays : ∀ i σ' σ, R i σ' σ → (s' i).laid σ' = (s i).laid σ)
    (batch : ∀ i σ' σ m r a, R i σ' σ → Lift (((s' i).batch σ' (g i m) r a).run h) (((s i).batch σ m r a).run h) (fun c y y' => y.1 = y'.1 ∧ y.2.1 = y'.2.1 ∧ R i y.2.2 y'.2.2 ∧ c = 0) 0)
    (part : ∀ i σ' σ t a b, R i σ' σ → Lift (((s' i).part σ' (t + old.count i) a b).run h) (((s i).part σ t a b).run h) (fun c y y' => y.1 = y'.1 ∧ R i y.2 y'.2 ∧ c = 0) 0) {a a' u u'} :
    Along ((((passing g x old).on ((programs d' s' a').layer (leakOfAll told'))).world u').at h) (((laid ((programs d s a).layer (leakOfAll told)) X).world u).at h) ok
      fun _ _ c v' v => ∃ es σ σ' who l₀ l, v = (es, (σ, who), l) ∧ v' = (es, (σ', old ++ who), l₀ ++ l) ∧ l₀.length = old.length ∧ (∀ i, R i (σ' i) (σ i)) ∧ c = 0 := by
  refine ⟨fun _ => rfl, ?_, ?_, ?_⟩
  · rintro _ _ _ _ _ y ⟨es, σ, σ', who, l₀, l, rfl, rfl, e, r, rfl⟩
    simp only [World.at, Layer.world, run_ask]
    exact .pure ⟨congrArg (fun v => (Option.or _ (firstOf v y)).getD _) (funext fun i => lays i _ _ (r i)), _, _, _, _, _, _, rfl, rfl, e, r, rfl⟩
  · rintro _ _ _ _ _ y - ⟨es, σ, σ', who, l₀, l, rfl, rfl, e, r, rfl⟩
    simp only [World.at, Layer.world, topped, Wrap.on, passing, Sum.elim_inl, Kits.programs, Program.layer, Program.all, leakOfAll, same, Ride.run_map, PMF.map_comp]
    refine (batch _ _ _ _ _ _ (r _)).bind ?_
    rintro _ ⟨_, _, _⟩ ⟨_, _, _⟩ ⟨p, q, k, rfl⟩; cases q; cases p
    exact .pure ⟨rfl, _, _, _, _, _, _, rfl, congrArg₂ (fun u v => (es, (_, u), v)) (List.append_assoc ..) (List.append_assoc ..), e, keep₂ r k, rfl⟩
  rintro _ _ _ _ _ t y ⟨es, σ, σ', who, l₀, l, rfl, rfl, e, r, rfl⟩
  simp only [World.at, Layer.world, topped, Wrap.on, passing, Option.elim_some, Kits.programs, Program.layer, Program.all, later, show (l₀ ++ l)[t + old.length]? = l[t]? by simp [← e, List.getElem?_append_right]]
  generalize who[t]? = o, l[t]? = o'
  obtain _ | b := o'; · exact .pure ⟨rfl, _, _, _, _, _, _, rfl, rfl, e, r, rfl⟩
  obtain _ | i := o; · exact .pure ⟨rfl, _, _, _, _, _, _, rfl, rfl, e, r, rfl⟩
  simp only [Option.elim, Ride.run_map, PMF.map_comp]
  refine (part _ _ _ _ _ _ (r _)).bind ?_
  rintro _ ⟨_, _⟩ ⟨_, _⟩ ⟨rfl, k, rfl⟩
  exact .pure ⟨rfl, _, _, _, _, _, _, rfl, rfl, e, keep₂ r k, rfl⟩
end FlashProve.Compiler.Joint
