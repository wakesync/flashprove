-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/YardRootsServe.lean: what the service with roots shows: the yard's view, the roots, and at each join the bonds on the copy of the site that joined. -/
import KL.YardRoots
import KL.YardServe
set_option autoImplicit false
set_option linter.ambiguousOpen false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
noncomputable section
open scoped ENNReal Classical
namespace FlashProve.Compiler.Yard.Roots
open VerifiableInference Ride Counted Star Kits Keys Function
variable {V Report Tail : Type} {Y : Yard V Report Tail} {R : Y.Roots} (s : R.Secrets) (x : Y.Secrets)
def plain (b : VerifiableInference.Shown R.face) : VerifiableInference.Shown Y.face := (b.1, b.2.1.1, b.2.2)
/-- The view without roots, bonds, queries and draws. -/
def bare (v : ServiceView R.face) : ServiceView Y.face := { commitment := v.commitment, published := (), batches := v.batches.map plain, parts := v.parts }
variable [Fintype Tail] [Nonempty Tail]
/-- After so many joins, this turn shows the bonds on the copy of a site that joins, made from that copy and these roots, and no others. -/
def Tied (h : Hash) (made : R.Made) (μ : Master Tail) (ahead : ℕ) (b : VerifiableInference.Shown R.face) : Prop := (Y.joining (plain b)).elim (b.2.1.2 = fun _ => none) fun y =>
  ∃ ν, ∃ kept ∈ ((Y.copiesOn x y.1 false μ ν).run h).support, y.2 = (kept.2.1.2.commitment, Y.files kept) ∧ ∀ e, if R.slot e = ahead then ∃ file ∈ ((tie s made kept.2.1 e).run h).support, b.2.1.2 e = some file else b.2.1.2 e = none
theorem holds {adm P b q p} (k : ∀ b p, HoldsInEveryRun (Y.service x) ⟨adm, b, 0, p⟩ P) : HoldsInEveryRun (service s x) ⟨adm, b, q, p⟩ fun h v => P h (bare v) ∧
    ∃ made ∈ ((roots s).run h).support, (v.published = fun j => (made j).2.1) ∧ ∃ μ, Drawn h (Y.model.part false) μ ∧ ∀ t u, v.batches[t]? = some u → Tied s x h made μ (Y.members ((bare v).batches.take t)).length u := fun run h view seen => by
  refine (Keys.invariant (service s x) run h (fun v σ => (Y.service x).Comes adm h (bare v) σ.1 ∧ σ.2 ∈ ((roots s).run h).support ∧ (v.published = fun j => (σ.2 j).2.1) ∧ Drawn h (Y.model.part false) σ.1.first ∧
      σ.1.joined = Y.members (bare v).batches ∧ ∀ t u, v.batches[t]? = some u → Tied s x h σ.2 σ.1.first (Y.members ((bare v).batches.take t)).length u) (fun y m => by
    obtain ⟨a, u, m⟩ := mem_bind m; obtain ⟨made, w, rfl⟩ := mem_map_run m
    have := Service.Comes.start (admits := adm) u
    obtain ⟨_, u', rfl⟩ := mem_map_run u; obtain ⟨μ, z, rfl⟩ := mem_map_run u'
    exact ⟨this, w, rfl, z, rfl, nofun⟩) (fun _ _ _ _ => id) (fun v σ c ok ⟨comes, a, d, drawn, joined, all⟩ y m => ?_) (fun v σ t u lt ⟨comes, a, d, drawn, joined, all⟩ y m => by
    obtain ⟨z, w, rfl⟩ := mem_map_run m
    have := comes.part (by simpa [bare] using lt) w
    cases Proof.mem_done w; exact ⟨this, a, d, drawn, joined, all⟩) view seen).elim fun σ ⟨comes, a, c, d, _, e⟩ => ⟨comes.holds k, _, a, c, _, d, e⟩
  obtain ⟨z, w, m⟩ := mem_bind m; obtain ⟨f, u, rfl⟩ := mem_map_run m
  have next := Service.Comes.batch (S := Y.service x) (σ := σ.1) (⟨c.mode, c.members⟩ : VerifiableInference.Batch Y.face.Mode) comes ok w
  obtain ⟨o, w', rfl⟩ := mem_map_run w; clear w; rename' w' => w
  have step : (o.2.2.1.first = σ.1.first ∧ ∀ l, o.2.2.1.joined = σ.1.joined ++ Y.members [(c.mode, o.1, l)]) ∧ ∀ l, Tied s x h σ.2 σ.1.first σ.1.joined.length (c.mode, (o.1, f), l) := by
    have same (p : o.2.2.1.first = σ.1.first) (q : o.2.2.1.joined = σ.1.joined) (n : ∀ l, Y.joining (c.mode, o.1, l) = none) : (o.2.2.1.first = σ.1.first ∧ ∀ l, o.2.2.1.joined = σ.1.joined ++ Y.members [(c.mode, o.1, l)]) ∧ ∀ l, Tied s x h σ.2 σ.1.first σ.1.joined.length (c.mode, (o.1, f), l) := by
      simp only [after, q, List.getElem?_eq_none le_rfl, Option.bind_none, Option.elim] at u
      exact ⟨⟨p, fun l => by simp [members, n, q]⟩, fun l => by rw [Tied, plain, n]; exact Proof.mem_done u⟩
    obtain ⟨⟨i, move⟩ | i, members⟩ := c <;> simp only [Ground.turn] at w
    · split at w; swap; · cases Proof.mem_done w; exact same rfl rfl fun _ => rfl
      split at w; swap; · cases Proof.mem_done w; exact same rfl rfl fun _ => rfl
      cases move <;> (obtain ⟨_, -, rfl⟩ := mem_map_run w; exact same rfl rfl fun _ => rfl)
    split at w; swap; · cases Proof.mem_done w; exact same rfl rfl fun _ => rfl
    obtain ⟨ν, -, w⟩ := mem_bind w; obtain ⟨kept, w', rfl⟩ := mem_map_run w
    simp only [after, List.getElem?_concat_length, Option.bind_some, update_self, Option.map_some, Option.elim] at u
    refine ⟨⟨rfl, fun _ => rfl⟩, fun _ => ⟨ν, kept, w', rfl, fun e => ?_⟩⟩
    have := mem_each u e; split <;> rename_i n
    · rw [if_pos n] at this; obtain ⟨file, a, b⟩ := mem_map_run this; exact ⟨file, a, b⟩
    · rw [if_neg n] at this; exact Proof.mem_done this
  have more : (bare { v with batches := v.batches ++ [(c.mode, (o.1, f), (c.members.zipIdx.filter (·.1.2)).map fun u => (u.1.1, o.2.1 u.2))] }).batches = (bare v).batches ++ [(c.mode, o.1, (c.members.zipIdx.filter (·.1.2)).map fun u => (u.1.1, o.2.1 u.2))] := List.map_append
  refine ⟨by convert next using 1; exact congrArg (fun l => ({ bare v with batches := l } : ServiceView Y.face)) more, a, d, step.1.1 ▸ drawn, (step.1.2 _).trans (by rw [more, joined]; exact List.filterMap_append.symm), fun t b e => ?_⟩
  have long : (bare v).batches.length = v.batches.length := List.length_map _
  rw [more, step.1.1]
  rcases Nat.lt_or_ge t v.batches.length with lt | ge
  · rw [List.take_append_of_le_length (long ▸ lt.le)]; exact all t b ((List.getElem?_append_left lt).symm.trans e)
  obtain rfl : t = v.batches.length := by have := (List.getElem?_eq_some_iff.1 e).1; simp at this; omega
  cases List.getElem?_concat_length.symm.trans e
  rw [List.take_left' long, ← joined]; exact step.2 _
end FlashProve.Compiler.Yard.Roots
