-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/YardsServe.lean: what yards side by side show: each yard's view, the roots, and at each join the bonds on the copy of the site that joined. After KL/YardRootsServe. -/
import KL.Yards
import KL.YardServe
set_option autoImplicit false
set_option linter.ambiguousOpen false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
noncomputable section
open scoped ENNReal Classical
namespace FlashProve.Compiler
open VerifiableInference Ride Counted Star Kits Keys Function
theorem Yard.turn_cases {V Report Tail : Type} [Fintype Tail] [Nonempty Tail] {Y : Yard V Report Tail} {x h σ m l o} (w : o ∈ (((Y.service x).batch σ m l).run h).support) : o.2.2.first = σ.first ∧
    ((∀ p, Y.joining (m, o.1, p) = none) ∧ o.2.2.joined = σ.joined ∨ ∃ i ν, ∃ kept ∈ ((Y.copiesOn x i false σ.first ν).run h).support, (∀ p, Y.joining (m, o.1, p) = some (i, kept.2.1.2.commitment, Y.files kept)) ∧ o.2.2.joined = σ.joined ++ [i] ∧ o.2.2.site i = some ([], kept, [])) := by
  obtain ⟨o, w', rfl⟩ := mem_map_run w; clear w
  obtain ⟨i, move⟩ | i := m <;> simp only [Yard.Ground.turn] at w'
  · split at w'; swap; · cases Proof.mem_done w'; exact ⟨rfl, .inl ⟨fun _ => rfl, rfl⟩⟩
    split at w'; swap; · cases Proof.mem_done w'; exact ⟨rfl, .inl ⟨fun _ => rfl, rfl⟩⟩
    cases move <;> (obtain ⟨_, -, rfl⟩ := mem_map_run w'; exact ⟨rfl, .inl ⟨fun _ => rfl, rfl⟩⟩)
  split at w'; swap; · cases Proof.mem_done w'; exact ⟨rfl, .inl ⟨fun _ => rfl, rfl⟩⟩
  obtain ⟨ν, -, w⟩ := mem_bind w'; obtain ⟨kept, u, rfl⟩ := mem_map_run w
  exact ⟨rfl, .inr ⟨i, ν, kept, u, fun _ => rfl, rfl, by simp⟩⟩
namespace Yards.Roots
variable {Report : Type} {n : ℕ} {V Tail : Fin n → Type} [∀ j, Fintype (Tail j)] [∀ j, Nonempty (Tail j)] {Y : ∀ j, Yard (V j) Report (Tail j)} {R : Roots Y} (s : R.Secrets) (x : ∀ j, (Y j).Secrets)
/-- The turns of one yard, without bonds. -/
def lane (j) (l : List (VerifiableInference.Shown R.face)) : List (VerifiableInference.Shown (Y j).face) := l.filterMap fun b => if e : b.1.1 = j then some (e ▸ b.1.2, b.2.1.1, b.2.2) else none
def only (v : ServiceView R.face) (j) : ServiceView (Y j).face := let who := v.batches.map (·.1.1)
  { commitment := default, published := (), batches := lane j v.batches, parts := v.parts.filterMap fun a => if who[a.1]? = some j then some ((who.take a.1).count j, a.2) else none }
/-- After these turns, this one shows the bonds on the copy of a site that joins, made from that copy and these roots, and no others. -/
def Tied (h : Hash) (made : R.Made) (μ : ∀ j, Master (Tail j)) (ahead : List (VerifiableInference.Shown R.face)) (b : VerifiableInference.Shown R.face) : Prop := ∀ e, let j := R.yardOf e
  ((lane j [b]).filterMap (Y j).joining).head?.elim (b.2.1.2 e = none) fun y => ∃ ν, ∃ kept ∈ (((Y j).copiesOn (x j) y.1 false (μ j) ν).run h).support, y.2 = (kept.2.1.2.commitment, (Y j).files kept) ∧
    if R.slot e = ((Y j).members (lane j ahead)).length then ∃ file ∈ ((tie s made e kept.2.1).run h).support, b.2.1.2 e = some file else b.2.1.2 e = none
theorem holds {adm : ∀ j, (Y j).face.Mode → List ClientRequest → Prop} {P : ∀ j, Hash → ServiceView (Y j).face → Prop} {b q p} (k : ∀ j b p, HoldsInEveryRun ((Y j).service (x j)) ⟨adm j, b, 0, p⟩ (P j)) : HoldsInEveryRun (service s x) (Limits.all adm b q p) fun h v => (∀ j, P j h (only v j)) ∧
    ∃ made ∈ ((roots s).run h).support, (v.published = fun j => (made j).2.1) ∧ ∃ μ, (∀ j, Yard.Drawn h ((Y j).model.part false) (μ j)) ∧ ∀ t u, v.batches[t]? = some u → Tied s x h made μ (v.batches.take t) u := fun run h view seen => by
  let A := Service.all (I := Yards.lane Report) fun j => (Y j).service (x j)
  let bare (v : ServiceView R.face) : ServiceView (Yards.all Y (Yards.lane Report)) := { commitment := default, published := fun _ => (default, ()), batches := v.batches.map fun b => (b.1, b.2.1.1, b.2.2), parts := v.parts }
  have same v j : (bare v).only j = only v j := by simp only [bare, ServiceView.only, only, lane, List.map_map, List.filterMap_map]; rfl
  refine (Keys.invariant (service s x) run h (fun v σ => A.Comes (fun m => adm m.1 m.2) h (bare v) σ.1 ∧ σ.2 ∈ ((roots s).run h).support ∧ (v.published = fun j => (σ.2 j).2.1) ∧ (∀ j, Yard.Drawn h ((Y j).model.part false) (σ.1.1 j).first ∧
      (σ.1.1 j).joined = (Y j).members (lane j v.batches)) ∧ ∀ t u, v.batches[t]? = some u → Tied s x h σ.2 (fun j => (σ.1.1 j).first) (v.batches.take t) u) (fun y m => by
    obtain ⟨a, u, m⟩ := mem_bind m; obtain ⟨made, w, rfl⟩ := mem_map_run m
    have := Service.Comes.start (S := A) (admits := fun m => adm m.1 m.2) u
    obtain ⟨z, u', rfl⟩ := mem_map_run u
    have each j : ∃ μ, Yard.Drawn h ((Y j).model.part false) μ ∧ z j = (default, (), ⟨μ, fun _ => none, [], fun _ => none, [], 0, fun _ => 0, []⟩) := by
      obtain ⟨_, a, e⟩ := mem_map_run (mem_each u' j); obtain ⟨μ, d, rfl⟩ := mem_map_run a; exact ⟨μ, d, e⟩
    choose μ d e using each; obtain rfl : z = _ := funext e
    exact ⟨this, w, rfl, fun j => ⟨d j, rfl⟩, nofun⟩) (fun _ _ _ _ => id) (fun v σ c ok ⟨comes, a, d, each, all⟩ y m => ?_) (fun v σ t u lt ⟨comes, a, d, each, all⟩ y m => ?_) view seen).elim
    fun σ ⟨comes, a, c, d, e⟩ => ⟨fun j => same view j ▸ comes.holds (fun b p => holds_together fun j => k j b p) j, _, a, c, _, (d · |>.1), e⟩
  swap
  · obtain ⟨z, w, rfl⟩ := mem_map_run m
    have next := comes.part (by simpa [bare] using lt) w
    have kept : z.2.1 = σ.1.1 := by
      simp only [Service.all] at w; cases e : σ.1.2[t]? <;> rw [e] at w; · rw [Proof.mem_done w]
      obtain ⟨_, u, rfl⟩ := mem_map_run w; cases Proof.mem_done u; exact update_eq_self ..
    exact ⟨next, a, d, kept ▸ each, kept ▸ all⟩
  obtain ⟨z, w, m⟩ := mem_bind m; obtain ⟨f, u, rfl⟩ := mem_map_run m
  have next := Service.Comes.batch (S := A) (σ := σ.1) (⟨c.mode, c.members⟩ : VerifiableInference.Batch (Yards.all Y (Yards.lane Report)).Mode) comes ok w
  obtain ⟨⟨j, mode⟩, members⟩ := c
  obtain ⟨o, w', rfl⟩ := mem_map_run w
  obtain ⟨first, turn⟩ := Yard.turn_cases w'
  let own := (members.zipIdx.filter (·.1.2)).map fun u => (u.1.1, o.2.1 u.2); let b : VerifiableInference.Shown R.face := (⟨j, mode⟩, (o.1, f), own)
  have one i : lane i [b] = if e : j = i then [e ▸ (mode, o.1, own)] else [] := by by_cases e : j = i; exacts [by subst e; simp [lane, b], by simp [lane, b, e]]
  have more i : lane i (v.batches ++ [b]) = lane i v.batches ++ lane i [b] := List.filterMap_append
  have firsts : (fun i => (update σ.1.1 j o.2.2 i).first) = fun i => (σ.1.1 i).first := funext fun i => by by_cases e : i = j; exacts [by subst e; rw [update_self, first], by rw [update_of_ne e]]
  refine ⟨by convert next using 1; exact congrArg (fun l => ({ bare v with batches := l } : ServiceView (Yards.all Y (Yards.lane Report)))) List.map_append, a, d, fun i => ⟨(congrFun firsts i).symm ▸ (each i).1, ?_⟩, fun t u' e => ?_⟩
  · show (update σ.1.1 j o.2.2 i).joined = (Y i).members (lane i (v.batches ++ [b]))
    rw [more, one, Yard.members, List.filterMap_append, ← Yard.members, ← (each i).2]
    by_cases e : j = i; swap; · rw [update_of_ne (Ne.symm e), dif_neg e]; exact (List.append_nil _).symm
    subst e; rw [update_self, dif_pos rfl]
    obtain ⟨p, q⟩ | ⟨_, _, _, _, p, q, -⟩ := turn <;> simp [p, q]
  show Tied s x h σ.2 (fun i => (update σ.1.1 j o.2.2 i).first) ((v.batches ++ [b]).take t) u'
  rw [firsts]
  rcases Nat.lt_or_ge t v.batches.length with lt | ge
  · rw [List.take_append_of_le_length lt.le]; exact all t u' ((List.getElem?_append_left lt).symm.trans e)
  obtain rfl : t = v.batches.length := by have := (List.getElem?_eq_some_iff.1 e).1; simp at this; omega
  cases List.getElem?_concat_length.symm.trans e
  rw [List.take_left' rfl]; intro i
  have made := mem_each u i; dsimp only [id] at made ⊢
  rw [show lane _ [_] = _ from one _, ← (each _).2]
  have none {l : List (Y (R.yardOf i)).Site} {β} {g : _ → Option β} : (if l.length = R.slot i then l[R.slot i]?.bind g else none) = none := by split; exacts [by rw [List.getElem?_eq_none (by omega)]; rfl, rfl]
  by_cases e : j = R.yardOf i; swap
  · rw [dif_neg e]; rw [update_of_ne (Ne.symm e), none] at made; exact Proof.mem_done made
  subst e; rw [dif_pos rfl]; rw [update_self] at made
  obtain ⟨p, q⟩ | ⟨site, ν, kept, w, p, q, r⟩ := turn
  · rw [List.filterMap_cons_none (p _)]; rw [q, none] at made; exact Proof.mem_done made
  rw [List.filterMap_cons_some (p _)]
  refine ⟨ν, kept, w, rfl, ?_⟩
  split <;> rename_i n
  · rw [if_pos n.symm, q, n, List.getElem?_concat_length, Option.bind_some, r] at made; obtain ⟨file, a, b⟩ := mem_map_run made; exact ⟨file, a, b⟩
  rw [if_neg (Ne.symm n)] at made; exact Proof.mem_done made
end Yards.Roots
end FlashProve.Compiler
