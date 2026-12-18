-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalOnceOneIndex.lean: a frame names one index, so groups, joint services and courts that klv keeps and seals have the form that the statements under roots ask. -/
import KL.FinalOnceSetsRun
import KL.FinalTwinOnce
import KL.FinalStarOnce
import KL.FinalOnceCourt
namespace KL.Final
open KL.Klv KL.Main KL.Bridge HashCore.F128 FlashProve FlashProve.Compiler VerifiableInference
open Quick.Run (L)
/-- The bytes that name a one-time program's index, and the files that it reads. -/
def onceNaming (half : Half) : List Bytes := onceBytes half :: (onceData half).map L
namespace Once.Proof
structure Speaks (S : System p128) (h : Half) : Prop where
  accepts : S.accepts
  same : h.part = S.once ∧ h.ties.1 = S.offline false ∧ S.onceData = h.data.leaves h.part
  points : S.pt = Word.point
theorem oneIndex {S S' h h'} (a : Speaks S h) (b : Speaks S' h') (tied : onceTied h ∧ onceTied h') (F : S.FormedOnce ∧ S'.FormedOnce) (has : S.once.near.isSome ∧ S'.once.near.isSome) (e : h.indexFrame = h'.indexFrame)
    (noCollision : Set.InjOn hexDigest {x | x ∈ onceNaming h ∨ x ∈ onceNaming h'}) : S.OneIndex S' := by
  have k := once_same ⟨a.accepts, b.accepts⟩ F ⟨a.same.1, b.same.1⟩ ⟨a.same.2.1, b.same.2.1⟩ ⟨a.same.2.2, b.same.2.2⟩
    (once_bytes tied.1 tied.2 ⟨a.same.1 ▸ has.1, b.same.1 ▸ has.2⟩ e (noCollision (.inl (.head _)) (.inr (.head _)))) fun e => by
      have plain l : digests l = l.map fun a => L (Hash.blake false a) := by simp only [digests, List.map_map, Function.comp_def, Task.spawn]
      rw [plain, plain] at e
      refine List.ext_getElem (by simpa using congrArg List.length e) fun n u v => Quick.Run.L_inj (noCollision (.inl (.tail _ (List.mem_map_of_mem (List.getElem_mem u)))) (.inr (.tail _ (List.mem_map_of_mem (List.getElem_mem v)))) ?_)
      have := congrArg (·[n]?) e
      simp only [List.getElem?_map, List.getElem?_eq_getElem u, List.getElem?_eq_getElem v, Option.map_some, Option.some.injEq] at this
      rw [hexDigest, hexDigest, Quick.Run.toByteArray_L, Quick.Run.toByteArray_L, this]
  exact ⟨k.2.1, k.2.2, a.points.trans b.points.symm⟩
theorem setupSpeaks (s : Setup) (g) : Speaks (Guarded.stack s.kernel g) (bif g then s.schedules.guard else s.schedules.model) ∧ s.onceFrame g = (bif g then s.schedules.guard else s.schedules.model).indexFrame := by
  have k := Guarded.sides (Final.Proof.checked s.accepted).1.passes
  obtain ⟨⟨_, _, _ | _⟩, _, _⟩ := s <;> cases g <;> first | exact ⟨⟨k.1, ⟨rfl, rfl, rfl⟩, rfl⟩, rfl⟩ | exact ⟨⟨k.2, ⟨rfl, rfl, rfl⟩, rfl⟩, rfl⟩
theorem judgeSpeaks (j : Judge) (g) : Speaks (Guarded.stack j.kernel g) (bif g then j.schedules.guard else j.schedules.model) ∧ j.onceFrame g = (bif g then j.schedules.guard else j.schedules.model).indexFrame := by
  have k := Guarded.sides (Says.Judging.checked j.accepted).1.passes
  cases g; exacts [⟨⟨k.1, ⟨rfl, rfl, rfl⟩, rfl⟩, rfl⟩, ⟨⟨k.2, ⟨rfl, rfl, rfl⟩, rfl⟩, rfl⟩]
end Once.Proof
/-- **A frame names one index**, short of a collision. -/
theorem Once.frameNamesOneIndex {setup other : Setup} (named : indexTied setup.schedules ∧ indexTied other.schedules) (formed : setup.FormedOnce ∧ other.FormedOnce) (noCollision : Set.InjOn hexDigest {x | x ∈ setup.onceDigested ∨ x ∈ other.onceDigested}) : PublicFiles.OneIndex setup other := fun g g' has has' e => by
  have among (s : Setup) g x (m : x ∈ onceNaming (bif g then s.schedules.guard else s.schedules.model)) : x ∈ s.onceDigested := .tail _ (List.mem_flatMap.2 ⟨_, by cases g <;> simp, m⟩)
  exact Proof.oneIndex (Proof.setupSpeaks setup g).1 (Proof.setupSpeaks other g').1 ⟨by have := tied_once named.1 g; cases g <;> exact this, by have := tied_once named.2 g'; cases g' <;> exact this⟩ ⟨formed.1.2.1.1 _ has, formed.2.2.1.1 _ has'⟩ ⟨by cases g <;> exact has, by cases g' <;> exact has'⟩
    ((Proof.setupSpeaks setup g).2.symm.trans (e.trans (Proof.setupSpeaks other g').2)) (noCollision.mono fun _ m => m.imp (among _ _ _) (among _ _ _))
/-- **So behind klv keep and klv seal on each room** a group has the form of Group.servesBesideRootsOnce. -/
theorem Group.formedOnce {G : Group} (kept : ∀ kit, Sets.Kept fun _ : Fin 1 => G.sets kit) (sealed : ∀ kit room, ∃ build, ((G.sets kit).setup room).SealedAllAs build)
    (noCollision : Set.InjOn hexDigest {x | ∃ kit room, x ∈ ((G.sets kit).setup room).onceDigested}) : (∀ kit, (G.sets kit).FormedOnce) ∧ ∀ kit other, PublicFiles.OneIndex ((G.sets kit).setup 0) ((G.sets other).setup 0) :=
  have each kit : (G.sets kit).FormedOnce := (Sets.Kept.formedOnce (kept kit) (fun _ _ => rfl) (noCollision.mono fun _ ⟨_, room, m⟩ => by exact ⟨kit, room, m⟩) fun _ => sealed kit).2.1 0
  ⟨each, fun kit other => Once.frameNamesOneIndex ⟨(kept kit).named 0 0, (kept other).named 0 0⟩ ⟨((each kit).2 0).1, ((each other).2 0).1⟩ (noCollision.mono fun _ m => m.elim (fun u => by exact ⟨kit, 0, u⟩) fun u => by exact ⟨other, 0, u⟩)⟩
/-- **Setups and rings** have the form if each member has it. -/
theorem Once.formedUnderRoots : (∀ J : Joint, (∀ i, indexTied (J.setup i).schedules) → (∀ i, (J.setup i).FormedOnce) → Set.InjOn hexDigest {x | ∃ i, x ∈ (J.setup i).onceDigested} → J.FormedOnce) ∧
    ∀ J : Ring, (∀ i, indexTied ((J.site i).rooms.setup 0).schedules) → (∀ i, (J.site i).rooms.FormedOnce) → Set.InjOn hexDigest {x | ∃ i, x ∈ ((J.site i).rooms.setup 0).onceDigested} → J.FormedOnce :=
  ⟨fun _ named each no => ⟨each, fun i j => frameNamesOneIndex ⟨named i, named j⟩ ⟨each i, each j⟩ (no.mono fun _ m => m.elim (fun u => by exact ⟨i, u⟩) fun u => by exact ⟨j, u⟩)⟩,
    fun _ named each no => ⟨each, fun i j => frameNamesOneIndex ⟨named i, named j⟩ ⟨((each i).2 0).1, ((each j).2 0).1⟩ (no.mono fun _ m => m.elim (fun u => by exact ⟨i, u⟩) fun u => by exact ⟨j, u⟩)⟩⟩
/-- The half of the files that holds a one-time program. -/
def Court.half (J : Court) : J.Program → Half := Sum.elim (fun y => let T := ((J.ring.site y.1).rooms.setup 0).schedules; bif y.2 then T.guard else T.model)
  fun y => let T := (J.judge y.1).schedules; bif y.2 then T.guard else T.model
/-- **So does a court.** -/
theorem Court.formedOnce {J : Court} (named : ∀ y, onceTied (J.half y)) (kits : ∀ i, (J.ring.site i).rooms.FormedOnce) (judges : ∀ j, (J.judge j).FormedOnce)
    (noCollision : Set.InjOn hexDigest {x | ∃ y, x ∈ onceNaming (J.half y)}) : J.FormedOnce := by
  have each : ∀ y, J.indexes.has y → let S := J.indexes.system y; (Once.Proof.Speaks S (J.half y) ∧ J.indexes.frame y = (J.half y).indexFrame) ∧ S.FormedOnce ∧ S.once.near.isSome := by
    rintro (⟨i, g⟩ | ⟨j, g⟩) has
    exacts [⟨Once.Proof.setupSpeaks _ g, ((kits i).2 0).1.2.1.1 g (by cases g <;> exact has), has⟩, ⟨Once.Proof.judgeSpeaks _ g, (judges j).2.1.1 g (by cases g <;> exact has), has⟩]
  exact ⟨⟨kits, judges⟩, fun y z a b e => have u := each y a; have v := each z b
    Once.Proof.oneIndex u.1.1 v.1.1 ⟨named _, named _⟩ ⟨u.2.1, v.2.1⟩ ⟨u.2.2, v.2.2⟩ (u.1.2.symm.trans (e.trans v.1.2)) (noCollision.mono fun _ m => m.elim (fun u => by exact ⟨y, u⟩) fun u => by exact ⟨z, u⟩)⟩
/-- **klr beside and klr copy** say yes only if on each side all kits have an index or none has: the premise of Sets.Kept.formedOnce. -/
theorem Sets.indexedAlike_ofLines {last : ℕ} {kinds : Fin (last + 1) → ℕ → Bool} {sets : ∀ kit, Rooms (kinds kit)} {plans : Fin (last + 1) → Option Scrolls} {first : Fin (last + 1) → Bool} {lines : Fin (last + 1) → Klp.Rooms.Line} (lined : ∀ kit, ((sets kit).setup 0).Lined (plans kit) (first kit) (lines kit))
    (yes : Klp.Rooms.indexedAlike (List.ofFn lines)) (kit guard) : ((sets kit).setup 0).kernel.hasIndex guard = ((sets 0).setup 0).kernel.hasIndex guard := by
  have one (s : Setup) g : s.kernel.hasIndex g = (bif g then s.schedules.guard else s.schedules.model).part.near.isSome := by obtain ⟨⟨_, _, _ | _⟩, _, _⟩ := s <;> cases g <;> rfl
  have line i := let ⟨_, _, _, _, a, b⟩ := lined i; Klp.Rooms.room_indexed _ _ _ _ _ _ _ _ _ a.read b
  have k := of_decide_eq_true yes _ (List.mem_ofFn.2 ⟨kit, rfl⟩) _ (List.mem_ofFn.2 ⟨0, rfl⟩)
  rw [one, one]; cases guard; exacts [(line kit).1.symm.trans (k.1.trans (line 0).1), (line kit).2.symm.trans (k.2.trans (line 0).2)]
end KL.Final
