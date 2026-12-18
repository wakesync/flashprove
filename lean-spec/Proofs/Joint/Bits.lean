-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Bits.AtOnce
import Proofs.Bits.Late
import Proofs.Bits.Lifts
import Proofs.Bits.Serves
import Proofs.Joint.Below
import Proofs.Sites.Below

/-! Serving with bits at several services, from serving where an ask gets the openings of all slots. -/

set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped ENNReal Classical
namespace Proofs.Bits
open Statements

theorem kept_at {α β κ : Type} [DecidableEq κ] (tag : α → κ) (x : κ) (keep : α → Option β) : ∀ (l : List α), (∀ a ∈ l, (keep a).isSome ↔ tag a = x) → ∀ (j : ℕ) b, (l.filterMap keep)[j]? = some b →
    ∃ t a, l[t]? = some a ∧ keep a = some b ∧ (l.map tag)[t]? = some x ∧ ((l.map tag).take t).count x = j
  | [], _, _, _, e => nomatch e
  | a :: l, h, j, b, e => by
    have ih := kept_at tag x keep l fun a m => h a (.tail _ m)
    have a₀ := h a (.head _)
    cases c : keep a with
    | none =>
      obtain ⟨t, y, u, v, w, z⟩ := ih j b (by simpa [c] using e)
      exact ⟨t + 1, y, u, v, w, by simp [c] at a₀; simpa [List.count_cons, a₀] using z⟩
    | some y =>
      simp [c] at a₀
      obtain _ | j := j
      · exact ⟨0, a, rfl, by simpa [c] using e, by simp [a₀], rfl⟩
      obtain ⟨t, y, u, v, w, z⟩ := ih j b (by simpa [c] using e)
      exact ⟨t + 1, y, u, v, w, by simpa [List.count_cons, a₀] using z⟩

variable {I : Interface} {M P F κ : Type} [DecidableEq κ]

/-- The turns with one tag, numbered in their order. -/
def only (tag : I.Mode → κ) (x : κ) (keep : I.Mode → I.BatchString → Option (M × F)) (C : Commitment) (published : P) (log : Trace) (samples : List ℕ) (v : ServiceView I) :
    ServiceView { I with Mode := M, Published := P, BatchString := F } :=
  let turns := v.batches.map (tag ·.1)
  ⟨C, published, v.batches.filterMap fun s => (keep s.1 s.2.1).map fun y => (y.1, y.2, s.2.2),
    v.asks.filterMap fun a => if turns[a.1]? = some x then some ((turns.take a.1).count x, a.2) else none, log, samples⟩

theorem Shows.only {Taken what listed φ below} {view : ServiceView I.withBits} (s : Shows Taken what listed φ below view) (tag : I.Mode → κ) (x : κ) (keep : I.Mode → I.BatchString → Option (M × F))
    (kept : ∀ a ∈ view.batches, (keep a.1 a.2.1).isSome ↔ tag a.1 = x) {Taken' φ'} (same : ∀ m f y, keep m f = some y → Taken m = Taken' y.1 ∧ ∀ r i own, φ m r i own → φ' y.1 r i own)
    (C) (published : P) (a b a' b') :
    Shows (I := { I with Mode := M, Published := P, BatchString := F }) Taken' what listed φ' (only tag x keep C published a b below) (only (I := I.withBits) tag x keep C published a' b' view) := by
  have turns : below.batches.map (tag ·.1) = view.batches.map (tag ·.1) := by rw [← s.batches]; simp [ServiceView.withoutBits]
  refine ⟨rfl, rfl, ?_, fun j mode file packages e => ?_⟩
  · simp only [Bits.only, ← s.batches, ServiceView.withoutBits, List.map_filterMap, List.filterMap_map, Option.map_map]; rfl
  obtain ⟨t, ⟨m, f, l⟩, u, v, w, rfl⟩ := kept_at (fun a : Shown I.withBits => tag a.1) x _ view.batches (fun a m => by simpa using kept a m) j _ e
  obtain ⟨y, v', ⟨⟩⟩ := Option.map_eq_some_iff.1 v
  obtain ⟨answer, asked, own, got⟩ := s.each t m f l u
  refine ⟨answer, List.mem_filterMap.2 ⟨_, asked, by simp only [turns]; exact if_pos w⟩, fun r p h o => ?_, fun slot g o => ?_⟩
  · obtain ⟨i, c, d⟩ := own r p h o
    exact ⟨i, (same _ _ _ v').2 _ _ _ c, (same _ _ _ v').1 ▸ d⟩
  obtain ⟨⟨t', z⟩, o, c⟩ := List.mem_filterMap.1 o
  dsimp only at c; split at c; swap; · cases c
  obtain ⟨c', rfl⟩ := Prod.mk.inj (Option.some.inj c)
  cases FlashProve.Compiler.Bits.Laid.count_ne ‹_› w c'
  exact got _ _ o

theorem Shows.published' {Taken what listed φ below} {view : ServiceView I.withBits} (s : Shows Taken what listed φ below view) (p : P) :
    Shows (I := { I with Published := P }) Taken what listed φ { below with published := p } { view with published := p } := ⟨s.commitment, rfl, s.batches, s.each⟩

section
variable {ι : Type} (Q : ι → HolographicProtocol)
abbrev AtSlots (mode : (jointInterface Q).Mode) := AtSlot (Q mode.1) mode.2
variable {Q} [DecidableEq ι]

theorem Shows.part {below view} (s : Shows (I := jointInterface Q) (jointTakes Q) () (·.2) (AtSlots Q) below view) (i) :
    Shows (I := (Q i).interface.withRenewals) (Q i).TakesIn () (·.2) (AtSlot (Q i)) (below.partBelow i) (view.part i) := by
  have k := s.only (·.1) i (fun m f => if h : m.1 = i then some ((h ▸ m.2 : Option (Q i).BatchLayout), f) else none) (fun a _ => by split <;> simp [*])
    (Taken' := (Q i).TakesIn) (φ' := AtSlot (Q i)) (by rintro ⟨j, m⟩ f y e; dsimp only at e; split at e <;> cases e; subst i; exact ⟨rfl, fun _ _ _ => id⟩)
    (view.published i).1 (view.published i).2 [] [] [] []
  convert k using 1 <;> simp only [ServiceView.part, ServiceView.partBelow, Bits.only, s.published, ServiceView.mk.injEq, true_and, and_true] <;>
    refine List.filterMap_congr fun a _ => ?_ <;> split <;> rfl

theorem seated_together {Z : ∀ i, Service (Q i).interface.withRenewals} {start} {admits : (jointInterface Q).Mode → _} (each : ∀ i, Seated (Z i) (fun m => admits ⟨i, m⟩) (AtSlot (Q i))) :
    Seated (Service.together Z start) admits (AtSlots Q) := by
  rintro h ⟨s, turns⟩ ⟨i, m⟩ l a made u
  simp only [Service.together, RandomizedAlgorithm.run_bind, RandomizedAlgorithm.run_pure, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at u
  obtain ⟨y, u, rfl⟩ := u
  exact each i h _ m l a y u

theorem seated_tied {α X masters ties} {Z : ∀ i, Service (Q i).interface.withRenewals} {draw : RandomizedAlgorithm (α × X)} {start release batchProverOf} {masterOf : Fin ties → Fin masters} {prove}
    {admits : (jointInterface Q).Mode → _} (each : ∀ i, Seated (Z i) (fun m => admits ⟨i, m⟩) (AtSlot (Q i))) :
    Seated (Service.staggeredWithTies Z draw start release batchProverOf masterOf prove) (Sum.elim admits fun _ r => r = []) (Sum.elim (AtSlots Q) ⊤) := by
  rintro h ⟨s, ⟨_, _, _⟩, _, _⟩ (⟨i, m⟩ | _) l a made u; swap; · exact fun _ _ _ => trivial
  simp only [Service.staggeredWithTies, RandomizedAlgorithm.run_bind, RandomizedAlgorithm.run_pure, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at u
  obtain ⟨_, -, y, u, rfl⟩ := u
  exact each i h _ m l a y u

/-- The turns that ask for nothing. -/
theorem Shows.ahead {X Y Z W} {below view} (s : Shows (I := { jointInterface Q with Mode := (jointInterface Q).Mode ⊕ X, Published := Y, BatchString := (jointInterface Q).BatchString ⊕ Z })
      (Sum.elim (jointTakes Q) ⊥) () (·.2) (Sum.elim (AtSlots Q) ⊤) below view) {f : X → Z} (asked : ∀ turn ∈ below.batches, turn.2.1.getRight? = turn.1.getRight?.map f) (p : W) :
    (∀ turn ∈ view.batches, turn.2.1.getRight? = turn.1.getRight?.map f) ∧
    let K : Interface := { jointInterface Q with Mode := (jointInterface Q).Mode ⊕ X, Published := Y, BatchString := (jointInterface Q).BatchString ⊕ Z }
    let keep (m : K.Mode) (f : K.BatchString) := m.getLeft?.bind fun m => f.getLeft?.map (m, ·)
    Shows (I := { jointInterface Q with Published := W }) (jointTakes Q) () (·.2) (AtSlots Q) (Bits.only (I := K) Sum.isLeft true keep below.commitment p below.trace below.randomSamples below)
      (Bits.only (I := K.withBits) Sum.isLeft true keep view.commitment p view.trace view.randomSamples view) := by
  have k : ∀ turn ∈ view.batches, turn.2.1.getRight? = turn.1.getRight?.map f := fun turn m => by
    rw [← s.batches] at asked; exact asked _ (List.mem_map_of_mem m)
  refine ⟨k, ?_⟩
  rw [s.commitment]
  intro K keep
  refine Shows.only (I := K) s Sum.isLeft true keep (fun a m => ?_) ?_ _ p _ _ _ _
  · have := k a m; revert this; obtain ⟨_ | _, _ | _, _⟩ := a <;> simp [keep]
  · rintro (_ | _) (_ | _) _ ⟨⟩; exact ⟨rfl, fun _ _ _ => id⟩
end

theorem seated_staggered {n α} {Q : Fin n → HolographicProtocol} {Z : ∀ i, Service (Q i).interface.withRenewals} {draw : RandomizedAlgorithm α} {start}
    {admits : (jointInterface Q).Mode → _} (each : ∀ i, Seated (Z i) (fun m => admits ⟨i, m⟩) (AtSlot (Q i))) :
    Seated (Service.staggered Z draw start) (Sum.elim admits fun _ r => r = []) (Sum.elim (AtSlots Q) ⊤) := by
  rintro h ⟨s, _, _⟩ (⟨i, m⟩ | _) l a made u; swap; · exact fun _ _ _ => trivial
  simp only [Service.staggered, RandomizedAlgorithm.run_bind, RandomizedAlgorithm.run_pure, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at u
  obtain ⟨_, -, y, u, rfl⟩ := u
  exact each i h _ m l a y u

/-- Completeness with bits, for any number of turns. -/
theorem holds_of {Z : Service I} {limits : Limits I.Mode} {Q φ Taken what listed} {R : Hash → _ → Prop} (seated : Seated Z limits.admits φ)
    (k : HoldsInEveryRun Z { limits with asks := limits.batches } Q) (step : ∀ h below view, Q h below → Shows Taken what listed φ below view → R h view) :
    HoldsInEveryRun (Z.withBits Taken what listed) limits R := fun run h v m =>
  let ⟨u, a, b⟩ := holds (limits := { limits with asks := limits.batches }) Taken what listed seated le_rfl k limits.asks run h v m; step h u v a b

section
variable (package : I.Package) (S : ServiceSimulator I (List (Option ℕ × ℕ)) (List ℕ)) (what : I.Ask) (listed : I.Answer → List Bytes) (Taken : I.Mode → ClientRequest → Prop)

def idleBits : LateSimulator I.withBits (List (Option ℕ × ℕ) × List (Option ℕ)) (Option ℕ) :=
  ⟨⟨S.State, S.start, S.query, fun s m l t => (S.batch s m l t.1).map fun y => (y.1, fun i => (y.2.1 i, none), y.2.2), fun s _ _ _ => PMF.pure (none, s)⟩, fun s _ _ _ _ => PMF.pure (none, s)⟩

include package
theorem late_or : ∃ S' : LateSimulator I.withBits _ (Option ℕ), UsualBits S what listed → ∀ {Z leak admits} {t : StepCount} {ε E}, ZeroKnowledgeBy S Z leak ⟨admits, t, 2 ^ 64, 2 ^ 64⟩ ε →
    Late.Splits leak admits (fun _ => id) id → ε + 1 / 2 ^ 192 + (t.1 : ℝ≥0∞) / 2 ^ 166 ≤ E →
    LateZeroKnowledgeBy S'.perAsk (Z.withBits Taken what listed) (leakBySlot Taken leak) ⟨admits, t, 2 ^ 64, 2 ^ 64⟩ E := by
  by_cases u : UsualBits S what listed; swap; · exact ⟨idleBits S, fun a => (u a).elim⟩
  exact (upgrade package (fun _ => id) id u Taken).imp fun _ k _ _ _ _ t _ _ z s le => (k z s t.2.2 le_rfl (t.2.2.trans (by norm_num))).mono le

theorem atOnce_or : ∃ S' : ServiceSimulator I.withBits _ (Option ℕ), PageSlots S what listed → ∀ {Z leak admits t ε E}, ZeroKnowledgeBy S Z leak ⟨admits, t, 2 ^ 64, 2 ^ 64⟩ ε →
    Late.Splits leak admits (fun _ => id) id → t ≤ 2 ^ 30 → ε + (t : ℝ≥0∞) / 2 ^ 166 ≤ E →
    ZeroKnowledgeBy S'.perAsk (Z.withBits Taken what listed) (leakBySlot Taken leak) ⟨admits, t, 2 ^ 64, 2 ^ 64⟩ E := by
  by_cases u : PageSlots S what listed; swap; · exact ⟨(idleBits S).1, fun a => (u a).elim⟩
  exact (hides package u Taken _).imp fun _ k _ _ _ _ t _ _ z s few le => Keys.hides_mono (k z (places_of_splits s) (few.trans (by norm_num)) _)
    ((add_le_add le_rfl (price_le le_rfl le_rfl (few.trans (by norm_num)))).trans le)
end

theorem few_of_splits {A B C : Type} {leak : Batch M → PMF (A × B)} {admits} {tell : M → List (C × ℕ) → A} {dec} (s : Late.Splits leak admits tell dec) (m l) (a : admits m l) : l.length ≤ 2 ^ 32 := by
  simpa using (places_of_splits s ⟨m, l.map (·, false)⟩ (by simpa [Function.comp_def] using a)).1

section
variable {J : CoServices} {y : J.Secrets}

theorem sites_serve (h below view) (k : J.ServesBelow y h below) (s : Shows (jointTakes J.iop) () (·.2) (AtSlots J.iop) below view) : J.Serves y h view :=
  ⟨fun i => servesEveryTurn (k.1 i) (s.part i), s.published ▸ k.2⟩

theorem sites_serveWith (x h below view) (k : J.ServesWithBelow y x h below) (s : Shows (jointTakes J.iop) () (·.2) (AtSlots J.iop) below view) : J.ServesWith y x h view :=
  ⟨fun i => servesEveryTurn (k.1 i) (s.part i), s.published ▸ k.2⟩

theorem sites_serveStaggered (h below view) (k : J.ServesStaggeredBelow y h below)
    (s : Shows (I := staggeredInterface J.iop) (Sum.elim (jointTakes J.iop) ⊥) () (·.2) (Sum.elim (AtSlots J.iop) ⊤) below view) : J.ServesStaggered y h view := by
  obtain ⟨p, asked, k⟩ := k
  obtain ⟨a, b⟩ := s.ahead asked p
  refine ⟨p, a, sites_serve h _ _ k ?_⟩
  convert b using 1 <;> simp only [Bits.only, ServiceView.mk.injEq, true_and, and_true] <;> refine List.filterMap_congr ?_ <;> rintro ⟨_ | _, _ | _, _⟩ _ <;> rfl
end

section
variable {n} {V : Installation n} {S} {y : V.Secrets} {N}

theorem servers_serve (h below view) (k : V.ServesBelow S y N h below) (s : Shows (I := V.interface S) V.Takes () (·.2) (AtSlots fun i => (V.server i).iop) below view) : V.Serves S y N h view := by
  have t := s.published' below.published.1
  unfold Installation.Serves; rw [s.published]
  exact ⟨fun i => ⟨servesEveryTurn (k.1 i).1 (Shows.part (Q := fun i => (V.server i).iop) t i), (k.1 i).2⟩, k.2⟩

theorem servers_serveStaggered (h below view) (k : V.ServesStaggeredBelow S y N h below)
    (s : Shows (I := V.publicPart.staggeredInterface S) (Sum.elim V.Takes ⊥) () (·.2) (Sum.elim (AtSlots fun i => (V.server i).iop) ⊤) below view) : V.ServesStaggered S y N h view := by
  obtain ⟨p, q, asked, k⟩ := k
  obtain ⟨a, b⟩ := Shows.ahead (Q := fun i => (V.server i).iop) s asked (p, q, below.published)
  refine ⟨p, q, a, servers_serve h _ _ k ?_⟩
  convert b using 1 <;> simp only [Bits.only, ServiceView.mk.injEq, true_and, and_true, s.published] <;> refine List.filterMap_congr ?_ <;> rintro ⟨_ | _, _ | _, _⟩ _ <;> rfl
end

theorem rule_serves {S} {R : InstallationRule S} {y : R.Secrets} (h below view) (k : R.ServesBelow y h below)
    (s : Shows (I := R.interface) (fun m => (R.pick m.1).Takes m.2) () (·.2) (fun m => AtSlots (fun i => ((R.pick m.1).server i).iop) m.2) below view) : R.Serves y h view := by
  unfold InstallationRule.Serves; rw [s.published, s.commitment]
  let x := below.published.1
  refine ⟨k.1, servers_serve h _ _ k.2 ?_⟩
  have t := s.only (P := ((R.pick x).interface S).Published) (·.1) x (fun m f => if h : m.1 = x then some ((h ▸ m.2 : ((R.pick x).interface S).Mode), f) else none) (fun a _ => by split <;> simp [*])
    (Taken' := (R.pick x).Takes) (φ' := AtSlots fun i => ((R.pick x).server i).iop) (by clear_value x; rintro ⟨j, m⟩ f y e; dsimp only at e; split at e <;> cases e; subst x; exact ⟨rfl, fun _ _ _ => id⟩)
    below.commitment below.published.2 [] [] [] []
  convert t using 1 <;> simp only [x, Bits.only, ServiceView.mk.injEq, true_and, and_true] <;>
    refine List.filterMap_congr fun a _ => ?_ <;> split <;> rfl

end Proofs.Bits
