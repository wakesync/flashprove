-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Services.Carry

/-! Completeness for requests with score and bits, and both properties through tries, held work and late starts. -/

noncomputable section
open scoped ENNReal Classical
namespace TwoParty
open VerifiableInference
namespace Carry
open KL KL.Klv KL.Paths KL.Final KL.Withheld FlashProve FlashProve.Compiler VerifiableInference
open Kits (placed)
local notation "Batch" => VerifiableInference.Batch
variable {I J : Interface} {A B C D N W X ι α β : Type}
def From (view : ServiceView (I.withBits SlotOpening)) (x : Handed I) : Prop := ∃ t l, view.batches[t]? = some (x.1.1, x.1.2.1, l) ∧ match x.2.1 with
  | .inl _ => (∀ o ∈ x.1.2.2, (o.1, o.2, x.2.2) ∈ l) ∧ (x.1.2.2 = [] → x.2.2 = none)
  | .inr slot => (t, slot.1, x.2.2) ∈ view.parts
variable (claims : Claims I D) (admits : I.Mode → List ClientRequest → Prop)
def Right (x : Handed I) : Prop := ∀ c ∈ x.2.1.getLeft?, ∃ l, admits x.1.1 l ∧ claims.Names (claims.declared x.1.1 l) x.1.2.1 ∧ ∀ o ∈ x.1.2.2, ∃ i, l[i]? = some o.1 ∧ c = claims.revealed x.1.1 l i o.1
def Items (view : ServiceView (I.withBits SlotOpening)) (handed : List (Handed I)) : Prop := ∀ x ∈ handed, From view x ∧ Right claims admits x
abbrev recorded (u : ServiceView I) (handed : List (Handed I)) : Record I := ⟨u.commitment, u.published, u.batches, handed⟩
abbrev stripped (u : ServiceView (I.withBits SlotOpening)) (handed : List (Handed I)) : Record I := ⟨u.commitment, u.published, u.batches.map fun turn => (turn.1, turn.2.1, turn.2.2.map fun own => (own.1, own.2.1)), handed⟩
variable (ask : I.Ask) (piece : I.Part → ℕ → Option SlotOpening) (seat : I.Package → Option ℕ)
/-- The old property gives the new one. -/
def Carries (Old : Hash → ServiceView I → Prop) (New : Hash → Record I → Prop) : Prop :=
  ∀ h below view handed, Old h below → Bits.Shows ask piece seat below view → Items claims admits view handed → New h (recorded below handed)
variable {claims admits ask piece seat} {s : Service (I.withBits SlotOpening)} {limits : Limits I.Mode} {Old : Hash → ServiceView I → Prop} {New : Hash → Record I → Prop}
theorem Carries.mono {admits'} (k : Carries claims admits ask piece seat Old New) (imp : ∀ m l, admits' m l → admits m l) : Carries claims admits' ask piece seat Old New :=
  fun h b v hd a c d => k h b v hd a c fun x m => (d x m).imp_right fun r c e => (r c e).imp fun _ => .imp_left (imp _ _)
theorem Carries.of (k : ∀ h below b p q r handed, let view : ServiceView (I.withBits SlotOpening) := ⟨below.commitment, below.published, b, p, q, r⟩
    Old h below → Bits.Shows ask piece seat below view → Items claims admits view handed → New h (recorded below handed)) : Carries claims admits ask piece seat Old New := by
  rintro h u ⟨c, y, b, p, q, r⟩ hd a shows; obtain ⟨rfl, rfl⟩ : c = _ ∧ y = _ := Prod.mk.inj shows.1; exact k _ _ _ _ _ _ _ a shows
theorem completes {φ} (old : HoldsInEveryRun s limits φ) (files : Files s (Named claims limits.admits :)) (step : ∀ h view handed, φ h view → Items claims limits.admits view handed → New h (stripped view handed)) :
    Completes s limits claims N New := by
  refine always old files fun h v u a ⟨b, c, d, e⟩ => ⟨fun x m => ?_, ?_⟩
  · have := e x m; obtain ⟨_ | _, _ | _⟩ := x <;> first | exact this | (obtain ⟨y, _, z, rfl, -, w⟩ := this; exact ⟨y, w z⟩)
  rw [record, b, c]; refine step h u _ a fun x m => ?_
  obtain ⟨y, n, m⟩ := List.mem_flatMap.1 m; have good := e y n
  obtain ⟨⟨_, mode, _, own⟩ | ⟨t, slot, bits⟩, ⟨file, p⟩ | p⟩ := y; rotate_left; iterate 2 cases m
  · obtain ⟨was, i, rfl⟩ := List.mem_map.1 m
    exact ⟨⟨t, _, Option.mem_toList.1 i, d ▸ List.mem_filterMap.2 ⟨_, n, rfl⟩⟩, nofun⟩
  obtain ⟨y, i, rfl⟩ := List.mem_map.1 m; obtain ⟨-, members, ok, -, rfl, named⟩ := good
  obtain ⟨t, j⟩ := List.getElem?_of_mem (show (mode, file, ((claims.values.own mode members).map Prod.fst).zip p) ∈ u.batches by rw [← c]; exact List.mem_filterMap.2 ⟨_, n, rfl⟩)
  refine ⟨⟨t, _, j, List.forall_mem_singleton.2 ?_, nofun⟩, ?_⟩
  · rw [List.zip_map_left]; exact List.mem_map.2 ⟨y, i, rfl⟩
  rintro _ ⟨⟩; refine ⟨_, ok, named ok, List.forall_mem_singleton.2 ?_⟩
  obtain ⟨z, w, e⟩ := List.mem_map.1 (List.of_mem_zip (a := y.1) i).1
  exact ⟨z.2, by rw [← e, List.getElem?_map, List.mem_zipIdx_iff_getElem?.1 (List.mem_filter.1 w).1]; rfl, e ▸ rfl⟩
theorem stripped_eq {below view handed} (k : Bits.Shows ask piece seat below view) : stripped view handed = recorded below handed := by
  obtain ⟨a, all, long, made, -⟩ := k; obtain ⟨a, b⟩ := Prod.mk.inj a
  rw [stripped, a, b, made]; exact congrArg (Record.mk _ _ · _) (List.ext_getElem (by simp [long]) fun _ _ _ => by simp [Bits.joined, Function.comp_def])
theorem Carries.completes {T : Hash → _ → Prop} (k : Carries claims limits.admits ask piece seat Old New) (old : HoldsInEveryRun s limits fun h view => T h view ∧ ∃ below, Old h below ∧ Bits.Shows ask piece seat below view)
    (files : Files s (Named claims limits.admits :)) : Completes s limits claims N New := Carry.completes old files fun h v hd ⟨_, u, a, b⟩ c => stripped_eq b ▸ k h u v hd a b c
variable {g : Reads I.Mode D A C} {served : A → List ℕ} {bit : B → ℕ → C} {leak : Batch I.Mode → PMF (A × B)}
/-- **The step from ServesWithBits.** -/
theorem serves {s : Service I} {T S ε count} (old : ServesWithBits ask piece seat s limits Old T S (bitsLeak served bit leak) ε) (tells : Tells claims g served bit leak) (carries : Carries claims limits.admits ask piece seat Old New)
    (files : Files s (Named claims limits.admits)) (same : limits.batches = count := by rfl) (perSlot : ∀ σ t a b, S.part σ t a b = S.part σ t a fun _ => b a := by exact fun _ _ _ _ => rfl) :
    Serves (s.withBits ask piece seat) limits claims New (bitsSimulator g served S count N) ε := ⟨carries.completes old.1 files.withBits, hidesBy old.2 tells same perSlot⟩

/-- Score and named bits of what is taken are the true values. -/
def Ties {M P F K Z : Type} (claims : Claims (proving M P F K) D) (admits : M → List ClientRequest → Prop) (pick : M → F → Option Z) (score : Z → ClientRequest → Option ℕ) (Takes : Z → ClientRequest → Bytes → SlotOpening → Prop) : Prop :=
  ∀ m l f, admits m l → claims.Names (claims.declared m l) f → ∀ batch ∈ pick m f, ∀ i, ∀ r ∈ l[i]?, ∀ client given, Takes batch r client given → ∃ c ∈ claims.revealed m l i r, c.score = score batch r ∧ c.bits = given.2
theorem accepted {M P F K Z : Type} {claims : Claims (proving M P F K) D} {admits file} {pick : M → F → Option Z} {score Takes TakesSlot view handed} (k : VerifiableInference.Accepted file pick Takes TakesSlot view)
    (items : Items claims admits view handed) (ties : Ties claims admits pick score Takes) : Accepted file pick score Takes TakesSlot handed := by
  rintro ⟨⟨m, f, p⟩, c | c, o⟩ x batch y <;> obtain ⟨⟨t, l, e, u⟩, v⟩ := items _ x
  · obtain ⟨l', a, b, d⟩ := v c rfl
    intro member z own w; obtain ⟨i, j, n⟩ := d member z; obtain ⟨given, q, r⟩ := (k t _ _ _ e batch y).1 _ _ _ (u.1 member z) own w
    exact ⟨given, q, r, by dsimp only at n; subst n; exact ties _ _ _ a b batch y i _ j _ _ r⟩
  · exact (k t _ _ _ e batch y).2 _ _ u
/-- For the values of a batch at a setup. -/
theorem graded_ties {setup : Setup} {places w s score l i r} {given : SlotOpening} (valid : ∀ c ∈ score r, setup.ValidOutput w (c :: r.prompt) r.output) (lt : i < setup.schedules.slots)
    (right : ∀ c ∈ score r, ∀ b ∈ (graded setup places w s score l).bits i, setup.IsVerdict w s (c :: r.prompt) r.output b) (k : ∃ c ∈ score r, ∃ b ∈ given.2, setup.IsVerdict w s (c :: r.prompt) r.output b) :
    let c := graded setup places w s score l; (if c.served r then c.bits i else none) = given.2 := by
  obtain ⟨c, a, b, d, e⟩ := k
  have := (Final.Proof.oneVerdict setup w s (valid c a).1).unique (right c a _ (if_pos lt)) e
  exact (if_pos (Option.isSome_of_mem a)).trans ((if_pos lt).trans ((congrArg some this).trans (Eq.symm d)))

section
variable {Mode V S : Type} {modes : Modes (Mode × Tag) V S ℕ} {Y : Outer modes} {hash : Hash}
theorem checked {cs prompt output} {mine : Y.Proof} (check : (((Y.bitCheck false).underRule endRule).check cs prompt output mine).evaluate hash = true) :
    (Y.verify cs.1 prompt output mine).evaluate hash = true ∧ mine.2.2.1.safeguardCommitment = cs.2 :=
  let ⟨a, b⟩ := of_decide_eq_true ((evaluate_bind ..).symm.trans ((evaluate_underRule ..).symm.trans check)); ⟨(evaluate_underRule ..).trans ((evaluate_bind ..).trans a), b⟩
theorem openable {Fit score slots R first} {view : ServiceView (sealedProofs Mode Tag ℕ)} (k : Y.Batches Fit score slots R hash first view) (m : first ∈ view.published.head?) (allows)
    (one : ∀ m member, ∀ s ∈ score m member, ∀ a b, R m (s :: member.prompt) member.output a → R m (s :: member.prompt) member.output b → a = b) :
    Openable fileOf (fun m f => some (m, f)) (Takes Y allows score R hash view.commitment view.published) (Y.TakesSlot slots hash view.commitment view.published) view := fun t y f l e z p all q =>
  (k.openable m allows one t y f l e z p all q).imp_left fun a r c n o b =>
    let ⟨g, u, v⟩ := a r c n o b; let ⟨_, u', v'⟩ := (k.openable m (fun _ _ => true) one t y f l e z p all q).1 r c n o b; ⟨g, u, v, Option.mem_unique u' u ▸ v'⟩
theorem proved {Fit score slots R first} {view : ServiceView (sealedProofs Mode Tag ℕ)} (k : Y.Batches Fit score slots R hash first view) : ∀ turn ∈ view.batches, Proved Y Fit (fun m => scored (score m)) hash view.commitment first turn := by
  intro turn m member slot own a
  obtain ⟨t, e⟩ := List.getElem?_of_mem m; obtain ⟨_, _, -, -, all⟩ := k t _ _ _ e
  have := all member slot own a
  split at this; swap; · rwa [if_neg ‹_›]
  obtain ⟨client, b, c, d, -, check, -, _, -, -, u, -⟩ := this
  exact (if_pos ‹_›).mpr ⟨client, b, _, congrArg (Option.map _) d, (checked check).1, (checked check).2, u⟩
end

/-! ## Turns that are passed on -/
theorem noSeat {below view} (k : Bits.Shows ask piece seat below view) {t : ℕ} {y} (e : view.batches[t]? = some y) : (∃ x, below.batches[t]? = some x ∧ x.1 = y.1 ∧ x.2.1 = y.2.1 ∧ ∀ o ∈ y.2.2, (o.1, o.2.1) ∈ x.2.2) ∧ ∀ o ∈ y.2.2, seat o.2.1 = none → o.2.2 = none := by
  obtain ⟨-, all, -, made, -⟩ := k
  rw [made, List.getElem?_zipWith] at e
  split at e; swap; · cases e
  cases e; refine ⟨⟨_, ‹_›, rfl, rfl, fun o m => ?_⟩, fun o m c => ?_⟩ <;> obtain ⟨z, u, rfl⟩ := List.mem_map.1 m; exacts [u, congrArg (Option.bind · _) c]
theorem passedAt {view : ServiceView I} {v : ServiceView J} (f : Shown I → Option (Shown J)) (flag : Shown I → Bool) (same : ∀ s ∈ view.batches, flag s = (f s).isSome) (a : v.batches = view.batches.filterMap f) {t y z}
    (e : view.batches[t]? = some y) (c : f y = some z) : ∃ j, v.batches[j]? = some z ∧ placed (view.batches.map flag) t = some j := by
  rw [List.map_congr_left same]
  have p : placed (view.batches.map (f · |>.isSome)) t = some _ := if_pos (by rw [List.getElem?_map, e, Option.map_some, c]; rfl)
  exact ⟨_, by rw [a, Bits.kept_at p, e]; exact c, p⟩
theorem packedFrom {l : List (ClientRequest × Option I.Package × Option SlotOpening)} {p : List (ClientRequest × Option I.Package)} {o} (u : (∀ y ∈ p, (y.1, y.2, o) ∈ l) ∧ (p = [] → o = none)) (no : ∀ y ∈ l, y.2.1.bind seat = none → y.2.2 = none) :
    let q := p.filterMap fun own => own.2.map (own.1, ·); (∀ y ∈ q, (y.1, y.2, o) ∈ (l.map fun own => (own.1, own.2.1.map (·, own.2.2))).filterMap fun own => own.2.map (own.1, ·)) ∧ (q = [] → o = none) := by
  refine ⟨fun y m => ?_, fun e => ?_⟩
  · obtain ⟨⟨_, _ | _⟩, a, ⟨⟩⟩ := List.mem_filterMap.1 m; exact List.mem_filterMap.2 ⟨_, List.mem_map_of_mem (u.1 _ a), rfl⟩
  · obtain _ | ⟨⟨r, _ | _⟩, _⟩ := p; exacts [u.2 rfl, no _ (u.1 _ (.head _)) rfl, nomatch e]
theorem packedRight {l : List ClientRequest} {p : List (ClientRequest × Option I.Package)} {Q : ℕ → ClientRequest → Prop} (u : ∀ o ∈ p, ∃ i, l[i]? = some o.1 ∧ Q i o.1) : ∀ o ∈ p.filterMap fun own => own.2.map (own.1, ·), ∃ i, l[i]? = some o.1 ∧ Q i o.1 := fun y m => by
  obtain ⟨⟨_, _ | _⟩, a, ⟨⟩⟩ := List.mem_filterMap.1 m; exact u _ a
theorem Carries.tried {may keeps} (k : Carries claims (fun m l => admits m l ∧ keeps m l) ask piece seat Old New) :
    Carries (claims.tried keeps) (admits ·.1) ask piece (·.bind seat) (fun h view => DropsOnly may view ∧ Old h (whatLeft view)) (ServedByTries New may) := fun h below view hd a shows items => by
  refine ⟨k h _ _ _ a.2 shows.left fun x i => ?_, a.1.1, ?_⟩
  · obtain ⟨⟨⟨⟨m, lost⟩, _ | f, p⟩, c, o⟩, n, ⟨⟩⟩ := List.mem_filterMap.1 i
    obtain ⟨⟨t, l, e, u⟩, v⟩ := items _ n
    obtain ⟨j, b, d⟩ := passedAt (view := ServiceView.inside view) (v := whatLeft (I := I.withBits SlotOpening) view.inside) _ (·.2.1.isSome) (fun _ _ => Option.isSome_map.symm) rfl (List.getElem?_map.trans (congrArg _ e)) rfl
    refine ⟨⟨j, _, b, ?_⟩, fun c w => ?_⟩
    · obtain c | c := c; · exact packedFrom u (noSeat shows e).2
      refine List.mem_filterMap.2 ⟨_, u, ?_⟩
      obtain ⟨-, ⟨⟩⟩ := Option.ite_none_right_eq_some.1 d
      simp only [← List.map_take, List.count_eq_countP, List.countP_map, Function.comp_def, beq_true]; erw [List.getElem?_map, e]; rfl
    obtain ⟨l, x, y, z⟩ := v c w
    by_cases q : lost = false ∧ keeps m l; swap; · exact absurd (y.1.trans (congrArg _ (if_neg q))) nofun
    exact ⟨l, ⟨x, q.2⟩, y.2 _ (if_pos q) _ rfl, packedRight (Q := fun i r => c = claims.revealed m l i r) fun o n => (z o n).imp fun _ => .imp_right (·.trans (congrArg (Option.map _) (if_pos q)))⟩
  rintro ⟨⟨m, _, p⟩, c, o⟩ n ⟨⟩
  obtain ⟨⟨t, l, e, u⟩, -⟩ := items _ n; obtain ⟨⟨⟨_, _, l'⟩, b, ⟨⟩, ⟨⟩, d⟩, no⟩ := noSeat shows e
  obtain c | c := c
  · obtain _ | ⟨y, _⟩ := p; · exact u.2 rfl
    have w := u.1 y (.head _); exact no _ w (by rw [Option.isSome_eq_false_iff.1 ((a.1.1 _ (List.mem_of_getElem? b)).2 _ (d _ w)) |> Option.isNone_iff_eq_none.1]; rfl)
  · obtain ⟨-, all, -, -, parts, asked⟩ := shows
    rw [show o = _ from asked _ u]; rcases w : all[t]? with _ | y; · rfl
    rw [show y = none from a.1.2 _ (parts t y w) (by rw [b]; rfl)]; rfl
variable (k : Carries claims admits ask piece seat Old New)
include k
theorem Carries.held {most} : Carries (claims.held W) (heldLimits W ⟨admits, 0, 0, 0⟩ 0).admits ask piece (·.bind seat) (fun h view => Old h (released view) ∧ AllAgree most view) (ServedWhenReleased New most) :=
  fun h below view hd a shows items => by
  refine ⟨k h _ _ _ a.1 (shows.released a.2) fun x m => ?_, a.2⟩
  obtain ⟨⟨⟨_ | _ | _ | _ | _, f | f, p⟩, c, o⟩, n, ⟨⟩⟩ := List.mem_filterMap.1 m
  obtain ⟨⟨t, l, e, u⟩, v⟩ := items _ n
  obtain ⟨j, b, d⟩ := passedAt (view := ServiceView.inside view) (v := released (I := I.withBits SlotOpening) view.inside) _ (·.2.1.isLeft) (fun s m => by
    obtain ⟨s, i, rfl⟩ := List.mem_map.1 m; obtain ⟨t, e⟩ := List.getElem?_of_mem i; obtain ⟨⟨⟨_, _, _⟩, b, ⟨⟩, ⟨⟩, -⟩, -⟩ := noSeat shows e; have := a.2 t _ b
    obtain ⟨_ | _ | _ | _ | _, _ | _, l⟩ := s <;> first | rfl | cases this) rfl (List.getElem?_map.trans (congrArg _ e)) rfl
  refine ⟨⟨j, _, b, ?_⟩, fun c w => ?_⟩
  · obtain c | c := c; exacts [packedFrom u (noSeat shows e).2, List.mem_filterMap.2 ⟨_, u, congrArg (Option.map _) d⟩]
  obtain ⟨l, x, y, z⟩ := v c w; obtain ⟨_, ⟨⟩, y⟩ := y _ rfl
  exact ⟨l, x, y, packedRight (Q := fun i r => c = claims.revealed _ l i r) z⟩
theorem Carries.earlier {other h p} {below : ServiceView (I.coming ι X)} {view hd} (a : Old h { below.before p with batches := below.batches.filterMap earlierTurn }) (left : ∀ s ∈ below.batches, s.1.isLeft = (earlierTurn s).isSome) (shows : Bits.Shows (I := I.coming ι X) ask piece seat below view)
    (items : Items (claims.coming ι X) (Sum.elim admits other) view hd) : New h ((recorded below hd).passing earlierTurn p) := by
  refine k h _ (ServiceView.before (I := I.withBits SlotOpening) view p) _ a (Bits.Shows.passed (I := I) shows _ _ (fun | (.inl _, .inl _, _), _ | (.inl _, .inr _, _), _ | (.inr _, _), _ => rfl) (fun m _ => m.isLeft) left (congrArg (·.1, p) shows.1) ⟨rfl, rfl⟩ ⟨rfl, rfl⟩) fun x m => ?_
  obtain ⟨⟨⟨_ | _, f | f, q⟩, c, o⟩, n, ⟨⟩⟩ := List.mem_filterMap.1 m
  obtain ⟨⟨t, l, e, u⟩, v⟩ := items _ n
  obtain ⟨j, b, d⟩ := passedAt (view := view) (v := ServiceView.before (I := I.withBits SlotOpening) view p) _ (·.1.isLeft) (fun s m => by
    obtain ⟨t, e⟩ := List.getElem?_of_mem m; obtain ⟨⟨⟨_, _, _⟩, b, ⟨⟩, ⟨⟩, -⟩, -⟩ := noSeat shows e; have := left _ (List.mem_of_getElem? b)
    obtain ⟨_ | _, _ | _, l⟩ := s <;> exact this) rfl e rfl
  refine ⟨⟨j, _, b, ?_⟩, fun c w => ?_⟩
  · obtain c | c := c; exacts [u, List.mem_filterMap.2 ⟨_, u, congrArg (Option.map _) d⟩]
  obtain ⟨l, x, y, z⟩ := v c w; obtain ⟨_, ⟨⟩, y⟩ := y _ rfl; exact ⟨l, x, y, z⟩
theorem Carries.came {other} {see : I.Published → List I.BatchFile → ι → X} : Carries (claims.coming ι X) (Sum.elim admits other) ask piece seat (fun h => Came see (Old h)) (ServedAsTheyCome New see) :=
  fun h below view hd ⟨p, a, b⟩ shows items => ⟨p, k.earlier (by convert a using 1; exact congrArg (ServiceView.mk _ _ · _ _ _) (List.filterMap_congr fun s _ => by obtain ⟨_ | _, _ | _, _⟩ := s <;> rfl)) (fun s m => by
    obtain ⟨t, e⟩ := List.getElem?_of_mem m; have := b t s e; obtain ⟨_ | _, _ | _, l⟩ := s <;> first | rfl | cases this) shows items, b⟩
omit k
theorem Carries.begun {n} {M : Fin n → Type} {claims : Claims (I.kits M) D} {admits other Old New} (k : Carries claims admits ask piece seat Old New) :
    Carries (I := I.begun M) (claims.coming _ _) (Sum.elim admits other) ask piece seat (fun h => Begun (Old h)) (ServedAsTheyCome New fun published _ i => published i) :=
  fun h below view hd ⟨p, a, b⟩ shows items => ⟨p, k.earlier (by convert a using 1; exact congrArg (ServiceView.mk _ _ · _ _ _) (List.filterMap_congr fun s _ => by obtain ⟨_ | _, _ | _, _⟩ := s <;> rfl)) (fun s m => by have := b s m; obtain ⟨_ | _, _ | _, l⟩ := s <;> first | rfl | cases this) shows items, fun _ s e => b s (List.mem_of_getElem? e)⟩
variable {S : ServiceSimulator I A B} {ok : A → Prop} {opens : Bits.Sealed S ask piece seat ok served bit (2 ^ 24)} {T : Hash → ServiceView (I.withBits SlotOpening) → Prop} (tells : Tells claims g served bit leak)
include tells
theorem servesByTries {may keeps s ε count} (old : TriesWithBits served bit opens limits Old T leak may keeps s ε) (carries : Carries claims (fun m l => limits.admits m l ∧ keeps m l) ask piece seat Old New)
    (files : Files s (Named (claims.tried keeps) (limits.admits ·.1))) (same : limits.batches = count := by rfl) :
    ServesByTries New ask piece seat limits claims may keeps (bitsSimulator (I := trying I) (g.passed (some ·.1)) (slotsIf served) opens.tried.simulator count N) s ε := serves old (tells.tried keeps) carries.tried files same
theorem servesWithHeldWork {n most} {services : Fin (n + 1) → Service I} {ε} (old : WithheldWithBits served bit opens limits Old T leak services ε) (carries : Carries claims limits.admits ask piece seat Old New)
    (files : ∀ c, FilesAll (services c) (Named claims limits.admits)) (same : limits.batches = most := by rfl) : ServesWithHeldWork New ask piece seat limits claims
      (fun turns => bitsSimulator (I := holding I W) (g.passed fun | .release m _ => some m | _ => none) (slotsIf served) (opens.waiting W most).simulator turns N) services ε :=
  same ▸ fun work turns keys le => serves (old W work turns keys le) tells.held carries.held (.keyed (fun c => (files c).held) keys)
end Carry
/-- **An own request without a proof gets no opening.** -/
theorem refusedGetsNoOpening {I : Interface} {D N : Type} (service : Service I) (ask piece seat) (limits : Limits I.Mode) (claims : Claims I D) :
    Always (prover (service.withBits ask piece seat) limits claims.values N) fun _ view => ∀ turn ∈ View.turns view, ∀ own ∈ turn.2.2, seat own.2.1 = none → own.2.2 = none :=
  Carry.always (FlashProve.Compiler.Bits.holds (limits := { limits with parts := limits.batches }) (Q := fun _ _ => True) le_rfl (fun _ _ _ _ => trivial) limits.parts) .any fun _ _ _ ⟨_, _, k⟩ e turn m =>
    let ⟨_, c⟩ := List.getElem?_of_mem (e.2.1 ▸ m); (Carry.noSeat k c).2
/-- **A slot has one opening**: packages and later calls give the same. -/
theorem oneOpeningForASlot {I : Interface} {D N : Type} (service : Service I) (ask piece seat) (limits : Limits I.Mode) (claims : Claims I D) :
    Always (prover (service.withBits ask piece seat) limits claims.values N) fun _ view => ∃ opening : (turn slot : ℕ) → Option SlotOpening,
      (∀ t, ∀ turn ∈ (View.turns view)[t]?, ∀ own ∈ turn.2.2, own.2.2 = (seat own.2.1).bind (opening t)) ∧ ∀ x ∈ View.laters view, x.2.2 = opening x.1 x.2.1 := by
  refine Carry.always (FlashProve.Compiler.Bits.holds (limits := { limits with parts := limits.batches }) (Q := fun _ _ => True) le_rfl (fun _ _ _ _ => trivial) limits.parts) .any ?_
  rintro _ _ _ ⟨_, -, -, all, -, made, -, asked⟩ e
  refine ⟨fun t slot => all[t]?.bind (·.bind (piece · slot)), fun t turn m o n => ?_, e.2.2.1 ▸ asked⟩
  rw [e.2.1, made, Option.mem_def, List.getElem?_zipWith] at m
  split at m; swap; · cases m
  rename_i v; cases m; obtain ⟨_, -, rfl⟩ := List.mem_map.1 n; simp only [v]; rfl
end TwoParty
