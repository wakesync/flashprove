-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalBitsServed.lean: what a served client holds passes the verifier of requests with bits, and what an ask gets passes it for a committed request. Definitions, and the way from checks of whole batches. -/
import KL.FinalBitsSealed
import KL.RequestSound
noncomputable section
open scoped ENNReal Classical
namespace VerifiableInference
open FlashProve.Compiler
variable {M P F K Z : Type}
abbrev proving (M P F K : Type) : Interface := ⟨M, P, F, K, Unit, ProofFiles × List Bytes × List ℕ⟩
/-- Slot and file of a client that has a proof. -/
def fileOf (package : ℕ × Option Bytes) : Option (ℕ × Bytes) := package.2.map (package.1, ·)
abbrev fileInTurn (package : Option (ℕ × Option Bytes)) : Option (ℕ × Bytes) := package.bind fileOf
variable (file : K → Option (ℕ × Bytes)) (pick : M → F → Option Z) (Takes : Z → ClientRequest → (client : Bytes) → SlotOpening → Prop) (TakesSlot : Z → ℕ → Option Bytes → Prop)
/-- In each batch, a client with a proof also holds an opening, and the two are taken; so is what an ask for a slot gets. -/
def Accepted (view : ServiceView ((proving M P F K).withBits SlotOpening)) : Prop := ∀ turn mode shared packages, view.batches[turn]? = some (mode, shared, packages) → ∀ batch ∈ pick mode shared,
  (∀ member package opening, (member, package, opening) ∈ packages → ∀ own ∈ file package, ∃ given ∈ opening, Takes batch member own.2 given) ∧
  ∀ slot answer, (turn, slot, answer) ∈ view.parts → TakesSlot batch slot (answer.map (·.1))
/-- The same before the openings are handed out. -/
def Openable (view : ServiceView (proving M P F K)) : Prop := ∀ turn mode shared packages, view.batches[turn]? = some (mode, shared, packages) → ∀ batch ∈ pick mode shared, ∀ all, (turn, (), all) ∈ view.parts →
  (∀ member package, (member, package) ∈ packages → ∀ own ∈ file package, ∃ given ∈ all.bind (openingAt · own.1), Takes batch member own.2 given) ∧ ∀ slot, TakesSlot batch slot (all.bind (·.2.1[slot]?))
/-- **4 and 5 for a service with bits.** Each view is made of one that is served, by handing out the openings; what is handed out is accepted; and the view tells only the leak. -/
def ServesWithBits {I : Interface} {A C : Type} (ask : I.Ask) (piece : I.Part → ℕ → Option SlotOpening) (seat : I.Package → Option ℕ) (service : Service I) (limits : Limits I.Mode) (Served : Hash → ServiceView I → Prop)
    (Taken : Hash → ServiceView (I.withBits SlotOpening) → Prop) (simulator : ServiceSimulator (I.withBits SlotOpening) A C) (leak : Batch I.Mode → PMF (A × C)) (error : ℝ≥0∞) : Prop :=
  (HoldsInEveryRun (service.withBits ask piece seat) limits fun hash view => Taken hash view ∧ ∃ below, Served hash below ∧ Bits.Shows ask piece seat below view) ∧
  ZeroKnowledgeBy simulator (service.withBits ask piece seat) leak limits error
end VerifiableInference
namespace KL.Paths
open FlashProve FlashProve.Compiler VerifiableInference OnRequest
/-- A batch's places and files, if the turn is a batch. -/
def batchIn {Mode F L : Type} : Option Mode → Option (F ⊕ L) → Option (Mode × F) | some mode, some (.inl file) => some (mode, file) | _, _ => none
namespace Outer
variable {Mode W S : Type} {modes : Modes (Mode × Tag) W S ℕ} (Y : Outer modes) (allows : Mode → List Token → Bool) (score : Mode → ClientRequest → Option ℕ) (slots : Mode → ℕ) (Right : Mode → List Token → List Token → ℕ → Prop)
  (hash : Hash) (commitment : Commitment) (published : List ProofFiles) (batch : Mode × (sealedProofs Mode Tag ℕ).BatchFile)
/-- **The verifier accepts the request with its score and the bits that were named**, if the files allow this score and temperature, and the bits are right. -/
def Takes (member : ClientRequest) (client : Bytes) (given : SlotOpening) : Prop := ∃ first ∈ published.head?, ∃ scoreClass ∈ score batch.1 member, ∃ bits ∈ given.2, let prompt := scoreClass :: member.prompt
  Right batch.1 prompt member.output bits ∧ (allows batch.1 prompt → (((Y.verifier allows).underRule endRule).verify (commitment, first.safeguardCommitment) ⟨prompt, member.output, bits⟩
    (Y.inner.proofOf first batch.1 batch.2.1 { batch.2.2.1 with client }, given.1)).evaluate hash = true)
/-- It accepts each slot as a committed request, with the bits that the opening shows. -/
def TakesSlot (slot : ℕ) (opening : Option Bytes) : Prop := slot < slots batch.1 → ∃ first ∈ published.head?, ∃ given ∈ opening, ∃ bits,
  Check.at (endRule.on hash) (Y.verifyCommitted (commitment, first.safeguardCommitment) slot bits (Y.inner.proofOf first batch.1 batch.2.1 batch.2.2.1) given) = some ()
end Outer
end KL.Paths

/-! ## Proofs -/
namespace VerifiableInference.Openable
open FlashProve FlashProve.Compiler KL KL.Paths
variable {M P F K Z : Type} {file : K → Option (ℕ × Bytes)} {pick : M → F → Option Z} {Takes : Z → ClientRequest → Bytes → SlotOpening → Prop} {TakesSlot : Z → ℕ → Option Bytes → Prop}
theorem accepted {seat} (seats : ∀ x, ∀ own ∈ file x, seat x = some own.1) {below : ServiceView (proving M P F K)} {view} (k : Openable file pick Takes TakesSlot below) (shows : Bits.Shows () openingAt seat below view) :
    Accepted file pick Takes TakesSlot view := fun turn mode shared packages e batch p => by
  obtain ⟨-, all, long, made, parts, asked⟩ := shows
  rw [made, List.getElem?_zipWith] at e
  split at e; swap; · cases e
  rename_i s a u v; cases e
  obtain ⟨x, y⟩ := k turn _ _ _ u batch p a (parts turn a v)
  have cut slot : (a.bind (openingAt · slot)).map (·.1) = a.bind (·.2.1[slot]?) := by cases a; rfl; simp [openingAt, Function.comp_def]
  refine ⟨fun member package opening m own o => ?_, fun slot answer m => ?_⟩
  · obtain ⟨z, m', ⟨⟩⟩ := List.mem_map.1 m
    obtain ⟨w, c, t⟩ := x _ _ m' own o
    exact ⟨w, by rw [seats _ own o]; exact c, t⟩
  · rw [show answer = _ from asked _ m, v, Option.bind_some, cut]; exact y slot
theorem seatsAlone (x) : ∀ own ∈ fileOf x, seatOf x = some own.1 := by obtain ⟨_, _ | _⟩ := x <;> rintro _ ⟨⟩; rfl
theorem seatsInTurn (x) : ∀ own ∈ fileInTurn x, seatInTurn x = some own.1 := by cases x; exacts [nofun, seatsAlone _]
theorem placed {I : Interface} {F budget} {v : ServiceView (I.withLinks F)} (within : v.ServedWithin budget) {t m f l} (e : v.batches[t]? = some (some m, some (.inl f), l)) :
    ∃ j, v.withoutLinks.batches[j]? = some (m, f, l.filterMap fun own => own.2.map (own.1, ·)) ∧ ∀ a p, (t, a, p) ∈ v.parts → (j, a, p) ∈ v.withoutLinks.parts := by
  have fine : ∀ x ∈ v.batches, ∀ g, x.2.1 = some (.inl g) → x.1.isSome := fun x mem g z => by
    obtain ⟨i, u⟩ := List.mem_iff_getElem?.1 mem; have := within i x u
    split at this; swap; · cases z.symm.trans this
    obtain ⟨⟨_, a, b⟩, -⟩ := this; cases z.symm.trans a; exact b.symm
  refine ⟨(v.turns.take t).count .batch, ?_, fun a p mem => List.mem_filterMap.2 ⟨_, mem, by simp [batchAt, ServiceView.turns, e]⟩⟩
  simp only [ServiceView.withoutLinks, ServiceView.turns]
  generalize v.batches = all at e fine
  induction all generalizing t with
  | nil => cases e
  | cons x rest ih =>
    obtain _ | t := t; · cases e; rfl
    have := ih e fun y mem => fine y (.tail _ mem); have z := fine x (.head _)
    obtain ⟨_ | _, _ | _ | _, _⟩ := x <;> first | exact this | (cases z _ rfl; done) | simpa using this
theorem only_at {I : Interface} {n} {M : Fin n → Type} {v : ServiceView (I.all M)} {t i m f l} (e : v.batches[t]? = some (⟨i, m⟩, f, l)) : ∃ j, (v.only i).batches[j]? = some (m, f, l) ∧ ∀ a p, (t, a, p) ∈ v.parts → (j, a, p) ∈ (v.only i).parts := by
  refine ⟨((v.batches.map (·.1.1)).take t).count i, ?_, fun a p mem => List.mem_filterMap.2 ⟨_, mem, by simp [e]⟩⟩
  simp only [ServiceView.only]
  generalize v.batches = all at e
  induction all generalizing t with
  | nil => cases e
  | cons x rest ih =>
    obtain _ | t := t; · cases e; simp
    have := ih e; by_cases c : x.1.1 = i <;> simpa [c] using this
theorem withLinks {L budget} {Takes : M × F → _} {TakesSlot} {v : ServiceView ((alone M P F).withLinks L)} (within : v.ServedWithin budget) (k : Openable fileOf (fun m f => some (m, f)) Takes TakesSlot v.withoutLinks) :
    Openable (M := Option M) (F := Option (F ⊕ L)) fileInTurn batchIn Takes TakesSlot v := by
  rintro turn (_ | m) (_ | f | f) l e _ ⟨⟩ all p
  obtain ⟨j, u, w⟩ := placed within e
  obtain ⟨x, y⟩ := k j m f _ u _ rfl all (w _ _ p)
  refine ⟨?_, y⟩
  rintro member (_ | package) m own o; · cases o
  exact x member package (List.mem_filterMap.2 ⟨_, m, rfl⟩) own o
theorem asRun {v : ServiceView (naming (proving M P F K))} (k : Openable file pick Takes TakesSlot (KL.asRun v)) : Openable (F := M × F) file (fun _ f => pick f.1 f.2) Takes TakesSlot v := fun turn m f l e =>
  k turn f.1 f.2 l (by simp only [KL.asRun, List.getElem?_map]; erw [e]; rfl)
theorem all {n} {M Z : Fin n → Type} {pick : ∀ i, M i → F → Option (Z i)} {Takes : ∀ i, Z i → _} {TakesSlot : ∀ i, Z i → _} {v : ServiceView ((proving Unit P F K).all M)} (k : ∀ i, Openable (P := P) file (pick i) (Takes i) (TakesSlot i) (v.only i)) :
    Openable (M := Σ i, M i) (Z := Σ i, Z i) file (fun m f => (pick m.1 m.2 f).map (⟨m.1, ·⟩)) (fun z => Takes z.1 z.2) (fun z => TakesSlot z.1 z.2) v := by
  rintro turn ⟨i, m⟩ f l e _ z all p
  obtain ⟨b, z', rfl⟩ := Option.map_eq_some_iff.1 z; obtain ⟨j, u, w⟩ := only_at e
  exact k i j m f l u b z' all (w _ _ p)
end VerifiableInference.Openable
namespace KL.Paths.Outer
open FlashProve FlashProve.Compiler VerifiableInference OnRequest
variable {Mode W S : Type} {modes : Modes (Mode × Tag) W S ℕ} {Y : Outer modes} {hash : Hash}
theorem OpensAt.committed {cs shared evidence slot bits} (k : Y.OpensAt hash cs shared evidence slot bits) : ∃ opening ∈ evidence[slot]?, Check.at (endRule.on hash) (Y.verifyCommitted cs slot bits shared opening) = some () :=
  let ⟨o, m, e⟩ := k; ⟨o, m, (Y.committed_iff ..).2 (by rw [e]; simp)⟩
theorem takes {cs prompt output evidence slot bits} {mine : Y.Proof} (check : (((Y.bitCheck false).underRule endRule).check cs prompt output mine).evaluate hash = true) (own : Y.slot mine = slot)
    (k : Y.OpensAt hash cs ((Y.bitCheck false).shared mine) evidence slot bits) (allows) : ∃ opening ∈ evidence[slot]?, allows mine.1.1 prompt → (((Y.verifier allows).underRule endRule).verify cs ⟨prompt, output, bits⟩ (mine, opening)).evaluate hash = true := by
  obtain ⟨o, m, e⟩ := k
  obtain ⟨a, b⟩ := of_decide_eq_true ((evaluate_bind ..).symm.trans ((evaluate_underRule ..).symm.trans check))
  refine ⟨o, m, fun yes => (evaluate_underRule ..).trans ((Y.verifier_iff ..).2 ((Y.verify_iff ..).2 ⟨⟨yes, b⟩, Option.eq_some_of_isSome a |>.trans rfl, (Y.committed_iff ..).2 ?_⟩))⟩
  rw [← Y.readSome_shared, own]; erw [e]; simp
theorem Batches.openable {Fit score slots Right first} {view : ServiceView (sealedProofs Mode Tag ℕ)} (k : Y.Batches Fit score slots Right hash first view) (m : first ∈ view.published.head?) (allows)
    (one : ∀ m member, ∀ s ∈ score m member, ∀ a b, Right m (s :: member.prompt) member.output a → Right m (s :: member.prompt) member.output b → a = b) :
    Openable fileOf (fun m f => some (m, f)) (Y.Takes allows score Right hash view.commitment view.published) (Y.TakesSlot slots hash view.commitment view.published) view := by
  rintro turn places file l e _ ⟨⟩ all p
  obtain ⟨evidence, reports, parts, each, members⟩ := k turn places file l e
  cases parts _ p
  refine ⟨?_, fun slot lt => let ⟨_, bits, u⟩ := each slot lt; let ⟨o, v, w⟩ := u.committed; ⟨first, m, o, v, bits, w⟩⟩
  rintro member ⟨slot, _ | client⟩ a _ ⟨⟩
  have g := members member slot _ a
  split at g; swap; · cases g
  obtain ⟨_, ⟨⟩, s, u, -, check, -, bits, -, right, own, opens, _, named, is⟩ := g
  cases one _ _ s u _ _ right is
  obtain ⟨o, v, w⟩ := takes check own opens allows
  exact ⟨(o, reports[slot]?), congrArg (Option.map _) v, first, m, s, u, bits, named, right, w⟩
end KL.Paths.Outer
namespace KL.Final.Bits.Proof
open FlashProve FlashProve.Compiler FlashProve.Compiler.Bits VerifiableInference
variable {I : Interface} {A B C X : Type} [Inhabited I.Package] {S : ServiceSimulator I A B} {ask : I.Ask} {seat : I.Package → Option ℕ} {ok : A → Prop} {served : A → List ℕ} {bit : B → ℕ → C} {s : Service I} {leak : VerifiableInference.Batch I.Mode → PMF (A × B)} {limits : Limits I.Mode} {ε : ℝ≥0∞}
theorem hides {piece : I.Part → ℕ → Option X} (g : Sealed S ask piece seat ok served bit (2 ^ 24)) (fine : ∀ b, ∀ told ∈ (leak b).support, ok told.1) (zk : ZeroKnowledgeBy S s leak limits ε)
    (few : limits.batches ≤ 2 ^ 30 ∧ limits.queries ≤ 2 ^ 64 ∧ 2 ^ 30 ≤ limits.parts) (parts) : ZeroKnowledgeBy g.simulator (s.withBits ask piece seat) (bitsLeak served bit leak) { limits with parts } (ε + limits.batches / 2 ^ 166) :=
  (g.hides fine (few.1.trans few.2.2) zk parts).mono' (add_le_add le_rfl (le_trans (by have := few.2.1; gcongr) (bitsPrice few.1)))
theorem serves {piece : I.Part → ℕ → Option SlotOpening} (g : Sealed S ask piece seat ok served bit (2 ^ 24)) (fine : ∀ b, ∀ told ∈ (leak b).support, ok told.1) {Served Taken} (taken : ∀ hash below view, Served hash below → Bits.Shows ask piece seat below view → Taken hash view)
    (k : HoldsInEveryRun s limits Served ∧ ZeroKnowledgeBy S s leak limits ε) (few : limits.batches ≤ 2 ^ 30 ∧ limits.queries ≤ 2 ^ 64 ∧ 2 ^ 30 ≤ limits.parts) :
    ServesWithBits ask piece seat s limits Served Taken g.simulator (bitsLeak served bit leak) (ε + limits.batches / 2 ^ 166) :=
  ⟨fun run h view seen => let ⟨u, a, b⟩ := holds (few.1.trans few.2.2) k.1 limits.parts run h view seen; ⟨taken h u view a b, u, a, b⟩, hides g fine k.2 few limits.parts⟩
theorem turns [Lifetime] : Lifetime.turns ≤ 2 ^ 30 ∧ 2 ^ 64 ≤ 2 ^ 64 ∧ 2 ^ 30 ≤ 2 ^ 64 := ⟨Lifetime.most, le_rfl, by norm_num⟩
theorem numbers {M} (b : VerifiableInference.Batch M) : (Provider.numbers b).Pairwise (· ≤ ·) :=
  List.Pairwise.sublist (List.filter_sublist.map _) (by rw [List.zipIdx_map_snd]; exact List.pairwise_le_range')
end KL.Final.Bits.Proof
