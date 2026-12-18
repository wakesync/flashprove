-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
FaceProof/IopSound.lean: a layout keeps the state function, at the credited errors; rounds that follow a layout are their proof system in it.
-/
import Face.RoundLink
import FaceProof.IopStrip

set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical

namespace FlashProve.Iop.Proof
open VerifiableInference Compiler

variable {Name α Label : Type}

theorem mean_ofFn {names : List Label} (distinct : names.Nodup) {n : ℕ} (length : names.length = n) (f : List Bytes → ℝ≥0∞) :
    mean names f = ∑' v : Fin n → Digest, PMF.uniformOfFintype (Fin n → Digest) v * f (List.ofFn fun i => digestBytes (v i)) := by
  subst length
  let e := distinct.getEquiv names
  rw [mean, ← (Equiv.arrowCongr e (Equiv.refl Digest)).tsum_eq]
  refine tsum_congr fun v => ?_
  simp only [PMF.uniformOfFintype_apply, Fintype.card_congr (Equiv.arrowCongr e (Equiv.refl Digest)).symm]
  congr 2
  refine List.ext_getElem (by simp) fun i h h' => ?_
  simp only [List.getElem_map, List.getElem_attach, List.getElem_ofFn, Equiv.arrowCongr_apply, Equiv.coe_refl, Function.comp, id]
  congr 2
  exact e.symm_apply_eq.2 rfl

theorem mean_distinct {names : List Label} (distinct : names.Nodup) {n : ℕ} (length : names.length = n) (f : List Bytes → ℝ≥0∞) :
    mean names f = mean (List.range n) f := by
  rw [mean_ofFn distinct length, mean_ofFn List.nodup_range List.length_range]

theorem chance_mean (names : List Label) (event : List Bytes → Prop) : chance names event = mean names fun c => if event c then 1 else 0 := by
  rw [chance, eventProbability, PMF.toOuterMeasure_apply, mean]
  refine tsum_congr fun v => ?_
  by_cases h : event (names.attach.map fun name => digestBytes (v name)) <;> simp [Set.indicator, h]

theorem chance_distinct {names : List Label} (distinct : names.Nodup) {n : ℕ} (length : names.length = n) (event : List Bytes → Prop) :
    chance names event = chance (List.range n) event := by
  rw [chance_mean, chance_mean, mean_distinct distinct length]

theorem chance_mono {names : List Label} {p q : List Bytes → Prop} (h : ∀ c, p c → q c) : chance names p ≤ chance names q :=
  MeasureTheory.OuterMeasure.mono _ fun _ m => h _ m

theorem chance_never {names : List Label} {event : List Bytes → Prop} (all : ∀ c, event c) (e : ℝ≥0∞) : chance names (¬ event ·) ≤ e := by
  simp [chance, eventProbability, all]

theorem mean_le {names : List Label} {f g : List Bytes → ℝ≥0∞} (h : ∀ c, f c ≤ g c) : mean names f ≤ mean names g :=
  ENNReal.tsum_le_tsum fun _ => mul_le_mul_right (h _) _

theorem mean_fixed (names : List Label) (c : ℝ≥0∞) : mean names (fun _ => c) = c := by rw [mean, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

/-- The errors from the toss j on. -/
def creditFrom (layout : Layout) (j : ℕ) (errors : List ℝ≥0∞) : List ℝ≥0∞ := errors.mapIdx fun i error => error / 2 ^ layout.work (j + i)

theorem creditFrom_zero (layout : Layout) (errors) : creditFrom layout 0 errors = layout.credit errors := by simp [creditFrom, Layout.credit]

theorem creditFrom_tail (layout : Layout) (j errors) : (creditFrom layout j errors).tail = creditFrom layout (j + 1) errors.tail := by
  cases errors <;> simp [creditFrom, List.mapIdx_cons, Nat.add_assoc, Nat.add_comm 1]

theorem creditFrom_head (layout : Layout) (j errors) : 2 ^ layout.work j * (creditFrom layout j errors).headD 0 = errors.headD 0 := by
  cases errors
  · simp [creditFrom]
  · simp only [creditFrom, List.mapIdx_cons, List.headD_cons, Nat.add_zero]
    exact ENNReal.mul_div_cancel (by simp) (by simp)

variable [DecidableEq Name]

theorem answers_congr {o o' : List (Name × Oracle)} {names : List Name} (same : ∀ name ∈ names, o.lookup name = o'.lookup name) (places) :
    answers o names places = answers o' names places := by
  unfold answers
  induction names with
  | nil => rfl
  | cons n l ih => rw [List.mapM_cons, List.mapM_cons, same n List.mem_cons_self, ih fun m h => same m (List.mem_cons_of_mem _ h)]

theorem lookup_cons_congr {β : Type} {o o' : List (Name × β)} {other : Name} (same : ∀ name ≠ other, o.lookup name = o'.lookup name) (new word) :
    ∀ name ≠ other, ((new, word) :: o).lookup name = ((new, word) :: o').lookup name := fun name h => by
  rw [List.lookup_cons, List.lookup_cons, same name h]

/-- A verifier does not read the oracle of a name that it avoids. -/
theorem enforces_congr {claim : α → Prop} {other : Name} (v : Verifier Name α) : ∀ {o o' errors}, v.Avoids other →
    (∀ name ≠ other, o.lookup name = o'.lookup name) → (v.Enforces claim o errors ↔ v.Enforces claim o' errors) := by
  induction v with
  | accept | reject => intros; rfl
  | message _ _ ih => exact fun w same => forall₂_congr fun m _ => ih m (w m) same
  | oracle _ _ _ ih => exact fun w same => forall₂_congr fun _ _ => ih w.2 (lookup_cons_congr same _ _)
  | toss _ _ ih => intro _ _ _ w same; simp only [Verifier.Enforces, fun c e => ih c (errors := e) (w c) same]
  | query _ _ _ ih =>
    intro _ _ _ w same
    simp only [Verifier.Enforces, answers_congr (fun n h => same n fun e => w.1 (e ▸ h)), fun c e => ih c (errors := e) (w.2 c) same]

theorem lookup_seal {β : Type} (word other : Name) (a b : β) : ∀ name ≠ other, [(word, a), (other, b)].lookup name = [(word, a)].lookup name :=
  fun name h => by simp [List.lookup_cons, beq_eq_false_iff_ne.2 h]

theorem enforces_mono {claim claim' : α → Prop} (imp : ∀ a, claim a → claim' a) (v : Verifier Name α) :
    ∀ {o errors}, v.Enforces claim o errors → v.Enforces claim' o errors := by
  induction v with
  | accept => exact imp _
  | reject => exact id
  | message _ _ ih | query _ _ _ ih => exact fun h m l => ih m (h m l)
  | oracle _ _ _ ih => exact fun h m l => ih (h m l)
  | toss _ _ ih => exact fun h => (chance_mono fun c no yes => no (ih c yes)).trans h

theorem enforces_all {claim : α → Prop} (all : ∀ a, claim a) (v : Verifier Name α) : ∀ o errors, v.Enforces claim o errors := by
  induction v with
  | accept => exact fun _ _ => all _
  | reject => exact fun _ _ => trivial
  | message _ _ ih | query _ _ _ ih => exact fun _ _ m _ => ih m _ _
  | oracle _ _ _ ih => exact fun _ _ _ _ => ih _ _
  | toss _ _ ih => exact fun _ _ => chance_never (fun c => ih c _ _) _

theorem enforces_dress {layout : Layout} (distinct : layout.Distinct) {claim : α → Prop} (v : Verifier Name α) :
    ∀ i j k o errors, (v.dress layout i j k).Enforces claim o (creditFrom layout j errors) ↔ v.Enforces claim o errors := by
  induction v with
  | accept | reject => intros; rfl
  | message _ _ ih => exact fun _ _ _ _ _ => forall₂_congr fun m _ => ih m _ _ _ _ _
  | oracle _ _ _ ih => exact fun _ _ _ _ _ => forall₂_congr fun _ _ => ih _ _ _ _ _
  | query _ _ _ ih => exact fun _ _ _ _ _ => forall₂_congr fun m _ => ih m _ _ _ _ _
  | toss count next ih =>
    intro i j k o errors
    have toss : ∀ E : List ℝ≥0∞, E.tail = (creditFrom layout j errors).tail → E.headD 0 = errors.headD 0 →
        (((layout.cells j).elim (.coins count fun coins => (next coins).dress layout i (j + 1) k) fun cell =>
          .draw ((List.range count).map cell) fun coins => (next coins).dress layout i (j + 1) k : Rounds Name α).Enforces claim o E ↔
          (Verifier.toss count next).Enforces claim o errors) := by
      intro E tail head
      cases e : layout.cells j with
      | none => simp only [Option.elim, Rounds.Enforces, Verifier.Enforces, tail, head, creditFrom_tail, ih]
      | some cell =>
        simp only [Option.elim, Rounds.Enforces, Verifier.Enforces, tail, head, creditFrom_tail, ih]
        rw [chance_distinct (List.nodup_range.map (distinct j cell e)) (n := count) (by simp)]
    have head := creditFrom_head layout j errors
    rw [Verifier.dress]
    split
    · next z => exact toss _ rfl (by rw [← head, z]; simp)
    · refine toss _ (by simp) ?_
      rw [← head]; cases creditFrom layout j errors <;> simp

theorem enforcesDressed {verifier : Verifier Name α} {one : Layout} (distinct : one.Distinct) {claim oracles errors} :
    (verifier.dress one 0 0 0).Enforces claim oracles (one.credit errors) ↔ verifier.Enforces claim oracles errors := by
  rw [← creditFrom_zero, enforces_dress distinct]

/-! ## A committed secret -/

variable {Secret Weights Safeguard Verdict : Type}

omit [DecidableEq Name] in
theorem extract_sampled (scheme : Scheme Name Secret) {point : Bytes} (p : point.length = 32) (answer word) :
    scheme.extract (sampled (point ++ answer) word) = scheme.decode point answer word := by
  simp [Scheme.extract, sampled, ← p]

/-- The rounds behind the seal, at a seal of the right form. -/
theorem enforces_rounds {scheme : Scheme Name Secret} {layout : SchemeLayout Name} (ne : layout.sealName ≠ scheme.word.1)
    (w : ∀ linking string second point answer, (scheme.proof linking string second point answer).Avoids layout.sealName)
    {linking string options} (distinct : (layout.proof linking (isSecond options)).Distinct) {root point : Bytes} (r : root.length = 32) (p : point.length = 32)
    {answer word claim} (errors : Bool → Bool → List ℝ≥0∞) :
    (scheme.rounds layout linking string options).Enforces claim [(scheme.word.1, word), (layout.sealName, [root ++ (point ++ answer)])]
      (layout.credit errors linking options) ↔
    (scheme.proof linking string (isSecond options) point answer).Enforces claim [(scheme.word.1, word)] (errors linking (isSecond options)) := by
  have found : answers [(scheme.word.1, word), (layout.sealName, [root ++ (point ++ answer)])] [layout.sealName] [0] = some [[root ++ (point ++ answer)]] := by
    simp [answers, List.lookup_cons, beq_eq_false_iff_ne.2 ne]
  have a : ((root ++ (point ++ answer)).drop 32).take 32 = point := by rw [← r, List.drop_left, r, ← p, List.take_left]
  have b : (root ++ (point ++ answer)).drop 64 = answer := by
    rw [← List.append_assoc, List.drop_left' (by simp [r, p])]
  simp only [Scheme.rounds, Rounds.Enforces, found, Option.some.injEq, forall_eq', List.flatten_cons, List.flatten_nil, List.append_nil, a, b,
    SchemeLayout.credit, enforcesDressed distinct]
  exact enforces_congr _ (w _ _ _ _ _) (lookup_seal _ _ _ _)

theorem Ties.dress {scheme : Scheme Name Secret} {layout : SchemeLayout Name} {bound errors} (regular : scheme.Regular layout bound errors)
    {string tied} (ties : scheme.Ties string errors tied) : ∃ Established : Oracle → Prop, ∀ anchor point, (scheme.dress layout).anchor.2.Holds anchor →
      point.length = 32 → scheme.Separates anchor point →
      (scheme.dress layout).salted.EstablishesAt string (layout.credit errors false) Established (fun anchor => tied (scheme.extract anchor)) anchor point ∧
      ((scheme.dress layout).salted.via ⟨layout.linkLabel, scheme.rounds layout true⟩).TiesAt string (layout.credit errors true)
        (fun anchor data copy => Established anchor → tied (scheme.extract anchor) data copy) anchor point := by
  obtain ⟨Established, ties⟩ := ties
  refine ⟨fun s => Established s.tail ((s.headD []).take 32) ((s.headD []).drop 32), fun anchor point h p sep => ?_⟩
  have shown : ∀ answer, Established (sampled (point ++ answer) anchor).tail (((sampled (point ++ answer) anchor).headD []).take 32)
      (((sampled (point ++ answer) anchor).headD []).drop 32) = Established anchor point answer := fun answer => by simp [sampled, ← p]
  constructor <;> intro options root answer copies r a c
  · show Rounds.Enforces _ (if _ then _ else _) _ _
    split
    swap
    · trivial
    refine (enforces_rounds regular.sealName.1 regular.sealName.2 (regular.cells _ _) r p errors).2 ?_
    simp only [shown, extract_sampled scheme p]
    exact (ties anchor point answer copies _ h p sep a c).1
  · refine (enforces_rounds regular.sealName.1 regular.sealName.2 (regular.cells _ _) r p errors).2 ?_
    simp only [shown, extract_sampled scheme p]
    exact enforces_mono (fun _ t l copy v one two f s => t s l copy v one two f) _ (ties anchor point answer copies _ h p sep a c).2

theorem rounds_mono {claim claim' : α → Prop} (imp : ∀ a, claim a → claim' a) (r : Rounds Name α) :
    ∀ {o errors}, r.Enforces claim o errors → r.Enforces claim' o errors := by
  induction r with
  | accept => exact imp _
  | reject => exact id
  | message _ _ ih | query _ _ _ _ ih => exact fun h m l => ih m (h m l)
  | oracle _ _ _ ih => exact fun h m l => ih (h m l)
  | coins _ _ ih | draw _ _ ih => exact fun h => (chance_mono fun c no yes => no (ih c yes)).trans h
  | work _ _ ih => exact ih

theorem EstablishesAt.tiesAt {part : Committed Name Secret} {string errors Established tied anchor point} (h : part.EstablishesAt string errors Established tied anchor point) :
    part.TiesAt string errors tied anchor point := fun options root answer copies r a c => rounds_mono (fun _ => And.right) _ (h options root answer copies r a c)

omit [DecidableEq Name] in
theorem mem_laidOut {iop : Protocol Weights Safeguard Verdict} {layout : ProtocolLayout iop.Name} {part} (mem : part ∈ (iop.laidOut layout).safeguard) :
    ∃ scheme ∈ iop.safeguard, part = (scheme.dress layout.safeguard).salted := by
  simp only [Option.map_map, Option.mem_def, Option.map_eq_some_iff] at mem
  obtain ⟨s, e, rfl⟩ := mem
  exact ⟨s, e, rfl⟩

omit [DecidableEq Name] in
theorem laidOutRoundByRound {iop : Protocol Weights Safeguard Verdict} {layout : ProtocolLayout iop.Name} {goal errors bounds}
    (sound : iop.RoundByRound goal errors) (regular : iop.Regular layout errors bounds) :
    ∃ compiled : (iop.laidOut layout).RoundByRound iop.model.extract iop.extractSafeguard goal bounds, compiled.Regular ∧ compiled.Good = sound.Good ∧
      ∀ total, iop.RegularLinks layout errors total → Nonempty (compiled.WithLinks (iop.links layout) total) := by
  have other : ∀ scheme ∈ iop.safeguard, iop.extractSafeguard = scheme.extract := fun s e => funext fun _ => by
    rw [Protocol.extractSafeguard, Option.mem_def.1 e]; rfl
  have model := fun string good => Ties.dress regular.model (sound.model string good)
  have guard := fun string good scheme mem => Ties.dress (regular.safeguard scheme mem) (sound.safeguard string good scheme mem)
  refine ⟨{ Good := sound.Good, Fixes := sound.Fixes, FixesSafeguard := sound.FixesSafeguard, Separates := iop.model.Separates
            SeparatesSafeguard := iop.safeguard.elim (fun _ _ => True) (·.Separates), sampleError := errors.sample
            modelErrors := layout.model.credit errors.model false, safeguardErrors := layout.safeguard.credit errors.safeguard false
            batchErrors := fun options => (layout.online options).credit (errors.online options)
            total := regular.total
            sample := ⟨sound.sample.1, fun part mem => ?_⟩, string := ?_, model := ?_, safeguard := ?_, batch := ?_ }, ?_, rfl, ?_⟩
  · obtain ⟨s, e, rfl⟩ := mem_laidOut mem
    rw [Option.mem_def.1 e]; exact sound.sample.2 s e
  · exact (chance_distinct regular.pieces.2.1 regular.pieces.1 _).trans_le (sound.string.trans regular.string)
  · exact fun string good anchor point h p sep => EstablishesAt.tiesAt ((model string good).choose_spec anchor point h p sep).1
  · intro string good part mem anchor point h p sep
    obtain ⟨s, e, rfl⟩ := mem_laidOut mem
    rw [Option.mem_def.1 e] at sep
    rw [other s e]
    exact EstablishesAt.tiesAt ((guard string good s e).choose_spec anchor point h p sep).1
  · intro string good options data data' copy copy' slots h h'
    refine (enforcesDressed (regular.online options).1).2 ?_
    have := sound.online string good options data data' copy copy' slots h fun s e => h' (s.dress layout.safeguard).salted (by simp [Option.mem_def.1 e])
    cases e : iop.safeguard <;> simp [e] at this ⊢ <;> exact this
  · refine ⟨regular.model.rounds false, fun part mem => ?_, regular.sample, fun _ options _ _ => (regular.online options).2 _ _ _, ?_, regular.words, regular.label, ?_,
      regular.pieces.2.2⟩
    · obtain ⟨s, e, rfl⟩ := mem_laidOut mem
      exact (regular.safeguard s e).rounds false
    · obtain ⟨short, long, h⟩ := regular.masks
      refine ⟨short, long, fun options => (h options).imp fun _ h => ⟨h.1, fun string data data' oracles => ?_⟩⟩
      exact (enforcesDressed (errors := []) (regular.online options).1).2 (h.2 string data data' oracles)
    · have := regular.labels
      cases e : iop.safeguard <;> simp [e] at this ⊢ <;> exact this
  · intro total links
    refine ⟨⟨layout.model.credit errors.model true, layout.safeguard.credit errors.safeguard true, ⟨?_, regular.model.rounds true⟩, fun part mem => ?_, ?_, ?_⟩⟩
    · exact ⟨fun string => if good : sound.Good string then (model string good).choose else fun _ => True, fun string good => by
        simp only [dif_pos (show sound.Good string from good)]; exact (model string good).choose_spec⟩
    · obtain ⟨s, e, rfl⟩ := mem_laidOut mem
      have l : (iop.links layout).safeguard = ⟨layout.safeguard.linkLabel, s.rounds layout.safeguard true⟩ := by
        simp only [Protocol.links, Option.mem_def.1 e]; rfl
      simp only [l, other s e, Option.mem_def.1 e, Option.elim]
      exact ⟨⟨fun string => if good : sound.Good string then (guard string good s e).choose else fun _ => True, fun string good => by
        simp only [dif_pos (show sound.Good string from good)]; exact (guard string good s e).choose_spec⟩, (regular.safeguard s e).rounds true⟩
    · have := links.labels
      cases e : iop.safeguard <;> simp [e, Protocol.links] at this ⊢ <;> exact this
    · intro a a' b b' c
      have := links.sum a a' b b' c
      dsimp only at this ⊢
      cases e : iop.safeguard <;> simp [e] at this ⊢ <;> exact this

omit [DecidableEq Name] in
theorem laidOutOpens {iop : Protocol Weights Safeguard Verdict} {layout : ProtocolLayout iop.Name} (decodes : iop.model.Decodes)
    (regular : (iop.model.word.2.tree layout.model.word).Regular) : (iop.laidOut layout).model.Opens iop.model.extract :=
  ⟨regular, fun string secret randomness => ⟨(decodes string secret randomness.1).1, fun point p =>
    ⟨((decodes string secret randomness.1).2 point p).1, (extract_sampled _ p _ _).trans ((decodes string secret randomness.1).2 point p).2⟩⟩⟩

end FlashProve.Iop.Proof
