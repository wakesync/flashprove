-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/AnyRoster.lean: guarded systems in which equal first bytes mean equal programs are members of one family. -/
import KL.AnyFiles
import KL.AnyPrograms
noncomputable section
namespace KL.Guarded
open Function FlashProve FlashProve.Compiler VerifiableInference AnyFiles
open scoped ENNReal NNRat
variable {p : ℕ} [Big p] {I : Type} (S : I → Guarded p) (m : ∀ i, (S i).Mode) (wide : I → List Token → List Token → Option (ℕ → Leaves (ZMod p))) (i : I) (σ : Bytes → HashCore.Dig)
abbrev strungAt : Guarded p := (S i).at ((S i).index.pieces.map (σ · |>.bytes))
/-- Only the data that the one-time programs list. -/
def _root_.KL.System.masked (A : System p) : System p := { A with onceData i := if i ∈ A.once.book.base then A.onceData i else 0 }
theorem masked_proof (A : System p) (t) : A.masked.proofOnce t = A.proofOnce t := by
  have : A.masked.seen false A.masked.onceData = A.seen false A.onceData := by
    funext z ans i; exact if_congr .rfl rfl (if_congr .rfl rfl (if_congr .rfl rfl (if_ctx_congr .rfl (fun m => if_pos m) fun _ => rfl)))
  funext _ _; unfold System.proofOnce; rw [this]; rfl
def half : Bool → System p | false => (S i).model | true => (strungAt S i σ).safe.masked
def loaded (A : System p) (point answer : Bytes) (word : Oracle) := A.load word (readLeaf [1, A.rows - 1] answer) (samplePoints p point) false
abbrev Twin (b : Bool) := {j // (half S i σ b).SameOnce (half S j σ b)}
/-- The system with clients that take more requests. -/
abbrev widened : Guarded p := { strungAt S i σ with inputs _ := wide i }
abbrev Mate := {j // SameBatch (widened S wide i σ) (m i) (strungAt S j σ) (m j)}
def tiedAll (b : Bool) (x : Bytes × Bytes × Oracle) (data : Bytes × Bytes) (copy : Oracle) : Prop := ∀ j : Twin S i σ b, let A := half S j σ b; let w := loaded A x.1 x.2.1 x.2.2; A.Format w ∧ A.Fixes data.1 copy w
def member : AnyFiles.Member ℕ (System.Outcome p) ℕ := let A := S i
  { W := A.model.Weights, G := A.Bare, pieces := A.index.pieces, model := (A.model.scheme.dress A.model.schemeLayout).salted, guard := (A.indexScheme.dress A.guardLayout).salted
    link := ⟨"link", A.model.scheme.rounds A.model.schemeLayout true⟩, link' := ⟨"link2", A.indexScheme.rounds A.guardLayout true⟩, configuration := A.describe (m i), slots := A.slots
    masks := 16 * volume A.maskShape, verdictMasks := 16 * volume A.maskShape, rounds s o x y := ((A.at s).proofBatch (m i) (Iop.isSecond o) x.1 y.1).dress (A.batchLayout (Iop.isSecond o)) 0 0 0
    holds := A.client (m i), verdict := A.read (m i), extract := A.model.scheme.extract, extract' := A.indexScheme.extract, Sep := A.model.scheme.Separates, Sep' := A.indexScheme.Separates
    tied σ b a := tiedAll S i σ b ((a.headD []).take 32, (a.headD []).drop 32, a.tail)
    shown σ x y word word' entries outcome := ∀ j : Mate S m wide i σ, let B := strungAt S j σ; ∀ (w : B.model.Weights) (s : B.safe.Weights), B.model.Fixes x.1 word w.1 → B.safe.Fixes y.1 word' s.1 → ∀ slot < B.slots,
      ∀ prompt : List Token, prompt.tail = (entries slot).prompt → B.client (m j) outcome slot (entries slot).masks prompt (entries slot).output → B.Gives (m j) w.1 s.1 outcome slot (entries slot) prompt
    claim w := A.toSystem.relation w (m i), IsRight w s := A.IsRight (m i) w.1 s.1 }
/-- **Equal first bytes mean equal programs**, where the texts behind them are known. -/
structure Alike (more : Bytes → List HashCore.Dig) (Known : I → AnyFiles.Step → HashCore.Game.Log → Prop) : Prop where
  wider : ∀ i, (∀ slot x y, ∀ mine ∈ (wide i x y).map (· slot), ∀ l ∈ (S i).mute.1, mine l = 0) ∧ ∀ x y, ∀ z ∈ (S i).inputs (m i) x y, z ∈ wide i x y
  early : ∀ i σ k e L H, HashCore.Game.Good (places more) H → e :: L <:+ H → (member S m wide i).Starts σ (e :: L) k → Known i k H → Known i k (e :: L)
  once : ∀ i j σ b l L, HashCore.Game.Good (places more) L → Known i (some (b, some l)) L → Known j (some (b, some l)) L → let A := half S i σ b; let B := half S j σ b; A.bound ++ A.frame = B.bound ++ B.frame → A.SameOnce B
  point : ∀ i j σ b L, HashCore.Game.Good (places more) L → Known i (some (b, none)) L → Known j (some (b, none)) L → let A := half S i σ b; let B := half S j σ b; A.frame = B.frame → A.code = B.code ∧ A.rows = B.rows ∧ A.pt = B.pt
  batch : ∀ i j σ L, HashCore.Game.Good (places more) L → Known i none L → Known j none L → (S i).describe (m i) = (S j).describe (m j) → (S i).frame = (S j).frame → (S i).guardFrame = (S j).guardFrame →
    SameBatch (widened S wide i σ) (m i) (widened S wide j σ) (m j)
theorem itself (b) : (half S i σ b).SameOnce (half S i σ b) := ⟨rfl, rfl, rfl, rfl, fun _ _ _ _ _ _ _ _ _ => rfl⟩
def raw (A : System p) (b : Bool) : Iop.Scheme ℕ (Bytes × Bytes × Oracle) :=
  { A.scheme with copy := (bif b then guardWord else given, A.scheme.copy.2), Randomness := Unit, encode := fun _ _ _ _ => [], answer := fun _ _ _ _ => [], decode := fun x y z => some (x, y, z)
                  offline := fun _ s => A.proofOnce (A.tie false s), link := fun _ s => A.proofOnce (A.tie true s) }
def lay (L : Iop.SchemeLayout ℕ) : Bool → Iop.SchemeLayout ℕ | false => L | true => { L with label := "safeguard", linkLabel := "link2", sampleLabel := "sample2" }
theorem raw_regular {round : ℚ≥0} (A : System p) (b) (count : ∀ l s, ∀ e ∈ (A.credited false (A.tie l s).moves).map up, e ≤ up round) : (raw A b).Regular (lay A.schemeLayout b) (up round) A.errors.model := by
  cases b
  · have r := A.named_regular given "weights" "link" "sample" count fun l m => labels_small l (by revert l; decide)
    exact ⟨⟨r.1.1, fun l => by have := r.1.2 l; cases l <;> exact this⟩, r.2, fun l => by have := r.3 l; cases l <;> exact this⟩
  · have r := A.named_regular guardWord _ _ _ count labels_short
    exact ⟨⟨r.1.1, fun l => by have := r.1.2 l; cases l <;> exact this⟩, r.2, fun l => by have := r.3 l; cases l <;> exact this⟩
theorem side_eq (b) : let A := half S i σ b; let L := lay A.schemeLayout b
    (member S m wide i).side σ b = ⟨AnyFiles.bare ((raw A b).dress L).salted [], ⟨L.linkLabel, fun _ => (raw A b).rounds L true []⟩, (raw A b).Separates, (member S m wide i).tied σ b, none, fun _ => ∀ k ∈ (none : Option (Key ℕ)), True⟩ := by
  cases b
  · have e (l) : (S i).model.scheme.rounds (S i).model.schemeLayout l ((member S m wide i).string σ) = (raw (S i).model false).rounds (S i).model.schemeLayout l [] := by cases l <;> rfl
    simp only [AnyFiles.Member.side, half, lay, ← e]; congr 1
  · have e (l) : (S i).indexScheme.rounds (S i).guardLayout l ((member S m wide i).string σ) = (raw (strungAt S i σ).safe.masked true).rounds (S i).guardLayout l [] := by
      funext o; simp only [Iop.Scheme.rounds, index_proof, ← masked_proof (Guarded.safe _)]; cases l <;> rfl
    have z : lay (half S i σ true).schemeLayout true = (S i).guardLayout := rfl
    simp only [z]
    refine congr (congr (congr (congr (congr (congrArg AnyFiles.Side.mk ?_) ?_) rfl) rfl) rfl) rfl
    · show AnyFiles.bare ((S i).indexScheme.dress (S i).guardLayout).salted ((member S m wide i).string σ) = _
      simp only [AnyFiles.bare, Iop.Scheme.dress, e]; rfl
    · exact congrArg (LinkProof.mk "link2" fun _ => ·) (e true)
variable {S m wide} {more Known} {round total : ℚ≥0} (T : ServiceTypes) (proof : T.Package → ProofFiles) (c : ∀ i, (S i).Vouched round total) (k : Alike S m wide more Known)
include c
theorem half_ok (b) : let A := half S i σ b; (A.accepts ∧ Certified A.toGround A.certs) ∧ A.once.book.OneSetting A.toGround A.onceData ∧ A.Formats := by
  cases b
  exacts [⟨⟨(sides (c i).passes).1, (c i).distance.1⟩, ((c i).settled []).1.1, ((c i).forces []).1.1⟩, ⟨⟨(sides (c i).passes).2, (c i).distance.1⟩, fun τ k => ((c i).settled _).2.1 τ fun j m => (k j m).trans (if_pos m), fun τ k => ((c i).forces _).2.1.1 τ fun j m => (k j m).trans (if_pos m)⟩]
theorem side_sound (b fine) : let A := half S i σ b; let L := lay A.schemeLayout b; ∃ est, ((member S m wide i).side σ b).Sound (up round) fine (L.credit A.errors.model false, L.credit A.errors.model true, est) := by
  intro A L
  have r : (raw A b).Regular L (up round) A.errors.model := raw_regular A b (by have := (Pair.bounded_round (c i).count.1).2.1 b; cases b <;> exact this)
  have : Nonempty (Twin S i σ b) := ⟨⟨i, itself ..⟩⟩
  have yes := (half_ok i σ c b).1
  have t : (raw A b).Ties [] A.errors.model fun x data copy => ∀ y ∈ x, tiedAll S i σ b y data copy := by
    refine ⟨fun word point answer => ∀ j : Twin S i σ b, (half S j σ b).Format (loaded A point answer word), fun word point answer copies second _ _ apart _ _ => ?_⟩
    intro Tied
    have tied index (format : ∀ j : Twin S i σ b, (half S j σ b).Format (loaded A point answer word)) (fixes : A.Fixes index (copies 1) (loaded A point answer word)) : Tied index := by
      rintro - n _ a z - _ ⟨⟩ j
      obtain rfl : n = 1 := le_antisymm z a
      have e := j.2.eq yes.1 (half_ok j.1 σ c b).1.1
      dsimp only; rw [loaded, ← e.2.2.1, ← e.2.2.2, ← show A.rows = (half S j σ b).rows from congrArg (·.2.2.1) j.2.sizes]; exact ⟨format j, fixes⟩
    exact ⟨System.once_all (fun j : Twin S i σ b => j.2) yes.1 yes.2 (fun j => (half_ok j.1 σ c b).2) false second answer (copies 1) apart fun index a z => ⟨a rfl, tied index (a rfl) z⟩,
      System.once_all (fun j : Twin S i σ b => j.2) yes.1 yes.2 (fun j => (half_ok j.1 σ c b).2) true second answer (copies 1) apart fun index _ z a => tied index a z⟩
  obtain ⟨est, t⟩ := Iop.Proof.Ties.dress r t
  simp only [Iop.Scheme.extract, show ∀ x y z, (raw A b).decode x y z = some (x, y, z) from fun _ _ _ => rfl, Option.mem_def, Option.some.injEq, forall_eq'] at t
  rw [side_eq]
  exact ⟨est, ⟨(r.3 false).1, (r.3 false).2.1, fun _ => (r.3 false).2.2.1 [], (r.3 false).2.2.2⟩, ⟨(r.3 true).1, (r.3 true).2.1, fun _ => (r.3 true).2.2.1 [], (r.3 true).2.2.2⟩, fun _ a z x y w => ⟨fun _ _ _ => (t a z x y w).1, (t a z x y w).2⟩⟩
include k T proof in
theorem top_plain {fine : Prop} (told : fine → ∀ F, let A := strungAt S i σ; ∀ f ∈ A.index.sure ++ A.index.far, f.Says { A.toGround with Format := F } (A.batchData (m i)) 0) :
    ((member S m wide i).top σ).Sound (up round) fine fun o => ((S i).batchLayout (Iop.isSecond o)).credit ((S i).chances.online o) :=
  have r := ((c i).regular T proof (m i)).online
  ⟨fun o x y => (r o).2 .., fun ok o x y word word' entries _ _ _ _ _ => (Iop.Proof.enforcesDressed (r o).1).2 (batch_all (fun j : Mate S m wide i σ => j.2) (c i).passes (fun j => (c j).passes)
    ⟨(c i).distance.1, ⟨(c i).distance.2.1.1, fun _ => ⟨nofun, fun _ _ => nofun⟩⟩, fun _ => (k.wider i).1, (c i).distance.2.2.2⟩ (told ok)
    (fun j => ⟨((c j).settled _).1.2 _, ⟨((c j).forces _).1.2 _, ((c j).forces _).2.2 _⟩, fun _ => carries_batch (c j).granted _⟩) ..)⟩
include k T proof in
theorem roster {fine} (told : ∀ i σ, fine σ → ∀ F, let A := strungAt S i σ; ∀ f ∈ A.index.sure ++ A.index.far, f.Says { A.toGround with Format := F } (A.batchData (m i)) 0) : Roster (member S m wide) (up round) (up total) fine more Known where
  early := k.early
  labels _ _ b := by cases b <;> exact ⟨fun l => by cases l <;> rfl, rfl, rfl⟩
  pieces i := (pieces_ok (c i).passes).2.2
  slots i := (show (S i).slots < _ from (of_decide_eq_true (c i).passes).2.1).le
  words i _ _ _ _ _ h := (of_decide_eq_true (of_decide_eq_true h).1).2.2
  samples i _ b := by
    have le := (Pair.bounded_round (c i).count.1).1
    cases b; exacts [fun a h => ((c i).samples.1 a h).trans le, fun a h => ((c i).samples.2 _ rfl a h).trans le]
  sound i σ := by
    choose est sound using fun b => side_sound (m := m) (wide := wide) i σ c b (fine σ)
    refine ⟨_, _, sound, top_plain i σ T proof c k (told i σ), ?_⟩
    · have one (f : Bool → List ℚ≥0) {e : Bytes → List ℝ≥0∞} (h : ∀ o, e o = (f (Iop.isSecond o)).map up) : ∃ b, AnyFiles.most e ≤ up (f b).sum :=
        (max_choice (f false).sum (f true).sum).elim (fun q => ⟨_, iSup_le fun o => by rw [h, up_sum, ← q]; exact le_most (f · |>.sum) _⟩) fun q => ⟨_, iSup_le fun o => by rw [h, up_sum, ← q]; exact le_most (f · |>.sum) _⟩
      obtain ⟨⟨a, ha⟩, ⟨a', ha'⟩, ⟨b, hb⟩, ⟨b', hb'⟩, d, hd⟩ := And.intro (one _ ((S i).credits false · |>.1)) (And.intro (one _ ((S i).credits true · |>.1)) (And.intro (one _ ((S i).credits false · |>.2.1))
        (And.intro (one _ ((S i).credits true · |>.2.1)) (one (fun d => ((S i).dues d).map fun q => q.2 / 2 ^ q.1) ((S i).credits false · |>.2.2)))))
      rw [Member.sampling_direct fun _ => rfl]
      refine ((add_zero _).trans_le (add_le_add (add_le_add (add_le_add ha ha') (add_le_add hb hb')) hd)).trans ?_
      simp only [← up_add]
      exact up_mono (le_trans (by simp only [List.sum_append, add_assoc]; exact le_add_self) (of_decide_eq_true (c i).count.1 a a' b b' d).2)
  joins i σ a a' x y word word' entries o t t' shown := by
    replace t := t ⟨i, itself ..⟩; replace t' := t' ⟨i, itself ..⟩
    have blind := (c i).blind _ (clip_clip _ _ : clip _ (loaded (half S i σ true) ((a'.headD []).take 32) ((a'.headD []).drop 32) a'.tail) = _)
    refine ⟨⟨_, clip_clip _ _, t.1⟩, dif_pos _, fun slot lt prompt e yes => ⟨⟨_, clip_clip _ _, blind.1.2 t'.1.1⟩, dif_pos _, ?_⟩⟩
    have := shown ⟨i, rfl, rfl, rfl, ⟨rfl, rfl⟩, ⟨rfl, (k.wider i).2, rfl⟩, fun _ _ _ _ _ _ _ _ => rfl⟩ ⟨_, clip_clip _ _, t.1⟩ ⟨_, clip_clip _ _, t'.1⟩ t.2 t'.2 slot lt prompt e yes
    refine ⟨⟨this.1, (of_decide_eq_true yes).1, fun _ _ => ?_⟩, fun v h => (congrFun₃ (blind.2 _ _) ..).mpr (this.2 v h)⟩
    have := (of_decide_eq_true yes).2; revert this; unfold System.input
    cases (S i).inputs (m i) prompt (entries slot).output; exacts [nofun, fun _ => rfl]
  sides i j σ b l L good u v e _ _ := by
    replace e : (half S j σ b).bound ++ (half S j σ b).frame = (half S i σ b).bound ++ (half S i σ b).frame := by cases b <;> exact e.symm
    have q := k.once i j σ b l L good u v e.symm; have r := q.eq (half_ok i σ c b).1.1 (half_ok j σ c b).1.1
    have z := q.sizes; simp only [Prod.mk.injEq] at z
    have : raw (half S i σ b) b = raw (half S j σ b) b := by simp only [raw, System.scheme, Programs.codeAt, r.1, q.pt, z]
    rw [side_eq, side_eq, this, r.2.1]; congr 1
    exact funext₃ fun _ _ _ => propext ⟨fun h x => h ⟨x.1, q.trans x.2⟩, fun h x => h ⟨x.1, (k.once j i σ b l L good v u e).trans x.2⟩⟩
  points i j σ b L good u v := by
    rw [side_eq, side_eq]; intro _ _ e
    obtain ⟨x, y, z⟩ := k.point i j σ b L good u v (by cases b <;> exact e)
    exact ⟨by cases b <;> exact congrArg₂ (fun (C : Code) r => Iop.Size.tree ⟨C.n, 16 * r⟩ _) x y, by funext _ _; show outsideF .. = outsideF ..; rw [x, y, z]⟩
  keys _ := nofun
  parts _ _ _ _ _ _ := nofun
  tops i j σ L good u v x y z _ _ := by
    have q := k.batch i j σ L good u v x y z; have q' := k.batch j i σ L good v u x.symm y.symm z.symm; have r := (q.eq (c i).passes (c j).passes).1
    have z := q.sizes; simp only [Prod.mk.injEq] at z
    unfold AnyFiles.Member.top; congr 1
    · exact congrArg₂ (fun (C : Code) r => (given, Iop.Size.tree ⟨C.n, 16 * r⟩ _)) q.codes.1 z.1
    · exact congrArg₂ (fun (C : Code) r => (guardWord, Iop.Size.tree ⟨C.n, 16 * r⟩ _)) q.codes.2 z.2.2.1
    · exact z.2.2.2.2.1
    · exact congrArg (16 * volume ·) z.2.2.2.2.2.2.2.2.1
    · exact funext₃ fun o a b => congrArg₂ (fun (v : Bool → Bytes → Bytes → Iop.Verifier ℕ (System.Outcome p)) (l : Bool → Iop.Layout) => Iop.Verifier.dress (l (Iop.isSecond o)) (v (Iop.isSecond o) a.1 b.1) 0 0 0) r.1 r.2
    · funext _ _ _ _ _ _; exact propext ⟨fun h x => h ⟨x.1, q.trans x.2⟩, fun h x => h ⟨x.1, q'.trans x.2⟩⟩
omit c in
theorem Vouched.renamed {S : Guarded p} (c : S.Vouched round total) (a b f g d) : Vouched { S with bound := a, guard := { S.guard with bound := b }, frame := f, guardFrame := g, describe := d } round total :=
  have k := of_decide_eq_true c.1
  have one (P : Programs) (x) : ({ P with bound := x } : Programs).accepts = P.accepts := rfl
  ⟨decide_eq_true ⟨Bool.rec ((one (S.toPair.side false) a).trans (k.1 false)) ((one (S.toPair.side true) b).trans (k.1 true)), k.2⟩, c.2, c.3, c.4, c.5, c.6, c.7⟩
end KL.Guarded
