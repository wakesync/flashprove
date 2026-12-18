-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/IopIndexedSound.lean: our oracle proof with its index is sound round by round, its layout is regular, and the compiler gives the soundness of the verifier under a key. -/
import KL.IopIndexedOurs
import KL.IopIndexedCompiled
noncomputable section
namespace KL.Guarded
open Function FlashProve FlashProve.Compiler VerifiableInference Paths
open scoped ENNReal NNRat
variable {p : ℕ} [Big p] {S : Guarded p} {round total : ℚ≥0} (front : ℕ)
/-- The errors of the direct proof, so much for the string, and 2^-140 for the index's sample. -/
def indexedOdds (S : Guarded p) (string : ℝ≥0∞) : IndexedIop.Errors S.Mode := ⟨{ S.chances with string, online := fun _ => S.chances.online }, up (1 / 2 ^ 140)⟩
/-- The word differs from the true one by errors that are near at the sample. -/
def Apart (S : Guarded p) (string : List Bytes) (mode : S.Mode) (word : Oracle) (sample : Bytes) : Prop := (S.at string).Parted mode word sample
variable (c : S.Vouched round total) (F : S.Formed)
include c F
theorem Vouched.keyedBatch {string} (far : S.Far string) (m : S.Mode × Tag) {answers} (o) (data data' : Bytes × Bytes) (copy copy' word) (entries : ℕ → Sealed) (holds : word.length = S.indexSizes.1)
    (true' : (S.indexed front).True string m.1 (IndexedIop.sample m.2) answers) (near : S.Apart string m.1 word (IndexedIop.sample m.2)) :
    ((S.indexed front).keyed m answers string o data data').Enforces (fun outcome => ∀ w found, S.model.Fixes data.1 copy w.1 → S.Holds string data' copy' found → ∀ slot < S.slots,
      (S.indexed front).goal (fun mode w => S.relation w mode) (fun mode w s => S.IsRight mode w.1 s.1) m w found outcome slot (entries slot)) [(given, copy), (guardWord, copy'), (indexWord, word)] (S.chances.online o) := by
  let E := oracleLeaf S.indexSizes.1 S.indexSizes.2.2 word - (S.at string).trueWord m.1
  let P := readLeaf (p := p) [1] (m.2.1.drop 32); let K := S.keyedBy Unit (fun _ => []) (fun _ => P) fun _ => E
  have v : K.Vouched round total := c.keyedBy F.free F.none fun _ => near
  have apart : (S.batchLayout (Iop.isSecond o)).Distinct := fun _ _ m => by cases m; exact fun _ _ => Cell.place.inj
  have cut : (List.replicate 64 0 ++ answers).drop 64 = answers := List.drop_left' (List.length_replicate ..)
  let Goal (pass : Leaves (ZMod p) → Bytes → Bool) : Prop := ∀ outcome, S.ownPass outcome = pass → ∀ w found, S.model.Fixes data.1 copy w.1 → S.Holds string data' copy' found → ∀ slot < S.slots,
    (S.indexed front).goal (fun mode w => S.relation w mode) (fun mode w s => S.IsRight mode w.1 s.1) m w found outcome slot (entries slot)
  have one := F.enforces (K := Unit) (describe := fun _ => []) (points := fun _ => P) (errors := fun _ => E) string (m.1, ()) (sealed := List.replicate 64 0 ++ answers) (z := word)
    (by rw [cut]; exact true'.2.trans (F.indexAt ..).2) holds rfl (Iop.isSecond o) data.1 data'.1 (P := Goal) (os := [(given, copy), (guardWord, copy')]) (es := (S.dues (Iop.isSecond o)).map (up ·.2)) (by simp) ?_
  · rw [roundsFrom_eq, cut, Iop.Proof.enforcesDressed apart] at one
    exact Iop.Proof.enforces_mono (fun o a => a o rfl) _ one
  rw [← Pair.strict_dues S.toPair]
  have far' : K.Far string := fun f a data => far f a data
  refine Iop.Proof.enforces_mono (fun o a o' same w found x y slot lt => ?_) _ (v.batch far' (m.1, ()) (Iop.isSecond o) data data' copy copy' entries
    (goal := fun w found outcome slot entry => ∀ prompt : List Token, prompt.tail = entry.prompt → K.client (m.1, ()) outcome slot entry.masks prompt entry.output → ∃ s ∈ found, K.claim (m.1, ()) w.1 prompt entry.output ∧
      ∀ v ∈ K.read (m.1, ()) outcome slot entry.verdictMasks, K.IsRight (m.1, ()) w.1 s.1 prompt entry.output v) fun w s _ _ _ h prompt a b => ⟨s, rfl, h prompt a b⟩)
  intro prompt tail yes
  have pass : K.ownPass o = S.ownPass o' := (congrFun (show (K.at string).ownPass = S.ownPass from strict_own S string) o).trans same.symm
  have yes' : S.client m.1 o' slot (entries slot).masks prompt (entries slot).output := yes
  obtain ⟨s, e, k, r⟩ := a w found x (fun _ => y) slot lt prompt tail (by unfold client at yes' ⊢; rw [pass]; exact yes')
  refine ⟨s, e, ⟨k, ?_⟩, fun v u => r v (by unfold read; rw [pass]; exact u)⟩
  simp only [client, System.input, decide_eq_true_eq] at yes'
  refine ⟨yes'.1, fun _ _ => ?_⟩
  cases e : S.inputs m.1 prompt (entries slot).output <;> simp_all [System.input]
variable {string : ℝ≥0∞} (rare : chance (List.range S.index.counts.sum) (¬ S.Far ·) ≤ string) {claim : S.Mode → S.model.Weights → List Token → List Token → Prop} {right : S.Mode → S.model.Weights → S.Bare → List Token → List Token → ℕ → Prop}
  (gives : ∀ mode w prompt output, (S.relation w mode prompt output → claim mode w prompt output) ∧ ∀ s v, S.IsRight mode w.1 s.1 prompt output v → right mode w s prompt output v)
/-- **Sound round by round**, at the errors of the direct proof and 2^-140. -/
def Vouched.indexedRounds : (S.indexed front).RoundByRound claim right (S.indexedOdds string) :=
  ⟨S.Far, fun _ data word w => S.model.Fixes data.1 word w.1, S.Holds, S.Apart, rare, ⟨c.samples.1, c.samples.2 _ rfl⟩, fun string _ => c.model string, fun string _ => c.ties string, fun _ _ _ _ => F.near _,
    fun m _ far _ o data data' copy copy' word entries _ _ holds true' near => Iop.Proof.enforces_mono (fun _ k w found x y slot lt prompt a b => let ⟨s, e, u, v⟩ := k w found x y slot lt prompt a b; ⟨s, e, (gives ..).1 u, fun z i => (gives ..).2 _ _ (v z i)⟩) _
      (c.keyedBatch front F far m o data data' copy copy' word entries holds.1 true' near)⟩
/-- **The layout is regular.** -/
theorem Vouched.indexedRegular (frame U proof) (mode : S.Mode) (apart : Injective S.describe) (long : ∀ m, front ≤ (S.describe m).length) (small : 1 / 2 ^ 140 ≤ round) :
    (S.indexedLayout front frame).Regular U proof (c.indexedRounds front F rare gives) (up round) (up (total + 1 / 2 ^ 140)) (S.calls + 4 + 2 ^ 47) 1 := by
  have c' : (S.tagged front).Vouched round total := c.pointed F.free F.none
  have tags : Injective (S.tagged front).describe := fun i j e => by
    obtain ⟨a, b⟩ := List.append_inj e (by simp [long, i.2.2, j.2.2]); obtain ⟨a, d⟩ := List.append_inj a (by simp [long])
    exact Prod.ext (apart ((List.take_append_drop front _).symm.trans ((congrArg₂ _ a b).trans (List.take_append_drop ..)))) (Subtype.ext d)
  have r := c'.allRegular U proof tags (mode, ⟨List.replicate 64 0, List.length_replicate ..⟩)
  have calm answers o x := by have := (F.calm (List.replicate 64 0 ++ answers) o x).2; rw [roundsFrom_eq, List.drop_left' (List.length_replicate ..)] at this; exact this
  refine ⟨fun _ => ⟨rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl⟩, pieces_ok c.passes, fun _ => (show S.slots < _ from (of_decide_eq_true c.passes).2.1).le, fun m outcome slot masks prompt output h => ?_, r.model, r.safeguard _ rfl, fun m o => ⟨fun _ _ m => by cases m; exact fun _ _ => Cell.place.inj, fun answers s x y => ?_⟩,
    ⟨(Pair.bounded_round c.count.1).1, up_mono small, fun _ => ⟨8 * _, by show 16 * _ = _; ring⟩⟩, fun m => ?_, tags, ⟨tagPlace front, fun _ => le_rfl, fun m rest => List.mem_singleton.2 (.symm ?_)⟩, fun m m' _ => ⟨rfl, fun s => ?_⟩, fun m => ?_⟩
  · have h : S.client m.1 outcome slot masks prompt output = true := h
    simp only [client, System.wellFormed, decide_eq_true_eq] at h
    exact h.1.2.2
  · obtain ⟨v, q, a, b⟩ := calm answers (Iop.isSecond o) (((S.tagged front).at s).seenBoth m x.1 y.1)
    have : (v.dress (S.batchLayout (Iop.isSecond o)) 0 0 0).Regular (up round) ((S.batchLayout (Iop.isSecond o)).credit (S.chances.online o)) 0 0 :=
      a.regular' (fun j => (S.work_le _ j).1.trans (by omega)) b ((S.credits false o).2.2 ▸ (Pair.bounded_round c.count.1).2.2 _)
    rw [← q] at this; exact this
  · rw [up_add]; exact add_le_add (priced (S := fun _ : Unit => S) (fun _ => c) ()) le_rfl
  · show HashCore.Game.digAt (firstInput "batch" (_ ++ m.2.1 ++ _ ++ rest)) _ = _
    rw [← List.take_append_drop 32 m.2.1, List.append_assoc, List.append_assoc, List.append_assoc, List.take_append_drop]
    exact first_digAt _ _ _ _ (by rw [List.length_take_of_le (long _)]; rfl) (List.length_take_of_le (by rw [m.2.2]; decide))
  · show (S.at s).Parted m = (S.at s).Parted m'
    funext _ _; simp only [Parted, trueWord, F.rows_alike s m m']
  obtain ⟨n, l, a, b, le⟩ := (S.tagged front).spun_sized U proof m c.passes
  refine ⟨n, l, 2 ^ 47, a, b, Paths.light_of a (small_salted (S.model.sizes (sides c.passes).1 true).1) (by rintro _ ⟨⟩; exact small_salted (S.safe.sizes (sides c.passes).2 true).1), ⟨Nat.clog_le_of_le_pow F.positive.2.1, nofun⟩,
    by change _ ≤ S.calls at le; omega, fun answers s o x y t roots k => ?_⟩
  obtain ⟨v, q, z, -⟩ := calm answers (Iop.isSecond o) (((S.tagged front).at s).seenBoth m x.1 y.1)
  exact (congrArg (fun r : Rounds _ _ => Counted.Few (r.run t roots) _ _) q).mpr (Costs.few' z k)
end KL.Guarded
namespace KL.Final
open KL.Klv FlashProve FlashProve.Compiler VerifiableInference
open scoped ENNReal
/-- **The oracle proof with its index**, and its layout in files. -/
abbrev PublicFiles.indexedIop (files : PublicFiles) : IndexedIop files.Places files.Weights files.Safeguard ℕ := files.kernel.indexed files.schedules.describe.length
abbrev PublicFiles.indexedLayout (files : PublicFiles) : files.indexedIop.Layout := files.kernel.indexedLayout _ files.indexFrame
end KL.Final
