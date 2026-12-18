-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/KeysPair.lean: a batch on two copies, and the same with one of them public. -/
import KL.KeysMend
import KL.KeysLinked
set_option autoImplicit false
set_option linter.ambiguousOpen false
set_option linter.unusedSectionVars false
noncomputable section
open scoped ENNReal Classical
namespace FlashProve.Compiler.Keys
open VerifiableInference Ride Counted Star Kits Function
open RandomizedOracleAlgorithm (each)
local notation "DA" => DeterministicOracleAlgorithm
variable {V Report : Type} {h : Hash}
/-- What a mode holds of a public commitment: draw, index and values, statement. -/
abbrev Pub (A : Store) (y : A.Root) : Type := {u : A.Drawn × Data × Bytes // A.Fit y u.1 u.2.1 ∧ u.2.2.length = 96}
def said (n : ℕ) (p : Posted) : DA Bytes := statementOf n p.1 p.2.1 p.2.2
def Pub.of {A : Store} {y} (any : Pub A y) (a : A.Made) (s : Bytes) : Pub A y := if c : A.Fit y a.1.1 (a.2.data 1) ∧ s.length = 96 then ⟨(a.1.1, a.2.data 1, s), c⟩ else any
def treeOf (a : Release ℕ) : Tree := ((a.trees 1).head?.map (·.2)).getD default
/-- It was made at this hash function. -/
def Store.At (A : Store) (h : Hash) (y : A.Root) (a : A.Made) : Prop := a.2 = (A.release y a.1).evaluate h ∧ ∀ i, (a.1.2 i).length = 32
theorem Store.at_make {A : Store} {trees leaves room abort once} (g : A.Good trees leaves room abort once) {y a} (m : a ∈ ((A.make trees leaves y).run h).support) : A.At h y a := by
  obtain ⟨d, u, m⟩ := mem_bind m; rw [step_map, PMF.mem_support_pure_iff] at m; subst m
  exact ⟨rfl, fun i => (length_tableOver (mem_withSalts.1 (always_of_quiet h (withSalts_noQuery g.stock.draw ..) u)).2).trans (ite_self _)⟩
theorem reel_long {K : Keys V Report} {m} (quiet : ((K.desk m.1).tape m.2).QueryBound 0) {t} (u : t ∈ ((K.reel m).run h).support) (i) (n : i.1 ≠ 0) : (t.2 i).length = 32 :=
  (length_tableOver (mem_withSalts.1 (always_of_quiet h (withSalts_noQuery quiet ..) u)).2).trans (if_neg n)
def onto (a g : Release ℕ) (batch : Bytes) : ProofFiles := ⟨a.weightsFile, a.namesFile 1, batch, [], g.commitment, g.weightsFile, g.namesFile 1⟩
section
variable (K : Keys V Report)
/-- The file of a batch, from the file without the openings of the model's copy (c) or of the safeguard's. -/
def mending (c : Bool) (form : ∀ k m, List Bytes → Bytes → Data → Data → Rounds ℕ ((K.desk k).Q m).Outcome) (z : K.Secrets) (m : K.Mode) (s : List Bytes) (a : K.model.Made) (g : (K.guard m.1).Made) (d : Data × Data) (M G D : Bytes) (file : Bytes) :=
  mend ((K.protocol m).configuration ++ (bif c then M else G) ++ (bif c then G else M)) D (bif c then K.model.part.copy.1 else K.second) (treeOf (bif c then a.2 else g.2))
    (fun p => (bif c then (K.model.committer z.1 a.1.1).copy [] 1 p else ((K.guard m.1).committer (z.2 m.1) g.1.1).copy [] 1 p).2) (form m.1 m.2 s · d.1 d.2)
    [bif c then (K.second, (K.guard m.1).part.copy.2) else K.model.part.copy] file
variable {K} {x : K.Secrets} {bounds sizes once asks} (good : K.Good x bounds sizes once asks)
omit K in
theorem writeOn_eq {W G : Type} (p : Protocol W G V) (n both s q seals retry) (h : Hash) {label s₁ s₂ slots} (a : p.label = label) (b : (statementOf n.1 both.1.commitment both.1.weightsFile (both.1.namesFile q.copy)).evaluate h = s₁)
    (c : (statementOf n.2 both.2.commitment both.2.weightsFile (both.2.namesFile q.copy)).evaluate h = s₂) (d : (levels ((seals.mapM fun sealed => hash (tagged 22 sealed)).evaluate h)).evaluate h = slots) :
    (writeOn p n both s q seals retry).evaluate h = let w := ((q.attempts s (both.1.data q.copy) (both.2.data q.copy)).write retry label (p.configuration ++ s₁ ++ · ++ (top slots ++ q.free ++ s₂)) (both.1.trees q.copy ++ both.2.trees q.copy)).evaluate h
      (⟨both.1.weightsFile, both.1.namesFile q.copy, w.1 ++ top slots ++ q.free ++ w.2.1, [], both.2.commitment, both.2.weightsFile, both.2.namesFile q.copy⟩, slots, w.2.2.1) := by
  subst a b c d; simp only [writeOn, evaluate_bind, evaluate_pure]
theorem mend_any (c : Bool) {ι} (names : Renames First ι) (z : K.Secrets) (y : K.Kept) (m : K.Mode) (t : (K.desk m.1).Tape m.2 × Salts) (l : Texts) (a : K.model.Holds h z.1 y.2.1) (g : (K.guard m.1).Holds h (z.2 m.1) (y.2.2 m.1)) (long : ∀ i, i.1 ≠ 0 → (t.2 i).length = 32)
    {W'} (P : Committed ℕ W') (name n) (hol : Release ℕ) {T} (junk : hol.trees 1 = [(bif c then K.model.part.copy.1 else K.second, T)]) (seat) (seals retry) :
    let ra := y.2.1.2; let rg := (y.2.2 m.1).2; let M := (said K.model.part.indexLength (posted ra)).evaluate h; let G := (said (K.guard m.1).part.indexLength (posted rg)).evaluate h; let D := (said 0 (posted hol)).evaluate h
    let B := K.desk m.1; let real := bif c then rg else ra; n = (bif c then (K.guard m.1).part.indexLength else K.model.part.indexLength) → Hits ι c M G D →
    let p := Kits.on { B.Q m.2 with configuration := (B.Q m.2).configuration ++ bif c then M else G } (fun _ _ _ _ => .reject) K.pieces P (hollow name)
    let q : p.Prover := ⟨1, zeros, seat, fun s _ _ second => (B.attempts m.2 (z.1, z.2 m.1) (y.2.1.1.1, (y.2.2 m.1).1.1) t.1 l s (ra.data 1) (rg.data 1) second).map id (erase (bif c then K.model.part.copy.1 else K.second))⟩
    let whole := (writeOn (K.protocol m) (K.lengths m.1) (ra, rg) y.1 (K.prover z y m t l) seals retry).evaluate (fun y => h (ι y))
    let cut := (writeOn p.salted (n, 0) (real, hol) y.1 (q.salted t.2) seals retry).evaluate h
    cut.2 = whole.2 ∧ whole.1 = onto ra rg whole.1.batch ∧ (cut.1.batch.drop 2).take 32 = (whole.1.batch.drop 2).take 32 ∧
    (K.mending c (fun k => (good.formed k).form) z m y.1 y.2.1 (y.2.2 m.1) (ra.data 1, rg.data 1) M G D cut.1.batch).evaluate h = (whole.1.batch, some whole.2.2) := by
  intro ra rg M G D B real hn hit p q
  let v : B.Before := ⟨(z.1, z.2 m.1), (y.2.1.1.1, (y.2.2 m.1).1.1), y.1, ra.data 1, rg.data 1, ⟨m.2, l.map fun u => (⟨0, u.1, u.2⟩, false)⟩⟩
  have lv : Desk.texts (v.batch.members.map (·.1)) = l := by simp [v, Desk.texts, comp_def]
  have tr second : let u := B.attempts m.2 (z.1, z.2 m.1) (y.2.1.1.1, (y.2.2 m.1).1.1) t.1 l y.1 (ra.data 1) (rg.data 1) second
      u.1.length = 2 ∧ u.2.EvenLeaves ∧ Tracks u.2 ((good.formed m.1).form m.2 y.1 u.1 (ra.data 1) (rg.data 1)) (K.copies m.1 (z.1, z.2 m.1) (y.2.1.1.1, (y.2.2 m.1).1.1)) := by
    have a := (good.desk m.1).small v t.1; have b := (good.formed m.1).tracks v t.1 second
    simp only [Desk.Before.attempt, Attempts.Small, lv] at a b
    exact ⟨by cases second; exacts [a.1.1, a.2], Fixed.even ((good.desk m.1).turn _ _ _ _ _ _ _ _ second).1, b⟩
  have ta := a.2.2.2; have tg := g.2.2.2; rw [good.names.2] at tg
  have ne := good.names.1; have ne' := beq_false_of_ne ne; have ne'' := beq_false_of_ne ne.symm
  have hashed : (seals.mapM fun sealed => hash (tagged 22 sealed)).evaluate (fun y => h (ι y)) = (seals.mapM fun sealed => hash (tagged 22 sealed)).evaluate h := Only.named names (only_mapM fun _ _ => lets.1.tagged 22 _)
  have low : ∀ d ∈ (seals.mapM fun sealed => hash (tagged 22 sealed)).evaluate h, d.length = 32 := by simp
  have k := mend_write (h := h) (given := K.copies m.1 (z.1, z.2 m.1) (y.2.1.1.1, (y.2.2 m.1).1.1)) (U := ((good.formed m.1).form m.2 y.1 · (ra.data 1) (rg.data 1))) (g := bif c then K.model.part.copy.1 else K.second) (T := treeOf (bif c then ra else rg)) (shape := bif c then K.model.part.copy.2 else (K.guard m.1).part.copy.2)
    (leaves := bif c then (K.model.committer z.1 y.2.1.1.1).copy [] 1 else ((K.guard m.1).committer (z.2 m.1) (y.2.2 m.1).1.1).copy [] 1) tr long (trees := ra.trees 1 ++ rg.trees 1) (trees' := real.trees 1 ++ hol.trees 1)
    (shapes := [bif c then (K.second, (K.guard m.1).part.copy.2) else K.model.part.copy]) (fun name shape leaves e => by
      simp only [Keys.copies, Store.copy, good.names.2, List.lookup_cons, List.lookup_nil] at e
      by_cases u : name = K.model.part.copy.1
      · subst u; simp only [BEq.rfl] at e; cases e; exact ⟨(y.2.1.1.2 ⟨1, 1, ·⟩), fun _ => a.2.2.1 _, by simp [ra, ta], fun n => by cases c; exacts [List.lookup_cons_self, absurd rfl n]⟩
      by_cases w : name = K.second
      · subst w; simp only [ne', BEq.rfl] at e; cases e; exact ⟨((y.2.2 m.1).1.2 ⟨1, 1, ·⟩), fun _ => g.2.2.1 _, by simp [ra, rg, ta, tg, List.lookup_cons, ne'], by cases c <;> simp⟩
      simp [beq_false_of_ne u, beq_false_of_ne w] at e)
    (fun name n => by replace n := beq_false_of_ne n; cases c <;> simp only [cond] at n junk <;> simp only [real, ra, rg, cond, ta, tg, junk, List.cons_append, List.nil_append, List.lookup_cons, n])
    (by cases c <;> simp [Keys.copies, Store.copy, good.names.2, List.lookup_cons, ne', treeOf, ra, rg, ta, tg, v]) c (cfg := (B.Q m.2).configuration) (M := M) (G := G) (D := D)
    names hit (length_top h low) retry
  have s1 : (statementOf (K.lengths m.1).1 ra.commitment ra.weightsFile (ra.namesFile 1)).evaluate (fun y => h (ι y)) = M := Only.named names (lets.1.statement _ _ _ _)
  have s2 : (statementOf (K.lengths m.1).2 rg.commitment rg.weightsFile (rg.namesFile 1)).evaluate (fun y => h (ι y)) = G := Only.named names (lets.1.statement _ _ _ _)
  have s3 : (statementOf n real.commitment real.weightsFile (real.namesFile 1)).evaluate h = bif c then G else M := by rw [hn]; cases c <;> simp only [real, cond, M, G, said, posted]
  have lab : (B.Q m.2).label = "batch" := ((good.desk m.1).plain _).1
  have lv : (levels ((seals.mapM fun sealed => hash (tagged 22 sealed)).evaluate h)).evaluate (fun y => h (ι y)) = (levels ((seals.mapM fun sealed => hash (tagged 22 sealed)).evaluate h)).evaluate h := Only.named names (lets.1.levelsAbove _ _ low)
  have r := length_top h low
  have e := writeOn_eq (K.protocol m) (K.lengths m.1) (ra, rg) y.1 (K.prover z y m t l) seals retry (fun y => h (ι y)) lab s1 s2 ((congrArg (fun u => (levels u).evaluate (fun y => h (ι y))) hashed).trans lv)
  have e' := writeOn_eq p.salted (n, 0) (real, hol) y.1 (q.salted t.2) seals retry h (s₂ := D) lab s3 rfl rfl
  generalize (levels _).evaluate h = slots at k r e e'
  intro whole cut
  dsimp only at k
  generalize hW : DeterministicOracleAlgorithm.evaluate (fun y => h (ι y)) _ = W at k; generalize hC : DeterministicOracleAlgorithm.evaluate h (Attempts.write (Name := ℕ) ..) = C at k
  replace e : whole = (onto ra rg (W.1 ++ top slots ++ zeros ++ W.2.1), slots, W.2.2.1) := e.trans (congrArg (fun W : Bytes × Bytes × _ × Bool => (onto ra rg (W.1 ++ top slots ++ zeros ++ W.2.1), slots, W.2.2.1)) hW)
  replace e' : cut = (onto real hol (C.1 ++ top slots ++ zeros ++ C.2.1), slots, C.2.2.1) := e'.trans (congrArg (fun W : Bytes × Bytes × _ × Bool => (onto real hol (W.1 ++ top slots ++ zeros ++ W.2.1), slots, W.2.2.1)) hC)
  clear_value whole cut
  obtain ⟨k0, k1, k2, k3⟩ := k
  subst e e'
  refine ⟨congrArg (Prod.mk _) (congrArg (·.1) k2), rfl, ?_, by cases c <;> exact k3⟩
  simp only [onto, List.append_assoc, k1, List.drop_left' k0, List.take_left' r]
omit K in
theorem Store.At.holds {A : Store} {trees leaves room abort once y a} (g : A.Good trees leaves room abort once) (k : A.At h y a) : A.Holds h y a :=
  ⟨k.1 ▸ (g.made _ _).1, k.1 ▸ g.read _ _, k.2, k.1 ▸ (g.made _ _).2⟩
theorem mend_on (c : Bool) (z : K.Secrets) (y : K.Kept) (m : K.Mode) (t : (K.desk m.1).Tape m.2 × Salts) (l : Texts) (a : K.model.At h z.1 y.2.1) (g : (K.guard m.1).At h (z.2 m.1) (y.2.2 m.1)) (long : ∀ i, i.1 ≠ 0 → (t.2 i).length = 32)
    {W'} (P : Committed ℕ W') (name n) (hol : Release ℕ) {T} (junk : hol.trees 1 = [(bif c then K.model.part.copy.1 else K.second, T)]) (seat) (seals retry) :
    let ra := y.2.1.2; let rg := (y.2.2 m.1).2; let M := (said K.model.part.indexLength (posted ra)).evaluate h; let G := (said (K.guard m.1).part.indexLength (posted rg)).evaluate h; let D := (said 0 (posted hol)).evaluate h
    let B := K.desk m.1; let real := bif c then rg else ra; n = (bif c then (K.guard m.1).part.indexLength else K.model.part.indexLength) →
    let p := Kits.on { B.Q m.2 with configuration := (B.Q m.2).configuration ++ bif c then M else G } (fun _ _ _ _ => .reject) K.pieces P (hollow name)
    let q : p.Prover := ⟨1, zeros, seat, fun s _ _ second => (B.attempts m.2 (z.1, z.2 m.1) (y.2.1.1.1, (y.2.2 m.1).1.1) t.1 l s (ra.data 1) (rg.data 1) second).map id (erase (bif c then K.model.part.copy.1 else K.second))⟩
    let whole := (writeOn (K.protocol m) (K.lengths m.1) (ra, rg) y.1 (K.prover z y m t l) seals retry).evaluate (under h c D)
    let cut := (writeOn p.salted (n, 0) (real, hol) y.1 (q.salted t.2) seals retry).evaluate h
    cut.2 = whole.2 ∧ whole.1 = onto ra rg whole.1.batch ∧ (cut.1.batch.drop 2).take 32 = (whole.1.batch.drop 2).take 32 ∧
    (K.mending c (fun k => (good.formed k).form) z m y.1 y.2.1 (y.2.2 m.1) (ra.data 1, rg.data 1) M G D cut.1.batch).evaluate h = (whole.1.batch, some whole.2.2) :=
  fun hn => mend_any good c (names ..) z y m t l (a.holds good.model) (g.holds (good.guard _)) long P name n hol junk seat seals retry hn (hits ⟨length_said .., length_said .., length_said ..⟩)
end
end FlashProve.Compiler.Keys
