-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FreeSigns.lean: secret signs are part of each batch's witness, at leaves that no rule or promise names. Any tables there are honest. -/
import KL.IndexTwo
import KL.KlpTop
namespace KL
open Function FlashProve FlashProve.Compiler VerifiableInference
/-- The leaves that rules and promises of a batch name. -/
def PairPlans.names (S : Pair) (H : PairPlans) : List ℕ := (S.batch.rules ++ H.promised).flatMap (·.ids)
/-- **The signs' leaves**: the batch's plans read them from the tables, and they are neither weights, safeguard, public data nor a holder's, and no rule or promise names them. -/
def Klv.Scrolls.signs (X : Klv.Scrolls) (S : Pair) : List ℕ :=
  let named := Std.HashSet.ofList (wts :: guardWts :: S.batch.book.base ++ S.config.own ++ (X.plans S).names S)
  (([false, true].flatMap fun second => (X.batch.at second).drafts.flatMap (·.cues.filterMap fun | .act (.own _ (.witness i)) => some i | _ => none)).filter (!named.contains ·)).eraseDups
theorem Klv.Scrolls.signs_free {X : Klv.Scrolls} {S : Pair} {i} (m : i ∈ X.signs S) : i ∉ (X.plans S).names S := fun n => by
  have := (List.mem_filter.1 (List.mem_eraseDups.1 m)).2
  simp [n] at this
/-- The leaves that a schedule shows to square to 1. -/
def squared (ms : List Move) : List ℕ := (ms.flatMap fun
  | .assert _ P _ => P.claims.filterMap fun | ⟨[], [⟨1, [], [(.leaf x, a), f]⟩, u]⟩ => if f = (.leaf x, a) ∧ u = ⟨-1, [], []⟩ then some x else none | _ => none
  | _ => []).eraseDups
/-- The leaf is made from tables at these leaves and from nothing else. -/
def madeFrom (made : Std.HashMap ℕ How) (leaves : List ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | n + 1, x => made[x]?.any fun | .witness i => i ∈ leaves | how => how.reads ≠ [] ∧ how.reads.eraseDups.all (madeFrom made leaves n)
/-- **The check on signs**: a batch with check matrices has such leaves, and each plan makes them all from the signs' leaves. That each stage uses them isn't tested. Behind an open door only the signs' leaves are asked for. -/
def Klv.Scrolls.signed (X : Klv.Scrolls) (S : Pair) : Bool := S.batch.door.or (S.index.far ≠ [] → X.signs S ≠ []) <| let leaves := X.signs S
  ∀ second : Bool, let ms := S.online second; let signs := squared ms
    let defined := Std.HashMap.ofList (ms.filterMap fun | .define id ps body => some (id, How.body ps [] body) | _ => none)
    (S.index.far ≠ [] → signs ≠ []) ∧ ∀ D ∈ (X.batch.at second).drafts,
      signs.all (madeFrom (defined.insertMany (D.cues.filterMap fun | .act (.own id how) => some (id, how) | _ => none)) leaves 16)
/-- What the programs klq and klr print. -/
def Klv.Scrolls.signsRead (X : Klv.Scrolls) (S : Pair) : Option (List ℕ) := if X.signed S then some (X.signs S) else none
theorem Klv.Scrolls.signsRead_some {X : Klv.Scrolls} {S : Pair} (h : (X.signsRead S).isSome) : X.signsRead S = some (X.signs S) ∧ X.signed S :=
  have k := Option.isSome_ite.1 h; ⟨if_pos k, k⟩
/-- Tables with these entries at these leaves. -/
def laySigns {F : Type} (leaves : List ℕ) (signs tables : Leaves F) : Leaves F := fun i => if i ∈ leaves then signs i else tables i
variable {p : ℕ} [Big p]
theorem Guarded.Met.congr {S : Guarded p} {H} {W W' : S.Witnesses} {x mode requests} (k : S.Met H W x mode requests) (branch : W'.model.branch x.1 = W.model.branch x.1) (verdict : W'.verdict mode x = W.verdict mode x)
    (same : ∀ i ∈ H.names S.toPair, W'.batch mode x (System.texts requests) i = W.batch mode x (System.texts requests) i) : S.Met H W' x mode requests := by
  obtain ⟨few, shared, own, told⟩ := k
  unfold Guarded.Met Guarded.verdictAt at *
  rw [branch, verdict]
  refine ⟨few, ?_⟩
  intro texts ω owed
  have named : ∀ i ∈ owed.ids, i ∈ H.names S.toPair := fun i n => by
    have one {l : List Props} (d) (m : i ∈ (l.getD d {}).ids) : ∃ P ∈ l, i ∈ P.ids := by
      rw [List.getD_eq_getElem?_getD] at m; cases e : l[d]? <;> rw [e] at m; exacts [(nomatch m), ⟨_, List.mem_of_getElem? e, m⟩]
    have : i ∈ (S.batch.rules.getD (W.model.branch x.1) {}).ids ∨ i ∈ (H.promised.getD (W.model.branch x.1) {}).ids := by
      simp only [owed, Plans.owed, Props.ids, Props.add, List.flatMap_append, List.mem_append] at n ⊢; tauto
    exact List.mem_flatMap.2 (this.elim (fun m => (one _ m).imp fun _ => And.imp_left (List.mem_append_left _)) fun m => (one _ m).imp fun _ => And.imp_left (List.mem_append_right _))
  have same i (n : i ∈ owed.ids) : ω i = S.beside true (S.batchData mode) x.1 (S.tables W mode x texts) i := ite_congr rfl (fun _ => rfl) fun _ => ite_congr rfl (fun _ => rfl) fun _ => by
    unfold Guarded.tables
    by_cases e : i = guardWts; · subst e; rw [update_self, update_self]
    rw [update_of_ne e, update_of_ne e]; exact same i (named i n)
  have with' mine : ∀ i ∈ owed.ids, withOwn S.config ω mine i = withOwn S.config _ mine i := fun i n => ite_congr rfl (fun _ => rfl) fun _ => same i n
  exact ⟨fun P sub u => (P.congr fun i n => same i (sub.ids n)).2 (shared P sub u), fun slot text n rel mine i => (owed.congr (with' mine)).2 (own slot text n rel mine i),
    fun slot lt => ⟨(told slot lt).1, (owed.congr (with' _)).2 (told slot lt).2⟩⟩
/-- The honest side with these signs in every batch. -/
def Spun.Witnesses.signed {S : Spun p} (W : S.Witnesses) (leaves : List ℕ) (signs : List Bytes → S.Mode → S.Secrets → Leaves (ZMod p)) : S.Witnesses :=
  { W with batch string mode x texts := laySigns leaves (signs string mode x) (W.batch string mode x texts) }
/-- **Any signs fit.** -/
theorem Spun.Meets.signed {S : Spun p} {H} {W : S.Witnesses} (k : S.Meets H W) {leaves} (free : ∀ i ∈ leaves, i ∉ H.names S.toPair) (signs) : S.Meets H (W.signed leaves signs) :=
  ⟨k.1, k.2.1, fun string x mode requests a => (k.2.2 string x mode requests a).congr rfl rfl fun i n => if_neg (free i · n)⟩
/-- **The same for several programs**, each with its leaves: the honest side takes the signs wherever some tables fit. -/
theorem Troupe.signed {I} (C : Troupe p I) {leaves : I → List ℕ} (free : ∀ j, ∀ i ∈ leaves j, i ∉ (C.plans j).names (C.room j).toPair) (signs : List Bytes → C.Mode → C.Secrets → Leaves (ZMod p)) :
    let tables string m x texts := laySigns (leaves m.1) (signs string m x) (C.best.tables string m x texts)
    ∀ x m requests, C.Fits x m requests → ∀ string, { C with tables }.best.tables string m x (System.texts requests) = tables string m x (System.texts requests) := fun _ m _ fits =>
  Troupe.Met.own (C := { C with tables := _ }) fun string => Guarded.Met.congr (fits.met string) rfl rfl fun i n => if_neg (free m.1 i · n)
end KL
