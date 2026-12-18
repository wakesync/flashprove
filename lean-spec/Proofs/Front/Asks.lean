-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Keys.Counts

/-! Counts the queries of the compiled verifier. -/

noncomputable section
open scoped Classical
open Statements
namespace Proofs.Front
open Proofs.Keys (FewParts)
variable {α β : Type}

/-- At most n queries, and then a result with Q. -/
def DB : DeterministicAlgorithm α → ℕ → (α → Prop) → Prop
  | .done x, _, Q => Q x
  | .query .., 0, _ => False
  | .query _ k, n + 1, Q => ∀ d, DB (k d) n Q

theorem DB.mono {a : DeterministicAlgorithm α} {m n P Q} (h : DB a m P) (le : m ≤ n) (imp : ∀ x, P x → Q x) : DB a n Q := by
  induction a generalizing m n with
  | done => exact imp _ h
  | query _ _ ih =>
    obtain _ | m := m; · exact h.elim
    obtain _ | n := n; · omega
    exact fun d => ih d (h d) (by omega)

theorem DB.bind {a : DeterministicAlgorithm α} {f : α → DeterministicAlgorithm β} {m n P Q} (h : DB a m P) (le : m ≤ n)
    (k : ∀ x, P x → DB (f x) (n - m) Q) : DB (a >>= f) n Q := by
  induction a generalizing m n with
  | done => exact (k _ h).mono (Nat.sub_le ..) fun _ => id
  | query _ _ ih =>
    obtain _ | m := m; · exact h.elim
    obtain _ | n := n; · omega
    exact fun d => ih d (h d) (by omega) (by simpa using k)

theorem DB.bound {a : DeterministicAlgorithm α} {n Q} (h : DB a n Q) : a.toRandomized.QueryBound n := by
  induction a generalizing n with
  | done => trivial
  | query _ _ ih => obtain _ | n := n; exacts [h.elim, fun d => ih d (h d)]

abbrev Any : α → Prop := fun _ => True

theorem DB.mapM {f : α → DeterministicAlgorithm β} {n} (h : ∀ x, DB (f x) n Any) : ∀ l : List α, DB (l.mapM f) (n * l.length) Any
  | [] => trivial
  | x :: l => by
    rw [List.mapM_cons]
    refine (h x).bind (by simp [Nat.mul_succ]) fun _ _ => (DB.mapM h l).bind (by simp [Nat.mul_succ]) fun _ _ => trivial

theorem db_digest {x} : DB (digestOf x) 1 Any := fun _ => trivial
theorem db_hash {x} : DB (Statements.hash x) 1 Any := fun _ => trivial
theorem db_chain {s l d} : DB (chain s l d) 1 Any := fun _ => trivial
theorem db_flush {t : Transcript} : DB t.flush 1 Any := by unfold Transcript.flush; split; exacts [trivial, db_chain]
theorem db_absorb {t : Transcript} {l d} : DB (t.absorb l d) 2 Any := db_flush.bind (by omega) fun _ _ => db_chain
theorem db_coins {s c} : DB (coinsFrom s c) c Any := by
  simpa [coinsFrom] using DB.mapM (f := fun i => Statements.hash (tagged 8 (s ++ littleEndian 8 i))) (fun _ => db_hash) (List.range c)
theorem db_leaf {rule : LeafRule} (few : FewParts rule) {a b c} : DB (rule.hash a b c) 9 Any := by
  cases rule with
  | salted | whole => exact db_hash.mono (by omega) fun _ => id
  | parts n =>
    have : n ≤ 8 := few
    exact (DB.mapM (fun _ => db_hash) (List.range n)).bind (by simp; omega) fun _ _ => db_hash.mono (by simp; omega) fun _ => id
theorem db_point {Secret} {S : Encoding Secret} {g root} : DB (S.point g root) 2 Any := db_chain.bind (by omega) fun _ _ => db_hash

def CB (c : Check α) (n : ℕ) (Q : α → Prop := Any) : Prop := DB c.run n fun o => ∀ x ∈ o, Q x

theorem CB.mono {c : Check α} {m n P Q} (h : CB c m P) (le : m ≤ n) (imp : ∀ x, P x → Q x) : CB c n Q :=
  DB.mono h le fun _ k x e => imp x (k x e)
theorem CB.pure {x : α} {n Q} (h : Q x) : CB (pure x) n Q := fun _ e => Option.some.inj e ▸ h
theorem CB.fail {n} {Q : α → Prop} : CB failure n Q := nofun
theorem CB.bind {a : Check α} {f : α → Check β} {m n P Q} (h : CB a m P) (le : m ≤ n) (k : ∀ x, P x → CB (f x) (n - m) Q) : CB (a >>= f) n Q :=
  DB.bind h le fun | none, _ => nofun | some x, u => k x (u x rfl)
theorem CB.lift {a : DeterministicAlgorithm α} {n Q} (h : DB a n Q) : CB (monadLift a) n Q :=
  DB.bind h le_rfl fun _ u _ e => Option.some.inj e ▸ u
theorem CB.guard {p : Prop} [Decidable p] : CB (guard p) 0 := by unfold _root_.guard; split; exacts [.pure trivial, .fail]

def RB (r : Reading α) (n : ℕ) (Q : α → Prop := Any) : Prop := ∀ file, CB (r file) n (Q ·.1)

theorem RB.mono {c : Reading α} {m n P Q} (h : RB c m P) (le : m ≤ n) (imp : ∀ x, P x → Q x) : RB c n Q :=
  fun f => (h f).mono le fun _ => imp _
theorem RB.le {c : Reading α} {m n P} (h : RB c m P) (le : m ≤ n) : RB c n := h.mono le fun _ _ => trivial
theorem RB.pure {x : α} {n Q} (h : Q x) : RB (pure x) n Q := fun _ => .pure h
theorem RB.fail {n} {Q : α → Prop} : RB failure n Q := fun _ => .fail
theorem RB.bind {a : Reading α} {f : α → Reading β} {m n P Q} (h : RB a m P) (le : m ≤ n) (k : ∀ x, P x → RB (f x) (n - m) Q) : RB (a >>= f) n Q :=
  fun file => CB.bind (h file) le fun x u => k x.1 u x.2
theorem RB.check {a : Check α} {n Q} (h : CB a n Q) : RB (monadLift a) n Q := fun _ => CB.bind h le_rfl fun _ u => .pure u
theorem RB.lift {a : DeterministicAlgorithm α} {n Q} (h : DB a n Q) : RB (monadLift a) n Q := .check (.lift h)
theorem RB.guard {p : Prop} [Decidable p] : RB (guard p) 0 := by unfold _root_.guard; split; exacts [.pure trivial, .fail]
theorem RB.read {k} : RB (Statements.read k) 0 := fun _ => by unfold Statements.read; dsimp only; split; exacts [.pure trivial, .fail]
theorem RB.mapM {f : α → Reading β} {n} (h : ∀ x, RB (f x) n) : ∀ l : List α, RB (l.mapM f) (n * l.length) (·.length = l.length)
  | [] => .pure rfl
  | x :: l => by
    rw [List.mapM_cons]
    refine (h x).bind (by simp [Nat.mul_succ]) fun _ _ => (RB.mapM h l).bind (by simp [Nat.mul_succ]) fun _ e => .pure (by simp [e])
theorem RB.whole {r : Reading α} {n file} (h : RB r n) : CB (Reading.whole file r) n :=
  CB.bind (h file) le_rfl fun _ _ => CB.bind .guard (by omega) fun _ _ => .pure trivial

local macro "pay " t:term : tactic => `(tactic| refine RB.bind $t (by omega) fun _ _ => ?_)
local macro "pay " t:term " with " x:ident h:ident : tactic => `(tactic| refine RB.bind $t (by omega) fun $x $h => ?_)

theorem dups (l : List ℕ) : l.eraseDups.length ≤ l.length := by
  have all : ∀ n (l : List ℕ), l.length ≤ n → l.eraseDups.length ≤ l.length := by
    intro n; induction n with
    | zero => intro l h; obtain rfl := List.length_eq_zero_iff.1 (Nat.le_zero.1 h); simp
    | succ n ih =>
      rintro (_ | ⟨a, l⟩) h; · simp
      have u := List.length_filter_le (fun b => !b == a) l
      rw [List.eraseDups_cons, List.length_cons, List.length_cons]
      exact Nat.succ_le_succ ((ih _ (u.trans (Nat.le_of_succ_le_succ h))).trans u)
  exact all _ l le_rfl

theorem rb_climb : ∀ h w known n, known.length ≤ n → RB (climb h w known) (h * n)
  | 0, _, _, _, _ => .pure trivial
  | h + 1, w, known, n, le => by
    unfold climb; dsimp only
    have k := dups ((known.map Prod.fst).map (· / 2))
    simp only [List.length_map] at k
    refine RB.bind (RB.mapM (n := 0) (fun _ => RB.bind .read le_rfl fun _ _ => .pure trivial) _) (by omega) fun _ _ => ?_
    refine RB.bind (RB.mapM (n := 1) (fun _ => ?_) _) (by rw [Nat.add_mul h 1 n]; omega) fun above e => ?_
    · split
      exacts [RB.bind (.lift db_hash) le_rfl fun _ _ => .pure trivial, .pure trivial]
    · exact (rb_climb h _ above n (by omega)).le (by rw [Nat.add_mul h 1 n]; omega)

theorem rb_paths {leaves root digests n} (small : leaves ≤ 2 ^ 35) (le : digests.length ≤ n) : RB (checkPaths leaves root digests) (35 * n) := by
  have : Nat.clog 2 leaves ≤ 35 := (Nat.clog_le_iff_le_pow (by omega)).2 small
  have := Nat.mul_le_mul_right n this
  unfold checkPaths
  pay RB.guard; pay rb_climb _ _ _ n le; exact RB.guard.le (by omega)

theorem rb_fours {known} : RB (climbFours known) known.length (·.length ≤ known.length) := by
  unfold climbFours; dsimp only
  have k := dups ((known.map Prod.fst).map (· / 4))
  simp only [List.length_map] at k
  refine RB.bind (RB.mapM (n := 0) (fun _ => RB.bind .read le_rfl fun _ _ => .pure trivial) _) (by omega) fun _ _ => ?_
  exact (RB.mapM (n := 1) (fun _ => RB.bind (.lift db_hash) le_rfl fun _ _ => .pure trivial) _).mono (by omega) fun _ e => by omega

def Small (f : OracleFormat) : Prop := f.symbols ≤ 2 ^ 35 ∧ FewParts f.rule

theorem rb_opening {f : OracleFormat} (s : Small f) {root places} : RB (f.opening root places) (45 * places.length) := by
  unfold OracleFormat.opening
  refine RB.bind (RB.mapM (n := 9) (fun _ => ?_) _) (by omega) fun leaves e => ?_
  · pay RB.read; pay RB.read; pay RB.lift (db_leaf s.2); exact .pure trivial
  have l : (leaves.map Prod.snd).length = places.length := by simp [e]
  have := s.1
  dsimp only
  split
  · pay rb_fours with x u; pay rb_paths (n := places.length) (by omega) (by omega); exact .pure trivial
  · pay rb_paths (n := places.length) (by omega) (by omega); exact .pure trivial

/-- The implementation's count of a verifier's queries. -/
def Asks : Verifier α → ℕ → Prop
  | .accept _, _ | .reject, _ => True
  | .message _ k, n => ∀ x, Asks (k x) n
  | .oracle _ f k, n => Small f ∧ ∃ m, 2 + m ≤ n ∧ Asks k m
  | .toss _ c k, n => ∃ m, c + 5 + m ≤ n ∧ ∀ x, Asks (k x) m
  | .query _ places k, n => ∃ m, 46 * places.length + 1 + m ≤ n ∧ ∀ x, Asks (k x) m

theorem Asks.mono {v : Verifier α} {m n} (h : Asks v m) (le : m ≤ n) : Asks v n := by
  induction v with
  | accept | reject => trivial
  | message _ _ ih => exact fun x => ih x (h x)
  | oracle => exact ⟨h.1, h.2.imp fun _ => And.imp_left (·.trans le)⟩
  | toss | query => exact Exists.imp (fun _ => And.imp_left (·.trans le)) h

theorem Asks.map {v : Verifier α} {n} (h : Asks v n) (f : α → β) : Asks (v.map f) n := by
  induction v generalizing n with
  | accept | reject => trivial
  | message _ _ ih => exact fun x => ih x (h x)
  | oracle _ _ _ ih => exact ⟨h.1, h.2.imp fun _ => And.imp_right ih⟩
  | toss _ _ _ ih | query _ _ _ ih => exact Exists.imp (fun _ => And.imp_right fun k x => ih x (k x)) h

theorem rb_run {v : Verifier α} : ∀ {n k t roots}, Asks v n → 3 * n ≤ 2 * k → (∀ e ∈ roots, Small e.2.1) → RB (v.run t roots) k := by
  induction v with intro n k t roots h le small
  | accept => exact .pure trivial
  | reject => exact .fail
  | message _ _ ih => unfold Verifier.run; pay RB.read; exact ih _ (h _) (by omega) small
  | oracle _ _ _ ih =>
    obtain ⟨s, m, a, b⟩ := h
    unfold Verifier.run; pay RB.read; pay RB.lift db_absorb
    exact ih b (by omega) (List.forall_mem_cons.2 ⟨s, small⟩)
  | toss _ c _ ih =>
    obtain ⟨m, a, b⟩ := h
    unfold Verifier.run
    refine RB.bind (m := 4) (P := Any) ?_ (by omega) fun _ _ => ?_
    · split; · exact .pure trivial
      pay RB.lift db_flush; pay RB.read; pay RB.lift db_hash; pay RB.guard; exact RB.lift db_absorb
    pay RB.lift db_flush; pay RB.lift db_coins; pay RB.lift db_absorb
    exact ih _ (b _) (by omega) small
  | query name places _ ih =>
    obtain ⟨m, a, b⟩ := h
    unfold Verifier.run
    split; · exact .fail
    rename_i f root e
    obtain ⟨_, _, rfl, -⟩ := List.lookup_eq_some_iff.1 e
    pay rb_opening (small (name, f, root) (by simp)); pay RB.lift db_flush
    exact ih _ (b _) (by omega) small

variable {Secret : Type} {S : Encoding Secret}

/-- The proofs of an encoding ask at most a (commit proof) and b (link). -/
structure Side (S : Encoding Secret) (a b : ℕ) : Prop where
  word : Small S.word
  copy : Small S.copy
  index : ∀ I ∈ S.index, Small I.format
  offline : ∀ s t p x y, Asks (S.offline s t p x y) a
  link : ∀ s t p x y, Asks (S.link s t p x y) b

theorem cb_file {a b} (h : Side S a b) (g linking : Bool) {k} (le : 3 * (if linking then b else a) ≤ 2 * k) {s key C file} : CB (S.checkString g linking s key C file) (k + 49) := by
  unfold Encoding.checkString
  refine RB.whole (RB.bind (m := k + 49) (P := Any) ?_ le_rfl fun _ _ => ?_)
  · unfold Encoding.readProof
    pay RB.read; pay RB.read; pay RB.read; pay RB.read; pay RB.lift (a := S.ofSaltedCommitment _) db_digest; pay RB.guard
    pay rb_opening (f := S.saltedCommitment) (places := [0]) ⟨Nat.one_le_two_pow, trivial⟩ |>.le (n := 45) le_rfl
    pay RB.lift db_point; pay RB.guard; pay RB.lift db_chain
    refine RB.bind (rb_run (k := k) (n := if linking then b else a) ?_ le ?_) (by omega) fun _ _ => .pure trivial
    · cases linking; exacts [h.offline .., h.link ..]
    · refine List.forall_mem_cons.2 ⟨h.word, List.forall_mem_map.2 fun I m => h.index I ?_⟩
      cases linking; exacts [by simpa using m, by simp at m]
  · pay RB.guard; exact .pure trivial

theorem cb_index {I : PublicIndex} {s key} : CB (I.check s key) 4 :=
  CB.bind (.lift (db_hash.bind (n := 2) (by omega) fun _ _ => db_hash)) (by omega) fun _ _ =>
    CB.bind (.lift (db_chain.bind (n := 2) (by omega) fun _ _ => db_hash)) (by omega) fun _ _ => CB.guard

theorem cb_files {a b} (h : Side S a b) (g) {k l} (u : 3 * a ≤ 2 * k) (v : 3 * b ≤ 2 * l) {s C files} : CB (S.checkStrings g s C files) (k + l + 105) := by
  have copy {C a b c d} : CB (checkCopy C a b c d) 3 :=
    CB.bind (.lift db_hash) (by omega) fun _ _ => CB.bind .guard (by omega) fun _ _ => CB.bind (.lift db_hash) (by omega) fun _ _ =>
      CB.bind (.lift db_hash) (by omega) fun _ _ => .pure trivial
  unfold Encoding.checkStrings
  refine CB.bind (m := 4) (P := Any) ?_ (by omega) fun _ _ => CB.bind (cb_file h g false u) (by omega) fun _ _ => ?_
  · unfold Encoding.checkKey; split; exacts [cb_index, CB.guard.mono (by omega) fun _ => id]
  dsimp only; split
  · exact CB.bind (m := 0) (.pure trivial) (by omega) fun _ (_ : True) => copy.mono (by omega) fun _ => id
  · exact CB.bind (cb_file h g true v) (by omega) fun _ _ => copy.mono (by omega) fun _ => id

theorem cb_batch {P : HolographicProtocol} {a b a' b' c} (w : Side P.weights a b) (g : Side P.safeguard a' b') {p key files}
    (index : ∀ I ∈ P.index p, Small I.format) (batch : ∀ s t x y z, Asks (P.onlineBatch p s t x y z) c)
    (le : 3 * (a + b + a' + b' + c + P.randomString.length) + 2 ^ 42 ≤ 2 ^ 50) {C} : CB (P.checkBatch p key C files) (2 ^ 49 - 2 ^ 40) := by
  unfold HolographicProtocol.checkBatch
  refine CB.bind (.lift (DB.mapM (fun _ => db_hash) _)) (by omega) fun _ _ => CB.bind (m := 4) (P := Any) ?_ (by omega) fun _ _ =>
    CB.bind (cb_files w false (k := 3 * a / 2 + 1) (l := 3 * b / 2 + 1) (by omega) (by omega)) (by omega) fun ⟨_, _, _⟩ _ =>
    CB.bind (cb_files g true (k := 3 * a' / 2 + 1) (l := 3 * b' / 2 + 1) (by omega) (by omega)) (by omega) fun ⟨_, _, _⟩ _ => RB.whole ?_
  · cases P.index p; exacts [.pure trivial, cb_index]
  pay RB.read; pay RB.read; pay RB.read; pay RB.lift db_chain
  refine RB.bind (rb_run (k := 3 * c / 2 + 1) (batch ..) (by omega) ?_) (by omega) fun _ _ => .pure trivial
  exact List.forall_mem_cons.2 ⟨w.copy, List.forall_mem_cons.2 ⟨g.copy, List.forall_mem_map.2 fun I m => index I (by simpa using m)⟩⟩

end Proofs.Front
