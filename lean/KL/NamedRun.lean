-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/NamedRun.lean: short of a collision, the end of the hash chain fixes mode, commitments, slots and outcome of an accepted batch. -/
import KL.NamedSpec
import FaceProof.ChargedOnce.Verdicts
noncomputable section
namespace KL.ByName
open FlashProve FlashProve.Compiler VerifiableInference HashCore HashCore.Game
open scoped Classical ENNReal
local notation "Bytes" => Compiler.Bytes
variable {N α : Type} [DecidableEq N] {h : Hash} {H : Game.Log} {X : Bytes → List Dig}
theorem run_eq (r : Rounds N α) : ∀ t roots, r.run t roots = ending r t roots >>= fun x => pure x.1 := by
  induction r with
  | accept => intro _ _; simp only [Rounds.run, ending, pure_bind]
  | reject => intro _ _; rfl
  | query _ _ marked _ ih => intro _ _; cases marked <;> simp only [Rounds.run, ending, bind_assoc, ih] <;> rfl
  | _ => intro _ _; simp only [Rounds.run, ending, bind_assoc, *]
theorem whole_map {β γ : Type} (file : Bytes) (x : Compiler.Reading β) (f : β → γ) : Reading.whole file (x >>= fun y => pure (f y)) = Reading.whole file x >>= fun y => pure (f y) := by
  simp only [Reading.whole, StateT.run_bind, StateT.run_pure, bind_assoc, pure_bind]
theorem ended_eq {W G V} (P : LinkedProtocol W G V) (c files links) : P.linkedBatch P.links c files links = ended P c (files, links) >>= fun x => pure x.1 := by
  simp only [Protocol.linkedBatch, ended, endedBatch, Protocol.checkBatch, Rounds.start, run_eq, bind_assoc, ← whole_map, pure_bind]; rfl
/-- endedBatch, where the rounds may also query under these roots. -/
def endedWith {W G V} (P : Protocol W G V) (more : List (P.Name × TreeShape × Bytes)) (c : Commitment × Commitment) (files : ProofFiles) (kept : KeptDigests) : Check ((Bytes × P.Outcome) × Transcript) := do
  let string ← drawString P.randomString
  let model ← P.model.check string c.1 files.weights files.names kept.1
  let safeguard ← (match P.safeguard with
    | some part => part.check string c.2 files.safeguardWeights files.safeguardNames kept.2
    | none => pure { statement := List.replicate 96 0, roots := [], data := ([], []) })
  Reading.whole files.batch do
    let options ← read 2
    let slotsRoot ← read 32
    let free ← read 32
    let statement := P.configuration ++ (← P.model.fileHashes) ++ model.statement ++ options ++ slotsRoot ++ free ++ safeguard.statement
    let last ← ending (P.rounds string options model.data safeguard.data) (← chain (littleEndian 32 0) P.label statement) (model.roots ++ safeguard.roots ++ more)
    pure ((slotsRoot, last.1), last.2)

abbrev Steps := List (String × Bytes)
def flushed (t : Transcript) : Steps := if t.pending = [] then [] else [("m", t.pending)]
/-- The steps of the chain that lead to a result with nothing pending. -/
def Went (h : Hash) (H : Game.Log) : Rounds N α → Transcript → List (N × Oracle) → Steps → α → Prop
  | .accept a, t, _, _, b => t.pending = [] ∧ a = b
  | .reject, _, _, _, _ => False
  | .message n k, t, o, l, b => ∃ m, m.length = n ∧ Went h H (k m) { t with pending := t.pending ++ m } o l b
  | .oracle x shape k, t, o, l, b => ∃ root l', l = flushed t ++ ("root", root) :: l' ∧ Went h H k ((t.absorb "root" root).evaluate h) ((x, oracleAt H shape (Dig.ofBytes root)) :: o) l' b
  | .coins n k, t, o, l, b => let u := t.flush.evaluate h
    ∃ l', l = flushed t ++ l' ∧ Went h H (k (((List.range n).mapM fun i => (Cell.coin (u.counter + i)).value u.state).evaluate h)) { u with counter := u.counter + n } o l' b
  | .draw cells k, t, o, l, b => let u := t.flush.evaluate h
    ∃ l', l = flushed t ++ ("drawn", []) :: l' ∧ Went h H (k ((cells.mapM fun cell => Cell.value u.state cell).evaluate h)) ((u.absorb "drawn" []).evaluate h) o l' b
  | .query names places marked k, t, o, l, b => ∃ found l', answers o names places = some found ∧ l = flushed t ++ ((if marked then [("open", [])] else []) ++ l') ∧
      Went h H (k found) ((if marked then t.absorb "open" [] else t.flush).evaluate h) o l' b
  | .work _ k, t, o, l, b => ∃ v l', l = flushed t ++ ("c", v) :: l' ∧ Went h H k (((t.flush.evaluate h).absorb "c" v).evaluate h) o l' b
theorem Went.head {r : Rounds N α} : ∀ {t o l b}, Went h H r t o l b → t.pending = [] ∨ ∃ rest l', l = ("m", t.pending ++ rest) :: l' := by
  have one {t : Transcript} {l l'} (e : l = flushed t ++ l') : t.pending = [] ∨ ∃ rest l', l = ("m", t.pending ++ rest) :: l' := by
    unfold flushed at e; split at e; exacts [.inl ‹_›, .inr ⟨[], _, by rw [List.append_nil]; exact e⟩]
  induction r with
  | accept => exact fun w => .inl w.1
  | reject => exact False.elim
  | message n k ih => exact fun ⟨m, _, w⟩ => (ih m w).imp (fun e => (List.append_eq_nil_iff.1 e).1) fun ⟨_, _, e⟩ => ⟨_, _, by rw [e, List.append_assoc]⟩
  | oracle => exact fun ⟨_, _, e, _⟩ => one e
  | coins => exact fun ⟨_, e, _⟩ => one e
  | draw => exact fun ⟨_, e, _⟩ => one e
  | query => exact fun ⟨_, _, _, e, _⟩ => one e
  | work => exact fun ⟨_, _, e, _⟩ => one e
theorem Went.one {r : Rounds N α} : ∀ {t o l a b}, Went h H r t o l a → Went h H r t o l b → a = b := by
  induction r with
  | accept => exact fun u v => u.2.symm.trans v.2
  | reject => exact False.elim
  | message n k ih =>
    rintro t o l a b ⟨m, x, u⟩ ⟨m', y, v⟩
    obtain rfl : m = m' := by
      have nil {m m' : Bytes} (e : t.pending ++ m = []) (z : m'.length = m.length) : m = m' := by
        cases (List.append_eq_nil_iff.1 e).2; exact (List.length_eq_zero_iff.1 z).symm
      obtain e | ⟨_, _, e⟩ := u.head; · exact nil e (y.trans x.symm)
      obtain e' | ⟨_, _, e'⟩ := v.head; · exact (nil e' (x.trans y.symm)).symm
      have := (Prod.mk.inj (List.cons.inj (e.symm.trans e')).1).2
      rw [List.append_assoc, List.append_assoc] at this
      exact (List.append_inj (List.append_cancel_left this) (x.trans y.symm)).1
    exact ih m u v
  | oracle _ _ _ ih => rintro t o l a b ⟨_, _, rfl, u⟩ ⟨_, _, e, v⟩; cases List.append_cancel_left e; exact ih u v
  | coins _ _ ih => rintro t o l a b ⟨_, rfl, u⟩ ⟨_, e, v⟩; cases List.append_cancel_left e; exact ih _ u v
  | draw _ _ ih => rintro t o l a b ⟨_, rfl, u⟩ ⟨_, e, v⟩; cases List.append_cancel_left e; exact ih _ u v
  | query _ _ _ _ ih => rintro t o l a b ⟨_, _, x, rfl, u⟩ ⟨_, _, y, e, v⟩; cases x.symm.trans y; cases List.append_cancel_left (List.append_cancel_left e); exact ih _ u v
  | work _ _ ih => rintro t o l a b ⟨_, _, rfl, u⟩ ⟨_, _, e, v⟩; cases List.append_cancel_left e; exact ih u v
/-- The log holds the chain. -/
def Path (H : Game.Log) : Bytes → Steps → Bytes → Prop
  | s, [], e => s = e
  | s, x :: l, e => ShortLabel x.1 ∧ ∃ d : Dig, (chainIn s x.1 x.2, d) ∈ H ∧ Path H d.bytes l e
theorem path_append {l' e} : ∀ {l s}, Path H s (l ++ l') e ↔ ∃ u, Path H s l u ∧ Path H u l' e
  | [], _ => ⟨fun p => ⟨_, rfl, p⟩, fun ⟨_, x, p⟩ => (show _ = _ from x) ▸ p⟩
  | _ :: _, _ => ⟨fun ⟨a, d, m, p⟩ => let ⟨u, x, y⟩ := path_append.1 p; ⟨u, ⟨a, d, m, x⟩, y⟩, fun ⟨u, ⟨a, d, m, x⟩, y⟩ => ⟨a, d, m, path_append.2 ⟨u, x, y⟩⟩⟩
theorem Path.long {e} : ∀ {l s}, Path H s l e → s.length = 32 → e.length = 32
  | [], _, p, z => (show _ = _ from p) ▸ z
  | _ :: _, _, ⟨_, _, _, p⟩, _ => p.long (Dig.length_bytes _)
theorem dig_inj {a b : Dig} (e : a.bytes = b.bytes) : a = b := by rw [← Dig.ofBytes_bytes a, e, Dig.ofBytes_bytes]
theorem chainIn_inj {s s' a b x y} (l : s.length = 32) (l' : s'.length = 32) (p : ShortLabel a) (q : ShortLabel b) (e : chainIn s a x = chainIn s' b y) : s = s' ∧ (a, x) = (b, y) := by
  have e := tagged_inj (by omega) e; simp only [List.append_assoc] at e
  obtain ⟨k, e⟩ := List.append_inj e (l.trans l'.symm)
  obtain rfl := eq_of_starts p q ((show firstInput a x = firstInput b y by simp only [firstInput, List.append_assoc, e]) ▸ starts_first _ _)
  exact ⟨k, congrArg _ (List.append_cancel_left (List.append_cancel_left e))⟩
theorem brief {a} (m : a ∈ ["m", "root", "drawn", "open", "c"]) : ShortLabel a := by
  refine ⟨lt_trans (by revert a; decide +kernel : _ < 10) (by norm_num), ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at m; rcases m with rfl | rfl | rfl | rfl | rfl <;> simp
theorem path_flush {t : Transcript} (lg : Logged h H (Compiler.asks h t.flush)) : Path H t.state (flushed t) (t.flush.evaluate h).state ∧ (t.flush.evaluate h).pending = [] := by
  unfold flushed Transcript.flush at *; split
  · exact ⟨rfl, ‹_›⟩
  · rw [if_neg ‹_›, asks_chain] at lg; rw [evaluate_chain]; exact ⟨⟨brief (by simp), _, lg _ (.head _), rfl⟩, rfl⟩
theorem path_absorb {t : Transcript} {a x l e} (m : a ∈ ["m", "root", "drawn", "open", "c"]) (lg : Logged h H (Compiler.asks h (t.absorb a x))) (p : Path H ((t.absorb a x).evaluate h).state l e) :
    Path H t.state (flushed t ++ (a, x) :: l) e := by
  unfold Transcript.absorb at *; rw [asks_bind, logged_append, asks_chain] at lg; rw [evaluate_bind, evaluate_chain] at p
  exact path_append.2 ⟨_, (path_flush lg.1).1, brief m, _, lg.2 _ (.head _), p⟩
theorem path_both {t : Transcript} {a x l e} (m : a ∈ ["m", "root", "drawn", "open", "c"]) (lf : Logged h H (Compiler.asks h t.flush)) (lg : Logged h H (Compiler.asks h ((t.flush.evaluate h).absorb a x)))
    (p : Path H (((t.flush.evaluate h).absorb a x).evaluate h).state l e) : Path H t.state (flushed t ++ (a, x) :: l) e := by
  have := path_absorb m lg p; rw [flushed, if_pos (path_flush lf).2] at this; exact path_append.2 ⟨_, (path_flush lf).1, this⟩
variable (good : Game.Good X H)
include good
/-- Chains from the state 0 with one end are one. -/
theorem Path.one {l : Steps} : ∀ {l' e}, Path H (littleEndian 32 0) l e → Path H (littleEndian 32 0) l' e → l = l' := by
  have last {l e} {x : String × Bytes} (p : Path H (littleEndian 32 0) (l ++ [x]) e) : ∃ u, ∃ d : Dig, Path H (littleEndian 32 0) l u ∧ ShortLabel x.1 ∧ (chainIn u x.1 x.2, d) ∈ H ∧ d.bytes = e ∧ littleEndian 32 0 ≠ e := by
    obtain ⟨u, p', a, d, m, rfl⟩ := path_append.1 p
    obtain ⟨L, sf⟩ := moment m
    exact ⟨u, d, p', a, m, rfl, fun z => (good.mono sf).2.1 (Finset.mem_union_right _ (dig_inj (zero_bytes.symm.trans z) ▸ zero_seen _))⟩
  induction l using List.reverseRecOn with
  | nil => intro l' e p q; obtain rfl | ⟨_, _, rfl⟩ := l'.eq_nil_or_concat'; exacts [rfl, let ⟨_, _, z⟩ := last q; (z.2.2.2.2 p).elim]
  | append_singleton l x ih =>
    intro l' e p q
    obtain ⟨u, d, p', a, m, rfl, z⟩ := last p
    obtain rfl | ⟨_, _, rfl⟩ := l'.eq_nil_or_concat'; · exact (z q).elim
    obtain ⟨u', d', q, a', m', y, -⟩ := last q
    cases dig_inj y
    obtain ⟨rfl, y⟩ := chainIn_inj (p'.long (length_littleEndian ..)) (q.long (length_littleEndian ..)) a a' (good.inj m m')
    rw [ih p' q, show x = _ from y]
theorem went {B} (r : Rounds N α) : ∀ {t : Transcript} {roots file rest a u qs e n s}, Reading.Does h (ending r t roots) file (a, u) rest qs → Logged h H qs → u.pending = [] → r.Regular B e n s →
    (∀ x ∈ roots, x.2.1.Regular) → ∃ l, Went h H r t (oraclesAt H roots) l a ∧ Path H t.state l u.state := by
  induction r with
  | accept => intro t roots file rest a u qs e n s run _ z _ _; obtain ⟨⟨⟩, -⟩ := Reading.does_pure.1 run; exact ⟨[], ⟨z, rfl⟩, rfl⟩
  | reject => intro t roots file rest a u qs e n s run; exact (Reading.does_failure.1 run).elim
  | message _ k ih =>
    intro t roots file rest a u qs e n s run lg z reg sh
    replace run := Reading.read_bind.1 run; obtain ⟨m, _, len, -, run⟩ := run
    obtain ⟨l, w⟩ : ∃ l, Went h H (k m) _ _ l a ∧ _ := by have := reg m; split at this <;> exact ih m run lg z this sh
    exact ⟨l, ⟨m, len, w.1⟩, w.2⟩
  | oracle _ _ k ih =>
    intro t roots file rest a u qs e n s run lg z reg sh
    replace run := Reading.read_bind.1 run; obtain ⟨m, _, -, -, run⟩ := run
    rw [Reading.lift_bind] at run; obtain ⟨_, run, rfl⟩ := run; rw [logged_append] at lg
    obtain ⟨l, w, p⟩ := ih run lg.2 z reg.2 (List.forall_mem_cons.2 ⟨reg.1, sh⟩)
    exact ⟨_, ⟨m, l, rfl, w⟩, path_absorb (by simp) lg.1 p⟩
  | coins _ k ih =>
    intro t roots file rest a u qs e n s run lg z reg sh
    simp only [ending, Reading.does_bind, does_mapM_lift, Reading.does_lift] at run
    obtain ⟨_, _, _, _, ⟨rfl, -, rfl⟩, ⟨_, _, _, q, ⟨rfl, -, rfl⟩, run, rfl⟩, rfl⟩ := run
    simp only [logged_append] at lg
    obtain ⟨l, w, p⟩ := ih _ run lg.2.2 z (reg.2.2 _) sh
    exact ⟨_, ⟨l, rfl, w⟩, path_append.2 ⟨_, (path_flush lg.1).1, p⟩⟩
  | draw _ k ih =>
    intro t roots file rest a u qs e n s run lg z reg sh
    simp only [ending, Reading.does_bind, does_mapM_lift, Reading.does_lift] at run
    obtain ⟨_, _, _, _, ⟨rfl, -, rfl⟩, ⟨_, _, _, _, ⟨rfl, -, rfl⟩, ⟨_, _, _, q, ⟨rfl, -, rfl⟩, run, rfl⟩, rfl⟩, rfl⟩ := run
    simp only [logged_append] at lg
    obtain ⟨l, w, p⟩ := ih _ run lg.2.2.2 z (reg.2.2 _) sh
    exact ⟨_, ⟨l, rfl, w⟩, path_both (by simp) lg.1 lg.2.2.1 p⟩
  | query names places marked k ih =>
    intro t roots file rest a u qs e n s run lg z reg sh
    simp only [ending, Reading.does_bind] at run
    obtain ⟨found, _, q₀, _, opened, ⟨t', _, q₁, q, mid, run, rfl⟩, rfl⟩ := run
    simp only [logged_append] at lg
    obtain ⟨-, ans⟩ := mapM_spec (G := fun n => ((oraclesAt H roots).lookup n).bind fun oracle : Oracle => places.mapM fun place => oracle[place]?) (fun n file a rest qs run lg => by
      rw [lookup_oraclesAt]
      cases q : roots.lookup n with
      | none => rw [q] at run; exact (Reading.does_failure.1 run).elim
      | some v => rw [q] at run; obtain ⟨_, m⟩ := Compiler.mem_of_lookup q; exact opening_oracle good (sh _ m) reg.1 run lg) _ _ _ _ _ opened lg.1
    cases marked <;> simp only [Bool.false_eq_true, if_false, if_true, Reading.does_liftM] at mid <;> obtain ⟨rfl, -, rfl⟩ := mid <;> obtain ⟨l, w, p⟩ := ih _ run lg.2.2 z (reg.2 found) sh
    exacts [⟨_, ⟨found, l, ans, rfl, w⟩, path_append.2 ⟨_, (path_flush lg.2.1).1, p⟩⟩, ⟨_, ⟨found, l, ans, rfl, w⟩, path_absorb (by simp) lg.2.1 p⟩]
  | work _ k ih =>
    intro t roots file rest a u qs e n s run lg z reg sh
    simp only [ending, Reading.does_bind, Reading.does_read, Reading.does_guard, Reading.does_lift] at run
    obtain ⟨_, _, _, _, ⟨rfl, -, rfl⟩, ⟨m, _, _, _, ⟨-, -, rfl⟩, ⟨_, _, _, _, ⟨rfl, -, rfl⟩, ⟨_, _, _, _, ⟨-, -, rfl⟩, ⟨_, _, _, q, ⟨rfl, -, rfl⟩, run, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := run
    simp only [logged_append, List.nil_append] at lg
    obtain ⟨l, w, p⟩ := ih run lg.2.2.2 z reg.2.2 sh
    exact ⟨_, ⟨m, l, rfl, w⟩, path_both (by simp) lg.1 lg.2.2.1 p⟩
/-- What an accepted check has hashed. -/
theorem with_form {W G V} {P : Protocol W G V} {part} (guarded : P.safeguard = some part) {B} {errors : Bytes → _} (rounds : ∀ o a b, (P.rounds ((drawString P.randomString).evaluate h) o a b).Regular B (errors o) 0 0) (copy : P.model.copy.2.Regular) (copy' : part.copy.2.Regular)
    (label : ShortLabel P.label) {more} (trees : ∀ e ∈ more, e.2.1.Regular) {c files kept root outcome u qs} (run : Check.Does h (endedWith P more c files kept) ((root, outcome), u) qs) (lg : Logged h H qs) (z : u.pending = []) :
    ∃ (head names head' names' : Dig) (options free : Bytes) (l : Steps), options.length = 2 ∧ root.length = 32 ∧ free.length = 32 ∧
      let statement := P.configuration ++ P.model.fileHashes.evaluate h ++ (digestBytes c.1 ++ head.bytes ++ names.bytes) ++ options ++ root ++ free ++ (digestBytes c.2 ++ head'.bytes ++ names'.bytes)
      Path H (littleEndian 32 0) ((P.label, statement) :: l) u.state ∧
      Went h H (P.rounds ((drawString P.randomString).evaluate h) options (dataAt H head names) (dataAt H head' names')) ((chain (littleEndian 32 0) P.label statement).evaluate h)
        ([(P.model.copy.1, P.model.namedAt H names), (part.copy.1, part.namedAt H names')] ++ oraclesAt H more) l outcome := by
  unfold endedWith at run
  rw [Check.lift_bind] at run; obtain ⟨_, run, rfl⟩ := run
  rw [Check.does_bind] at run; obtain ⟨model, _, _, r1, run, rfl⟩ := run
  rw [guarded] at run
  rw [Check.does_bind] at run; obtain ⟨guard, _, _, r2, run, rfl⟩ := run
  replace run := Reading.read_bind.1 (Reading.does_whole.1 run); obtain ⟨options, _, lo, -, run⟩ := run
  replace run := Reading.read_bind.1 run; obtain ⟨_, _, ls, -, run⟩ := run
  replace run := Reading.read_bind.1 run; obtain ⟨free, _, lf, -, run⟩ := run
  rw [Reading.lift_bind] at run; obtain ⟨_, run, rfl⟩ := run
  rw [Reading.lift_bind] at run; obtain ⟨_, run, rfl⟩ := run
  rw [Reading.does_bind] at run; obtain ⟨⟨_, _⟩, _, _, _, r3, run, rfl⟩ := run
  rw [Reading.does_pure] at run; obtain ⟨⟨⟩, -, rfl⟩ := run
  simp only [logged_append] at lg
  obtain ⟨-, l1, l2, -, l0, l3, -⟩ := lg
  let Z : Family P.Name := ⟨X, 0, fun _ _ => ⟨Unit, fun _ => True, .reject, [], []⟩, fun _ _ _ => rfl⟩
  obtain ⟨head, names, _, _, e1, e2, e3, e4, -⟩ := (check_form Z good r1 l1).2
  obtain ⟨head', names', _, _, g1, g2, g3, g4, -⟩ := (check_form Z good r2 l2).2
  obtain ⟨l, w, p⟩ := went good _ r3 l3 z (rounds ..) (by rw [e2, g2]; exact List.forall_mem_cons.2 ⟨copy, List.forall_mem_cons.2 ⟨copy', trees⟩⟩)
  rw [e1, g1] at l0 w p; rw [e2, g2, e3, g3] at w; rw [evaluate_chain] at p; rw [asks_chain] at l0
  exact ⟨head, names, head', names', options, free, l, lo, ls, lf, ⟨label, _, l0 _ (.head _), p⟩, by rw [← e4, ← g4]; exact w⟩
omit good in
theorem parts {a a' o o' r r' f f' : Bytes} {c d c' d' : Commitment} {x y z w x' y' z' w' : Dig} (lo : o.length = o'.length) (lr : r.length = r'.length) (lf : f.length = f'.length)
    (e : a ++ (digestBytes c ++ x.bytes ++ y.bytes) ++ o ++ r ++ f ++ (digestBytes d ++ z.bytes ++ w.bytes) = a' ++ (digestBytes c' ++ x'.bytes ++ y'.bytes) ++ o' ++ r' ++ f' ++ (digestBytes d' ++ z'.bytes ++ w'.bytes)) :
    a = a' ∧ (c, d) = (c', d') ∧ (o, r, f) = (o', r', f') ∧ (x, y, z, w) = (x', y', z', w') := by
  have three {a a' : Bytes} {c c' : Commitment} {x y x' y' : Dig} (e : a ++ (digestBytes c ++ x.bytes ++ y.bytes) = a' ++ (digestBytes c' ++ x'.bytes ++ y'.bytes)) : a = a' ∧ c = c' ∧ x = x' ∧ y = y' := by
    have one {a a' : Bytes} {x x' : Dig} (e : a ++ x.bytes = a' ++ x'.bytes) : a = a' ∧ x = x' := (List.append_inj' e (by simp only [Dig.length_bytes])).imp_right dig_inj
    simp only [digestBytes_eq, ← List.append_assoc] at e
    have p := one e; have q := one p.1; have s := one q.1; exact ⟨s.1, digEquiv.injective s.2, q.2, p.2⟩
  obtain ⟨p, rfl, rfl, rfl⟩ := three e
  obtain ⟨q, rfl⟩ := List.append_inj' p lf; obtain ⟨s, rfl⟩ := List.append_inj' q lr; obtain ⟨t, rfl⟩ := List.append_inj' s lo
  obtain ⟨rfl, rfl, rfl, rfl⟩ := three t; exact ⟨rfl, rfl, rfl, rfl⟩
theorem one_line {a b x y : Bytes} (la : a.length = 32) (lb : b.length = 32) (l : Logged h H (Compiler.asks h (listed (some a) x))) (l' : Logged h H (Compiler.asks h (listed (some b) y)))
    (e : (listed (some a) x).evaluate h = (listed (some b) y).evaluate h) : a = b ∧ x = y := by
  cases x <;> cases y <;> simp only [listed, evaluate_bind, evaluate_pure, asks_bind, asks_hash, evaluate_hash', Option.some.injEq, Prod.mk.injEq, logged_append, logged_cons, reduceCtorEq, false_and, true_and] at l l' e
  · exact ⟨e, rfl⟩
  · rw [dig_inj e] at l; exact List.append_inj (tagged_inj (by decide) (good.inj l.1.1 l'.1.1)) (la.trans lb.symm)
end KL.ByName
