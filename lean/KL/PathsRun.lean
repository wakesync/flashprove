-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/PathsRun.lean: rounds that query a public word under a root from the key, beside the rounds that hold the word. A file for one is rewritten as a file for the other. -/
import FaceProof.CompilerQueries2
import FaceProof.ProverGeneralTrees
import Face.IopLayout
namespace KL.Paths
open FlashProve FlashProve.Compiler VerifiableInference HashCore.Game
variable {Name α β : Type} [DecidableEq Name] (name : Name) (word : ℕ → Bytes)

/-- The verifier that holds the word reads it in the place of each query. -/
def inlineIop : Iop.Verifier Name α → Iop.Verifier Name α
  | .accept a => .accept a
  | .reject => .reject
  | .message n next => .message n fun m => inlineIop (next m)
  | .oracle own size next => .oracle own size (inlineIop next)
  | .toss n next => .toss n fun c => inlineIop (next c)
  | .query names places next => if names = [name] then inlineIop (next [places.map word]) else .query names places fun found => inlineIop (next found)
def inline : Rounds Name α → Rounds Name α
  | .accept a => .accept a
  | .reject => .reject
  | .message n next => .message n fun m => inline (next m)
  | .oracle own shape next => .oracle own shape (inline next)
  | .coins n next => .coins n fun c => inline (next c)
  | .draw cells next => .draw cells fun c => inline (next c)
  | .query names places marked next => if names = [name] then inline (next [places.map word]) else .query names places marked fun found => inline (next found)
  | .work bits next => .work bits (inline next)
theorem inline_dress {layout : Iop.Layout} (plain : ∀ k, layout.marked k = false) (v : Iop.Verifier Name α) : ∀ i j k k', inline name word (v.dress layout i j k) = (inlineIop name word v).dress layout i j k' := by
  induction v with
  | toss n next ih =>
    intro i j k k'; simp only [Iop.Verifier.dress, inlineIop]
    cases layout.cells j <;> split <;> simp only [inline, Option.elim, ih _ _ _ k k']
  | query names places next ih =>
    intro i j k k'; simp only [Iop.Verifier.dress, inlineIop, inline]
    split
    · exact ih ..
    · simp only [Iop.Verifier.dress, plain, ih _ _ _ _ (k' + 1)]
  | message n next ih => intro i j k k'; simp only [Iop.Verifier.dress, inlineIop, inline, ih _ _ _ k k']
  | oracle o s next ih => intro i j k k'; simp only [Iop.Verifier.dress, inlineIop, inline, ih _ _ k k']
  | _ => exact fun _ _ _ _ => rfl
/-- The word is queried alone, at distinct places of its n, while no message waits to be hashed; and no oracle takes its name. -/
def Calm (n : ℕ) : Rounds Name α → Bool → Prop
  | .accept _, _ | .reject, _ => True
  | .message _ next, _ => ∀ m, Calm n (next m) false
  | .oracle own _ next, _ => own ≠ name ∧ Calm n next true
  | .coins _ next, _ | .draw _ next, _ => ∀ c, Calm n (next c) true
  | .query names places marked next, clear => (if names = [name] then marked = false ∧ clear = true ∧ places.Nodup ∧ ∀ place ∈ places, place < n else name ∉ names) ∧ ∀ found, Calm n (next found) true
  | .work _ next, _ => Calm n next true

/-- A reading with the bytes that it used. -/
def spent (x : Reading β) : Reading (β × Bytes) := fun file => do let r ← x file; pure ((r.1, file.take (file.length - r.2.length)), r.2)
def openAll (roots : List (Name × TreeShape × Bytes)) (names : List Name) (places : List ℕ) : Reading (List (List Bytes)) := names.mapM fun name =>
  match roots.lookup name with
  | some (shape, root) => shape.opening root places
  | none => failure
/-- The rounds, with the file written anew: at a query of the word, own gives the symbols and what is written. -/
def recode (own : List ℕ → Reading (List Bytes × Bytes)) : Rounds Name α → Transcript → List (Name × TreeShape × Bytes) → Reading (α × Bytes)
  | .accept result, _, _ => pure (result, [])
  | .reject, _, _ => failure
  | .message length next, transcript, roots => do
    let message ← read length
    let r ← recode own (next message) { transcript with pending := transcript.pending ++ message } roots
    pure (r.1, message ++ r.2)
  | .oracle other shape next, transcript, roots => do
    let root ← read 32
    let r ← recode own next (← transcript.absorb "root" root) ((other, shape, root) :: roots)
    pure (r.1, root ++ r.2)
  | .coins count next, transcript, roots => do
    let transcript ← transcript.flush
    let coins ← (List.range count).mapM fun i => (Cell.coin (transcript.counter + i)).value transcript.state
    recode own (next coins) { transcript with counter := transcript.counter + count } roots
  | .draw cells next, transcript, roots => do
    let transcript ← transcript.flush
    let values ← cells.mapM fun cell => cell.value transcript.state
    recode own (next values) (← transcript.absorb "drawn" []) roots
  | .query names places marked next, transcript, roots =>
    if names = [name] then do
      let found ← own places
      let r ← recode own (next [found.1]) transcript roots
      pure (r.1, found.2 ++ r.2)
    else do
      let found ← spent (openAll roots names places)
      let r ← recode own (next found.1) (← (if marked then transcript.absorb "open" [] else transcript.flush)) roots
      pure (r.1, found.2 ++ r.2)
  | .work bits next, transcript, roots => do
    let transcript ← transcript.flush
    let nonce ← read 8
    let test ← Compiler.hash (tagged 44 (transcript.state ++ nonce))
    guard (number nonce < 2 ^ (bits + 9) ∧ number test % 2 ^ bits = 0)
    let r ← recode own next (← transcript.absorb "c" nonce) roots
    pure (r.1, nonce ++ r.2)
/-- Symbols and paths are read under the root and left out. -/
def cutting (shape : TreeShape) (root : Bytes) (places : List ℕ) : Reading (List Bytes × Bytes) := do pure (← shape.opening root places, [])
/-- Symbols and paths are written from the tree. -/
def pasting (tree : Tree) (places : List ℕ) : Reading (List Bytes × Bytes) := pure (places.map word, tree.opening places)

/-! ## Both verifiers are the rewriting without its output -/

theorem spent_bind (x : Reading β) (f : β → Reading α) : (spent x >>= fun q => f q.1) = x >>= f := by
  funext file; show (x file >>= _) >>= _ = x file >>= _; rw [bind_assoc]; exact bind_congr fun _ => pure_bind ..
theorem lift_congr {x : DeterministicOracleAlgorithm β} {n P} (few : FewAlg x n P) {f g : β → Reading α} (e : ∀ a, P a → f a = g a) : (liftM x >>= f) = liftM x >>= g := by
  funext file
  have : ∀ (x : DeterministicOracleAlgorithm β) n, FewAlg x n P → (x.bind fun a => (f a file).run) = x.bind fun a => (g a file).run := fun x => by
    induction x with
    | done a => exact fun _ h => by simp only [DeterministicOracleAlgorithm.bind, e a h]
    | query i k ih => exact fun _ h => congrArg (DeterministicOracleAlgorithm.query i) (funext fun d => ih d _ (h.2 d))
  have k (f : β → Reading α) : (liftM x >>= f) file = x.bind fun a => (f a file).run := by
    show ((x >>= _) >>= _) >>= _ = x >>= _
    rw [bind_assoc, bind_assoc]; rfl
  rw [k, k]; exact this x n few
theorem held_eq (tree : Tree) (r : Rounds Name α) : ∀ t roots, Prod.fst <$> recode name (pasting word tree) r t roots = (inline name word r).run t roots := by
  induction r with
  | query names places marked next ih =>
    intro t roots; simp only [recode, inline]; split
    · simp only [pasting, pure_bind, bind_pure_comp, Functor.map_map, ih]
    · simp only [Rounds.run, map_bind, bind_pure_comp, Functor.map_map, ih]
      exact spent_bind (openAll roots names places) fun found => (if marked then liftM (t.absorb "open" []) else liftM t.flush) >>= fun t' => (inline name word (next found)).run t' roots
  | reject => exact fun _ _ => rfl
  | _ => intro t roots; simp only [recode, inline, Rounds.run, map_bind, bind_pure_comp, Functor.map_map, map_pure, *]
theorem lookup_last {γ : Type} (x : γ) : ∀ roots : List (Name × γ), (∀ e ∈ roots, e.1 ≠ name) → (roots ++ [(name, x)]).lookup name = some x ∧ ∀ other ≠ name, (roots ++ [(name, x)]).lookup other = roots.lookup other
  | [], _ => ⟨by simp, fun _ ne => by simp [List.lookup_cons, beq_false_of_ne ne]⟩
  | (a, b) :: l, h => have ih := lookup_last x l fun e m => h e (List.mem_cons_of_mem _ m)
    ⟨by simp [List.lookup_cons, beq_false_of_ne (h _ List.mem_cons_self).symm, ih.1], fun o ne => by simp only [List.cons_append, List.lookup_cons, ih.2 o ne]⟩
theorem mapM_same {γ : Type} {f g : γ → Reading β} : ∀ {l : List γ}, (∀ a ∈ l, f a = g a) → l.mapM f = l.mapM g
  | [], _ => rfl
  | a :: l, h => by rw [List.mapM_cons, List.mapM_cons, h a List.mem_cons_self, mapM_same fun b m => h b (List.mem_cons_of_mem _ m)]
theorem keyed_eq {n} (shape : TreeShape) (root : Bytes) (r : Rounds Name α) : ∀ t roots clear, Calm name n r clear → (clear → t.pending = []) → (∀ e ∈ roots, e.1 ≠ name) →
    Prod.fst <$> recode name (cutting shape root) r t roots = r.run t (roots ++ [(name, shape, root)]) := by
  induction r with
  | accept => exact fun _ _ _ _ _ _ => map_pure ..
  | reject => exact fun _ _ _ _ _ _ => rfl
  | message n next ih =>
    intro t roots _ c _ a; simp only [recode, Rounds.run, map_bind, bind_pure_comp, Functor.map_map]
    exact bind_congr fun m => ih m _ _ _ (c m) nofun a
  | oracle o s next ih =>
    intro t roots _ c _ a; simp only [recode, Rounds.run, map_bind, bind_pure_comp, Functor.map_map]
    exact bind_congr fun m => lift_congr (few_absorb ..) fun t e => ih _ _ _ c.2 (fun _ => e) (List.forall_mem_cons.2 ⟨c.1, a⟩)
  | coins n next ih =>
    intro t roots _ c _ a; simp only [recode, Rounds.run, map_bind]
    exact lift_congr (few_flush _) fun t e => bind_congr fun m => ih _ _ _ _ (c m) (fun _ => e) a
  | draw n next ih =>
    intro t roots _ c _ a; simp only [recode, Rounds.run, map_bind]
    exact bind_congr fun _ => bind_congr fun m => lift_congr (few_absorb ..) fun t e => ih _ _ _ _ (c m) (fun _ => e) a
  | work n next ih =>
    intro t roots _ c _ a; simp only [recode, Rounds.run, map_bind, bind_pure_comp, Functor.map_map]
    exact bind_congr fun _ => bind_congr fun _ => bind_congr fun _ => bind_congr fun _ => lift_congr (few_absorb ..) fun t e => ih _ _ _ c (fun _ => e) a
  | query names places marked next ih =>
    intro t roots _ c p a; obtain ⟨k, l⟩ := lookup_last name (shape, root) roots a
    simp only [recode, Rounds.run, Calm] at c ⊢; split <;> rename_i e
    · rw [if_pos e] at c; obtain ⟨⟨rfl, x, -⟩, c⟩ := c; subst e
      simp only [cutting, List.mapM_cons, List.mapM_nil, k, map_bind, bind_pure_comp, Functor.map_map, bind_map_left, map_pure, Transcript.flush, p x, if_true, Bool.false_eq_true, if_false, liftM_pure, pure_bind]
      exact bind_congr fun m => ih _ _ _ _ (c _) (fun _ => p x) a
    · rw [if_neg e] at c
      simp only [map_bind, bind_pure_comp, Functor.map_map]
      refine (spent_bind (openAll roots names places) fun found => (if marked then liftM (t.absorb "open" []) else liftM t.flush) >>= fun t' => Prod.fst <$> recode name (cutting shape root) (next found) t' roots).trans ?_
      rw [show openAll roots names places = openAll (roots ++ [(name, shape, root)]) names places from mapM_same fun o m => by rw [l o fun e => c.1 (e ▸ m)]]
      refine bind_congr (x := openAll _ names places) fun found => ?_
      cases marked
      · exact lift_congr (few_flush _) fun t e => ih _ _ _ _ (c.2 _) (fun _ => e) a
      · exact lift_congr (few_absorb ..) fun t e => ih _ _ _ _ (c.2 _) (fun _ => e) a

/-! ## The file that is written -/

variable {h : Hash}
/-- The reading depends on the bytes that it uses alone. -/
def Local (h : Hash) (x : Reading β) : Prop := ∀ file b rest, Reading.at h x file = some (b, rest) → ∃ used, file = used ++ rest ∧ ∀ rest', Reading.at h x (used ++ rest') = some (b, rest')
theorem Local.pure (b : β) : Local h (pure b) := fun _ _ _ e => by cases e; exact ⟨[], rfl, fun _ => rfl⟩
theorem Local.fail : Local h (failure : Reading β) := nofun
theorem Local.read (n) : Local h (read n) := fun file _ _ e => by
  rw [Reading.at_read] at e; split at e <;> cases e
  exact ⟨_, (List.take_append_drop ..).symm, Reading.at_read_append h (List.length_take_of_le ‹_›)⟩
theorem Local.lift (x : DeterministicOracleAlgorithm β) : Local h (liftM x) := fun _ _ _ e => by rw [Reading.at_liftM] at e; cases e; exact ⟨[], rfl, fun _ => Reading.at_liftM ..⟩
theorem Local.guard (p : Prop) [Decidable p] : Local h (guard p) := by unfold _root_.guard; split; exacts [.pure _, .fail]
theorem Local.bind {x : Reading β} {f : β → Reading α} (a : Local h x) (b : ∀ v, Local h (f v)) : Local h (x >>= f) := fun file r rest e => by
  rw [Reading.at_bind] at e; obtain ⟨⟨v, mid⟩, e, e'⟩ := Option.bind_eq_some_iff.1 e
  obtain ⟨u, rfl, k⟩ := a _ _ _ e; obtain ⟨u', rfl, k'⟩ := b _ _ _ _ e'
  exact ⟨u ++ u', (List.append_assoc ..).symm, fun _ => by rw [Reading.at_bind, List.append_assoc, k]; exact k' _⟩
theorem Local.mapM {γ : Type} {f : γ → Reading β} (a : ∀ v, Local h (f v)) : ∀ l : List γ, Local h (l.mapM f)
  | [] => .pure _
  | _ :: l => by rw [List.mapM_cons]; exact (a _).bind fun _ => (Local.mapM a l).bind fun _ => .pure _
theorem Local.climb : ∀ height width known, Local h (climb height width known)
  | 0, _, _ => .pure _
  | n + 1, _, _ => (Local.mapM (fun _ => (Local.read _).bind fun _ => .pure _) _).bind fun _ =>
    (Local.mapM (fun _ => by split; exacts [(Local.lift _).bind fun _ => .pure _, .pure _]) _).bind fun _ => Local.climb n _ _
theorem Local.paths (leaves root known) : Local h (checkPaths leaves root known) := (Local.guard _).bind fun _ => (Local.climb _ _ _).bind fun _ => .guard _
theorem Local.opening (shape : TreeShape) (root places) : Local h (shape.opening root places) := by
  refine (Local.mapM (fun _ => (Local.read _).bind fun _ => (Local.read _).bind fun _ => (Local.lift _).bind fun _ => .pure _) _).bind fun _ => Local.bind ?_ fun _ => .pure _
  unfold TreeShape.checkLeaves; split; swap; exact .paths _ _ _
  exact Local.bind ((Local.mapM (fun _ => (Local.read _).bind fun _ => .pure _) _).bind fun _ => .mapM (fun _ => (Local.lift _).bind fun _ => .pure _) _) fun _ => .paths _ _ _
theorem Local.all (roots : List (Name × TreeShape × Bytes)) (names places) : Local h (openAll roots names places) := .mapM (fun _ => by split; exacts [.opening _ _ _, .fail]) _
theorem spent_does {x : Reading β} (a : Local h x) {file r rest qs} (e : Reading.Does h (spent x) file r rest qs) (rest') : Reading.at h (spent x) (r.2 ++ rest') = some (r, rest') := by
  obtain ⟨⟨b, mid⟩, _, _, e, e', -⟩ := (Check.does_bind (x := x file)).1 e
  obtain ⟨u, rfl, k⟩ := a _ _ _ e.1; cases (Check.does_pure.1 e').1
  refine (Check.at_bind h (x _) _).trans ?_
  simp only [List.length_append, Nat.add_sub_cancel, List.take_left']
  rw [show Check.at h (x (u ++ rest')) = _ from k rest']; simp
/-- If what own writes is read back by own', the written file is read back. -/
theorem recode_back {n} {own own' : List ℕ → Reading (List Bytes × Bytes)} {ok : List Bytes → Prop} (sub : ∀ a b, ok (a ++ b) → ok a ∧ ok b)
    (back : ∀ places file r rest qs, places.Nodup → (∀ place ∈ places, place < n) → Reading.Does h (own places) file r rest qs → ok qs → ∀ rest', ∃ x, Reading.at h (own' places) (r.2 ++ rest') = some ((r.1, x), rest'))
    (r : Rounds Name α) : ∀ t roots clear file out rest qs, Calm name n r clear → Reading.Does h (recode name own r t roots) file out rest qs → ok qs →
      ∀ rest', ∃ x, Reading.at h (recode name own' r t roots) (out.2 ++ rest') = some ((out.1, x), rest') := by
  induction r with
  | accept => rintro t roots _ _ _ _ _ - e - rest'; cases (Reading.does_pure.1 e).1; exact ⟨_, rfl⟩
  | reject => exact fun _ _ _ _ _ _ _ _ e => (Reading.does_failure.1 e).elim
  | message n next ih =>
    intro t roots _ _ _ _ _ c e g rest'
    simp only [recode, Reading.does_bind, Reading.does_pure, Reading.does_read] at e
    obtain ⟨m, _, _, _, ⟨l, -, rfl⟩, ⟨o, _, _, _, e, ⟨rfl, rfl, rfl⟩, rfl⟩, rfl⟩ := e
    obtain ⟨x, k⟩ := ih m _ _ _ _ _ _ _ (c m) e (sub _ _ (sub _ _ g).2).1 rest'
    exact ⟨_, by simp only [recode, Reading.at_bind, List.append_assoc, Reading.at_read_append h l, Option.bind_some, k]; rfl⟩
  | oracle o s next ih =>
    intro t roots _ _ _ _ _ c e g rest'
    simp only [recode, Reading.does_bind, Reading.does_pure, Reading.does_read, Reading.does_liftM] at e
    obtain ⟨m, _, _, _, ⟨l, -, rfl⟩, ⟨_, _, _, _, ⟨rfl, rfl, rfl⟩, ⟨o, _, _, _, e, ⟨rfl, rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := e
    obtain ⟨x, k⟩ := ih _ _ _ _ _ _ _ c.2 e (sub _ _ (sub _ _ (sub _ _ g).2).2).1 rest'
    exact ⟨_, by simp only [recode, Reading.at_bind, List.append_assoc, Reading.at_read_append h l, Option.bind_some, Reading.at_liftM, k]; rfl⟩
  | coins n next ih =>
    intro t roots _ _ _ _ _ c e g rest'
    simp only [recode, Reading.does_bind, Reading.does_liftM] at e
    obtain ⟨_, _, _, _, ⟨rfl, rfl, rfl⟩, ⟨m, _, _, _, a, e, rfl⟩, rfl⟩ := e
    have z := Reading.at_mapM_of h (f := fun i => liftM ((Cell.coin ((t.flush.evaluate h).counter + i)).value (t.flush.evaluate h).state)) (g := _) (hf := fun _ _ => Reading.at_liftM ..) (l := List.range n)
    cases (z _).symm.trans a.1
    obtain ⟨x, k⟩ := ih _ _ _ _ _ _ _ _ (c _) e (sub _ _ (sub _ _ g).2).2 rest'
    exact ⟨_, by simp only [recode, Reading.at_bind, Option.bind_some, Reading.at_liftM, z, k]; rfl⟩
  | draw n next ih =>
    intro t roots _ _ _ _ _ c e g rest'
    simp only [recode, Reading.does_bind, Reading.does_liftM] at e
    obtain ⟨_, _, _, _, ⟨rfl, rfl, rfl⟩, ⟨m, _, _, _, a, ⟨_, _, _, _, ⟨rfl, rfl, rfl⟩, e, rfl⟩, rfl⟩, rfl⟩ := e
    have z := Reading.at_mapM_of h (f := fun cell : Cell => liftM (cell.value (t.flush.evaluate h).state)) (g := _) (hf := fun _ _ => Reading.at_liftM ..) (l := n)
    cases (z _).symm.trans a.1
    obtain ⟨x, k⟩ := ih _ _ _ _ _ _ _ _ (c _) e (sub _ _ (sub _ _ (sub _ _ g).2).2).2 rest'
    exact ⟨_, by simp only [recode, Reading.at_bind, Option.bind_some, Reading.at_liftM, z, k]; rfl⟩
  | work n next ih =>
    intro t roots _ _ _ _ _ c e g rest'
    simp only [recode, Reading.does_bind, Reading.does_pure, Reading.does_read, Reading.does_liftM, Reading.does_guard] at e
    obtain ⟨_, _, _, _, ⟨rfl, rfl, rfl⟩, ⟨m, _, _, _, ⟨l, -, rfl⟩, ⟨_, _, _, _, ⟨rfl, rfl, rfl⟩, ⟨_, _, _, _, ⟨y, rfl, rfl⟩, ⟨_, _, _, _, ⟨rfl, rfl, rfl⟩, ⟨o, _, _, _, e, ⟨rfl, rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := e
    obtain ⟨x, k⟩ := ih _ _ _ _ _ _ _ c e (sub _ _ (sub _ _ (sub _ _ (sub _ _ (sub _ _ (sub _ _ g).2).2).2).2).2).1 rest'
    exact ⟨_, by simp only [recode, Reading.at_bind, List.append_assoc, Reading.at_read_append h l, Option.bind_some, Reading.at_liftM, Reading.at_guard, if_pos y, k]; rfl⟩
  | query names places marked next ih =>
    intro t roots _ _ _ _ _ c e g rest'
    simp only [recode, Calm] at c e ⊢; split at e <;> rename_i z
    · rw [if_pos z] at c ⊢; simp only [Reading.does_bind, Reading.does_pure] at e
      obtain ⟨f, _, _, _, a, ⟨o, _, _, _, e, ⟨rfl, rfl, rfl⟩, rfl⟩, rfl⟩ := e
      obtain ⟨x, k⟩ := ih _ _ _ _ _ _ _ _ (c.2 _) e (sub _ _ (sub _ _ g).2).1 rest'
      obtain ⟨y, l⟩ := back _ _ _ _ _ c.1.2.2.1 c.1.2.2.2 a (sub _ _ g).1 (o.2 ++ rest')
      exact ⟨_, by simp only [Reading.at_bind, List.append_assoc, l, Option.bind_some, k]; rfl⟩
    · rw [if_neg z] at c ⊢; rw [← apply_ite liftM] at e ⊢; simp only [Reading.does_bind, Reading.does_pure, Reading.does_liftM] at e
      obtain ⟨f, _, _, _, a, ⟨_, _, _, _, ⟨rfl, rfl, rfl⟩, ⟨o, _, _, _, e, ⟨rfl, rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := e
      obtain ⟨x, k⟩ := ih _ _ _ _ _ _ _ _ (c.2 _) e (sub _ _ (sub _ _ (sub _ _ g).2).2).1 rest'
      exact ⟨_, by simp only [Reading.at_bind, List.append_assoc, spent_does (.all _ _ _) a, Option.bind_some, Reading.at_liftM, k]; rfl⟩

variable {name word} {shape : TreeShape} {r : Rounds Name α} {t : Transcript} {roots : List (Name × TreeShape × Bytes)} {clear : Bool}
/-- The word fills an unsalted tree. -/
structure Fills (shape : TreeShape) (word : ℕ → Bytes) : Prop where
  regular : shape.Regular
  bare : shape.rule.saltLength = 0
  long : ∀ place < shape.leaves, (word place).length = shape.leafLength
def treeOf (shape : TreeShape) (word : ℕ → Bytes) : DeterministicOracleAlgorithm Tree := shape.build fun place => ([], word place)
def rootOf (shape : TreeShape) (word : ℕ → Bytes) : DeterministicOracleAlgorithm Bytes := shape.root fun place => ([], word place)
theorem at_fst {x : Reading (α × β)} {file a rest} : Reading.at h (Prod.fst <$> x) file = some (a, rest) ↔ ∃ b, Reading.at h x file = some ((a, b), rest) := by
  rw [map_eq_pure_bind, Reading.at_bind]; cases Reading.at h x file <;> simp [Prod.ext_iff]
/-- **A file that passes at the word passes, with symbols and paths, under the root.** -/
theorem paste_passes (fills : Fills shape word) (calm : Calm name shape.leaves r clear) (empty : clear → t.pending = []) (other : ∀ e ∈ roots, e.1 ≠ name) {file out rest}
    (e : Reading.at h (recode name (pasting word ((treeOf shape word).evaluate h)) r t roots) file = some (out, rest)) (rest') :
    Reading.at h (r.run t (roots ++ [(name, shape, (rootOf shape word).evaluate h)])) (out.2 ++ rest') = some (out.1, rest') := by
  rw [← keyed_eq name shape _ r t roots clear calm empty other, at_fst]
  refine recode_back name (ok := fun _ => True) (fun _ _ _ => ⟨trivial, trivial⟩) (fun places file r rest qs _ low e _ rest' => ?_) r _ _ _ _ _ _ _ calm ⟨e, rfl⟩ trivial rest'
  cases (Reading.does_pure.1 e).1
  have := shape.opening_build h (fun place => ([], word place)) places (fun p m => ⟨low p m, fills.long p (low p m), .inl fills.bare⟩) rest'
  rw [TreeShape.build_root] at this
  exact ⟨[], by rw [cutting, Reading.at_bind]; erw [this]; rfl⟩
end KL.Paths
