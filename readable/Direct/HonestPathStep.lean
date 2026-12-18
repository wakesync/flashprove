-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The honest prover's messages from a script on, and one step back. -/
import Prover.Said
import Direct.HonestSeeds
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical
namespace Readable.Direct
open KL Function
variable [Setting] (A : Aim) (last : Script) (K : ℕ → Option Rows)

def _root_.Readable.Step.takes : Step → Option (ℕ × List ℕ)
  | .send id shape => some (id, shape) | .commit id n rows _ => some (id, [n - 1, rows - 1]) | _ => none
def _root_.Readable.Step.told : Step → Option ℕ | .send id _ | .query id .. => some id | _ => none
def _root_.Readable.Covered.sent : Covered → Prop | .oracle _ => False | _ => True
def opened (f M : Values) (s i r : ℕ) : Values := clip [s, r] fun l => f (placeOf M (i + 1) (l.headD 0) :: l.tail)
namespace Script
def Covers (id : ℕ) (x : Covered) : Prop := (id, x) ∈ last.covers.toList
def veils (f r : ℕ) : Prop := ∀ v, last.Covers f (.oracle v) → v.covers r
def fixed (i : ℕ) : Prop := i ∈ indexAns :: last.data.toList.map (·.1) ++ last.drawn.toList.map (·.1)
def Indexed (n rows : ℕ) : Prop := n = last.positions ∧ ∃ length body, last.indexSteps.back? = some (.define indexRows [⟨length - 1, 0⟩, ⟨rows - 1, 1⟩] body)
/-- What the sizes and numbers of the last script meet. -/
structure Veiled : Prop where
  apart : last.nums.Nodup
  small : ∀ id n rows rule v, .commit id n rows rule ∈ last.loud → last.Covers id (.oracle v) → v.tails ≤ v.length ∧ 0 < v.length ∧ v.tails * rows ≤ 2 ^ 64
  solved : ∀ id, last.Covers id .solved → id ∈ last.revealed
  answers : ∀ id f z, last.Covers id (.answers f z) → id ∈ last.revealed ∨ ∀ r, last.veils f r
  answered : ∀ id f z, last.Covers id (.answers f z) → ∃ shape, .send id shape ∈ last.loud
  columns : ∀ id f M s i r, .query id f M s i r ∈ last.loud → id ∈ last.revealed ∨ ∀ r, last.veils f r
  data : ∀ q ∈ last.data, ¬Brought q.1
/-- The point meets all definitions, and the public data are right. -/
structure Meets (x : Point) : Prop where
  defined : ∀ id vs body, .define id vs body ∈ last.all → (∀ i ∈ id :: ids body, ¬Brought i) → x.τ id = bodyVal x.τ x.ρ vs [] body
  ghosts : ∀ id g, .ghost id g ∈ last.all → g.plain → (∀ i ∈ id :: g.ids, ¬Brought i) → x.τ id = g.val x.τ
  made : ∀ r : ℕ, ∀ t ∈ last.tosses[r]?, ∀ q ∈ t.made.toList, ¬Brought q.1 → ¬q.2.2 matches .matrix .. → x.τ q.1 = q.2.2.val Setting.ground.gen (x.raw (r, q.2.1))
  coins : ∀ k, x.ρ k = coinOf prime ∘ x.raw k
  sent : ∀ id shape, .send id shape ∈ last.loud → ¬Brought id → clip shape (x.τ id) = x.τ id
  opened : ∀ id f M s i r, .query id f M s i r ∈ last.loud → ¬Brought id → ¬Brought M → clip [s, r] (x.τ id) = x.τ id ∧
    (f = indexWord → (∃ y, x.τ M = (Made.spots (i + 1) (s + 1)).val 0 y) → last.Indexed (i + 1) (r + 1) → x.τ id = opened (x.hid f) (x.τ M) s i r)
  listed : ∀ q ∈ last.data, x.τ q.1 = listed q.2.1 q.2.2
  drawn : ∀ q ∈ last.drawn, ¬Brought q.1 → x.τ q.1 = q.2.2.val Setting.ground.gen (Setting.string q.2.1)
  index : ∀ length rows body, last.indexSteps.back? = some (.define indexRows [⟨length - 1, 0⟩, ⟨rows - 1, 1⟩] body) → 0 < last.positions ∧ 0 < length ∧ 0 < rows →
    (x.hid indexWord = coded last.positions length rows (Setting.start 0) (x.τ indexRows) (Setting.start indexErrors) ∧
      Generates last.kinds ∧ Setting.rows = rows) ∧ x.τ indexAns = coded 2 length rows (Setting.start indexZ) (x.τ indexRows) 0
  circuit : ∀ q ∈ last.delegated, (∀ i ∈ q.2.outputs :: q.2.inputs, ¬Brought i) → Setting.parameters.direct ∨ q.2.Holds (q.2.inputs.map x.τ) (x.τ q.2.outputs)
def Passes (x : Point) : Prop := ∀ c ∈ last.checks.toList, (∀ i ∈ ids c.terms, ¬Brought i) → c.check x.τ x.ρ
/-- Equal up to the end of these steps. -/
structure Early (a : List Step) (x y : Point) : Prop where
  hid : x.hid = y.hid
  fixed : ∀ i, last.fixed i → x.τ i = y.τ i
  told : ∀ i ∈ a.filterMap Step.told, x.τ i = y.τ i
  inputs : ∀ q ∈ last.delegated, (last.ahead q.1).length ≤ a.length → x.τ q.2.inputs.head! = y.τ q.2.inputs.head!
  raw : ∀ k : KL.Name, k.1 < draws a → x.raw k = y.raw k
def Equal (a : List Step) (x y : Point) : Prop := ∀ i ∈ a.filterMap Step.told, i ∉ last.revealed → x.τ i = y.τ i
structure Alike (x y : Point) : Prop where
  (hid : x.hid = y.hid) (raw : x.raw = y.raw)
  fixed : ∀ i, last.fixed i → x.τ i = y.τ i
  masked : ∀ id, last.Covers id .masked → x.τ id = y.τ id
  answers : ∀ id f z, last.Covers id (.answers f z) → ∀ l, last.veils f (l.getD 1 0) → x.τ id l = y.τ id l
  columns : ∀ id f M s i r, .query id f M s i r ∈ last.loud → f ≠ indexWord → ∀ l, last.veils f (l.getD 1 0) → x.τ id l = y.τ id l
  inputs : ∀ q ∈ last.delegated, last.Equal (last.ahead q.1) x y → x.τ q.2.inputs.head! = y.τ q.2.inputs.head!
  late : ∀ id q, last.Covers id (.late q) → x.τ id = y.τ id
end Script

/-- Along the values of x, from toss now, run and message k on, the array id is v: the register next,
or the word or the answers of committed rows. -/
inductive SaysOn (x : Point) (h : Hid) (id : ℕ) (v : Values) : Tree → (now run k : ℕ) → Mind → (ℕ → Option Rows) → Prop
  | message {shape narrow sealed cover next now run k m W} : last.nums[k]? = some id → (cover matches .masked | .bare | .solved) → v = clip (tops shape) (narrowed narrow (m.next h)) →
      SaysOn x h id v (.send shape narrow sealed cover next) now run k m W
  | answers {shape narrow sealed o z next now run k m W w} : last.nums[k]? = some id → W o = some w → v = w.answers h z → SaysOn x h id v (.send shape narrow sealed (.answers o z) next) now run k m W
  | late {n l narrow sealed z next now run k m W} (keys : ℕ → ℕ) : last.nums[k]? = some id → v = m.lately narrow z n (keys · % 2 ^ 42) h →
      SaysOn x h id v (.send (n :: l) narrow sealed (.late z) next) now run k m W
  | word {n rows narrow veil next now run k m W} : last.nums[k]? = some id → v = Rows.word ⟨veil, id, n, rows, narrow, fun h => narrowed narrow (m.next h)⟩ h Setting.ground →
      SaysOn x h id v (.commit n rows narrow veil next) now run k m W
  | send {shape narrow sealed cover next now run k m W} (i) : last.nums[k]? = some i → SaysOn x h id v (next i ((if sealed then x.hid else x.τ) i)) now run (k + 1) m W →
      SaysOn x h id v (.send shape narrow sealed cover next) now run k m W
  | commit {n rows narrow veil next now run k m W} (i) : last.nums[k]? = some i → (let w : Rows := ⟨veil, i, n, rows, narrow, fun h => narrowed narrow (m.next h)⟩
      SaysOn x h id v (next i (x.hid i)) now run (k + 1) (m.set "rows" i w.value) (update W i w)) → SaysOn x h id v (.commit n rows narrow veil next) now run k m W
  | query {o f M t n rows sealed next now run k m W} (i) : last.nums[k]? = some i → SaysOn x h id v (next i ((if sealed then x.hid else x.τ) i)) now run (k + 1) m W →
      SaysOn x h id v (.query o f M t n rows sealed next) now run k m W
  | ghost {f next now run k m W} : SaysOn x h id v next now run k (f m) W → SaysOn x h id v (.ghost f next) now run k m W
  | toss {next now run k m W} : SaysOn x h id v next (now + 1) 0 k m W → SaysOn x h id v (.toss next) now run k m W
  | strings {n risk next now run k m W} : SaysOn x h id v (next (x.raw (now - 1, run))) now (run + 1) k m W → SaysOn x h id v (.strings n risk next) now run k m W
  | any {next now run k m W} (y) : SaysOn x h id v (next y) now run k m W → SaysOn x h id v (.any next) now run k m W
  | given {fact next now run k m W} (y) : fact y → (∀ z, fact z → z = y) ∨ y = last.inputs x → SaysOn x h id v (next y) now run k m W → SaysOn x h id v (.given fact next) now run k m W
  | pick {i shape next now run k m W} : SaysOn x h id v (next (x.hid i)) now run k m W → SaysOn x h id v (.pick i shape next) now run k m W
  | vouch {l next now run k m W} : SaysOn x h id v next now run k m W → SaysOn x h id v (.vouch l next) now run k m W
  | note {l next now run k m W} : SaysOn x h id v next now run k m W → SaysOn x h id v (.note l next) now run k m W
  | foretell {key l next now run k m W} : SaysOn x h id v next now run k m W → SaysOn x h id v (.foretell key l next) now run k m W
  | check {p next now run k m W} : SaysOn x h id v next now run k m W → SaysOn x h id v (.check p next) now run k m W
  | own {p next now run k m W} : SaysOn x h id v next now run k m W → SaysOn x h id v (.own p next) now run k m W

variable (c : Script) (has : Point → Prop) (L : Ledger) (say : ℕ → Point → Hid → Values) (N : ℕ → Prop)
structure On (x : Point) (h : Hid) : Prop where
  (has : has x) (meets : last.Meets x) (path : L.path h)
  held : ∀ id, ∀ q ∈ L.sealed id, x.τ id = q.1 h
/-- The arrays with numbers in N are those of this state. -/
structure Follows (x : Point) (h : Hid) : Prop where
  sent : ∀ id cover, N id → last.Covers id cover → cover.sent → x.τ id = say id x h ∨ ∃ o z, cover = .answers o z ∧ ∃ w ∈ K o, clip (tops w.shape) (x.τ id) = w.answers h (x.τ z)
  opened : ∀ id f M s i r, N id → .query id f M s i r ∈ last.loud → f ≠ indexWord → ∀ W, (∃ w ∈ L.words f, W = w.word h Setting.ground) ∨
    (N f ∧ (∃ v, last.Covers f (.oracle v)) ∧ W = say f x h) → x.τ id = opened W (x.τ M) s i r
structure BesidePoint (x y : Point) : Prop where
  (has : has y) (meets : last.Meets y) (alike : last.Alike x y) (equal : last.Equal c.loud x y)
  sealed : ∀ id, ∀ q ∈ L.sealed id, ∀ l, q.2 l → x.τ id l = y.τ id l
def BareSaid (x y : Point) : Prop := ∀ id, N id → last.Covers id .bare → ∀ h, y.τ id = say id y h ∨ y.τ id = x.τ id
/-- What the ledger E has of the arrays with numbers in N. -/
structure Backed (E : Ledger) (x : Point) (h : Hid) : Prop where
  masked : ∀ id shape, N id → .send id shape ∈ last.loud → last.Covers id .masked →
    ∃ q ∈ E.masked id, shape = tops q.1 ∧ (width id ≠ 16 → q.1 = [shape.headD 0 + 1, 2])
  oracle : ∀ f n rows rule v, N f → .commit f n rows rule ∈ last.loud → last.Covers f (.oracle v) →
    ∃ w ∈ E.words f, (w.toVeil = v ∧ w.n = n ∧ w.rows = rows ∧ w.narrow = decide (width f ≠ 16)) ∧ say f x h = w.word h Setting.ground
  answers : ∀ id f z, N id → last.Covers id (.answers f z) → ∃ w ∈ E.words f, x.τ id = w.answers h (x.τ z)
  late : ∀ id shape q, N id → .send id shape ∈ last.loud → last.Covers id (.late q) → E.Lates id shape (x.τ q) (x.τ id) h
def Ledger.Masking (L E : Ledger) : Prop := (∀ f, ∀ q ∈ L.masked f, q ∈ E.masked f) ∧ ∀ f, ∀ q ∈ L.late f, q ∈ E.late f
theorem Ledger.Masking.of {L E : Ledger} (a : E.masked = L.masked := by rfl) (b : E.late = L.late := by rfl) : L.Masking E := ⟨fun _ _ => a ▸ id, fun _ _ => b ▸ id⟩
def Ledger.Within (L E : Ledger) : Prop := (∀ f, ∀ w ∈ L.words f, w ∈ E.words f) ∧ L.Masking E
def ShapedPath : Prop := (∀ m ∈ last.loud, ∀ id shape, m.takes = some (id, shape) → N id → ∀ x h, clip shape (say id x h) = say id x h ∧
    (width id ≠ 16 → ∀ l, (say id x h l).val < 2 ^ 64)) ∧ ∀ id, N id → last.Covers id .bare → ∀ x h h', say id x h = say id x h'
def Script.Served (x : Point) (h : Hid) : Prop := L.valid h ∧ (A.serves h fun n => x.τ (ownNumber n)) ∧ h.Lucky last.covers.toList x.τ
/-- What the prover has to meet. -/
def Script.owed : List (Claim ⊕ Vouched) := c.checks.toList.map .inl ++ c.record.vouched.map .inr
def Settles (x : Point) : Claim ⊕ Vouched → Prop | .inl k => k.check x.τ x.ρ | .inr y => (y.at x.τ).Right ∧ ∀ l ∈ y.read.flatten ++ y.said, ¬Brought l.id
structure Result (t : Tree) (ledger : Point → Ledger) : Prop where
  causal : ∀ a m b id, last.loud = a ++ m :: b → c.loud.length ≤ a.length → m.num = some id → ∀ x y, last.Early a x y → say id x = say id y
  shaped : ShapedPath last say (· ∉ c.nums)
  quiet : L.ended → ∀ x h, On last has L x h → last.nums ⊆ c.nums
  run : ∀ x h, On last has L x h → Follows last K L say (· ∉ c.nums) x h →
    ((ledger x).Tidy ∧ (ledger x).Closed ∧ (ledger x).path h) ∧ L.Within (ledger x) ∧ Backed last say (· ∉ c.nums) (ledger x) x h ∧
    (∀ k, (k.isLeft → Script.Served A last L x h) → k ∈ last.owed → k ∈ c.owed ∨ Settles x k) ∧
    (∀ id cover, id ∉ c.nums → last.Covers id cover → SaysOn last x h id (say id x h) t c.tosses.size c.last.runs.size c.nums.length L.mind L.words) ∧
    ∀ y, BesidePoint last c has L x y → BareSaid last say (· ∉ c.nums) x y → ledger x = ledger y ∧ last.Equal last.loud x y ∧
      (last.Passes x → last.Passes y → ∀ i ∈ last.revealed, i ∈ c.revealed ∨ x.τ i = y.τ i)
abbrev Proved (t : Tree) : Prop := ∃ say ledger, Result A last K c has L say t ledger
variable {A last K c has L say N}
theorem shaped_zero : ShapedPath last 0 N := ⟨fun _ _ _ _ _ _ _ _ => ⟨clip_zero _, fun _ _ => by simp⟩, fun _ _ _ _ _ _ => rfl⟩
theorem Proved.void {t} (none : ∀ x h, ¬On last has L x h) : Proved A last K c has L t :=
  ⟨0, fun _ => L, fun _ _ _ _ _ _ _ _ _ _ => rfl, shaped_zero, fun _ x h a => (none x h a).elim, fun x h a => (none x h a).elim⟩
theorem Backed.mono {E E' x h} (a : Backed last say N E x h) (le : E.Within E') : Backed last say N E' x h :=
  ⟨fun i s n m v => (a.1 i s n m v).imp fun q b => ⟨le.2.1 _ q b.1, b.2⟩, fun f n r u v x y z => (a.2 f n r u v x y z).imp fun w b => ⟨le.1 _ w b.1, b.2⟩,
    fun i f z x y => (a.3 i f z x y).imp fun w b => ⟨le.1 _ w b.1, b.2⟩,
    fun i s q x y z => (a.4 i s q x y z).imp fun _ => .imp fun _ => .imp_left (le.2.2 _ _)⟩
/-- One node: it reads the key, adds these steps, and the prover says m. -/
theorem Proved.step {κ : Type} (key : Point → κ) (new : List Step) (m : Hid → Values) {c' : Script} {has' : κ → Point → Prop} {L' : κ → Ledger}
    {t : Tree} {t' : κ → Tree} (rest : ∀ k, Proved A last K c' (has' k) (L' k) (t' k))
    (loud : c'.loud = c.loud ++ new) (short : new.length ≤ 1) (grows : c'.loud <+: last.loud) (apart : last.nums.Nodup) (revealed : c'.revealed = c.revealed)
    (early : ∀ a x y, c'.loud <+: a → last.Early a x y → key x = key y)
    (shaped : ShapedPath last (fun _ _ => m) (· ∈ new.filterMap Step.num))
    (quiet : L.ended → new.filterMap Step.num = [] ∧ ∀ k, (L' k).ended)
    (words : ∀ k, L.Within (L' k) ∧ (∀ x h, has x → Script.Served A last L x h → (L' k).valid h) ∧ ∀ f, ∀ w ∈ (L' k).words f, w ∈ L.words f ∨
      f ∈ new.filterMap Step.num ∧ (∃ v, last.Covers f (.oracle v)) ∧ ∀ h, w.word h Setting.ground = m h)
    (go : ∀ x h, On last has L x h → Follows last K L (fun _ _ => m) (· ∈ new.filterMap Step.num) x h → On last (has' (key x)) (L' (key x)) x h ∧
      Backed last (fun _ _ => m) (· ∈ new.filterMap Step.num) (L' (key x)) x h ∧
      (∀ k, (k.isLeft → Script.Served A last L x h) → k ∈ c'.owed → k ∈ c.owed ∨ Settles x k) ∧
      (∀ id cover, last.Covers id cover → ∀ v, (if id ∈ new.filterMap Step.num then v = m h else
        SaysOn last x h id v (t' (key x)) c'.tosses.size c'.last.runs.size c'.nums.length (L' (key x)).mind (L' (key x)).words) → SaysOn last x h id v t c.tosses.size c.last.runs.size c.nums.length L.mind L.words) ∧
      ∀ y, BesidePoint last c has L x y → BareSaid last (fun _ _ => m) (· ∈ new.filterMap Step.num) x y → key x = key y ∧ BesidePoint last c' (has' (key x)) (L' (key x)) x y) :
    Proved A last K c has L t := by
  choose say ledger R using rest
  set N := new.filterMap Step.num
  have nums : c'.nums = c.nums ++ N := by rw [Script.nums, loud, List.filterMap_append]; rfl
  have fresh i (a : i ∈ N) : i ∉ c.nums := fun b =>
    (List.nodup_append.1 (nums ▸ apart.sublist (grows.sublist.filterMap _))).2.2 i b i a rfl
  have out {i} (a : i ∉ c'.nums) : i ∉ c.nums ∧ i ∉ N := by simpa [nums] using a
  have out' {i} (a : i ∉ c.nums) (b : i ∉ N) : i ∉ c'.nums := by simp [nums, a, b]
  refine ⟨fun id x => if id ∈ N then m else say (key x) id x, fun x => ledger (key x) x, fun a s b id e le num x y u => ?_,
    ⟨fun s hs id shape e n x h => ?_, fun id n v x h h' => ?_⟩, fun e x h a => ?_, fun x h a fol => ?_⟩
  · split; · rfl
    have pre : c'.loud <+: a := by
      refine List.prefix_of_prefix_length_le grows ⟨_, e.symm⟩ (not_lt.1 fun lt => ‹¬_› ?_)
      rw [loud, List.length_append] at lt
      obtain ⟨r, hr⟩ := grows
      obtain _ | ⟨n, _ | _⟩ := new <;> simp at lt short; · omega
      rw [loud, e, List.append_assoc] at hr
      cases (List.append_inj hr (by omega)).2
      simp [N, num]
    rw [← early a x y pre u]; exact (R _).causal a s b id e pre.length_le num x y u
  · dsimp only; split; exacts [shaped.1 s hs id shape e ‹_› x h, (R _).shaped.1 s hs id shape e (out' n ‹_›) x h]
  · dsimp only; split; exacts [shaped.2 id ‹_› v x h h', (R _).shaped.2 id (out' n ‹_›) v x h h']
  · have := (R _).quiet ((quiet e).2 _) x h (go x h a ⟨by simp [(quiet e).1], by simp [(quiet e).1]⟩).1
    rwa [nums, (quiet e).1, List.append_nil] at this
  obtain ⟨a', backed, checks, tells, two⟩ := go x h a ⟨fun id v n u s => by simpa only [if_pos n] using fol.sent id v (fresh _ n) u s,
    fun id f M s i r n u ne W w => fol.opened id f M s i r (fresh _ n) u ne W (w.imp_right fun w => ⟨fresh _ w.1, w.2.1, by rw [if_pos w.1]; exact w.2.2⟩)⟩
  obtain ⟨w1, w2, w3⟩ := words (key x)
  obtain ⟨r1, r2, r3, r4, r5, r6⟩ := (R _).run x h a' ⟨fun id v n u s => by simpa only [if_neg (out n).2] using fol.sent id v (out n).1 u s,
    fun id f M s i r n u ne W w => fol.opened id f M s i r (out n).1 u ne W <| w.elim (fun ⟨w, b, e⟩ => (w3 f w b).imp (⟨w, ·, e⟩)
      fun g => ⟨fresh _ g.1, g.2.1, by rw [if_pos g.1, e, g.2.2]⟩) fun w => .inr ⟨(out w.1).1, w.2.1, by rw [if_neg (out w.1).2]; exact w.2.2⟩⟩
  have backed := backed.mono r2
  refine ⟨r1, ⟨fun f w b => r2.1 f w (w1.1 f w b), fun f w b => r2.2.1 f w (w1.2.1 f w b), fun f w b => r2.2.2 f w (w1.2.2 f w b)⟩, ⟨fun id s n => (em _).elim (backed.1 id s) fun u => r3.1 id s (out' n u),
    fun f n r u v g => ?_, fun id f z n => (em _).elim (backed.3 id f z) fun u => r3.3 id f z (out' n u),
    fun id s q n => (em _).elim (backed.4 id s q) fun u => r3.4 id s q (out' n u)⟩,
    fun k s u => (r4 k (fun l => ⟨w2 x h a.has (s l), (s l).2⟩) u).elim (checks k s) .inr, fun id v n u => tells id v u _ ?_, fun y b bare => ?_⟩
  · split; exacts [backed.2 f n r u v ‹_›, r3.2 f n r u v (out' g ‹_›)]
  · split; exacts [rfl, r5 id v (out' n ‹_›) u]
  obtain ⟨e, b'⟩ := two y b fun id n u h => by simpa only [if_pos n] using bare id (fresh _ n) u h
  have := r6 y b' fun id n u h => by simpa only [if_neg (out n).2, e] using bare id (out n).1 u h
  rw [← e, ← revealed]; exact this
/-- A node without a message. -/
theorem Proved.calm {κ : Type} (key : Point → κ) (new : List Step) (f : Mind → Mind) {c' : Script} {has' : κ → Point → Prop}
    {t : Tree} {t' : κ → Tree} (rest : ∀ k, Proved A last K c' (has' k) (L.think f) (t' k))
    (loud : c'.loud = c.loud ++ new) (none : new = [] ∨ new = [.draw]) (grows : c'.Grows last) (apart : last.nums.Nodup) (revealed : c'.revealed = c.revealed)
    (early : ∀ a x y, c'.loud <+: a → last.Early a x y → key x = key y) (alike : ∀ x y, last.Alike x y → last.Equal c.loud x y → key x = key y)
    (up : ∀ x, has x → last.Meets x → has' (key x) x)
    (checks : ∀ x h, On last has L x h → ∀ k, (k.isLeft → Script.Served A last L x h) → k ∈ c'.owed → k ∈ c.owed ∨ Settles x k)
    (tells : ∀ x h id v, has x → last.Meets x → SaysOn last x h id v (t' (key x)) c'.tosses.size c'.last.runs.size c.nums.length (f L.mind) L.words →
      SaysOn last x h id v t c.tosses.size c.last.runs.size c.nums.length L.mind L.words) : Proved A last K c has L t := by
  have e : new.filterMap Step.num = [] ∧ new.filterMap Step.told = [] ∧ new.length ≤ 1 := by rcases none with rfl | rfl <;> simp [Step.num, Step.told]
  refine .step key new 0 rest loud e.2.2 grows.loud apart revealed early shaped_zero (fun x => ⟨e.1, fun _ => x⟩)
    (fun _ => ⟨⟨fun _ _ => id, .of⟩, fun _ _ _ => And.left, fun _ _ => .inl⟩) fun x h a _ => ⟨⟨up x a.has a.meets, a.meets, a.path, a.held⟩,
      by constructor <;> simp [e.1], checks x h a, fun id _ _ v u => tells x h id v a.has a.meets (by rwa [if_neg (by simp [e.1]), Script.nums, loud, List.filterMap_append, e.1, List.append_nil] at u), fun y b _ => ?_⟩
  have k := alike x y b.alike b.equal
  exact ⟨k, k ▸ up y b.has b.meets, b.meets, b.alike, by simpa [Script.Equal, loud, e.2.1] using b.equal, b.sealed⟩
end Readable.Direct
