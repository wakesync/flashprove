-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/JointSeat.lean: a kit or a judge, on masters that may be common. -/
import KL.JointBench
import KL.SealedRooms
noncomputable section
namespace KL.Final
open KL.Klv KL.Bridge KL.Bond KL.Cards HashCore.F128 FlashProve FlashProve.Compiler VerifiableInference Counted
open scoped ENNReal Classical
/-- A sealed kit runs a kit's programs under other frames and first bytes. -/
inductive Seat
  | kit (site : Site)
  | sealed (site : Site) (bytes : site.rooms.Seal)
  | judge (judge : Judge) (provider : judge.Provider) (budget : LinkBudget) (renews : provider.Renews budget)
namespace Seat
def papers : Seat → Papers | kit s | sealed s _ => s.papers | judge j .. => j.schedules
def plans : Seat → Scrolls | kit s | sealed s _ => s.provider.plans 0 | judge _ P .. => P.plans
def budget : Seat → LinkBudget | kit s | sealed s _ => s.budget | judge _ _ b _ => b
def Renews : Seat → Prop | kit s | sealed s _ => s.member.Renews | judge .. => True
def Apart (bytes : Bytes) : Seat → Prop | kit s => s.member.Apart bytes | sealed _ b => ∀ room, Unrelated bytes (b.batch room) | judge j .. => Unrelated bytes j.schedules.describe
def Room : Seat → Type | kit s | sealed s _ => s.rooms.Room | judge .. => Unit
def cast : (s : Seat) → Cast p128 s.Room | kit s => s.provider.troupe.toCast | sealed s b => s.provider.troupe.toCast.named (s.rooms.names b) | judge _ P .. => P.troupe.toCast
def Tables : Seat → Type | kit s | sealed s _ => s.member.Tables | judge _ P .. => P.Tables
section
variable (s : Seat) (guard : Bool)
abbrev Places : Type := s.cast.Mode
abbrev Secrets : Type := Spun.Secrets s.cast.S
abbrev planned := s.plans.plans s.papers.pair
/-- As for a Site. -/
def half := bif guard then s.papers.guard else s.papers.model
def frame : Bytes := match s with | sealed _ b => bif guard then b.safeguardFrame else b.frame | s => (s.half guard).frame
def stamp := let half := s.half guard; (half.code, half.rows, half.tail, s.frame guard)
def points : ℕ := let side := s.papers.pair.side guard; asked (side.offline false).moves given + s.budget.links * asked (side.link false).moves given
def Spares : Prop := ∀ q ∈ (bif guard then s.plans.guard else s.plans.model).1.view.answers, q.2.1 = given → q.1 = givenAns
end
def filling : (s : Seat) → s.Tables → Spun.Witnesses s.cast.S × (s.Room → PairPlans) × (List Bytes → s.Places → s.Secrets → Texts → Leaves (ZMod p128)) × (s.Places → s.Secrets → Texts → ℕ → ℕ)
  | kit s, T => let C := s.troupe T; (C.W, C.plans, C.tables, C.verdict) | sealed s b, T => let C := (s.troupe T).named (s.rooms.names b); (C.W, C.plans, C.tables, C.verdict)
  | judge _ P .., T => let C := (P.taking T).troupe; (C.W, C.plans, C.tables, C.verdict)
/-- The kit's troupe, or the judge's. -/
def troupe (s : Seat) (T : s.Tables) : Troupe p128 s.Room := let f := s.filling T; ⟨s.cast, s.planned, f.1, f.2.1, f.2.2.1, f.2.2.2, 0⟩
def linksAt : (s : Seat) → s.Room → PairLinks | kit s, room | sealed s _, room => (s.provider.plans room).links (s.rooms.files room).schedules.pair | judge _ P .., _ => P.links
def first : (s : Seat) → s.Places | kit s | sealed s _ => s.provider.somePlaces | judge .. => ⟨(), ()⟩
def blank : (s : Seat) → s.Tables → s.Secrets | kit s, T | sealed s _, T => (s.provider.taking T).blank | judge .., T => (T.1.model.blank, T.1.blank)
def admits [Lifetime] : (s : Seat) → Option s.Places → List ClientRequest → Prop | kit s | sealed s _ => s.member.admits | judge _ P .. => fun m => P.limitsWithLinks.admits (m.map fun _ => ())
def Quiet : (s : Seat) → s.Secrets → Prop | kit s | sealed s _ => s.member.Quiet | judge .. => fun _ => True
def route : (s : Seat) → s.Secrets → Option s.Places → List ClientRequest → Option s.Places | kit s | sealed s _ => s.member.route | judge .. => fun _ asked _ => asked
def standsFor : (s : Seat) → Option s.Places → Option s.Places | kit s | sealed s _ => s.member.standsFor | judge .. => id
def score : (s : Seat) → s.Secrets → Option s.Places → ClientRequest → Option ℕ | kit s | sealed s _ => s.member.score | judge .. => fun _ _ _ => none
/-- Only kits write classes. -/
def carrier : Option Seat → Carrier Unit (Option ℕ) | some (kit _) | some (sealed ..) => Member.classes | _ => { write _ _ := id, unwrite _ := id, Clean _ _ := True, unwrite_write _ _ _ _ _ := rfl }
def leak : (s : Seat) → s.Secrets → VerifiableInference.Batch (Option s.Places) → PMF ((Option s.Places × List (Option ℕ) × Option (List Bool × List ℕ)) × Option (List ℕ))
  | kit s, x, batch | sealed s _, x, batch => s.member.leak x batch
  | judge .., x, batch => (leakWithLinks (Judge.Provider.leakWithBits x.2 x.1) ⟨batch.mode.map fun _ => (), batch.members⟩).map fun told => ((batch.mode, batch.corrupted.map fun _ => none, told.1), told.2)
def Served : (s : Seat) → s.Secrets → Hash → ServiceView (Ride.Linked s.Places ℕ) → Prop
  | kit s, x => s.member.Served x
  | sealed s b, x => fun hash view => s.provider.ServedUnder b s.budget x.2 x.1 hash (Routing.lifted (I := s.rooms.interfaceAsRun) (Option.map s.provider.standsFor) view)
  | judge _ _ b _, x => fun hash view => Judge.Provider.ServedWithLinks b x.2 x.1 hash (Judge.plainView view)
section
variable (s : Seat) (T : s.Tables) (x : s.Secrets)
abbrev nodeAt (blank : s.Secrets) : Star.Node ℕ := (s.troupe T).node (s.plans.links s.papers.pair) s.first blank (2 ^ 26) s.budget
abbrev node := s.nodeAt T (s.blank T)
def tag (m : Option s.Places) (request : ClientRequest) := (carrier s).write () (s.score x m request) request
def unruled : Service (Ride.Linked s.Places ℕ) := ((s.node T).service x).onRequests (s.tag x)
end
/-- A twin or bond; a judge or sealed kit has none. -/
inductive Tie : (s : Seat) → s.Tables → Bool → Type | mk (s : Site) (T guard) (t : Joined (s.member.footing T) guard) : Tie (kit s) T guard
namespace Tie
def site : ∀ {s : Seat} {T g}, s.Tie T g → Site | _, _, _, mk s .. => s
def tables : ∀ {s : Seat} {T g} (t : s.Tie T g), t.site.member.Tables | _, _, _, mk _ T .. => T
def joined : ∀ {s : Seat} {T g} (t : s.Tie T g), Joined (t.site.member.footing t.tables) g | _, _, _, mk _ _ _ t => t
def own : ∀ {s : Seat} {T g} (t : s.Tie T g), s.Secrets → t.site.member.Secrets | _, _, _, mk .. => id
def draws : ∀ {s : Seat} {T g} (t : s.Tie T g), s.cast.S.Both s.planned → t.site.member.base.kernel.Both (t.site.member.footing t.tables).planned | _, _, _, mk .. => id
def taking : ∀ {s : Seat} {T g} (_ : s.Tie T g) (T'), s.Tie T' g | _, _, _, mk s _ g t, T' => mk s T' g { t with }
variable {s : Seat} {T g} (t : s.Tie T g)
theorem shares {x a r w d} : Spun.Shares s.cast.S s.planned (s.troupe T).W g x a r w d → t.site.member.base.kernel.Shares _ (t.site.member.footing t.tables).tables g (t.own x) a (t.draws r) w d := by cases t; exact id
end Tie
def Fits : (s : Seat) → s.Tables → s.Secrets → s.Places → List ClientRequest → Prop | kit s, T | sealed s _, T => (s.provider.taking T).troupe.Fits | judge j .., _ => fun _ _ l => l.length ≤ j.schedules.slots
variable (s : Seat) (T : s.Tables) (x : s.Secrets)
abbrev takes : Option s.Places → List ClientRequest → Prop := (Limits.withLinks ⟨s.Fits T x, 0, 0, 0⟩).admits
theorem steady : let C := s.troupe T; let L := s.plans.links s.papers.pair; (C.Steady (2 ^ 24) (2 ^ 51) (2 ^ 24) (1 / 2 ^ 381) (1 / 2 ^ 180) ∧ (C.atLink L s.linksAt).Steady (2 ^ 24) (2 ^ 51) (2 ^ 24) (1 / 2 ^ 381) (1 / 2 ^ 180)) ∧
    L.passes C.S.toPair C.H ∧ C.S.toPair.sizes.start ≤ 2 ^ 48 ∧ (Spun.atLink C.S).toPair.sizes.start ≤ 2 ^ 48 := by
  obtain s | ⟨s, y⟩ | ⟨j, P, b, r⟩ := s; exacts [Rooms.Proof.steady (s.provider.taking T).toStaff, let ⟨a, b, c⟩ := Rooms.Proof.steady (s.provider.taking T).toStaff; let N := s.rooms.names y
    ⟨⟨a.1.named (C := s.troupe T) N, a.2.namedLink (C := s.troupe T) N⟩, PairLinks.passes_named N.bound N.guardBound b, c⟩, (P.taking T).steady r]
theorem forms (c) : let C := s.troupe T; (C.stamp c = let a := s.stamp c; ⟨a.1.n, a.1.len, a.2.1, a.2.2.1, a.2.2.2, clip [2 ^ 35 - 1] fun l => KL.Word.point (l.headD 0), a.1.skip⟩) ∧ C.S.index = s.papers.index ∧
    C.points false c + s.budget.links * C.points true c = s.points c ∧ (s.Spares c → ∀ q ∈ (C.S.plansOf C.H c).viewOnce.answers, q.2.1 = given → q.1 = givenAns) := by cases s <;> cases c <;> exact ⟨rfl, rfl, rfl, id⟩
theorem facts (renews : s.Renews) : let C := s.troupe T; (∀ m l, s.Fits T x m l → C.Met x m l) ∧ (s.Quiet x → ∀ m, C.Met x m []) ∧ Nonempty C.S.Mode ∧ (s.budget.batches ≤ C.H.serves ∧ s.budget.links * Scrolls.reads s.papers.pair ≤ C.H.spare) ∧
    ∀ i, 37 * (C.room i).slots + effort ((C.room i).online false) + effort ((C.room i).online true) + C.S.index.counts.sum + 9 ≤ 2 ^ 53 := by
  obtain s | ⟨s, y⟩ | ⟨j, P, b, r⟩ := s; rotate_right; · exact ⟨(P.taking T).met x, fun _ m => (P.taking T).met x m [] (Nat.zero_le _), ⟨()⟩, ⟨r.2.2.2, r.2.1⟩, (P.taking T).work⟩
  all_goals have idle {f : PublicFiles} (m : f.Places) : f.Admitted m [] := by obtain ⟨_, _, _ | _⟩ := f <;> refine ⟨Nat.zero_le _, ?_⟩; exact nofun; unfold Says.Further.placed roomy; split; exacts [⟨Nat.zero_le _, nofun⟩, fun _ => nofun]
  · exact ⟨fun _ _ => Troupe.Fits.met, fun quiet m => (Rooms.Proof.fitted (s.provider.taking T).toStaff m _ [] (quiet _) (idle _)).met, (Proof.facts (s.rooms.setup 0)).2.1, ⟨renews.2.2, renews.1⟩, Rooms.Proof.work (s.provider.taking T)⟩
  have e := (Troupe.same_named (C := s.troupe T) (s.rooms.names y)).1
  exact ⟨fun _ _ k => (congrFun₃ e ..).mpr k.met, fun quiet m => (congrFun₃ e ..).mpr (Rooms.Proof.fitted (s.provider.taking T).toStaff m _ [] (quiet _) (idle _)).met, (Proof.facts (s.rooms.setup 0)).2.1, ⟨renews.2.2, renews.1⟩, Rooms.Proof.work (s.provider.taking T)⟩
theorem keeps [Lifetime] : ∀ m l, s.admits m l → let m' := s.route x m l; s.takes T x m' (l.map (s.tag x m')) ∧ s.standsFor m' = m := by
  obtain s | ⟨s, _⟩ | ⟨j, P, b, r⟩ := s
  iterate 2 exact fun
      | none, _, y => ⟨List.map_eq_nil_iff.2 y, rfl⟩
      | some u, l, y => let P := s.provider.taking T; let m := P.pick x.1 x.2 u l; (Rooms.Proof.picks P x.2 x.1 u l y).imp (congrArg (P.troupe.Fits x m <| l.map ·) (Rooms.Proof.tag_eq _ x.1 _ m.2)).mpr (congrArg some)
  exact fun | none, _, y => ⟨List.map_eq_nil_iff.2 y, rfl⟩ | some _, _, y => ⟨(List.length_map _).trans_le y, rfl⟩
theorem tells_named {p I} [Big p] (C : Troupe p I) (N L first a t b x u) : (C.node L first a t b).tells x u = ((C.named N).node L first a t b).tells x u := by
  have k (C : Troupe p I) first a x u : PMF.pure ((C.node L first a t b).tells x u) = leakWithLinks (C.tells x) u := (congrFun (Star.Node.leak_eq ..) u).symm
  have one {α} {a b : α} (e : PMF.pure a = PMF.pure b) : a = b := (PMF.mem_support_pure_iff ..).1 (e ▸ (PMF.mem_support_pure_iff ..).2 rfl)
  have := k (C.named N) first a x u; rw [(Troupe.same_named N).2] at this
  exact one ((k C first a x u).trans this.symm)
set_option maxHeartbeats 800000 in
theorem leak_eq (blank b) : s.leak x b = let m := s.route x b.mode (b.members.map (·.1)); let y := (s.nodeAt T blank).tells x ⟨m, b.members.map fun r => (s.tag x m r.1, r.2)⟩; PMF.pure ((m, b.corrupted.map (s.score x m), y.1), y.2) := by
  have n {I} (C : Troupe p128 I) (L first a a' b x) : ((C.node L first a (2 ^ 26) b).parts.node b).tells x = (C.node L first a' (2 ^ 26) b).tells x := funext fun | ⟨none, _⟩ | ⟨some _, _⟩ => rfl
  have k s T x blank b : (kit s).leak x b = let m := (kit s).route x b.mode (b.members.map (·.1)); let y := ((kit s).nodeAt T blank).tells x ⟨m, b.members.map fun r => ((kit s).tag x m r.1, r.2)⟩; PMF.pure ((m, b.corrupted.map ((kit s).score x m), y.1), y.2) := by
    rw [leak, Member.leak_eq s.member T, Star.Node.leak_eq, show (s.member.node T).tells x = (nodeAt (kit s) T blank).tells x from n (s.troupe T) ..]; exact (congrArg _ (PMF.pure_map ..)).trans (PMF.pure_map ..)
  obtain s | ⟨s, y⟩ | ⟨j, P, n, r⟩ := s; · exact k s T x blank b
  · have t u : ((sealed s y).nodeAt T blank).tells x u = ((kit s).nodeAt T blank).tells x u := (tells_named ((kit s).troupe T) (s.rooms.names y) _ _ blank _ _ x u).symm
    simp only [t]; exact k s T x blank b
  obtain ⟨m, l⟩ := b
  refine (congrArg (PMF.map _) ((P.taking T).tells_eq (budget := n) blank (2 ^ 26) x m l).symm).trans ((PMF.pure_map ..).trans ?_)
  exact congrArg (fun u => let y := (nodeAt (judge j P n r) T blank).tells x ⟨m, u⟩; PMF.pure ((m, _, y.1), y.2)) (List.map_id' l).symm
end Seat
end KL.Final
