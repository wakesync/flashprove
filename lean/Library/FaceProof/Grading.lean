-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
FaceProof/Grading.lean: a service that grades its requests itself. Requests come in as clients wrote them. For each one the service
picks a label, the least rung of the mode's ladder that the request meets (the last if it meets none), writes it into the
request by a public map, and proves the written request by the tagged service, as if the scheduler had written it. Where the
label rides (a head token, the seed's number) is the map's business: here it is abstract, with a map that reads it off again.
What changes is in plain sight: the simulator of the grading service is told the label of each corrupted request beside the
tagged service's leak (Labels.leak); what a score tells in place of the pass bit is not stated here.
The lifts of statements 4 to 6 from the tagged service are in FaceProof/GradingLift.
-/
import Face.Service

set_option autoImplicit false
noncomputable section

namespace VerifiableInference
variable {I : Interface} {Mode Label AtBatch AtPart AtBatch' AtPart' : Type}

/-- **Where a label rides.** A public map writes a label into a request at a mode, and another reads the request back, for
requests that are clean at the mode. Under a carrier that reuses a field of the client's own (the seed's number), a request
that already holds a label there is not clean: it is outside the batches that the statements cover (Carrier.CleanWithin). -/
structure Carrier (Mode Label : Type) where
  write : Mode → Label → ClientRequest → ClientRequest
  unwrite : Mode → ClientRequest → ClientRequest
  Clean : Mode → ClientRequest → Prop
  /-- The labels that the carrier can write so that they read back. -/
  Takes : Mode → Label → Prop := fun _ _ => True
  unwrite_write : ∀ mode label request, Takes mode label → Clean mode request → unwrite mode (write mode label request) = request

/-- Who picks the labels: one for each request at a mode, written by a carrier. The labels may follow the secrets. -/
structure Labels (Mode Label : Type) extends Carrier Mode Label where
  label : Mode → ClientRequest → Label
  takes : ∀ mode request, Clean mode request → Takes mode (label mode request) := by intros; trivial

namespace Labels
variable (labels : Labels Mode Label)

/-- The request with its label written in. -/
def tag (mode : Mode) (request : ClientRequest) : ClientRequest := labels.write mode (labels.label mode request) request

/-- The batch with every request labelled; who is corrupted does not change. -/
def batch (b : Batch Mode) : Batch Mode := ⟨b.mode, b.members.map fun member => (labels.tag b.mode member.1, member.2)⟩

/-- **The leak of the grading service**: the labels of the corrupted requests, and the leak of the labelled batch. -/
def leak (leak : Batch Mode → PMF (AtBatch × AtPart)) (b : Batch Mode) : PMF ((List Label × AtBatch) × AtPart) :=
  (leak (labels.batch b)).map fun leaked => ((b.corrupted.map (labels.label b.mode), leaked.1), leaked.2)

end Labels

/-- A batch as the adversary sees it, with the labels read off. -/
def Carrier.untagShown (carrier : Carrier I.Mode Label) (s : Shown I) : Shown I :=
  (s.1, s.2.1, s.2.2.map fun member => (carrier.unwrite s.1 member.1, member.2))

def Carrier.untagView (carrier : Carrier I.Mode Label) (view : ServiceView I) : ServiceView I :=
  { view with batches := view.batches.map carrier.untagShown }

/-- The adversary of the grading service, facing the labelled service: it reads the labels off what it is shown. -/
def Carrier.adversary (carrier : Carrier I.Mode Label) : Adversary I → Adversary I
  | .stop => .stop
  | .query input next => .query input fun answer => carrier.adversary (next answer)
  | .sample bound next => .sample bound fun draw => carrier.adversary (next draw)
  | .nextBatch next => .nextBatch fun shown => carrier.adversary (next (carrier.untagShown shown))
  | .askPart batch ask next => .askPart batch ask fun part => carrier.adversary (next part)

/-- The scheduler of the grading service, facing the labelled service: it reads the labels off the view and labels its batch. -/
def Labels.scheduler (labels : Labels I.Mode Label) (scheduler : ServiceView I → Option (Batch I.Mode)) :
    ServiceView I → Option (Batch I.Mode) :=
  fun view => (scheduler (labels.untagView view)).map labels.batch

/-- Every request of an admitted batch is clean. -/
def Carrier.CleanWithin (carrier : Carrier Mode Label) (limits : Limits Mode) : Prop :=
  ∀ mode requests, limits.admits mode requests → ∀ request ∈ requests, carrier.Clean mode request

/-- Labels keep admission from the grading service's limits to the labelled service's: a batch that the first admit is admitted
labelled by the second, and the counts are the same. -/
def Labels.Keeps (labels : Labels Mode Label) (limits grading : Limits Mode) : Prop :=
  grading.batches = limits.batches ∧ grading.queries = limits.queries ∧ grading.parts = limits.parts ∧
    ∀ mode requests, grading.admits mode requests → limits.admits mode (requests.map (labels.tag mode))

/-- **The grading service.** It takes requests as clients wrote them, labels each and proves the labelled batch by the given
service. Packages, parts and the published files are the given service's. -/
def Service.grading (service : Service I) (labels : Labels I.Mode Label) : Service I :=
  { service with batch := fun state mode requests => service.batch state mode (requests.map (labels.tag mode)) }

/-- Its simulator is told the label of each corrupted request beside the leak of the labelled batch, and writes the labels in
by the public carrier. -/
def ServiceSimulator.grading (simulator : ServiceSimulator I AtBatch AtPart) (carrier : Carrier I.Mode Label) :
    ServiceSimulator I (List Label × AtBatch) AtPart :=
  { simulator with
    batch := fun state mode requests told => simulator.batch state mode (List.zipWith (carrier.write mode) told.1 requests) told.2 }

/-- A simulator that reads what it is told through two functions, at a batch by its mode. -/
def ServiceSimulator.reading (simulator : ServiceSimulator I AtBatch AtPart) (now : I.Mode → AtBatch' → AtBatch)
    (later : AtPart' → AtPart) : ServiceSimulator I AtBatch' AtPart' :=
  { simulator with
    batch := fun state mode requests told => simulator.batch state mode requests (now mode told)
    part := fun state index ask told => simulator.part state index ask (later told) }

end VerifiableInference
