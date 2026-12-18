-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The copies for functions in bf16. -/
import Run.Sites
namespace Readable.Kernel
open Lean Meta Elab Term Command
noncomputable section
#plain Bfloat Mixed
instance {α} [Control α] : Control (Exactly α) := control% Exactly
instance {α} [Control α] [Control.Right α] : Control.Right (Exactly α) := rightly%
#steer Frame Floats Lodging Bfloat.Sites Bfloat.Plan Bfloat.Normed Kept Bfloat.Tiles Mixed.Scan Mixed.Steps LateClaim AfterRootC Folded LeftOnU
end
set_option Elab.async false in set_option maxHeartbeats 0 in set_option maxRecDepth 100000 in
run_meta copies [``Bfloat.batchText, ``Bfloat.modelProof, ``Mixed.batchText, ``Mixed.modelProof, ``instControlFloats, ``instControlSites, ``instControlPlan, ``instControlNormed]
end Readable.Kernel
