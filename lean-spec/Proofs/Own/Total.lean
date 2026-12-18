-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Earlier.Installations
import Proofs.Own.Defs

/-! Sites, judges and installations whose tables are witnesses for all secrets. -/

namespace Statements

abbrev JudgeProverSetup.AllWitnesses {J : Judge} (plans : JudgeProverSetup J) : Prop := ∀ secrets, plans.HaveWitnesses secrets

class CoServices.Total (J : CoServices) : Prop where
  all : ∀ c i, (J.tables c i).AllWitnesses (J.member i).proverDescription.contents (J.member i).proverDescription.Fits

theorem CoServices.areWitnesses (J : CoServices) [k : J.Total] (c i) : (J.tables c i).AllWitnesses (J.member i).proverDescription.contents (J.member i).proverDescription.Fits := k.all c i

class Installation.Total {n} (V : Installation n) : Prop where
  sites : V.coServices.Total
  judges : ∀ j c, ((V.judge j).proverSetup c).AllWitnesses

scoped instance {n} (V : Installation n) [k : V.Total] : V.coServices.Total := k.sites

theorem Installation.witnesses {n} (V : Installation n) [k : V.Total] (j c) : ((V.judge j).proverSetup c).AllWitnesses := k.judges j c

end Statements
