import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.SexticLargeSieve
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.SexticIterate
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.SexticRemoveSixth

namespace OrdinaryV89.SexticLargeSieve

/-- The restricted bound in Lemma B.3 is the endpoint of the exponent iteration. -/
theorem restricted : Spec.restrictedStatement := by
  intro S hS
  simpa only [SexticSieveDefs.Spec.hypothesisValue, Real.rpow_one] using
    SexticIterate.hypothesis_one S hS

/-- Removing sixth powers at the endpoint gives the all-row bound in Lemma B.3. -/
theorem all_rows : Spec.allRowsStatement := by
  intro S hS
  have h := SexticRemoveSixth.remove_sixth_one S hS (SexticIterate.hypothesis_one S hS)
  simpa only [SexticRemoveSixth.Spec.unrestrictedBound, SexticSieveDefs.Spec.dualBoundValue,
    Real.rpow_one, add_comm] using h

end OrdinaryV89.SexticLargeSieve
