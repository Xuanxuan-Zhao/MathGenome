import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.C03_02
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN07.TVS
import MathGenome.Internal.FunctionalAnalysis.ExpandedFA.P1.TvsQuotient

namespace JointAnalysis.AN07.C03_02

theorem completeSubspaceClosed : C03_02Spec.CompleteSubspaceClosed :=
  ExpandedFA.P1.complete_subspace_closed

theorem closedSubspaceComplete : C03_02Spec.ClosedSubspaceComplete :=
  ExpandedFA.P1.closed_subspace_complete

theorem closedSubspaceFSpace : C03_02Spec.ClosedSubspaceFSpace :=
  ExpandedFA.P1.closed_subspace_fSpace

theorem closedQuotientFSpace : C03_02Spec.ClosedQuotientFSpace :=
  ExpandedFA.P1.closed_quotient_fSpace

theorem closedSubspaceFrechet : C03_02Spec.ClosedSubspaceFrechet :=
  ExpandedFA.P1.closed_subspace_frechet

theorem closedQuotientFrechet : C03_02Spec.ClosedQuotientFrechet :=
  ExpandedFA.P1.closed_quotient_frechet

end JointAnalysis.AN07.C03_02
