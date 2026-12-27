import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.C06_07
import MathGenome.Internal.FunctionalAnalysis.ExpandedFA.P1.KreinSmulian

namespace JointAnalysis.AN07.C06_07

open ExpandedFA.P1.KreinSmulian
universe u v

theorem convex : Spec.convex.{u,v} := convex_closed_criterion

theorem subspace : Spec.subspace.{u,v} := subspace_closed_criterion

theorem sequential : Spec.sequential.{u,v} := sequential_closed_criterion

end JointAnalysis.AN07.C06_07
