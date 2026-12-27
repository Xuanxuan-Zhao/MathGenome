import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.RapidLinks
import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.ProductLines

namespace JointAnalysis.AN07.D01_15.Spec

/-- Row zero identifies the sequences, and the weighted square sums define
the topology on the same space for both conclusions. -/
def RapidNuclearFrechet.{u} : Prop :=
  RapidSequences.Spec.Representation.{u} ∧
  RapidSequences.Spec.Frechet.{u} ∧ RapidLinks.Spec.Nuclear.{u}

/-- The index type is arbitrary, independently of the scalar universe. -/
def ScalarProductNuclear.{u,v} : Prop :=
  ProductLines.Spec.NuclearProduct.{u,v}

end JointAnalysis.AN07.D01_15.Spec
