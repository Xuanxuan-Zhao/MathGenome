import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.DCount

/-! Transverse counts and their computation by representatives.
The class predicates express existence of a computation. Uniqueness
under the closedness and boundary hypotheses belongs to TOP02-2.6. -/
noncomputable section
namespace JointTopology.DCount
universe u v

abbrev normalSign : CountData.normalSignType.{u,v} :=
  @CountData.normalSignValue.{u,v}

abbrev HasFiniteTransversePreimage : CountData.HasFiniteTransversePreimageType.{u,v} :=
  @CountData.HasFiniteTransversePreimageValue.{u,v}

abbrev signedCount : CountData.signedCountType.{u,v} :=
  @CountData.signedCountValue.{u,v}

abbrev IsSignedCountOfClass : CountData.IsSignedCountOfClassType.{u,v} :=
  @CountData.IsSignedCountOfClassValue.{u,v}

abbrev modTwoCount : CountData.modTwoCountType.{u,v} :=
  @CountData.modTwoCountValue.{u,v}

abbrev IsModTwoCountOfClass : CountData.IsModTwoCountOfClassType.{u,v} :=
  @CountData.IsModTwoCountOfClassValue.{u,v}

end JointTopology.DCount
