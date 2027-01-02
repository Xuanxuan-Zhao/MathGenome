import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.Support.Suspension
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.Support.Star

noncomputable section
namespace IndexGeometry.AN10.Suspension
universe u v w

abbrev SA : Spec.SAType.{u} := @Spec.SA
abbrev CA : Spec.CAType.{u} := @Spec.CA
abbrev mapSA : Spec.mapSAType.{u,v} := @Spec.mapSA
abbrev mapCA : Spec.mapCAType.{u,v} := @Spec.mapCA
abbrev coneInclusion : Spec.coneInclusionType.{u} := @Spec.coneInclusion
abbrev evOne : Spec.evOneType.{u} := @Spec.evOne
abbrev IsExtension : Spec.IsExtensionType.{u,v,w} := @Spec.IsExtension
abbrev imageEquiv : Spec.imageEquivType.{u,v,w} := @Spec.imageEquiv
abbrev Q : Spec.QType.{u} := @Spec.Q
abbrev z : Spec.zType := @Spec.z

variable {J : Type u} {A : Type v} {B : Type w}
  [NonUnitalCStarAlgebra J] [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]

@[simp] theorem mapSA_apply (φ : A →⋆ₙₐ[ℂ] B) (f : SA A) (t : unitInterval) :
    (mapSA φ f).val t = φ (f.val t) := rfl

@[simp] theorem mapCA_apply (φ : A →⋆ₙₐ[ℂ] B) (f : CA A) (t : unitInterval) :
    (mapCA φ f).val t = φ (f.val t) := rfl

variable {ι : J →⋆ₙₐ[ℂ] A} {π : A →⋆ₙₐ[ℂ] B}

@[simp] theorem imageEquiv_apply (h : IsExtension ι π) (j : J) :
    (imageEquiv h j).val = ι j := rfl

theorem unitized_surjective (h : IsExtension ι π) :
    Function.Surjective (Unitization.starMap π :
      Star.ForcedUnitization A → Star.ForcedUnitization B) :=
  Unitization.starMap_surjective h.2.2

end IndexGeometry.AN10.Suspension
