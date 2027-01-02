import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.C04.GroupCstar
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.Support.FourierLCA

noncomputable section
namespace IndexGeometry.AN10.C04.Abelian.Spec
open MeasureTheory Haar.Spec GroupCstar
open scoped ZeroAtInfty ComplexConjugate
universe u v w
local instance {X : Type*} [TopologicalSpace X] : MeasurableSpace X := borel X

def identification : Prop :=
  ∀ {G : Type u} [TopologicalSpace G] [CommGroup G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] (μ : Measure G) (hμ : LeftHaar μ)
    m j, Laws μ m j →
    ∀ (B : Type v) [NonUnitalCStarAlgebra B] (b : Inclusion μ m j B)
      (C : Type w) [NonUnitalCStarAlgebra C] (c : Inclusion μ m j C),
      (∀ f, ‖b.emb f‖ = full μ f) →
      (∀ f, ∃ T, Evaluates μ (leftRegular μ hμ) f T ∧ ‖c.emb f‖ = ‖T‖) →
      ∃ (E : B ≃⋆ₐ[ℂ] C₀(PontryaginDual G, ℂ)) (D : C ≃⋆ₐ[ℂ] C₀(PontryaginDual G, ℂ)),
        Isometry E ∧ Isometry D ∧ ∀ f χ,
          E (b.emb f) χ = (∫ t, f t * conj (χ t : ℂ) ∂μ) ∧
          D (c.emb f) χ = ∫ t, f t * conj (χ t : ℂ) ∂μ

end IndexGeometry.AN10.C04.Abelian.Spec
