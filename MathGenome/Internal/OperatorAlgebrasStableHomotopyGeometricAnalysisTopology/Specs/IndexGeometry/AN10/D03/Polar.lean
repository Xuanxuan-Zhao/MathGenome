import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.Support.Modular
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.Support.Antilinear

noncomputable section
namespace IndexGeometry.AN10.D03.Spec
open Modular.Spec PositivePowers ExpandedFA.SpectralMeasure
open ExpandedFA.Unbounded.MeasurableSpectralCalculus FourVolumeAnalysis.AN09
universe u

def polar : Prop :=
  ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (M : StarSubalgebra ℂ (Star.Spec.Operator H)) (Ω : H), Setting H M Ω →
    (∀ (x : M) y, (x.val Ω,y) ∈ S₀ H M Ω ↔ y = (star x.val) Ω) ∧
    (∀ x y z, (x,y) ∈ S H M Ω → (x,z) ∈ S H M Ω → y = z) ∧
    (∀ x y, (x,y) ∈ S H M Ω ↔ (y,x) ∈ S H M Ω) ∧
    C05.Spec.CyclicVector H (Set.centralizer (M : Set (Star.Spec.Operator H))) Ω ∧
    (∀ b ∈ Set.centralizer (M : Set (Star.Spec.Operator H)), (b Ω,(star b) Ω) ∈ Sadj H M Ω) ∧
    ∃ (E : ProjectionValuedMeasure ℝ H) (C : BoundedRealization E) (J : H ≃ₗᵢ⋆[ℂ] H),
      let D := measurableIntegral C Complex.ofReal
      E (Set.Iic 0) = 0 ∧ Delta H M Ω = (D.graph : Set (H × H)) ∧
      SymmetricSpec.selfAdjoint D ∧ (∀ x : D.domain, 0 ≤ (inner ℂ (x : H) (D x)).re) ∧
      Function.Injective D ∧ IsPolar H M Ω J (power C (1/2)).graph ∧
      J Ω = Ω ∧ (Ω,Ω) ∈ Delta H M Ω ∧
      (∀ x y, (x,y) ∈ Delta H M Ω ↔ (J y,J x) ∈ Delta H M Ω) ∧
      (∀ x y, (x,y) ∈ Sadj H M Ω ↔ (J x,y) ∈ (power C (1/2)).graph) ∧
      (∀ x y, (x,y) ∈ Sadj H M Ω ↔ (x,J y) ∈ (power C (-(1/2))).graph) ∧
      (∀ t : ℝ, ∀ x y, (x,y) ∈ (power C (Complex.I*t)).graph ↔
        (J x,J y) ∈ (power C (Complex.I*t)).graph)

end IndexGeometry.AN10.D03.Spec
