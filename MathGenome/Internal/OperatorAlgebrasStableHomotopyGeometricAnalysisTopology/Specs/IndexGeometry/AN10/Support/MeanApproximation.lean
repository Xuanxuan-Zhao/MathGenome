import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.Support.Amenability
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.C04.Convolution

noncomputable section
namespace IndexGeometry.AN10.MeanApproximation.Spec
open MeasureTheory Filter Haar.Spec Amenability.Spec
open scoped Topology ComplexOrder
universe u
local instance {G : Type u} [TopologicalSpace G] : MeasurableSpace G := borel G

variable {G : Type u} [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] (μ : Measure G)

def Probability (p : Cc G) : Prop :=
  (∀ x, 0 ≤ p x) ∧ (∫ x, p x ∂μ) = 1

def approximation : Prop :=
  ∀ {G : Type u} [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] (μ : Measure G) (hμ : LeftHaar μ)
    (m : X G →ₗ[ℂ] ℂ), (∀ f : X G, (∀ x, 0 ≤ f.val x) → 0 ≤ m f) →
    m (unitFunction G) = 1 → (∀ s f, m (translate s f) = m f) →
    (∀ (ℓ : ScalarLp μ 1 →L[ℂ] ℂ) (k : ScalarLp μ 1),
      ∃ T : X G, (∀ z, T.val z = ℓ (rightTranslation μ hμ z k)) ∧
        ‖T.val‖ ≤ ‖ℓ‖ * ‖k‖ ∧ ∀ g : Cc G, Probability μ g →
          ∃ U : X G, (∀ z, U.val z = ℓ (rightTranslation μ hμ z (ccToLp μ hμ 1 g))) ∧
            m T = m U * ∫ x, k x ∂μ) ∧
    ∃ l : Filter {p : Cc G // Probability μ p}, l.NeBot ∧
      (∀ f : X G, Tendsto (fun p => ∫ z, p.val z * f.val z ∂μ) l (𝓝 (m f))) ∧
      ∀ c : Cc G → Cc G → Cc G,
        (∀ f g x, c f g x = ∫ t, f t * g (t⁻¹ * x) ∂μ) →
        ∀ g : Cc G, Probability μ g → ∀ s : G,
        let err := fun p : {p : Cc G // Probability μ p} =>
          let v := ccToLp μ hμ 1 (c g p.val)
          leftTranslation μ hμ 1 s v - v
        (∀ ℓ : ScalarLp μ 1 →L[ℂ] ℂ, Tendsto (fun p => ℓ (err p)) l (𝓝 0)) ∧
        (∀ ℓ : Lp ℝ 1 μ →L[ℝ] ℝ,
          Tendsto (fun p => ℓ (Complex.reCLM.compLpL 1 μ (err p))) l (𝓝 0))

end IndexGeometry.AN10.MeanApproximation.Spec
