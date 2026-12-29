import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.AN18_C06_GRID
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.FlatPushEvaluation

noncomputable section
open MeasureTheory Filter Topology
open scoped ENNReal
namespace A056.Flat
attribute [local instance] group uniform topology compatible

/-- Approximation by the stable grid, including chains of infinite normal mass,
and uniqueness of a box chain from its action on tests. -/
def Spec.injectivity : Prop :=
  ∃ (_ : Fact IntegerFlatMetric.Spec.laws) (_ : Fact PolyhedralOperations.Spec.boundary),
  ∀ N : ℕ, ∃ C : ℝ≥0∞, 0 < C ∧ C < ∞ ∧ ∀ m : ℤ,
  ∃ G : ℝ → Chain N m → E N → Chain N m,
    (∀ A, Tendsto (fun δ => ∫⁻ v, norm (A - G δ A v) ∂gridLaw N δ)
      (𝓝[>] (0 : ℝ)) (𝓝 0)) ∧
    (∀ δ, 0 < δ → ∀ A,
      @Measurable _ _ _ (borel (Chain N m)) (G δ A) ∧
      (∃ F : ℝ → E N → Chain N m,
        TendstoInMeasure (gridLaw N δ) F (𝓝[>] (0 : ℝ)) (G δ A) ∧
        ∀ η, gridWidthOK η → ∀ᵐ v ∂gridLaw N δ,
          ∃ L P T, ExtendsPush (gridCompression δ η v) L P T ∧ F η v = T m A) ∧
      (∀ D : PolyhedralChain N m,
        (∫⁻ v, norm (A - G δ A v) ∂gridLaw N δ) ≤
          (1+C) * norm (A - embed D) + C * ENNReal.ofReal δ * normalMass (embed D)) ∧
      ∀ K, IsChainBox K → A ∈ inSet K m →
        ∀ᵐ v ∂gridLaw N δ, ∃ Q, IsCubical δ Q ∧ G δ A v = embed Q) ∧
    ∀ T : Chain N m →+ AmbientCurrent N m,
      (∀ D : PolyhedralChain N m, T (embed D) = D.val) →
      (∀ α : AmbientTest N m, Continuous (fun A => T A α)) →
      (∀ δ, 0 < δ → ∀ K, IsChainBox K → ∀ A ∈ inSet K m, T A = 0 →
        ∀ᵐ v ∂gridLaw N δ, G δ A v = 0) ∧
      ∀ K J, IsChainBox K → IsChainBox J →
        ∀ A ∈ inSet K m, ∀ B ∈ inSet J m, T A = T B → A = B

end A056.Flat
