import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.AN18_C06_GRID
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.FlatPushEvaluation
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.AN18_C05_CURRENTS

noncomputable section
open MeasureTheory Filter Topology
open scoped ENNReal
namespace A056.Flat
attribute [local instance] group uniform topology compatible

/-- For any measurable versions of the transition pushes and their limit in
probability, control the geometric boundary mass in both stages. -/
def Spec.geometricBoundaryAverage : Prop :=
  ∃ (_ : Fact IntegerFlatMetric.Spec.laws) (_ : Fact PolyhedralOperations.Spec.boundary),
  ∀ N : ℕ, ∃ c : ℝ≥0∞, 0 < c ∧ c < ∞ ∧
    ∀ {δ : ℝ}, 0 < δ → ∀ {m : ℤ} {K : Set (E N)}, IsChainBox K →
    ∀ T : Chain N m →+ AmbientCurrent N m,
    (∀ D : PolyhedralChain N m, T (embed D) = D.val) →
    (∀ α : AmbientTest N m, Continuous (fun A => T A α)) →
    ∀ A ∈ inSet K m, CompactNormal (T A) →
    ∀ (F : ℝ → E N → Chain N m) (G : E N → Chain N m),
    let μ := gridLaw N δ
    let b := fun B => currentMass (currentBoundary (T B))
    (∀ η, gridWidthOK η →
      @Measurable _ _ _ (borel (Chain N m)) (F η) ∧
      ∀ᵐ v ∂μ, ∃ L P U, ExtendsPush (gridCompression δ η v) L P U ∧ F η v = U m A) →
    @Measurable _ _ _ (borel (Chain N m)) G →
    TendstoInMeasure μ F (𝓝[>] (0 : ℝ)) G →
    (∀ η, gridWidthOK η → Measurable (fun v => b (F η v)) ∧
      (∫⁻ v, b (F η v) ∂μ) ≤ c * b A) ∧
    Measurable (fun v => b (G v)) ∧ (∫⁻ v, b (G v) ∂μ) ≤ c * b A

end A056.Flat
