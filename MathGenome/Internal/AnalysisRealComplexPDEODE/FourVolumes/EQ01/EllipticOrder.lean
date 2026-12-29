import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.EllipticOrder
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ01.SpatialTrace
import MathGenome.Internal.LinearPDE.P201.Elliptic.WeakComparison

noncomputable section
open MeasureTheory P201Specs
namespace FourVolumes.EQ01.EllipticOrder

private def zeroTest {n : ℕ} (Ω : Domain n) (φ : Test ℝ Ω) : H10 ℝ Ω :=
  ⟨Truncation.testToH Ω φ, by
    change Truncation.testToH Ω φ ∈ (hZeroSubmodule ℝ Ω : Set (H ℝ Ω 1))
    rw [P201.Truncation.hZero_eq_closure_test Ω]
    exact subset_closure ⟨φ, rfl⟩⟩

private theorem zeroTest_nonneg {n : ℕ} (Ω : Domain n) (φ : Test ℝ Ω)
    (hφ : ∀ x, 0 ≤ φ x) :
    ∀ᵐ x ∂domainMeasure Ω, 0 ≤ hZeroUnderlying Ω (zeroTest Ω φ) x := by
  change ∀ᵐ x ∂domainMeasure Ω, 0 ≤ hUnderlying Ω 1 (P201.Truncation.testToH Ω φ) x
  filter_upwards [P201.Truncation.testToH_underlying Ω φ] with x hx
  rw [hx]
  exact hφ x

theorem comparison : Spec.comparison := by
  intro m Ω hΩ
  constructor
  · obtain ⟨T, _, hs, _⟩ := SpatialTrace.realTrace.2.2.1 m Ω hΩ
    exact ⟨T, hs⟩
  intro T hT A hA ν hν hell c hc hpos u v f g hu hv hfg htrace
  refine P201.WeakComparison.ordered_trace Ω hΩ T hT A hA ν hν hell c hc hpos
    (fun φ => f (zeroTest Ω φ)) u v htrace ?_ ?_
  · intro φ _
    exact (hu φ (zeroTest Ω φ) rfl).le
  · intro φ hφ
    exact (hfg _ (zeroTest_nonneg Ω φ hφ)).trans (hv φ (zeroTest Ω φ) rfl).ge

end FourVolumes.EQ01.EllipticOrder
