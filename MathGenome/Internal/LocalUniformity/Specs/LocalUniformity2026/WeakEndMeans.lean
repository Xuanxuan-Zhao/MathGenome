import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.ZContinuation
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.ZEnergyCuspMeasure

namespace LocalUniformity.Eisenstein.WeakEndMeansSpec

open MeasureTheory
open scoped ContDiff
open KubSpec (Group)
open ZQuotientSpec ZEnergySpec ZSeriesSpec ZContinuationSpec ZEnergyCuspMeasureSpec

def endHeightSmoothTestStatement : Prop :=
  ∀ {H : Subgroup Group} {m : Integer} {T : ℝ},
    QuotientCharts H → ∀ (e : End H m T) (φ : ℝ → ℂ),
      ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Set.Ioi T →
      ∃ u : OrbitSpace H → ℂ, SmoothTest u ∧
        (∀ z y, u (e.coord (z, y)).val = φ y.val) ∧
        tsupport u ⊆ cuspRegion H e.representative T

def weakEndMeansStatement : Prop :=
  ∀ (H : Subgroup Group) (m : Integer), Geometry H m →
    ∀ T ≥ (2 : ℝ), ∀ (d : VolumeFrame H) (e : Ends H m T) (h : EnergySpace d),
      HasZeroMeans e h → (∀ v, WeakEquation criticalParameter h v 0) →
      ∀ i, ∀ᵐ y ∂heightVolume T,
        horizontalMean (e.endAt i) (fun x => scalarMap d h x) y = 0

end LocalUniformity.Eisenstein.WeakEndMeansSpec
