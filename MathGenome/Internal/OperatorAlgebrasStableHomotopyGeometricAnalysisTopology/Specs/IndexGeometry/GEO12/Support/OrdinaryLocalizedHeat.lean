import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.OrdinaryDensity
import Mathlib.MeasureTheory.Integral.Prod

noncomputable section
open scoped Manifold Topology ContDiff
open MeasureTheory Filter Set
open IndexGeometry.GEO12 IndexGeometry.GEO12.Geometry IndexGeometry.GEO12.RicciFlow
open IndexGeometry.GEO12.ReducedLength IndexGeometry.GEO12.LengthFirst

namespace IndexGeometry.GEO12.OrdinaryLocalizedHeat
variable {M : Manifold}
local instance (M : Manifold) : MeasurableSpace M := borel M

def ratio (g : ℝ → RiemannianMetric M) (b t : ℝ) (x : M) :=
  volumeDensity (g t) x (basis x) / volumeDensity (g b) x (basis x)

def gramRoot (k : RiemannianMetric M) (a x : M) :=
  Real.sqrt (Matrix.of (fun i j => k.g x (coordField a i x) (coordField a j x))).det

def LocalResidual (g : ℝ → RiemannianMetric M) (V : ∀ t, Volume (g t)) (b : ℝ) (p : M) :=
  let v := fun t => density (b-t) (ordinary g b p t)
  ∀ s r : ℝ, 0 < s → s < r → r < b → ∀ (a : M) (χ : M → ℝ),
    ContMDiff M.model 𝓘(ℝ, ℝ) ∞ χ → (∀ x, 0 ≤ χ x) → HasCompactSupport χ →
    tsupport χ ⊆ (extChartAt M.model a).source ∩ connectedComponent p →
    let F := fun z : ℝ × M =>
      ((deriv (fun u => v u z.2) z.1 - scalar (g z.1) z.2 * v z.1 z.2) * χ z.2 -
        d χ z.2 (gradient (g z.1) (v z.1) z.2)) * ratio g b z.1 z.2
    IntegrableOn F (Icc s r ×ˢ connectedComponent p) (volume.prod (V b).measure.μ) ∧
      0 ≤ ∫ z in Icc s r ×ˢ connectedComponent p, F z ∂volume.prod (V b).measure.μ

end IndexGeometry.GEO12.OrdinaryLocalizedHeat

namespace Specs.IndexGeometry.GEO12.OrdinaryLocalizedHeat
open _root_.IndexGeometry.GEO12.OrdinaryLocalizedHeat

def localized : Prop :=
  ∀ (M : Manifold) (g : ℝ → RiemannianMetric M) (T C : ℝ),
  Closed M → 0 < T → IsFlow g (Ico 0 T) → TypeIBound g T C →
  ∀ (b : ℝ) (p : M), b ∈ Ioo 0 T → ∀ V : ∀ t, Volume (g t),
  (∀ (t : ℝ) (a x : M), x ∈ (extChartAt M.model a).source →
    0 < gramRoot (g t) a x ∧ ratio g b t x = gramRoot (g t) a x / gramRoot (g b) a x) →
  (∀ (a x : M), x ∈ (extChartAt M.model a).source →
    Sobolev.rho (V b).density a x = gramRoot (g b) a x) →
  OrdinaryDensity.Subsolution g b p (fun t => density (b-t) (ordinary g b p t)) →
  LocalResidual g V b p

end Specs.IndexGeometry.GEO12.OrdinaryLocalizedHeat
