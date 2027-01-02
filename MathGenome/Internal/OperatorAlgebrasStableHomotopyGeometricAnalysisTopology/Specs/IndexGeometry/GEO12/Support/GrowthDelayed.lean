import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.ReducedLength

open scoped Manifold ContDiff
open MeasureTheory Set IndexGeometry.GEO12 IndexGeometry.GEO12.Geometry
open IndexGeometry.GEO12.RicciFlow IndexGeometry.GEO12.ReducedLength

def Specs.IndexGeometry.GEO12.GrowthDelayed.delayed : Prop :=
  ∀ (M : Manifold) (g : ℝ → RiemannianMetric M) (T D : ℝ),
      Closed M → 0 < T → IsFlow g (Ico 0 T) → 0 ≤ D →
      (∀ s ∈ Ico 0 T, ∀ y : M, ∀ v : Tangent M y,
        |ricci (g s) y v v| ≤ D / (T-s) * (g s).g y v v) →
      ∃ E : ℝ, 0 ≤ E ∧ ∀ (s : ℝ) (y : M) (u : ℝ) (z : M), RegularDomain T s y u z →
      ∀ η : ℝ → M, ContMDiffOn 𝓘(ℝ, ℝ) M.model ∞ η Geometry.unitInterval →
        η 0 = y → η 1 = z →
        (∀ r ∈ Geometry.unitInterval, speedSq (g u) η Geometry.unitInterval r =
          (distance (g u) y z).toReal ^ 2) →
      ∃ c, (let b := Real.sqrt (backwardTime s u); let J := Icc 0 b; c 0 = y ∧ c b = z ∧ CurveAC c J ∧ IntegrableOn (speedSq (g s) c J) J) ∧
        (let J := Icc 0 (Real.sqrt (backwardTime s u)); ∫ r in J, speedSq (g (s-r^2)) c J r / 2) ≤ E * (distance (g u) y z).toReal ^ 2 /
          Real.sqrt (backwardTime s u)
