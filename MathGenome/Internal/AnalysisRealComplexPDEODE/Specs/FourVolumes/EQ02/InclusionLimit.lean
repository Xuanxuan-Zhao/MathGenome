import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ02.Inclusions
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ02.Polygons
import Mathlib.Topology.UniformSpace.UniformConvergence

open Set Filter MeasureTheory FourVolumes.EQ02
open scoped Topology Pointwise NNReal
noncomputable section
namespace Specs.FourVolumes.EQ02.InclusionLimit
universe u

def polygonLimitType : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {K : Set E} {F : E → Set E}, CompactValuesOn K F → ConvexValuesOn K F →
    InclusionUSCOn K F → ∀ {a b : ℝ} {x : ℝ → E} {L : ℝ≥0} (p : ℕ → PolygonData E a b)
    {e : ℕ → ℝ}, Tendsto e atTop (𝓝 0) →
    (∀ m, ∀ i : Fin (p m).n, ∀ t ∈ Ioo ((p m).node i.castSucc) ((p m).node i.succ),
      ∃ z ∈ K, dist z ((p m).path t) ≤ e m ∧ ∃ v ∈ F z, dist ((p m).velocity i) v ≤ e m) →
    (∀ m, LipschitzOnWith L ((p m).path) (Icc a b)) →
    TendstoUniformlyOn (fun m => (p m).path) x atTop (Icc a b) → MapsTo x (Icc a b) K →
    InclusionPath K F (Icc a b) x ∧
    ∀ t ∈ Icc a b, ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ᶠ m in atTop, ∀ s ∈ Icc a b, ∀ r ∈ Icc a b, s < r →
        dist s t < δ → dist r t < δ →
        (r - s)⁻¹ • ((p m).path r - (p m).path s) ∈ F (x t) + Metric.closedBall (0 : E) ε

def exactLimitType : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {K : Set E} {F : E → Set E}, CompactValuesOn K F → ConvexValuesOn K F →
    InclusionUSCOn K F → ∀ {a b : ℝ} {x : ℝ → E} {L : ℝ≥0} (y : ℕ → ℝ → E),
    (∀ m, InclusionPath K F (Icc a b) (y m)) →
    (∀ m, LipschitzOnWith L (y m) (Icc a b)) →
    TendstoUniformlyOn y x atTop (Icc a b) → MapsTo x (Icc a b) K →
    InclusionPath K F (Icc a b) x ∧
    ∀ t ∈ Icc a b, ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ᶠ m in atTop, ∀ s ∈ Icc a b, ∀ r ∈ Icc a b, s < r →
        dist s t < δ → dist r t < δ →
        (r - s)⁻¹ • (y m r - y m s) ∈ F (x t) + Metric.closedBall (0 : E) ε

def initialClusterType : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {K : Set E} {F : E → Set E}, CompactValuesOn K F → ConvexValuesOn K F →
    InclusionUSCOn K F → ∀ {h : ℝ} {x : ℝ → E} {v : E},
    InclusionPath K F (Icc 0 h) x →
    MapClusterPt v (𝓝[Ioc 0 h] 0) (fun t => t⁻¹ • (x t - x 0)) → v ∈ F (x 0)

end Specs.FourVolumes.EQ02.InclusionLimit
