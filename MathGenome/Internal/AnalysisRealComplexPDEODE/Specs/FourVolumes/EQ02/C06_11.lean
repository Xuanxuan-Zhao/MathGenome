import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ02.ViablePolygons

open Set Filter Metric
open scoped Topology
namespace FourVolumes.EQ02.Specs
local notation "V" n:max => EuclideanSpace ℝ (Fin n)

/-- Only values of the representative f on K are used. -/
def nagumo : Prop :=
  ∀ {n : ℕ} {K : Set (V n)} {f : V n → V n},
    K.Nonempty → IsClosed K → ContinuousOn f K →
    ((∀ z ∈ K, ∃ T : ℝ, 0 < T ∧ ∃ x,
      ClassicalIVP (univ ×ˢ K) (fun _ => f) (Icc 0 T) x 0 z) ↔
      ∀ z ∈ K, f z ∈ nagumoCone K z) ∧
    (IsCompact K → (∀ z ∈ K, f z ∈ nagumoCone K z) →
      ∀ z ∈ K, ∃ x, ClassicalIVP (univ ×ˢ K) (fun _ => f) (Ici 0) x 0 z)

def singletonTest : Prop :=
  (liminf (fun h : ℝ =>
    ((infDist (0 + h * Real.sqrt |(0 : ℝ)|) ({0} : Set ℝ) / h : ℝ) : EReal))
    (𝓝[>] 0) = 0) ∧
  ClassicalIVP (univ ×ˢ ({0} : Set ℝ)) (fun _ x => Real.sqrt |x|)
    (Ici 0) (fun _ => 0) 0 0 ∧
  ClassicalIVP univ (fun _ x : ℝ => Real.sqrt |x|)
    (Ici 0) (fun t => t^2 / 4) 0 0 ∧
  ∀ t : ℝ, 0 < t → t^2 / 4 ∉ ({0} : Set ℝ)

end FourVolumes.EQ02.Specs
