import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.ResultC03_01
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.ResultC03_06

noncomputable section
namespace IndexGeometry.GEO12.Heat.C03_07
open Geometry Sobolev Set Filter MeasureTheory
open scoped Topology
open ExpandedFA.TraceIdeals.TraceClassDefinitions
local instance baseMeas (M : Manifold) : MeasurableSpace M := borel M

variable {M : Manifold} {E : SmoothBundle M ℂ}

def correction (A : Data E) (x : M) : ℂ :=
  (E.rank : ℂ) / 6 * (scalar A.g x : ℂ) - LinearMap.trace ℂ (E.fiber x) (A.V x)

def result : Prop :=
  ∀ {M : Manifold} {E : SmoothBundle M ℂ} [Nonempty M] (A : Data E)
    (μ : Volume A.g) (_hr : 0 < E.rank) (P : Partition E univ)
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (Q : Presentation A μ H),
  ∃ (ι : Type) (_ : Countable ι) (b : HilbertBasis ι ℂ H) (e : ι → ℝ)
    (T : ℝ → H →L[ℂ] H),
    Diagonalizes A μ Q P b e ∧ C03_01.Dynamics b e T ∧
    (∀ R : ℝ, {j | e j ≤ R}.Finite) ∧
    Integrable (correction A) μ.ν.μ ∧
    let α := (M.dim : ℝ) / 2
    let vol := μ.ν.μ.real univ
    let ω := Real.pi ^ α / Real.Gamma (1 + α)
    (∃ C δ : ℝ, 0 ≤ C ∧ 0 < δ ∧ ∀ t ∈ Ioc (0 : ℝ) δ,
      ‖(((4 * Real.pi * t) ^ α : ℝ) : ℂ) * trace (T t) -
        ((E.rank : ℂ) * (vol : ℂ) + (t : ℂ) * ∫ x, correction A x ∂μ.ν.μ)‖ ≤ C * t^2) ∧
    Tendsto (fun R : ℝ => ({j | e j ≤ R}.ncard : ℝ) /
      ((E.rank * ω * vol / (2 * Real.pi) ^ M.dim) * R ^ α)) atTop (𝓝 1)

end IndexGeometry.GEO12.Heat.C03_07
