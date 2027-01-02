import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.ActionWeakVariation
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.ReducedLength

noncomputable section
open scoped Manifold ContDiff Topology
open Set
namespace IndexGeometry.GEO12.ActionVariation
open Geometry RicciFlow ReducedLength
variable {M : Manifold}

def chartMetric (g : ℝ → RiemannianMetric M) (t₀ : ℝ) (a : M)
    (z : ℝ × Model M) : Matrix (Fin M.dim) (Fin M.dim) ℝ :=
  let y := (extChartAt M.model a).symm z.2
  Matrix.of fun i j => (g (t₀-z.1^2)).g y (coordField a i y) (coordField a j y)

def chartPotential (g : ℝ → RiemannianMetric M) (t₀ : ℝ) (a : M)
    (z : ℝ × Model M) : ℝ :=
  2*z.1^2 * scalar (g (t₀-z.1^2)) ((extChartAt M.model a).symm z.2)

def chartMetricType := {M : Manifold} → (ℝ → RiemannianMetric M) → ℝ → M →
  ℝ × Model M → Matrix (Fin M.dim) (Fin M.dim) ℝ
def chartMetricValue : chartMetricType := @chartMetric
def chartPotentialType := {M : Manifold} → (ℝ → RiemannianMetric M) → ℝ → M →
  ℝ × Model M → ℝ
def chartPotentialValue : chartPotentialType := @chartPotential

def ChartEquation : Prop :=
  ∀ {M : Manifold} (g : ℝ → RiemannianMetric M) (T t₀ : ℝ) (p : M) (t : ℝ) (x : M),
  Closed M → IsFlow g (Ico 0 T) → RegularDomain T t₀ p t x →
  ContMDiffOn (𝓘(ℝ, ℝ).prod M.model) 𝓘(ℝ, ℝ) ∞
    (fun z : ℝ × M => scalar (g z.1) z.2) (Ico 0 T ×ˢ univ) →
  let I := Icc 0 (Real.sqrt (t₀-t))
  ∀ (a : M) (l r : ℝ) (O : Set (Model M)),
  let J := Icc l r
  let e := extChartAt M.model a
  let G := chartMetric g t₀ a
  let U := chartPotential g t₀ a
  l < r → J ⊆ I → IsOpen O → O ⊆ e.target →
  (∀ i j, ContDiffOn ℝ ∞ (fun z => G z i j) (J ×ˢ O)) ∧
  ContDiffOn ℝ ∞ U (J ×ˢ O) ∧
  (∀ z ∈ J ×ˢ O, ∀ i j, G z i j = G z j i) ∧
  (∀ z ∈ J ×ˢ O, ∀ v : Model M, v ≠ 0 → 0 < ∑ i, ∑ j, G z i j * v i * v j) ∧
  ∀ (c : ℝ → M) (V : ℝ → Model M),
  let q := e ∘ c
  ContinuousOn c I → MapsTo c J e.source → MapsTo q J O →
  ContDiffOn ℝ ∞ q J → ContDiffOn ℝ ∞ V J →
  (∀ s ∈ J, HasDerivWithinAt q (V s) J s) →
  (∀ s ∈ J, ∀ i, HasDerivWithinAt (fun u => momentum G u (q u) (V u) i)
    (force G U s (q s) (V s) i) J s) →
  ∀ s ∈ J, J ∈ 𝓝[I] s → a = c s →
  let W := velocity c I
  let k := g (t₀-s^2)
  HasDerivWithinAt (fun u => components a (c u) (W u))
    (components a (c s) ((2*s^2) • gradient k (scalar k) (c s) -
      (4*s) • sharp k (c s) (ricci k (c s) (W s)) -
      leviCivita k (Geometry.extend (c s) (W s)) (c s) (W s))) I s
end IndexGeometry.GEO12.ActionVariation
