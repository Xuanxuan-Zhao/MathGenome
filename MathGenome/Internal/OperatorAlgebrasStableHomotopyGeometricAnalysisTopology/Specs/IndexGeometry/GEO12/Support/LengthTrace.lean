import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.ActionMinimum
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.MetricVariation

noncomputable section
open scoped Manifold ContDiff
open MeasureTheory IndexGeometry.GEO12 IndexGeometry.GEO12.Geometry
open IndexGeometry.GEO12.RicciFlow IndexGeometry.GEO12.ReducedLength
open IndexGeometry.GEO12.MetricVariation
namespace IndexGeometry.GEO12.LengthTrace
variable {M : Manifold}

/-- The second variation density before weighting. D is ∇_X Y for the
scaled transported field, with backward metric velocity 2 Ric. -/
def indexDensity (h : RiemannianMetric M) (x : M) (X E : Tangent M x) (s τ : ℝ) :=
  let Y := Real.sqrt (s / τ) • E
  let D := (2 * s)⁻¹ • Y - sharp h x (ricci h x Y)
  hess h (scalar h) x Y Y + 2 * h.g x D D - 2 * rm h x Y X X Y -
    2 * h.g x (symbolRate h (fun z v w => 2 * ricci h z v w) x Y Y) X

def traceDensity (h : RiemannianMetric M) (x : M) (X : Tangent M x) (s : ℝ) :=
  s * Real.sqrt s * (laplacian h (scalar h) x + 2 * pair h (ricci h) (ricci h) x -
    2 * ricci h x X X - 2 * scalar h x / s + M.dim / (2 * s ^ 2))

def TraceFormula (g : ℝ → RiemannianMetric M) (t₀ t : ℝ) (γ : ℝ → M) (f : M → ℝ) : Prop :=
  let τ := backwardTime t₀ t
  let I := Set.Icc 0 τ
  let X := velocity γ I
  let h := fun s => g (t₀ - s)
  let A := fun s => traceDensity (h s) (γ s) (X s) s
  ∃ E : ∀ s, Frame M (γ s),
    (∀ s ∈ Set.Ioc 0 τ,
      orthonormal (h s) (γ s) (E s) ∧
      (∀ i, HasDerivWithinAt (fun r => components (γ s) (γ r) (E r i))
        (components (γ s) (γ s) (-sharp (h s) (γ s) (ricci (h s) (γ s) (E s i)) -
          leviCivita (h s) (extend (γ s) (E s i)) (γ s) (X s))) I s) ∧
      Real.sqrt s * (∑ i, indexDensity (h s) (γ s) (X s) (E s i) s τ) = A s / τ) ∧
    (∀ i, let B := fun s => Real.sqrt s * indexDensity (h s) (γ s) (X s) (E s i) s τ
          IntegrableOn B I ∧
          2 * Real.sqrt τ * hess (g t) f (γ τ) (E τ i) (E τ i) = ∫ s in I, B s) ∧
    IntegrableOn A I ∧
    2 * Real.sqrt τ * laplacian (g t) f (γ τ) = (∫ s in I, A s) / τ

end IndexGeometry.GEO12.LengthTrace

namespace Specs.IndexGeometry.GEO12.LengthTrace
open _root_.IndexGeometry.GEO12.LengthTrace

def support : Prop :=
  ∀ (M : Manifold) (g : ℝ → RiemannianMetric M) (T t₀ : ℝ) (p : M),
    Closed M → IsFlow g (Set.Ico 0 T) →
    ∀ (t : ℝ) (x : M), RegularDomain T t₀ p t x →
    ∃ (J : Set ℝ) (U : Set M) (C : ℝ), IsOpen J ∧ t ∈ J ∧ IsOpen U ∧ x ∈ U ∧ 0 < C ∧
    ∀ u ∈ J, ∀ y ∈ U, RegularDomain T t₀ p u y →
    ∀ γ, Admissible g t₀ p u y γ → action g t₀ u γ = leastAction g t₀ p u y →
    let τ := backwardTime t₀ u
    let I := Set.Icc 0 τ
    ∃ f : M → ℝ, ScalarOn M U f ∧ f y = ordinary g t₀ p u y ∧
      (∀ z ∈ U, ordinary g t₀ p u z ≤ f z) ∧
      (∀ z ∈ U, ∀ v : Tangent M z, |hess (g u) f z v v| ≤ C * (g u).g z v v) ∧
      gradient (g u) f (γ τ) = velocity γ I τ ∧ TraceFormula g t₀ u γ f ∧
      2 * laplacian (g u) f y ≤ speedSq (g u) γ I τ - scalar (g u) y +
        (M.dim - ordinary g t₀ p u y) / τ

end Specs.IndexGeometry.GEO12.LengthTrace
