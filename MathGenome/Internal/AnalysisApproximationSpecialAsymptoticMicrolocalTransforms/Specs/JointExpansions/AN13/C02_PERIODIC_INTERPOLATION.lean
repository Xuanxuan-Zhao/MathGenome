import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN13.Periodic
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN13.ProjectionBound

noncomputable section
namespace Specs.JointExpansions.AN13.Periodic.Odd

def node (n : ℕ) (j : Fin (2*n+1)) : Circle :=
  ((2 * Real.pi * j.val / ↑(2*n+1 : ℕ) : ℝ) : Circle)

def weight (n : ℕ) (j : Fin (2*n+1)) (x : Circle) : ℝ :=
  (dirichletKernel n (x - node n j)).re / ↑(2*n+1 : ℕ)

def lebesgue (n : ℕ) (x : Circle) : ℝ :=
  (∑ j : Fin (2*n+1), ‖dirichletKernel n (x - node n j)‖) / ↑(2*n+1 : ℕ)

def interpolates (K : Type) [RCLike K] (n : ℕ) (V : Submodule K C(Circle,K))
    (L B : ℝ) : Prop :=
  ∃ P : C(Circle,K) →L[K] C(Circle,K), ‖P‖ = L ∧ LinearMap.IsProj V P ∧
    ∀ f : C(Circle,K),
      (∀ x, P f x = ∑ j, (weight n j x : K) * f (node n j)) ∧
      (∀ j, P f (node n j) = f (node n j)) ∧
      (∀ g ∈ V, (∀ j, g (node n j) = f (node n j)) → g = P f) ∧
      ‖f - P f‖ ≤ B * Metric.infDist f (V : Set C(Circle,K))

def periodicInterpolation : Prop :=
  ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ n : ℕ,
    Function.Injective (node n) ∧
    (∀ j x, (weight n j x : ℂ) = dirichletKernel n (x - node n j) / ↑(2*n+1 : ℕ)) ∧
    (∀ i j, dirichletKernel n (node n i - node n j) =
      if i = j then ↑(2*n+1 : ℕ) else (0 : ℂ)) ∧
    ∃ L : ℝ, IsGreatest (Set.range (lebesgue n)) L ∧
      c * (1 + Real.log (n+1)) ≤ L ∧ L ≤ C * (1 + Real.log (n+1)) ∧
      interpolates ℝ n (realTrigDegree n) L ((1+C)*(1+Real.log (n+1))) ∧
      interpolates ℂ n (complexTrigDegree n) L ((1+C)*(1+Real.log (n+1)))

end Specs.JointExpansions.AN13.Periodic.Odd
