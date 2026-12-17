import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Distributions.Poisson.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Prod

open Filter MeasureTheory ProbabilityTheory
open scoped Topology RealInnerProductSpace BigOperators NNReal

namespace ArithmeticShiftLaws

/-- Real embedding of a finite vector of real observations and natural counts. -/
noncomputable def countVectorEmbedding {ι κ : Type*} [Fintype ι] [Fintype κ]
    (x : (ι → ℝ) × (κ → ℕ)) : EuclideanSpace ℝ (ι ⊕ κ) :=
  WithLp.toLp 2 (Sum.elim x.1 (fun j => (x.2 j : ℝ)))

/-- The joint law of independent standard normals and independent Poisson counts. -/
noncomputable def gaussianPoissonTarget (ι κ : Type*) [Fintype ι] [Fintype κ] (θ : ℝ≥0) :
    ProbabilityMeasure ((ι → ℝ) × (κ → ℕ)) :=
  ⟨(Measure.pi (fun _ : ι => gaussianReal 0 1)).prod
    (Measure.pi (fun _ : κ => poissonMeasure θ)), inferInstance⟩

namespace MomentLimitSpec

def mixedExponentialIntegrability : Prop :=
  ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (θ : ℝ≥0)
    (a : EuclideanSpace ℝ (ι ⊕ κ)) (t : ℝ),
    Integrable (fun x => Real.exp (t * |⟪a, countVectorEmbedding x⟫|))
      (gaussianPoissonTarget ι κ θ : Measure _)

def mixedEvenRemainder : Prop :=
  ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (θ : ℝ≥0)
    (a : EuclideanSpace ℝ (ι ⊕ κ)) (t : ℝ),
    Tendsto (fun r : ℕ => |t| ^ (2 * r) *
      (∫ x, ⟪a, countVectorEmbedding x⟫ ^ (2 * r)
        ∂(gaussianPoissonTarget ι κ θ : Measure _)) / ((2 * r).factorial : ℝ))
      atTop (𝓝 0)

def gaussianRemainder : Prop :=
  ∀ (v : ℝ≥0) (t : ℝ) (r : ℕ),
    ‖charFun (gaussianReal 0 v) t -
      ∑ k ∈ Finset.range (2 * r),
        (((t : ℂ) * Complex.I) ^ k / (k.factorial : ℂ)) *
          ((∫ x : ℝ, x ^ k ∂gaussianReal 0 v) : ℂ)‖
      ≤ (t ^ 2 * (v : ℝ) / 2) ^ r / (r.factorial : ℝ)

/-- Weak convergence under all scalar projection moment limits. The original count
coordinates retain their natural-number topology, including in the limiting law.
Empty families give the Gaussian-only or Poisson-only case. -/
def gaussianPoissonMomentLimit : Prop :=
  ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (θ : ℝ≥0)
    (μ : ℕ → ProbabilityMeasure ((ι → ℝ) × (κ → ℕ))),
    (∀ n (a : EuclideanSpace ℝ (ι ⊕ κ)) (k : ℕ),
      Integrable (fun x => ⟪a, countVectorEmbedding x⟫ ^ k) (μ n : Measure _)) →
    (∀ (a : EuclideanSpace ℝ (ι ⊕ κ)) (k : ℕ),
      Tendsto (fun n => ∫ x, ⟪a, countVectorEmbedding x⟫ ^ k ∂(μ n : Measure _)) atTop
        (𝓝 (∫ x, ⟪a, countVectorEmbedding x⟫ ^ k
          ∂(gaussianPoissonTarget ι κ θ : Measure _)))) →
    Tendsto μ atTop (𝓝 (gaussianPoissonTarget ι κ θ))

end MomentLimitSpec
end ArithmeticShiftLaws
