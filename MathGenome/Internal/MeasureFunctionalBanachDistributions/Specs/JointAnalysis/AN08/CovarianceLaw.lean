import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN08.Gaussian

open MeasureTheory ProbabilityTheory
open scoped Matrix
namespace JointAnalysis.AN08.Specs
local notation "E" ι:arg => EuclideanSpace ℝ ι

def equalCovarianceLaw : Prop :=
  ∀ {ι κ σ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    [Fintype σ] [DecidableEq σ] (A : Matrix ι κ ℝ) (B : Matrix ι σ ℝ),
    A * Aᵀ = B * Bᵀ →
    (stdGaussian (E κ)).map (Matrix.toEuclideanLin A) =
      (stdGaussian (E σ)).map (Matrix.toEuclideanLin B)

def orthonormalRowsLaw : Prop :=
  ∀ {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (A : Matrix ι κ ℝ), A * Aᵀ = 1 →
    (stdGaussian (E κ)).map (Matrix.toEuclideanLin A) = stdGaussian (E ι)

end JointAnalysis.AN08.Specs
