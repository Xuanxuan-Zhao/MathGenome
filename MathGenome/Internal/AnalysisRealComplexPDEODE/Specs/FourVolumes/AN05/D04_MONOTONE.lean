import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.WeightedConvergence

open TopologicalSpace
namespace FourVolumes.AN05.Expected

def decreasingContinuity : Prop := weightedConvergence

def productSymmetry : Prop :=
  ∀ {n : ℕ}, 1 ≤ n → ∀ {Ω : Opens (Cn n)} {p : ℕ} {T : Current Ω},
    PositiveCurrent p T → ClosedCurrent T →
    ∀ (us vs : List (Cn n → ℝ)), p + us.length ≤ n →
    (∀ u ∈ us, BoundedPSH Ω u) → us.Perm vs →
    ∀ S R, RecursiveProduct T us S → RecursiveProduct T vs R →
    S = R ∧ ∀ w, BoundedPSH Ω w → ∀ M N,
      PotentialProduct w S M → PotentialProduct w R N → M = N

/-- Both additivity and nonnegative homogeneity, including zero coefficients.
The lists on either side of the variable slot may be empty. -/
def productLinear : Prop :=
  ∀ {n : ℕ}, 1 ≤ n → ∀ {Ω : Opens (Cn n)} {p : ℕ} {T : Current Ω},
    PositiveCurrent p T → ClosedCurrent T →
    ∀ (xs ys : List (Cn n → ℝ)) (u v : Cn n → ℝ) (a b : ℝ),
    p + xs.length + 1 + ys.length ≤ n →
    (∀ f ∈ xs ++ ys, BoundedPSH Ω f) →
    BoundedPSH Ω u → BoundedPSH Ω v → 0 ≤ a → 0 ≤ b →
    let g := fun z => a * u z + b * v z
    BoundedPSH Ω g ∧
    ∀ S R Q, RecursiveProduct T (xs ++ u :: ys) S →
      RecursiveProduct T (xs ++ v :: ys) R →
      RecursiveProduct T (xs ++ g :: ys) Q →
      Q = a • S + b • R ∧ ∀ w, BoundedPSH Ω w → ∀ M N L,
        PotentialProduct w S M → PotentialProduct w R N → PotentialProduct w Q L →
        L = a • M + b • N

end FourVolumes.AN05.Expected
