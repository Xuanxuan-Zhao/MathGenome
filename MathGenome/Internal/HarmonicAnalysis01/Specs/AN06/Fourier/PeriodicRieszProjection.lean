import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.Fourier.DirichletSums
import MathGenome.Internal.FourierSobolev.Specs.P102.U2.CZLp

/-! Periodic conjugation, Riesz projections, and symmetric Fourier sums, AN06-C01-06. -/

noncomputable section

open Filter MeasureTheory
open scoped NNReal Topology

namespace AN06.Fourier.PeriodicRieszProjectionSpec

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

abbrev Circle := AddCircle (1 : ℝ)
abbrev haar : Measure Circle := AddCircle.haarAddCircle
abbrev Exponent := P102.U2.CZLpData.Exponent
abbrev Space (p : Exponent) := Lp ℂ p.val haar
abbrev Operator (p : Exponent) := Space p →L[ℂ] Space p

abbrev toSpace (p : Exponent) : C(Circle, ℂ) →L[ℂ] Space p :=
  ContinuousMap.toLp p.val haar ℂ

open P102.Periodic.Expected (coefficient synthesis)

/-- The conjugate operator multiplies each finite Fourier mode by `-i sign(k)`. -/
def ConjugateOnPolynomials (p : Exponent) (H : Operator p) : Prop :=
  ∀ c : ℤ →₀ ℂ, H (toSpace p (synthesis 1 c)) =
    toSpace p (Finsupp.linearCombination ℂ (fun k : ℤ =>
      (-Complex.I * (k.sign : ℂ)) • (fourier k : C(Circle, ℂ))) c)

/-- The projection at threshold `m` keeps exactly the finite modes with `m ≤ k`. -/
def ProjectionOnPolynomials (p : Exponent) (m : ℤ) (P : Operator p) : Prop :=
  ∀ c : ℤ →₀ ℂ, P (toSpace p (synthesis 1 c)) =
    toSpace p (Finsupp.linearCombination ℂ (fun k : ℤ =>
      if m ≤ k then (fourier k : C(Circle, ℂ)) else 0) c)

/-- Bounded conjugation, uniformly bounded threshold projections, and strong convergence
of the ordinary symmetric partial sums for every input and every `1 < p < ∞`. -/
def RieszProjection : Prop :=
  ∀ p : Exponent,
    (∃ H : Operator p,
      ConjugateOnPolynomials p H ∧
      (∀ (f : Space p) (k : ℤ),
        coefficient 1 (H f) k = (-Complex.I * (k.sign : ℂ)) * coefficient 1 f k) ∧
      (∀ U : Operator p, ConjugateOnPolynomials p U → U = H)) ∧
    (∃ (P : ℤ → Operator p) (C : ℝ≥0),
      (∀ m, ‖P m‖ ≤ C) ∧
      (∀ m, ProjectionOnPolynomials p m (P m)) ∧
      (∀ (m : ℤ) (f : Space p) (k : ℤ),
        coefficient 1 (P m f) k = if m ≤ k then coefficient 1 f k else 0) ∧
      (∀ m, (P m).comp (P m) = P m) ∧
      (∀ (m : ℤ) (U : Operator p), ProjectionOnPolynomials p m U → U = P m)) ∧
    (∃ (S : ℕ → Operator p) (C : ℝ≥0),
      (∀ N, ‖S N‖ ≤ C) ∧
      (∀ (N : ℕ) (f : Space p),
        (S N f : Circle → ℂ) =ᵐ[haar] DirichletSumsSpec.partialSum N f) ∧
      (∀ f : Space p, Tendsto (fun N => S N f) atTop (𝓝 f)))

end AN06.Fourier.PeriodicRieszProjectionSpec
