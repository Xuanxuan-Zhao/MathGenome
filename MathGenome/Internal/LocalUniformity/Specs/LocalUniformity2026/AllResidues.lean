import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.DenseBoxes

open Filter

namespace LocalUniformity.AllResiduesSpec

/-- The global controlled degree depends only on the degree of the residue tests.
The exponents in the test bound and the correlation bound are uniform along the
local scale and can be increased together. -/
def allResiduesStatement.{w,u,v} : Prop :=
  ∀ d₀ : ℕ, ∃ D : ℕ,
    ∀ {ι : Type w} (l : Filter ι) (t h P X : ι → ℝ) (N : ι → ℕ)
      (primes : ι → Finset ℕ) (ν : ι → ℕ → ℝ) (J j : ℕ)
      (f : ι → IntegerSequence) (B : ι → ℕ → IntegerSequence),
      DenseBoxesSpec.hypotheses.{w,u,v} l t h P X N primes ν d₀ J j f B →
      ∃ C : ℝ, 0 < C ∧ ∀ᶠ i in l, ∃ G : IntegerSequence,
        ControlledSpec.IsTestAt.{0,0} D (t i) C G ∧
        (Real.exp (t i ^ C))⁻¹ ≤
          ‖finiteAverage (DenseBoxesSpec.sample (N i)).integers
            (fun n => f i n * conjugate (G n))‖

end LocalUniformity.AllResiduesSpec
