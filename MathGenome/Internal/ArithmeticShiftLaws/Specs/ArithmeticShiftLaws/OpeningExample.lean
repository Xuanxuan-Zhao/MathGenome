import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.GaussianLaw

open Filter
open scoped Topology

namespace ArithmeticShiftLaws.OpeningExampleSpec

open GaussianLawSpec

/-- The three observations at a common uniform integer through the cutoff converge
to the law obtained from the independent Gaussian draws at positions (0) and (1/2),
with the draw at (0) reused in the second coordinate on the even residue class. -/
def convergenceStatement : Prop :=
  Tendsto (fun j : ℕ => openingGaussianLaw ⟨j + 1, Nat.succ_pos j⟩)
    atTop (𝓝 openingGaussianTarget)

/-- The same limit holds along every sequence of positive cutoffs tending to infinity. -/
def convergenceAlongStatement : Prop :=
  ∀ (N : ℕ → ℕ+), Tendsto (fun j => (N j).val) atTop atTop →
    Tendsto (fun j => openingGaussianLaw (N j)) atTop (𝓝 openingGaussianTarget)

end ArithmeticShiftLaws.OpeningExampleSpec
