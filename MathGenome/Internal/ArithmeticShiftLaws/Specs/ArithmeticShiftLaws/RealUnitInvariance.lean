import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.PartialDilations
import Mathlib.Analysis.Normed.Module.Basic

open MeasureTheory Set

namespace ArithmeticShiftLaws.RealUnitInvarianceSpec

open ResidueSpecs PartialDilationsSpec

/-- The unit action on residues and the positive dilation of the real coordinate. -/
noncomputable def unitDilation (a : profiniteIntValueˣ) (r : ℝ) (x : Space) : Space :=
  ((a : profiniteIntValue) * x.1, r * x.2)

/-- Equation (reals) for bounded scalar observables on the residue-position space. -/
def realUnitInvarianceStatement : Prop :=
  ∀ (f : Space → ℝ), Measurable f →
    (∃ M : ℝ, ∀ x : Space, x.2 ∈ Ioo (0 : ℝ) 1 → ‖f x‖ ≤ M) →
    (∀ (c d : ℕ) [NeZero c] [NeZero d], c.Coprime d →
      f =ᵐ[ambientMeasure.restrict (domain c d 1)] f ∘ dilation c d) →
    ∀ (a : profiniteIntValueˣ) (r : ℝ), 0 < r →
      f =ᵐ[ambientMeasure.restrict (univ ×ˢ Ioo (0 : ℝ) (min 1 r⁻¹))]
        f ∘ unitDilation a r

end ArithmeticShiftLaws.RealUnitInvarianceSpec
