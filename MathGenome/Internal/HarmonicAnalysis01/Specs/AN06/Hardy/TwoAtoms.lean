import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.Hardy.AtomicData

/-! The two-atom assertions of AN06-C06-01. -/

open MeasureTheory

namespace Specs.AN06.Hardy

/-- The homogeneous Hardy bound for mean-zero functions supported in a ball. -/
def ballSupportedL2BoundType : Prop :=
  ∀ (d : ℕ), 0 < d → ∃ C : ℝ, 0 < C ∧
    ∀ (f : Fourier.L2 d) (c : Fourier.Euclidean d) (r : ℝ), 0 < r →
      (∀ᵐ x ∂volume, x ∉ Metric.ball c r → f x = 0) →
      (∫ x, f x) = 0 →
      ∃ h : H1 d, (embedding d h : Fourier.Euclidean d → ℂ) =ᵐ[volume] f ∧
        ‖h‖ ≤ C * ((volume.real (Metric.ball c r)) ^ (1 / 2 : ℝ) * ‖f‖)

/-- The Hardy norm of a normalized two-atom is bounded independently of its ball. -/
def twoAtomHardyBoundType : Prop :=
  ∀ (d : ℕ), 0 < d → ∃ C : ℝ, 0 < C ∧
    ∀ a : TwoAtom d, ∃ h : H1 d, embedding d h = a.val ∧ ‖h‖ ≤ C

/-- Summable coefficients on two-atoms give a convergent Lebesgue L¹ series. -/
def twoAtomicSynthesisType : Prop :=
  ∀ (d : ℕ), 0 < d → ∀ (a : ℕ → TwoAtom d) (coeff : ℕ → ℂ),
    Summable (fun j => ‖coeff j‖) →
    ∃ f : L1 d, HasSum (fun j => coeff j • (a j).val) f ∧ ‖f‖ ≤ ∑' j, ‖coeff j‖

/-- The two-atomic range is the original Hardy space, with equivalent norms. -/
def twoAtomicEquivalenceType : Prop :=
  ∀ (d : ℕ), 0 < d → ∃ C : ℝ, 0 < C ∧
    ∀ f : L1 d,
      ((∃ h : H1 d, embedding d h = f) ↔ HasTwoAtomicSeries f) ∧
      ∀ h : H1 d, embedding d h = f →
        twoAtomicNorm f ≤ ‖h‖ ∧ ‖h‖ ≤ C * twoAtomicNorm f

end Specs.AN06.Hardy
