import MathGenome.Internal.HarmonicAnalysis02.Specs.FourierAN06.Testing.FormData
import MathGenome.Internal.HarmonicAnalysis02.Specs.FourierAN06.Testing.CubeBMO

/-! # Necessity in the David–Journé criterion -/

open MeasureTheory
open scoped ENNReal InnerProductSpace

namespace Specs.FourierAN06.Testing

open Specs.AN06.Fourier (L2)
open Specs.AN06.SingularIntegrals (OffSupport Operator)

noncomputable section

/-- View a smooth compactly supported test as a Lebesgue (L^2) class. -/
def testToL2 {d : ℕ} (f : Test d) : L2 d :=
  (f.continuous.memLp_of_hasCompactSupport f.hasCompactSupport).toLp f

/-- A bounded operator realizes a form when it agrees on all pairs of tests.
Mathlib's inner product is linear in its second entry. -/
def IsL2Realization {d : ℕ} (T : TestForm d) (S : Operator d) : Prop :=
  ∀ f g : Test d, T f g = ⟪testToL2 g, S (testToL2 f)⟫_ℂ

def IsL2RealizationType : Type := ∀ {d : ℕ}, TestForm d → Operator d → Prop

/-- The original form kernel represents the realization outside each compact
almost-everywhere support of an (L^2) input. -/
def offSupportOfL2RealizationType : Prop :=
  ∀ {d : ℕ} (T : StandardKernelForm d) (S : Operator d),
    IsL2Realization T.toTestForm S → OffSupport S T.kernel

/-- A bounded realization implies the weak boundedness test. -/
def weakBoundednessOfL2RealizationType : Prop :=
  ∀ {d : ℕ} (T : TestForm d) (S : Operator d),
    IsL2Realization T S → WeakBoundedness T

/-- Both constant-test actions of a realized standard form are represented by
locally integrable functions with finite cube BMO seminorm. -/
def bmoOfL2RealizationType : Prop :=
  ∀ {d : ℕ} (T : StandardKernelForm d) (S : Operator d),
    IsL2Realization T.toTestForm S →
      (∃ b : Euclidean d → ℂ, RepresentsConstantTest T.toTestForm b ∧
        cubeBMOENormValue b < ∞) ∧
      (∃ c : Euclidean d → ℂ, RepresentsConstantTest T.toTestForm.adjoint c ∧
        cubeBMOENormValue c < ∞)

end

end Specs.FourierAN06.Testing
