import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.SingularIntegrals.Kernels
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Adjoint of a two-variable kernel

The off-support identity and the exchange of the Hölder estimates in
AN-06, Theorem 2.4.
-/

open scoped NNReal

namespace Specs.AN06.SingularIntegrals

def adjointKernelType : Type := ∀ {d : ℕ}, Kernel d → Kernel d

/-- The kernel of the Hilbert adjoint, with its variables exchanged. -/
def adjointKernel : adjointKernelType := fun K x y => star (K y x)

def adjointKernelMeasurableType : Prop :=
  ∀ {d : ℕ} {K : Kernel d}, KernelMeasurable K → KernelMeasurable (adjointKernel K)

def adjointKernelSizeType : Prop :=
  ∀ {d : ℕ} {K : Kernel d} {A : ℝ≥0}, KernelSize K A → KernelSize (adjointKernel K) A

def adjointKernelFirstRegularityType : Prop :=
  ∀ {d : ℕ} {K : Kernel d} {α : ℝ} {A : ℝ≥0},
    KernelSecondRegularity K α A → KernelFirstRegularity (adjointKernel K) α A

def adjointKernelSecondRegularityType : Prop :=
  ∀ {d : ℕ} {K : Kernel d} {α : ℝ} {A : ℝ≥0},
    KernelFirstRegularity K α A → KernelSecondRegularity (adjointKernel K) α A

def adjointOffSupportType : Prop :=
  ∀ {d : ℕ} {T : Operator d} {K : Kernel d} {A : ℝ≥0},
    KernelMeasurable K → KernelSize K A → OffSupport T K →
    OffSupport (ContinuousLinearMap.adjoint T) (adjointKernel K)

def standardKernelAdjointType : Prop :=
  ∀ {d : ℕ} {T : Operator d} {K : Kernel d} {α : ℝ} {A : ℝ≥0},
    StandardKernel T K α A →
    StandardKernel (ContinuousLinearMap.adjoint T) (adjointKernel K) α A

end Specs.AN06.SingularIntegrals
