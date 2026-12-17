import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.Lattice
import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.LatticeKernel

open MeasureTheory

namespace ComplexShiftLimits

noncomputable section

abbrev torusKernelHaar := @LatticeKernelSpec.torusKernelHaar
abbrev IsMeasurableTorusSection := @LatticeKernelSpec.IsMeasurableTorusSection
abbrev torusSection := @LatticeKernelSpec.torusSection
abbrev torusFibreKernelWithSection := @LatticeKernelSpec.torusFibreKernelWithSection
abbrev torusLiftKernelWithSection := @LatticeKernelSpec.torusLiftKernelWithSection
abbrev torusFibreKernel := @LatticeKernelSpec.torusFibreKernel
abbrev torusLiftKernel := @LatticeKernelSpec.torusLiftKernel
abbrev torusLiftLaw := @LatticeKernelSpec.torusLiftLaw

variable {s m : ℕ} {Λ : Submodule ℤ (ExponentVector s)}
variable (b : Module.Basis (Fin m) ℤ Λ)

@[fun_prop]
theorem measurable_torusSection : Measurable (torusSection b) :=
  LatticeKernelSpec.measurable_torusSection b

theorem torusSection_isSection (h : ∃ σ, IsMeasurableTorusSection b σ) :
    IsMeasurableTorusSection b (torusSection b) := by
  unfold torusSection LatticeKernelSpec.torusSection
  rw [dite_eq_left h]
  exact Classical.choose_spec h

theorem torusFibreKernelWithSection_apply (σ : Torus m → Torus s)
    (hσ : Measurable σ) (y : Torus m) :
    torusFibreKernelWithSection b σ hσ y =
      (torusKernelHaar b : Measure (torusKernel b)).map
        (fun e : torusKernel b => σ y * (e : Torus s)) :=
  rfl

theorem torusLiftKernelWithSection_apply (σ : Torus m → Torus s)
    (hσ : Measurable σ) (W : ShiftSpec.Path (Torus m)) :
    torusLiftKernelWithSection b σ hσ W =
      (ShiftLimits.ProcessSpec.iid (torusKernelHaar b) :
        Measure (ShiftSpec.Path (torusKernel b))).map
        (fun (e : ShiftSpec.Path (torusKernel b)) h => σ (W h) * (e h : Torus s)) :=
  rfl

end

end ComplexShiftLimits
