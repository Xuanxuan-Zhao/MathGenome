import MathGenome.Internal.HarmonicAnalysis01.AN06.SingularIntegrals.ConvolutionData
import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.SingularIntegrals.Kernels

/-!
# Standard kernels and radial truncations

The shared data for two-variable Calderón–Zygmund operators and their
convolution specializations.
-/

open MeasureTheory Set
open scoped ENNReal NNReal

namespace AN06.SingularIntegrals

open AN06.Fourier (Euclidean)

noncomputable section

abbrev Kernel (d : ℕ) := Specs.AN06.SingularIntegrals.Kernel d

abbrev KernelMeasurable {d : ℕ} (K : Kernel d) : Prop :=
  Specs.AN06.SingularIntegrals.KernelMeasurable K

abbrev zeroDiagonal {d : ℕ} (K : Kernel d) : Kernel d :=
  Specs.AN06.SingularIntegrals.zeroDiagonal K

abbrev OffSupport {d : ℕ} (T : Operator d) (K : Kernel d) : Prop :=
  Specs.AN06.SingularIntegrals.OffSupport T K

abbrev KernelSize {d : ℕ} (K : Kernel d) (A : ℝ≥0) : Prop :=
  Specs.AN06.SingularIntegrals.KernelSize K A

abbrev KernelFirstRegularity {d : ℕ} (K : Kernel d) (α : ℝ) (A : ℝ≥0) : Prop :=
  Specs.AN06.SingularIntegrals.KernelFirstRegularity K α A

abbrev KernelSecondRegularity {d : ℕ} (K : Kernel d) (α : ℝ) (A : ℝ≥0) : Prop :=
  Specs.AN06.SingularIntegrals.KernelSecondRegularity K α A

abbrev StandardKernel {d : ℕ} (T : Operator d) (K : Kernel d) (α : ℝ) (A : ℝ≥0) : Prop :=
  Specs.AN06.SingularIntegrals.StandardKernel T K α A

abbrev radialTruncation {d : ℕ} (K : Kernel d) (f : Euclidean d → ℂ) (ε : ℝ)
    (x : Euclidean d) : ℂ :=
  Specs.AN06.SingularIntegrals.radialTruncation K f ε x

abbrev maximalTruncation {d : ℕ} (K : Kernel d) (f : Euclidean d → ℂ)
    (x : Euclidean d) : ℝ≥0∞ :=
  Specs.AN06.SingularIntegrals.maximalTruncation K f x

abbrev convolutionKernel {d : ℕ} (k : Euclidean d → ℂ) : Kernel d :=
  Specs.AN06.SingularIntegrals.convolutionKernel k

/-- A kernel is jointly measurable off the diagonal exactly when its
zero-diagonal version is jointly measurable on the entire product. -/
theorem kernelMeasurable_iff {d : ℕ} (K : Kernel d) :
    KernelMeasurable K ↔ Measurable (Function.uncurry (zeroDiagonal K)) := by
  let s : Set (Euclidean d × Euclidean d) := {z | z.1 ≠ z.2}
  have hs : MeasurableSet s := (isOpen_ne_fun continuous_fst continuous_snd).measurableSet
  have hoff :
      s.domRestrict (Function.uncurry (zeroDiagonal K)) = fun z => K z.val.1 z.val.2 := by
    funext z
    exact ite_eq_right z.property
  have hdiag :
      sᶜ.domRestrict (Function.uncurry (zeroDiagonal K)) = fun _ => (0 : ℂ) := by
    funext z
    have hz : z.val.1 = z.val.2 := not_not.mp z.property
    exact ite_eq_left hz
  constructor
  · intro h
    exact measurable_of_restrict_of_restrict_compl hs (hoff.symm ▸ h)
      (hdiag.symm ▸ measurable_const)
  · intro h
    have hr := s.measurable_restrict_apply h
    rw [hoff] at hr
    exact hr

/-- An off-support formula depends only on the off-diagonal kernel values. -/
theorem offSupport_congr {d : ℕ} (T : Operator d) {K L : Kernel d}
    (hKL : ∀ x y, x ≠ y → K x y = L x y) :
    OffSupport T K ↔ OffSupport T L := by
  have transfer (K L : Kernel d) (hKL : ∀ x y, x ≠ y → K x y = L x y)
      (h : OffSupport T K) : OffSupport T L := by
    intro f h2 S hS hzero
    filter_upwards [h f h2 S hS hzero] with x hx hxS
    rw [hx hxS]
    apply integral_congr_ae
    filter_upwards [hzero] with y hy
    by_cases hxy : x = y
    · subst y
      simp [hy hxS]
    · rw [hKL x y hxy]
  exact ⟨transfer K L hKL, transfer L K (fun x y hxy => (hKL x y hxy).symm)⟩

/-- Every positive-radius cutoff excludes the diagonal. -/
theorem radialTruncation_congr {d : ℕ} {K L : Kernel d}
    (hKL : ∀ x y, x ≠ y → K x y = L x y) (f : Euclidean d → ℂ) (ε : ℝ) (hε : 0 < ε)
    (x : Euclidean d) : radialTruncation K f ε x = radialTruncation L f ε x := by
  apply setIntegral_congr_fun (measurableSet_lt measurable_const
    ((continuous_const.sub continuous_id).norm.measurable))
  intro y hy
  have hxy : x ≠ y := sub_ne_zero.mp (norm_pos_iff.mp (hε.trans hy))
  exact congrArg (fun z : ℂ => z * f y) (hKL x y hxy)

/-- The maximal truncation also depends only on the off-diagonal values. -/
theorem maximalTruncation_congr {d : ℕ} {K L : Kernel d}
    (hKL : ∀ x y, x ≠ y → K x y = L x y) (f : Euclidean d → ℂ) (x : Euclidean d) :
    maximalTruncation K f x = maximalTruncation L f x := by
  refine iSup_congr fun ε => iSup_congr fun hε => ?_
  exact congrArg (fun z : ℂ => ‖z‖ₑ) (radialTruncation_congr hKL f ε hε x)

end

end AN06.SingularIntegrals
