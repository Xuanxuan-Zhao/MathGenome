import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN13.Periodic

noncomputable section

namespace JointExpansions.AN13.Periodic

abbrev Circle := P102.Periodic.Circle (2 * Real.pi)
abbrev haar := P102.Periodic.haar (2 * Real.pi)
abbrev mode := P102.Periodic.mode (2 * Real.pi)
abbrev frequencies := P102.Periodic.frequencies
abbrev coefficient := P102.Periodic.coefficient (2 * Real.pi)
abbrev dirichletKernel := P102.Periodic.dirichletKernel (2 * Real.pi)
abbrev partialSum := P102.Periodic.partialSum (2 * Real.pi)
abbrev convolution := P102.Periodic.convolution (2 * Real.pi)

abbrev cosMode := Specs.JointExpansions.AN13.Periodic.cosMode
abbrev sinMode := Specs.JointExpansions.AN13.Periodic.sinMode

def realTrigDegree (n : ℕ) : Submodule ℝ C(Circle, ℝ) :=
  Submodule.span ℝ (insert 1 ((cosMode '' Set.Icc 1 n) ∪ (sinMode '' Set.Icc 1 n)))

def complexTrigDegree (n : ℕ) : Submodule ℂ C(Circle, ℂ) :=
  Submodule.span ℂ (mode '' Set.Icc (-(n : ℤ)) (n : ℤ))

/-- Angular representatives cancel the period factor in the general Fourier mode. -/
theorem mode_coe (k : ℤ) (t : ℝ) :
    mode k (t : Circle) = Complex.exp (Complex.I * k * t) := by
  rw [mode, P102.Periodic.mode_formula, Complex.ofReal_mul, Complex.ofReal_ofNat]
  have h : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  congr 1
  field_simp

end JointExpansions.AN13.Periodic
