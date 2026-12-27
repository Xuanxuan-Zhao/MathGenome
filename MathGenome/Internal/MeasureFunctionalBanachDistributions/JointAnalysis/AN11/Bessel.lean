import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN11.Schwartz
import MathGenome.Internal.HarmonicAnalysis01.AN06.FunctionSpaces.BesselData
import MathGenome.Internal.FourierSobolev.Specs.P102.U2.CZLp

noncomputable section
open MeasureTheory
open P102.Specs.U3 (Euclidean)
open P102.U2.CZLpData (Exponent)
open AN06.Fourier.Tempered

namespace JointAnalysis.AN11.Bessel

variable {d : ℕ}

/-- The potential of AN11-C04-11 and AN11-C06-06 on the weak tempered dual. -/
abbrev J (s : ℝ) : Schwartz.WeakDual d →L[ℂ] Schwartz.WeakDual d :=
  AN06.FunctionSpaces.besselPotential s

theorem fourier_J (s : ℝ) (u : Schwartz.WeakDual d) :
    Schwartz.weakFourier d (J s u) =
      multiply (AN06.FunctionSpaces.besselSymbol s) (Schwartz.weakFourier d u) := by
  change fourier d (multiplier (AN06.FunctionSpaces.besselSymbol s) u) =
    multiply _ (fourier d u)
  rw [multiplier_apply, ContinuousLinearEquiv.apply_symm_apply]

/-- The exponent carries exactly the restrictions 1 < p < ∞. -/
def H (s : ℝ) (p : Exponent) : Set (Schwartz.WeakDual d) :=
  {u | HasLpRepresentative p.val (J s u)}

def normH (s : ℝ) (p : Exponent) (u : H (d := d) s p) : ℝ :=
  ‖Classical.choose u.property‖

/-- Every representative gives the same norm. -/
theorem normH_eq {s : ℝ} {p : Exponent} (u : H (d := d) s p)
    (f : Lp ℂ p.val (volume : Measure (Euclidean d)))
    (hf : regularLp f = J s u.val) : normH s p u = ‖f‖ := by
  have h : regularLp (Classical.choose u.property) = J s u.val :=
    Classical.choose_spec u.property
  exact congrArg (fun g => ‖g‖) (regularLp_injective (h.trans hf.symm))

end JointAnalysis.AN11.Bessel
