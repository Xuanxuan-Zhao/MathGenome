import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.MPeriodic

noncomputable section

open UnitAddTorus

namespace Geo05.MFourierTestsSpec

open MPeriodicSpec

/-- The real and imaginary parts of every character are smooth periodic tests. -/
def SmoothFourierTests : Prop :=
  ∀ k : Fin 2 → ℤ,
    IsSmoothPeriodic (fun x => (mFourier k x).re) ∧
    IsSmoothPeriodic (fun x => (mFourier k x).im)

/-- The two real partial derivatives together give the coordinate derivative
of the complex character. -/
def FourierPartial : Prop :=
  ∀ (k : Fin 2 → ℤ) (i : Fin 2) (x : MTorusSpec.T),
    ((periodicPartial (fun t => (mFourier k t).re) i x : ℝ) : ℂ) +
      ((periodicPartial (fun t => (mFourier k t).im) i x : ℝ) : ℂ) * Complex.I =
      (2 * (Real.pi : ℂ) * Complex.I * (k i : ℂ)) * mFourier k x

/-- Weak differentiation acts on the Fourier coefficient by the coordinate multiplier. -/
def GradientFourierCoeff : Prop :=
  ∀ (f : TorusL2) (G : TorusVectorL2), HasDistributionalGradient f G →
    ∀ (k : Fin 2 → ℤ) (i : Fin 2),
      mFourierCoeff (fun x => (WithLp.ofLp (G x) i : ℂ)) k =
        (2 * (Real.pi : ℂ) * Complex.I * (k i : ℂ)) *
          mFourierCoeff (fun x => (f x : ℂ)) k

/-- A real square-integrable function has at most one distributional gradient
as a square-integrable vector field. -/
def GradientUnique : Prop :=
  ∀ (f : TorusL2) (G H : TorusVectorL2),
    HasDistributionalGradient f G → HasDistributionalGradient f H → G = H

end Geo05.MFourierTestsSpec
