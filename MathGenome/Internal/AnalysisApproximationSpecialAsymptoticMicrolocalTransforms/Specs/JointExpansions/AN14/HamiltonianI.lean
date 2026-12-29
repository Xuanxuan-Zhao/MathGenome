import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic

namespace Specs.JointExpansions.AN14

def hamiltonianIType := ℂ → ℂ → ℂ → ℂ

noncomputable def hamiltonianI (t q p : ℂ) : ℂ :=
  p ^ 2 / 2 - 2 * q ^ 3 - t * q

def hasDerivAt_hamiltonianIType : Prop :=
  ∀ {q p : ℂ → ℂ} {t : ℂ}, HasDerivAt q (p t) t →
    HasDerivAt p (6 * q t ^ 2 + t) t →
    HasDerivAt (fun s => hamiltonianI s (q s) (p s)) (-q t) t

end Specs.JointExpansions.AN14
