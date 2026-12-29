import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN14.EllipticData
import Mathlib.Analysis.Calculus.Deriv.Basic

noncomputable section
namespace Specs.JointExpansions.AN14.Jacobi
open Legendre Real

def am (m : ℝ) := Function.invFun (fun φ => F φ m)
def sn (m u : ℝ) := sin (am m u)
def cn (m u : ℝ) := cos (am m u)
def dn (m u : ℝ) := √(1 - m * sn m u ^ 2)

def realInversion : Prop :=
  ∀ (m : ℝ), 0 < m → m < 1 →
    Function.Bijective (fun φ => F φ m) ∧
    (∀ φ, am m (F φ m) = φ) ∧
    (∀ u, F (am m u) m = u) ∧
    (sn m 0 = 0 ∧ cn m 0 = 1 ∧ dn m 0 = 1) ∧
    (sn m (K m) = 1 ∧ cn m (K m) = 0 ∧ dn m (K m) = √(1 - m)) ∧
    ∀ u : ℝ,
      HasDerivAt (am m) (dn m u) u ∧
      sn m u ^ 2 + cn m u ^ 2 = 1 ∧
      dn m u ^ 2 + m * sn m u ^ 2 = 1 ∧
      HasDerivAt (sn m) (cn m u * dn m u) u ∧
      HasDerivAt (cn m) (-sn m u * dn m u) u ∧
      HasDerivAt (dn m) (-m * sn m u * cn m u) u ∧
      am m (u + 2 * K m) = am m u + π ∧
      sn m (u + 2 * K m) = -sn m u ∧
      cn m (u + 2 * K m) = -cn m u ∧
      dn m (u + 2 * K m) = dn m u

end Specs.JointExpansions.AN14.Jacobi
