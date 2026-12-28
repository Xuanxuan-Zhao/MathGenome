import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Tactic.FinCases

noncomputable section
namespace FourVolumeAnalysis.AN02.Curved

abbrev Plane := EuclideanSpace ℝ (Fin 2)
def X : Plane →L[ℝ] ℝ := EuclideanSpace.proj 0
def Y : Plane →L[ℝ] ℝ := EuclideanSpace.proj 1
def pt (x y : ℝ) : Plane := !₂[x,y]
def u (z : Plane) := Y z - (X z)^2
def G (z : Plane) := pt (u z) ((u z)^2)
def f (z : Plane) := Y z - (1/4 : ℝ) * (X z)^2
def multiplier (γ : ℝ) := X + γ • Y
def L (γ : ℝ) (z : Plane) := f z - multiplier γ (G z)
def diag (g : Plane → ℝ) (t : ℝ) :=
  fderiv ℝ (fderiv ℝ g) 0 (pt t 0) (pt t 0)

end FourVolumeAnalysis.AN02.Curved

open FourVolumeAnalysis.AN02.Curved
namespace Specs.FourVolumeAnalysis.AN02

def curvedLevel : Prop :=
  ContDiff ℝ 2 f ∧ ContDiff ℝ 2 G ∧
  (∀ z, Module.finrank ℝ (LinearMap.range (fderiv ℝ G z).toLinearMap) = 1) ∧
  (∀ z, G z = 0 ↔ Y z = (X z)^2) ∧
  (∀ v, fderiv ℝ G 0 v = 0 ↔ ∃ t, v = pt t 0) ∧
  (∀ l : Plane →L[ℝ] ℝ, fderiv ℝ f 0 = l.comp (fderiv ℝ G 0) ↔
    ∃ γ, l = multiplier γ) ∧
  Function.Injective multiplier ∧
  (∀ t, diag f t = -t^2 / 2 ∧ ∀ γ, diag (L γ) t = 3*t^2 / 2) ∧
  (∀ t : ℝ, t ≠ 0 → diag f t < 0 ∧ ∀ γ, 0 < diag (L γ) t) ∧
  (∀ x, f (pt x (x^2)) = 3*x^2 / 4) ∧
  G 0 = 0 ∧ (∀ z, G z = 0 → z ≠ 0 → f 0 < f z)

end Specs.FourVolumeAnalysis.AN02
