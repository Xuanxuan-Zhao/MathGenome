import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.FDeriv.Prod

noncomputable section
namespace JointAnalysis.AN08.SmoothMaximum

variable {m : ℕ}

def partition (β : ℝ) (z : Fin m → ℝ) : ℝ := ∑ i, Real.exp (β * z i)

def phi (β : ℝ) (z : Fin m → ℝ) : ℝ := Real.log (partition β z) / β

def weight (β : ℝ) (z : Fin m → ℝ) (i : Fin m) : ℝ :=
  Real.exp (β * z i) / partition β z

def entry (β : ℝ) (z : Fin m → ℝ) (i j : Fin m) : ℝ :=
  β * ((if i = j then weight β z i else 0) - weight β z i * weight β z j)

def row (a : Fin m → ℝ) : (Fin m → ℝ) →L[ℝ] ℝ :=
  ∑ i, a i • ContinuousLinearMap.proj i

namespace Specs

def approximation : Prop :=
  ∀ {m : ℕ} [NeZero m] {β : ℝ}, 0 < β → ∀ z : Fin m → ℝ,
    let M := Finset.univ.sup' Finset.univ_nonempty z
    M ≤ phi β z ∧ phi β z ≤ M + Real.log m / β

def derivatives : Prop :=
  ∀ {m : ℕ} [NeZero m] {β : ℝ}, 0 < β → ∀ z : Fin m → ℝ,
    HasFDerivAt (phi β) (row (weight β z)) z ∧
    (∑ i, weight β z i) = 1 ∧
    ∀ i, (0 < weight β z i ∧ weight β z i ≤ 1) ∧
      HasFDerivAt (fun x => weight β x i) (row (entry β z i)) z ∧
      ∀ j, |entry β z i j| ≤ β

end Specs
end JointAnalysis.AN08.SmoothMaximum
