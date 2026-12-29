import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Ring

noncomputable section
open Polynomial
namespace JointExpansions.AN15.InnerLayer

def taylorCoeff (a : ℝ → ℝ) (k : ℕ) : ℝ :=
  iteratedDerivWithin k a (Set.Icc 0 1) 0 / k.factorial

def shift (c : ℝ) (P : ℝ[X]) : ℝ[X] := derivative P - C c * P

def inverse (c : ℝ) (Q : ℝ[X]) : ℝ[X] :=
  -∑ i ∈ Finset.range (Q.natDegree + 1),
    C ((c⁻¹) ^ (i+1)) * (derivative^[i] Q)

def primitive (d : ℝ) (R : ℝ[X]) : ℝ[X] :=
  C d + ∑ i ∈ Finset.range (R.natDegree + 1),
    C (R.coeff i / ((i : ℝ) + 1)) * X ^ (i+1)

def profile (c : ℝ) (P : ℝ[X]) (s : ℝ) : ℝ :=
  Real.exp (-c*s) * P.eval s

def forcingTerm (a b : ℝ → ℝ) (i : ℕ) (P : ℝ[X]) : ℝ[X] :=
  C (taylorCoeff a (i+1)) * X^(i+1) * shift (a 0) P +
  C (taylorCoeff b i) * X^i * P

def poly (a b : ℝ → ℝ) (d : ℕ → ℝ) (j : ℕ) : ℝ[X] :=
  primitive (d j) (inverse (a 0)
    (-∑ i : Fin j, forcingTerm a b i.val (poly a b d (j - (i.val+1)))))
termination_by j
decreasing_by omega

def inverseSpec : Prop :=
  ∀ c : ℝ, 0 < c → inverse c 0 = 0 ∧ ∀ Q : ℝ[X], shift c (inverse c Q) = Q

def layerSpec : Prop :=
  ∀ (a b : ℝ → ℝ) (d : ℕ → ℝ), 0 < a 0 →
    let U := fun j => profile (a 0) (poly a b d j)
    (∀ s, U 0 s = d 0 * Real.exp (-(a 0)*s)) ∧
    (∀ j, U j 0 = d j) ∧
    ∀ j s, deriv (deriv (U j)) s + a 0 * deriv (U j) s =
      -∑ i ∈ Finset.range j,
        (taylorCoeff a (i+1) * s^(i+1) * deriv (U (j-(i+1))) s +
         taylorCoeff b i * s^i * U (j-(i+1)) s)

end JointExpansions.AN15.InnerLayer
