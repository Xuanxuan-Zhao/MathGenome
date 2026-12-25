import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_ResolutionDefs
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_MonomialCount
import Mathlib.RingTheory.PowerSeries.WellKnown

namespace Specs.JointGeometry.GEO02.FreeSeries

open ModuleDefs ResolutionDefs

/-- The degree-`d` coefficient of `t^a P(t)`, allowing an integer shift. -/
noncomputable def shiftedCoeff (P : PowerSeries ℤ) (a d : ℤ) : ℤ :=
  if a ≤ d then P.coeff (d - a).toNat else 0

/-- The power series expansion of `1 / (1 - t)^n` over the integers. -/
noncomputable def polynomialRingSeries (n : ℕ) : PowerSeries ℤ :=
  (PowerSeries.invOneSubPow ℤ n).val

def shiftedCoeffType := PowerSeries ℤ → ℤ → ℤ → ℤ

def polynomialRingSeriesType := ℕ → PowerSeries ℤ

def polynomialRingSeries_eq_geometric_powType : Prop :=
  ∀ n : ℕ, polynomialRingSeries n = (PowerSeries.mk (1 : ℕ → ℤ)) ^ n

def polynomialRingSeries_coeffType : Prop :=
  ∀ (n m : ℕ), (polynomialRingSeries n).coeff m = (Nat.choose (n + m - 1) m : ℤ)

def finite_monomialMultiplesType : Prop :=
  ∀ {n r : ℕ} (shifts : Fin r → ℤ) (u : Term n r) (d : ℤ),
    Finite {v : Term n r // divides u v ∧ termDegree shifts v = d}

def monomialMultipleCount_eqType : Prop :=
  ∀ {n r : ℕ} (shifts : Fin r → ℤ) (u : Term n r) (d : ℤ),
    (Nat.card {v : Term n r // divides u v ∧ termDegree shifts v = d} : ℤ) =
      shiftedCoeff (polynomialRingSeries n) (termDegree shifts u) d

def freeHilbertSeries_eqType : Prop :=
  ∀ (k : Type*) [Field k] (n : ℕ) {r : ℕ} (shifts : Fin r → ℤ) (d : ℤ),
    freeHilbertSeries k n shifts d =
      ∑ i, shiftedCoeff (polynomialRingSeries n) (shifts i) d

end Specs.JointGeometry.GEO02.FreeSeries
