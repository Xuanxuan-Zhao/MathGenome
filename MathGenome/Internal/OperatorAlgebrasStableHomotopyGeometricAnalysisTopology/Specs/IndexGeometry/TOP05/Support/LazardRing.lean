import Mathlib.RingTheory.MvPowerSeries.Substitution
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.Algebra.IsPrimePow

noncomputable section
namespace IndexGeometry.TOP05.Lazard
open MvPowerSeries

/-- The pair (r,s) labels the coefficient of U^(r+1) V^(s+1). -/
abbrev Index := ℕ × ℕ
abbrev Free := MvPolynomial Index ℤ

def weight (k : Index) : ℕ := k.1 + k.2 + 1
def homotopyDegree (k : Index) : ℕ := 2 * weight k

def rawCoeff : ℕ → ℕ → Free
  | 1, 0 | 0, 1 => 1
  | i+1, j+1 => MvPolynomial.X (i,j)
  | _, _ => 0

def series : MvPowerSeries (Fin 2) Free :=
  fun e => rawCoeff (e 0) (e 1)

theorem series_zero : constantCoeff series = 0 := rfl

abbrev Triple := MvPowerSeries (Fin 3) Free

def associator : Triple :=
  substAlgHom (R := Free)
    (HasSubst.cons_subst_zero_left (0 : Fin 3) 1 2 series_zero) series -
    substAlgHom (R := Free)
      (HasSubst.cons_subst_zero_right (0 : Fin 3) 1 2 series_zero) series

def relations : Ideal Free :=
  Ideal.span (Set.range (fun k : Index => MvPolynomial.X k - MvPolynomial.X k.swap) ∪
    Set.range (fun e => coeff e associator))

abbrev Ring := Free ⧸ relations

def coefficient (i j : ℕ) : Ring :=
  Ideal.Quotient.mk relations (rawCoeff i j)

def weightPiece (n : ℕ) : Submodule ℤ Ring :=
  (MvPolynomial.weightedHomogeneousSubmodule ℤ weight n).map
    (Ideal.Quotient.mk relations).toIntLinearMap

def d (i : ℕ) : ℕ :=
  if IsPrimePow (i+1) then (i+1).minFac else 1

end IndexGeometry.TOP05.Lazard

namespace IndexGeometry.TOP05.Lazard
def weightType := Index → ℕ
def homotopyDegreeType := Index → ℕ
def seriesType := MvPowerSeries (Fin 2) Free
def relationsType := Ideal Free
def RingType := Type
def coefficientType := ℕ → ℕ → Ring
def weightPieceType := ℕ → Submodule ℤ Ring
def dType := ℕ → ℕ
end IndexGeometry.TOP05.Lazard
