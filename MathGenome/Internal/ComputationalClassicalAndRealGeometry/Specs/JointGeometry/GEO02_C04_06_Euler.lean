import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_FreeSeries
import Mathlib.Algebra.Ring.Basic

namespace Specs.JointGeometry.GEO02.Euler

open ModuleDefs ResolutionDefs


/-- Multiplication by `1 - t` on integer-indexed coefficient sequences. -/
def oneSubShift : AddMonoid.End (ℤ → ℤ) where
  toFun H d := H d - H (d - 1)
  map_zero' := by ext d; exact sub_zero (0 : ℤ)
  map_add' H G := by
    ext d
    change H d + G d - (H (d - 1) + G (d - 1)) = _
    exact add_sub_add_comm (H d) (G d) (H (d - 1)) (G (d - 1))

def exactOnDegreeType : Prop :=
  ∀ {k : Type*} [Field k] {n r : ℕ} {target : Fin r → ℤ}
    {N : Submodule (Polynomial k n) (FreeModule k n r)}
    (R : FiniteGradedFreeResolution target N) (d : ℤ),
    (∀ y ∈ quotientDegreePiece target N d,
      ∃ x ∈ freeDegreePiece (R.shifts 0) d, R.augmentation x = y) ∧
    (∀ y ∈ freeDegreePiece (R.shifts 0) d, R.augmentation y = 0 ↔
      ∃ x ∈ freeDegreePiece (R.shifts 1) d, (R.differential 0).mulVecLin x = y) ∧
    (∀ i y, y ∈ freeDegreePiece (R.shifts (i + 1)) d →
      ((R.differential i).mulVecLin y = 0 ↔
        ∃ x ∈ freeDegreePiece (R.shifts (i + 2)) d, (R.differential (i + 1)).mulVecLin x = y))

def hilbertSeries_eq_alternatingType : Prop :=
  ∀ {k : Type*} [Field k] {n r : ℕ} {target : Fin r → ℤ}
    {N : Submodule (Polynomial k n) (FreeModule k n r)}
    (R : FiniteGradedFreeResolution target N) (d : ℤ),
    hilbertSeries target N d =
      ∑ i ∈ Finset.range (R.length + 1), (-1 : ℤ)^i * freeHilbertSeries k n (R.shifts i) d

/-- Coefficientwise form of the Hilbert numerator identity, including negative shifts. -/
def hilbertNumerator_eq_bettiType : Prop :=
  ∀ {k : Type*} [Field k] {n r : ℕ} {target : Fin r → ℤ}
    {N : Submodule (Polynomial k n) (FreeModule k n r)}
    (R : FiniteGradedFreeResolution target N) (d : ℤ),
    (oneSubShift ^ n) (hilbertSeries target N) d =
      ∑ i ∈ Finset.range (R.length + 1), (-1 : ℤ)^i * (bettiNumber R i d : ℤ)

end Specs.JointGeometry.GEO02.Euler
