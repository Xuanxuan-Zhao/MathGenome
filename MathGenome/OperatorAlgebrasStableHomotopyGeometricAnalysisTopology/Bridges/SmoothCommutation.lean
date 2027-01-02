import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.ResultC02_02
import Batteries.Tactic.OpenPrivate

noncomputable section
namespace IndexGeometry.GEO12.C02_02
open Operators C01_04 C01_05 Realization
open private squareStar from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.ResultC01_05
open private commuteLap from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.ResultC02_02

/-- The two commutation identities on smooth sections, including both
endpoints of the complex. No Green operator or spectral inverse is used. -/
def smoothCommutationStatement : Prop :=
  ∀ {M : Manifold} {n : ℕ} (C : FirstOrderComplex M ℂ n) (A : C.Adjoints),
  Closed M → ∀ (_ : Sobolev.DensityMeasure A.density) (_ : Parts C),
    ∀ (i : Fin n) (u : (C.B i).sections),
      (C.laplacian A (nextDeg i) (block C.d i (nextDeg i) u) =
        block C.d i (nextDeg i) (C.laplacian A i u)) ∧
      C.laplacian A (prev i) (C.adjointBlock A (prev i) i u) =
        C.adjointBlock A (prev i) i (C.laplacian A i u)

theorem smoothCommutation : smoothCommutationStatement := by
  intro M n C A hM ν P i u
  constructor
  · exact commuteLap (C := C) (A := A) i u
  by_cases h : (prev i).val + 1 = i.val
  · have eq : nextDeg (prev i) = i := by
      rw [nextDeg,dite_eq_left (show (prev i).val + 1 < n by omega)]
      exact Fin.ext h
    simp only [FirstOrderComplex.laplacian,LinearMap.add_apply,LinearMap.comp_apply,map_add]
    rw [eq, squareStar hM ν P, map_zero, zero_add, squareStar hM ν P, add_zero]
  · simp [FirstOrderComplex.adjointBlock,h]

end IndexGeometry.GEO12.C02_02
