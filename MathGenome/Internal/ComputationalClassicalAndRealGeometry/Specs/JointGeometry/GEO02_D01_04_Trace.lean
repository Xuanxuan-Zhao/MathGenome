import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_InvariantDefs
import Mathlib.LinearAlgebra.Trace
import Mathlib.RingTheory.PowerSeries.Inverse

namespace JointGeometry.GEO02.Invariants

open MvPolynomial
open scoped PowerSeries

noncomputable section

variable {k : Type*} [Field k] {n : ℕ}

/-- Restriction of column substitution to the homogeneous polynomials of degree `d`. -/
def degreeSubstitution (M : Matrix (Fin n) (Fin n) k) (d : ℕ) :
    Module.End k (degreePiece k n d) :=
  (substitution M).toLinearMap.restrict fun f hf => by
    change IsHomogeneous (substitution M f) d
    change IsHomogeneous f d at hf
    simpa only [substitution, one_mul] using
      hf.aeval (fun j => ∑ i : Fin n, M i j • X i)
        (n := 1) fun j => IsHomogeneous.sum _ _ _ fun i _ => by
          rw [smul_eq_C_mul]
          exact isHomogeneous_C_mul_X _ _

end

end JointGeometry.GEO02.Invariants

namespace Specs.GEO02.D01_04_Trace

open JointGeometry.GEO02.Invariants
open scoped PowerSeries

/-- The generating series of traces for each element of the given finite matrix action. -/
def traceSeriesType : Prop :=
  ∀ {k : Type*} [Field k] [CharZero k] {n : ℕ} {G : Type*} [Group G] [Finite G]
    (A : MatrixRepresentation k n G) (g : G),
    PowerSeries.mk (fun d => LinearMap.trace k (degreePiece k n d) (degreeSubstitution (A g) d)) =
      (↑(molienDenominator (A g)) : PowerSeries k)⁻¹

end Specs.GEO02.D01_04_Trace
