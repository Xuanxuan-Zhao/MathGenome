import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_SignTests
import Mathlib.Algebra.Squarefree.Basic
import Mathlib.LinearAlgebra.Matrix.BilinearForm

namespace Specs.JointGeometry.GEO13_C01_03

open Polynomial
open Specs.JointGeometry.GEO13_SignTests

universe u

/-- Each distinct real root contributes the sign of the value of the weight there. -/
def weightedTraceSignatureStatement : Prop :=
  ∀ {R : Type u} [Field R] [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R]
    (P H : R[X]) (hP : P.Monic), Squarefree P → 0 < P.natDegree →
    letI : FiniteDimensional R (AdjoinRoot P) := hP.finite_adjoinRoot
    ∀ hs : (weightedTraceForm P H).IsSymm,
      signature (weightedTraceForm P H) hs =
        ∑ a ∈ P.roots.toFinset, (SignType.sign (H.eval a) : ℤ)

/-- For fixed degrees, integer polynomials in the coefficients of the input compute
all matrix entries uniformly. The leading coefficient of the monic input is fixed. -/
def weightedTraceMatrixStatement : Prop :=
  ∀ n m : ℕ, 0 < n →
    ∃ entries : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n ⊕ Fin (m + 1)) ℤ),
      ∀ {R : Type u} [Field R] [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R]
        (P H : R[X]) (hP : P.Monic) (hn : P.natDegree = n),
        Squarefree P → H.natDegree ≤ m →
        ∀ i j : Fin P.natDegree,
          (weightedTraceForm P H).toMatrix (AdjoinRoot.powerBasis' hP).basis i j =
            (entries (Fin.cast hn i) (Fin.cast hn j)).eval₂ (Int.castRingHom R)
              (Sum.elim (fun k : Fin n => P.coeff k) (fun k : Fin (m + 1) => H.coeff k))

end Specs.JointGeometry.GEO13_C01_03
