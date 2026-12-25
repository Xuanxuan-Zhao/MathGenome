import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_SignTests
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.QuadraticForm.Signature
import Mathlib.LinearAlgebra.QuadraticForm.Prod

namespace Specs.JointGeometry.GEO13_Inertia

open Specs.JointGeometry.GEO13_SignTests
open QuadraticForm

universe u v w z

/-- Both counts in any orthogonal basis are the maximal dimensions of the
corresponding definite subspaces, even when the form has a radical. -/
def inertiaStatement : Prop :=
  ∀ {R : Type u} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    {V : Type v} [AddCommGroup V] [Module R V] [FiniteDimensional R V]
    {ι : Type w} [Fintype ι]
    (B : LinearMap.BilinForm R V) (_hB : B.IsSymm)
    (b : Module.Basis ι R V) (_hb : B.IsOrthoᵢ b),
    (IsGreatest {d | ∃ U : Submodule R V, Module.finrank R U = d ∧
        (B.toQuadraticMap.restrict U).PosDef}
      (Finset.univ.filter fun i => 0 < B (b i) (b i)).card) ∧
    (IsGreatest {d | ∃ U : Submodule R V, Module.finrank R U = d ∧
        ((-B.toQuadraticMap).restrict U).PosDef}
      (Finset.univ.filter fun i => B (b i) (b i) < 0).card)

/-- The upstream signature agrees with the difference in any orthogonal basis. -/
def signatureOfOrthogonalBasisStatement : Prop :=
  ∀ {R : Type u} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    {V : Type v} [AddCommGroup V] [Module R V] [FiniteDimensional R V]
    {ι : Type w} [Fintype ι]
    (B : LinearMap.BilinForm R V) (hB : B.IsSymm)
    (b : Module.Basis ι R V) (_hb : B.IsOrthoᵢ b),
    signature B hB = diagonalSignature (fun i => B (b i) (b i))

/-- Each inertia count adds on orthogonal direct sums. -/
def inertiaProdStatement : Prop :=
  ∀ {R : Type u} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    {V : Type v} [AddCommGroup V] [Module R V] [FiniteDimensional R V]
    {W : Type z} [AddCommGroup W] [Module R W] [FiniteDimensional R W]
    (Q : QuadraticForm R V) (S : QuadraticForm R W),
    (sigPos (Q.prod S)) = (sigPos Q) + (sigPos S) ∧
    (sigNeg (Q.prod S)) = (sigNeg Q) + (sigNeg S)

/-- A single finite tree of integer polynomial sign tests computes both
inertia counts from the entries of a symmetric matrix of the given size. -/
def inertiaSignTestStatement : Prop :=
  ∀ m : ℕ, ∃ tree : SignTestTree (m * m) (ℕ × ℕ),
    ∀ {R : Type u} [Field R] [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R]
      (A : Matrix (Fin m) (Fin m) R) (_hA : A.IsSymm),
      tree.eval (fun k => A (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2) =
        ((sigPos A.toBilin'.toQuadraticMap), (sigNeg A.toBilin'.toQuadraticMap))

end Specs.JointGeometry.GEO13_Inertia
