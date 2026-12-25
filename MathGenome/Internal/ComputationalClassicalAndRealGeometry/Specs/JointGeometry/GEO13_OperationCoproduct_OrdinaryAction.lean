import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_OperationCoproduct
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_OperationCoproduct_CanonicalEvaluation
import Mathlib.Algebra.FreeAlgebra

noncomputable section

open scoped DirectSum
open JointGeometry.EMSpaces.Specs (F₂)
open JointGeometry.EM.Specs (Family spectrum ShiftedClass operationAction operationUnit)
open JointGeometry.HigherDiagonals.Specs (Operation)
open JointGeometry.Homology.Specs (reducedHC)
open JointGeometry.Spectra.Specs (BasedCW convenientSuspensionSpectrum)
open JointGeometry.Squares.Specs (AbsoluteFamily RelativeFamily ReducedFamily Laws)
open JointGeometry.Transgression.Specs (ordinaryToReduced)
open JointGeometry.OperationCoproduct.Specs
open JointGeometry.OperationCoproduct.CanonicalEvaluation.Specs (Data homGroup)

namespace JointGeometry.OperationCoproduct.OrdinaryAction.Specs

abbrev ReducedGrade (X : BasedCW.{0}) (n : ℕ) : Type := reducedHC F₂ X.space n

abbrev ReducedTotal (X : BasedCW.{0}) := ⨁ n, ReducedGrade X n

def reducedOf (X : BasedCW.{0}) (n : ℕ) : ReducedGrade X n →ₗ[F₂] ReducedTotal X :=
  DirectSum.lof F₂ ℕ (ReducedGrade X) n

namespace Expected

/-- The composition algebra acts on ordinary cohomology and on the reduced
cohomology of based CW spaces, using the selected stable comparison. -/
def ordinaryAction : Prop :=
  ∀ (D : Family.{0}) (T : ∀ j, Operation.{0} j) (A : AbsoluteFamily.{0})
    (R : RelativeFamily.{0}) (U : ReducedFamily.{0}),
    Laws T A R U → ∀ d : Data D U,
    let S := d.S
    letI : ∀ q, AddCommGroup (Grade S D q) :=
      fun q => homGroup d.preadditive S D (spectrum D) q
    letI : ∀ q, Module F₂ (Grade S D q) := fun q => d.V (spectrum D) q
    ∃ g : DirectSum.GRing (Grade S D),
      letI := g
      ∃ alg : DirectSum.GAlgebra F₂ (Grade S D),
        letI := alg
        let ι : ∀ j, Grade S D j →+ Total S D := DirectSum.of (Grade S D)
        ∃ (ε : Total S D →ₐ[F₂] F₂)
          (act : ∀ X : TopCat.{0}, Total S D →ₐ[F₂] Module.End F₂ (Coh X))
          (red : ∀ X : BasedCW.{0}, Total S D →ₐ[F₂] Module.End F₂ (ReducedTotal X)),
          ι 0 (operationUnit S D) = 1 ∧
          (∀ p q (a : Grade S D p) (b : Grade S D q),
            ι (p+q) (cast (congrArg (fun i : ℤ => ShiftedClass S D (spectrum D) i)
              (Nat.cast_add p q).symm) (operationAction S D a b)) = ι p a * ι q b) ∧
          (∀ q (t : F₂) (a : Grade S D q), ι q (t • a) = t • ι q a) ∧
          ι 0 (d.sq 0) = 1 ∧
          (∀ q (a : Grade S D (q+1)), ε (ι (q+1) a) = 0) ∧
          Function.Surjective (FreeAlgebra.lift F₂ fun j => ι j (d.sq j)) ∧
          (∀ X n j (x : CohGrade X n), act X (ι j (d.sq j)) (cohOf X n x) =
            cohOf X (n+j) (A X n j x)) ∧
          (∀ (X : BasedCW.{0}) (n j : ℕ) (a : Grade S D j) (x : ReducedGrade X n),
            red X (ι j a) (reducedOf X n x) =
              reducedOf X (n+j) (d.c X (n+j : ℕ)
                (cast (congrArg (ShiftedClass S D (convenientSuspensionSpectrum X))
                  (by simp [Nat.cast_add, add_comm]))
                  (operationAction S D a ((d.c X n).symm x))))) ∧
          (∀ (X : BasedCW.{0}) (n j : ℕ) (a : Grade S D j) (x : CohGrade X.space n),
            ∃ y : CohGrade X.space (n+j),
              act X.space (ι j a) (cohOf X.space n x) = cohOf X.space (n+j) y ∧
              ordinaryToReduced X.space (n+j : ℕ) y =
                d.c X (n+j : ℕ)
                  (cast (congrArg (ShiftedClass S D (convenientSuspensionSpectrum X))
                    (by simp [Nat.cast_add, add_comm]))
                    (operationAction S D a ((d.c X n).symm (ordinaryToReduced X.space n x)))))

end Expected
end JointGeometry.OperationCoproduct.OrdinaryAction.Specs
