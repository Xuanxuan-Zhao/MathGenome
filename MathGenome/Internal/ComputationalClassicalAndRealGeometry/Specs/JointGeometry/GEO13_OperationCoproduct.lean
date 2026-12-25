import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_D01_A06
import Mathlib.RingTheory.Bialgebra.Basic
import Mathlib.RingTheory.TensorProduct.Maps

noncomputable section

open scoped DirectSum TensorProduct
open JointGeometry.EMSpaces.Specs (F₂)
open JointGeometry.Homology.Specs (HC cohomologyCross)
open JointGeometry.HigherDiagonals.Specs (Operation Coherent IsAlexanderWhitney)
open JointGeometry.Squares.Specs (AbsoluteFamily RelativeFamily ReducedFamily Laws)
open JointGeometry.Spectra.Specs (BasedCW ConvenientSpectrum convenientSuspensionSpectrum)
open JointGeometry.EM.Specs (Family spectrum ShiftModel ShiftedClass operationAction operationUnit)
open JointGeometry.StableBasis.Specs
open JointGeometry.Transgression.Specs (ordinaryToReduced)
open P202Specs.AlexanderWhitney (productSpace)

namespace JointGeometry.OperationCoproduct.Specs

abbrev Grade (S : ShiftModel.{0}) (D : Family.{0}) (n : ℕ) := HClass S D n
abbrev Total (S : ShiftModel.{0}) (D : Family.{0}) [∀ n, AddCommGroup (Grade S D n)] :=
  ⨁ n, Grade S D n

abbrev CohGrade (X : TopCat.{0}) (n : ℕ) : Type := HC F₂ X n
abbrev Coh (X : TopCat.{0}) := ⨁ n, CohGrade X n

def cohOf (X : TopCat.{0}) (n : ℕ) : CohGrade X n →ₗ[F₂] Coh X :=
  DirectSum.lof F₂ ℕ (CohGrade X) n

/-- Action on the tensor product obtained by acting on its two factors. -/
def tensorAction {B : Type*} [Semiring B] [Algebra F₂ B]
    (act : ∀ X : TopCat.{0}, B →ₐ[F₂] Module.End F₂ (Coh X))
    (X Y : TopCat.{0}) :
    B ⊗[F₂] B →ₐ[F₂] Module.End F₂ (Coh X ⊗[F₂] Coh Y) :=
  Module.endTensorEndAlgHom.comp (Algebra.TensorProduct.map (act X) (act Y))

namespace Expected

/-- The graded bialgebra of actual stable maps, with its action and the
exterior Cartan identity on ordinary mod-two singular cohomology. -/
def operationCoproduct : Prop :=
  ∀ (D : Family.{0}) (T : ∀ j, Operation.{0} j) (A : AbsoluteFamily.{0})
    (R : RelativeFamily.{0}) (U : ReducedFamily.{0}),
    Coherent T → IsAlexanderWhitney (T 0) → Laws T A R U →
    ∃ (S : ShiftModel.{0}) (c : ShiftedComparison S D)
      (G : ∀ (E : ConvenientSpectrum.{0}) (q : ℤ), AddCommGroup (ShiftedClass S D E q))
      (V : ∀ (E : ConvenientSpectrum.{0}) (q : ℤ), letI := G E q
        Module F₂ (ShiftedClass S D E q))
      (sq : ∀ j : ℕ, Grade S D j),
      letI : ∀ j, AddCommGroup (Grade S D j) := fun j => G (spectrum D) j
      letI : ∀ j, Module F₂ (Grade S D j) := fun j => V (spectrum D) j
      ∃ (g : DirectSum.GSemiring (Grade S D)),
        letI := g
        ∃ b : Bialgebra F₂ (Total S D),
          letI := b
          letI : Module F₂ (Total S D) := Algebra.toModule
          let ι : ∀ n, Grade S D n →+ Total S D := DirectSum.of (Grade S D)
          ∃ (act : ∀ X : TopCat.{0}, Total S D →ₐ[F₂] Module.End F₂ (Coh X))
            (cross : ∀ X Y : TopCat.{0},
                Coh X ⊗[F₂] Coh Y →ₗ[F₂] Coh (productSpace X Y)),
            Normalized c ∧
            (ι 0 (operationUnit S D) = 1) ∧
            (∀ p q (x : Grade S D p) (y : Grade S D q),
              ι (p + q) (cast (congrArg (HClass S D) (Nat.cast_add p q).symm)
                (operationAction S D x y)) = ι p x * ι q y) ∧
            (∀ q (t : F₂) (x : Grade S D q), ι q (t • x) = t • ι q x) ∧
            (ι 0 (sq 0) = 1) ∧
            (∀ s, Bialgebra.comulAlgHom F₂ (Total S D) (ι s (sq s)) =
              ∑ ij ∈ Finset.antidiagonal s, ι ij.1 (sq ij.1) ⊗ₜ[F₂] ι ij.2 (sq ij.2)) ∧
            (∀ q (x : Grade S D (q + 1)),
              Bialgebra.counitAlgHom F₂ (Total S D) (ι (q + 1) x) = 0) ∧
            (∀ n (x : Grade S D n), ∃ (incl : ∀ j, Grade S D j →ₗ[F₂] Total S D)
                (t : ∀ i : Cartan.Specs.CartanIndex n,
                Grade S D i.val.1 ⊗[F₂] Grade S D i.val.2),
              (∀ j y, incl j y = ι j y) ∧
              Bialgebra.comulAlgHom F₂ (Total S D) (ι n x) =
                ∑ i : Cartan.Specs.CartanIndex n,
                  TensorProduct.map (incl i.val.1) (incl i.val.2) (t i)) ∧
            (∀ X n j (x : CohGrade X n),
              act X (ι j (sq j)) (cohOf X n x) =
                cohOf X (n + j) (A X n j x)) ∧
            (∀ (X : BasedCW.{0}) (n j : ℕ) (a : Grade S D j) (x : CohGrade X.space n),
              ∃ y : CohGrade X.space (n + j),
                act X.space (ι j a) (cohOf X.space n x) =
                  cohOf X.space (n + j) y ∧
                ordinaryToReduced X.space (n+j : ℕ) y =
                  c X (n+j : ℕ)
                    (cast (congrArg (ShiftedClass S D (convenientSuspensionSpectrum X))
                      (by simp [Nat.cast_add, add_comm]))
                      (operationAction S D a ((c X n).symm (ordinaryToReduced X.space n x))))) ∧
            (∀ (X Y : TopCat.{0}) (p q : ℕ) (x : CohGrade X p) (y : CohGrade Y q),
              cross X Y (cohOf X p x ⊗ₜ[F₂] cohOf Y q y) =
                cohOf (productSpace X Y) (p+q) (cohomologyCross F₂ X Y p q x y)) ∧
            (∀ X Y a z, act (productSpace X Y) a (cross X Y z) =
              cross X Y (tensorAction act X Y (Bialgebra.comulAlgHom F₂ (Total S D) a) z))

end Expected
end JointGeometry.OperationCoproduct.Specs
