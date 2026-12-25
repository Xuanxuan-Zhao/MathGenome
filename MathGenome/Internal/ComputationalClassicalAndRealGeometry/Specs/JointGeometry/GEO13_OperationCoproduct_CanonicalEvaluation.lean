import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_StableBasis
import Mathlib.LinearAlgebra.FiniteDimensional.Defs

noncomputable section

open CategoryTheory
open JointGeometry.EMSpaces.Specs (F₂)
open JointGeometry.Homology.Specs (HC reducedHC)
open JointGeometry.HigherDiagonals.Specs (Operation Coherent IsAlexanderWhitney)
open JointGeometry.Squares.Specs (AbsoluteFamily RelativeFamily ReducedFamily Laws)
open JointGeometry.Spectra.Specs (BasedCW ConvenientSpectrum stableCategory
  convenientSuspensionSpectrum)
open JointGeometry.EM.Specs (Family ShiftModel ShiftedClass spectrum operationAction operationUnit)
open JointGeometry.StableBasis.Specs
open JointGeometry.Transgression.Specs (ordinaryToReduced)

namespace JointGeometry.OperationCoproduct.CanonicalEvaluation.Specs

/-- Stable Hom addition in the chosen preadditive stable category. -/
abbrev homGroup (P : Preadditive stableCategory.{0}) (S : ShiftModel.{0}) (D : Family.{0})
    (E : ConvenientSpectrum.{0}) (q : ℤ) : AddCommGroup (ShiftedClass S D E q) :=
  letI := P
  inferInstance

/-- A common realization of the stable operations and their evaluations on the
fundamental classes. Every module uses the Hom addition of the same stable category. -/
structure Data (D : Family.{0}) (U : ReducedFamily.{0}) where
  S : ShiftModel.{0}
  c : ShiftedComparison S D
  preadditive : Preadditive stableCategory.{0}
  V (E : ConvenientSpectrum.{0}) (q : ℤ) :
    letI := homGroup preadditive S D E q
    Module F₂ (ShiftedClass S D E q)
  sq (j : ℕ) : HClass S D j
  normalized : Normalized c
  word (X : BasedCW.{0}) (n : ℕ) (I : List ℕ)
      (x : ShiftedClass S D (convenientSuspensionSpectrum X) n) :
    c X ((n + I.sum : ℕ) : ℤ)
      (cast (congrArg (ShiftedClass S D (convenientSuspensionSpectrum X))
        (by simp [Nat.cast_add, add_comm]))
          (operationAction S D (stableMonomial sq I) x)) =
      iterate U X.space n (c X n x) I
  bilinear (E : ConvenientSpectrum.{0}) (p q : ℤ) :
    letI := homGroup preadditive S D (spectrum D) p
    letI := homGroup preadditive S D E q
    letI := homGroup preadditive S D E (p + q)
    letI := V (spectrum D) p
    letI := V E q
    letI := V E (p + q)
    ∃ b : HClass S D p →ₗ[F₂] ShiftedClass S D E q →ₗ[F₂] ShiftedClass S D E (p + q),
      ∀ a x, b a x = operationAction S D a x
  comparison (X : BasedCW.{0}) (n : ℕ) :
    letI := homGroup preadditive S D (convenientSuspensionSpectrum X) n
    letI := V (convenientSuspensionSpectrum X) n
    ShiftedClass S D (convenientSuspensionSpectrum X) n ≃ₗ[F₂] reducedHC F₂ X.space n
  comparison_apply (X : BasedCW.{0}) (n : ℕ)
      (x : ShiftedClass S D (convenientSuspensionSpectrum X) n) :
    comparison X n x = c X n x
  basis (q : ℕ) :
    letI := homGroup preadditive S D (spectrum D) q
    letI := V (spectrum D) q
    Module.Basis (Index q) F₂ (HClass S D q)
  basis_apply (q : ℕ) (I : Index q) :
    basis q I = cast (congrArg (HClass S D) (congrArg Nat.cast I.property))
      (stableMonomial sq I.val.val)
  reducedEvaluation (n q : ℕ) (h : q < n) :
    letI := homGroup preadditive S D (spectrum D) q
    letI := V (spectrum D) q
    HClass S D q ≃ₗ[F₂] Stage D n q
  reducedEvaluation_apply (n q : ℕ) (h : q < n) (a : HClass S D q) :
    reducedEvaluation n q h a = evaluate c n q a
  ordinaryEvaluation (n q : ℕ) (h : q < n) :
    letI := homGroup preadditive S D (spectrum D) q
    letI := V (spectrum D) q
    HClass S D q ≃ₗ[F₂] HC F₂ (D.K n).space ((n : ℤ) + q)
  ordinaryEvaluation_reduce (n q : ℕ) (h : q < n) (a : HClass S D q) :
    ordinaryToReduced (D.K n).space ((n : ℤ) + q) (ordinaryEvaluation n q h a) =
      reducedEvaluation n q h a
  finiteCohomology (n : ℕ) (h : 0 < n) (k : ℕ) :
    FiniteDimensional F₂ (HC F₂ (D.K n).space k)
  fundamental (n : ℕ) (h : 0 < n) : HC F₂ (D.K n).space n
  fundamental_reduce (n : ℕ) (h : 0 < n) :
    ordinaryToReduced (D.K n).space n (fundamental n h) = D.universal n

namespace Expected

def canonicalEvaluation : Prop :=
  ∀ (D : Family.{0}) (T : ∀ j, Operation.{0} j) (A : AbsoluteFamily.{0})
    (R : RelativeFamily.{0}) (U : ReducedFamily.{0}),
    Coherent T → IsAlexanderWhitney (T 0) → Laws T A R U → Nonempty (Data D U)

end Expected
end JointGeometry.OperationCoproduct.CanonicalEvaluation.Specs
