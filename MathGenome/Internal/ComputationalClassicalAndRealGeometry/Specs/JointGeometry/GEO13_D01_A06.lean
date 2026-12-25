import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_StableBasis
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_Partitions
import Mathlib.LinearAlgebra.FiniteDimensional.Defs

noncomputable section

open JointGeometry.EMSpaces.Specs (F₂)
open JointGeometry.HigherDiagonals.Specs (Operation Coherent IsAlexanderWhitney)
open JointGeometry.Squares.Specs (AbsoluteFamily RelativeFamily ReducedFamily Laws)
open JointGeometry.Spectra.Specs (BasedCW ConvenientSpectrum convenientSuspensionSpectrum)
open JointGeometry.EM.Specs (Family spectrum ShiftModel ShiftedClass operationAction operationUnit)
open JointGeometry.StableBasis.Specs
open Specs.JointGeometry.GEO13 (hilbertProduct steenrodParts)

namespace JointGeometry.GEO13.Specs.Expected

/-- The admissible basis and Hilbert series of the actual stable mod-two operations.
The product in bidegrees `p, q` is `operationAction` specialized to the
representing spectrum, and the integer power series records vector space dimensions. -/
def stableOperationDegreeSeries : Prop :=
  ∀ (D : Family.{0}) (T : ∀ j, Operation.{0} j) (A : AbsoluteFamily.{0})
    (R : RelativeFamily.{0}) (U : ReducedFamily.{0}),
    Coherent T → IsAlexanderWhitney (T 0) → Laws T A R U →
    ∃ (S : ShiftModel.{0}) (c : ShiftedComparison S D)
      (G : ∀ (E : ConvenientSpectrum.{0}) (q : ℤ), AddCommGroup (ShiftedClass S D E q))
      (V : ∀ (E : ConvenientSpectrum.{0}) (q : ℤ), letI := G E q
        Module F₂ (ShiftedClass S D E q))
      (sq : ∀ j : ℕ, HClass S D j)
      (basis : ∀ q : ℕ, letI := G (spectrum D) q
        letI := V (spectrum D) q
        Module.Basis (Index q) F₂ (HClass S D q)),
      Normalized c ∧
      (∀ (E : ConvenientSpectrum.{0}) (p q : ℤ),
        letI := G (spectrum D) p
        letI := G E q
        letI := G E (p + q)
        letI := V (spectrum D) p
        letI := V E q
        letI := V E (p + q)
        ∃ b : HClass S D p →ₗ[F₂] ShiftedClass S D E q →ₗ[F₂] ShiftedClass S D E (p + q),
          ∀ a x, b a x = operationAction S D a x) ∧
      (∀ (p q r : ℤ) (a : HClass S D p) (b : HClass S D q) (x : HClass S D r),
        cast (congrArg (HClass S D) (add_assoc p q r))
          (operationAction S D (operationAction S D a b) x) =
            operationAction S D a (operationAction S D b x)) ∧
      (∀ (q : ℤ) (a : HClass S D q),
        cast (congrArg (HClass S D) (zero_add q))
          (operationAction S D (operationUnit S D) a) = a ∧
        cast (congrArg (HClass S D) (add_zero q))
          (operationAction S D a (operationUnit S D)) = a) ∧
      (∀ (X : BasedCW.{0}) (n : ℕ) (I : List ℕ)
        (x : ShiftedClass S D (convenientSuspensionSpectrum X) n),
        c X ((n + I.sum : ℕ) : ℤ)
          (cast (congrArg (ShiftedClass S D (convenientSuspensionSpectrum X))
            (by simp [Nat.cast_add, add_comm]))
              (operationAction S D (stableMonomial sq I) x)) =
          iterate U X.space n (c X n x) I) ∧
      (∀ q : ℤ, q < 0 → Subsingleton (HClass S D q)) ∧
      (∀ (q : ℕ) (I : Index q),
        letI := G (spectrum D) q
        letI := V (spectrum D) q
        basis q I = cast (congrArg (HClass S D) (congrArg Nat.cast I.property))
          (stableMonomial sq I.val.val)) ∧
      (letI := G (spectrum D) 0
       letI := V (spectrum D) 0
       ∃ I : Index 0, I.val.val = [] ∧ (∀ J : Index 0, J = I) ∧
         basis 0 I = operationUnit S D) ∧
      (∀ q : ℕ, letI := G (spectrum D) q
        letI := V (spectrum D) q
        FiniteDimensional F₂ (HClass S D q)) ∧
      PowerSeries.mk (fun q : ℕ =>
        letI := G (spectrum D) q
        letI := V (spectrum D) q
        (Module.finrank F₂ (HClass S D q) : ℤ)) = hilbertProduct steenrodParts

end JointGeometry.GEO13.Specs.Expected
