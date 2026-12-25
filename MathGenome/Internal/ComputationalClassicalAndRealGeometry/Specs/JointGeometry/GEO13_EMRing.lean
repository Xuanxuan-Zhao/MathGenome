import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_Partitions
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_Transgression
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_TransgressiveBasis

/-! The mod-two cup ring of the representing Eilenberg–Mac Lane spaces. -/

noncomputable section

open CategoryTheory
open Specs.JointGeometry.GEO13 (AdmissibleSequence excess weight)
open JointGeometry.Spectra.Specs (BasedCW BasedMap suspension)
open JointGeometry.EMSpaces.Specs (F₂ HasHomotopyGroups Represents IsSuspensionComparison loopAdjoint)
open JointGeometry.Homology.Specs (reducedHC)
open JointGeometry.SpaceCofibers.Specs (HasBasedInverse pullback)
open JointGeometry.HigherDiagonals.Specs (Operation Coherent IsAlexanderWhitney)
open JointGeometry.Squares.Specs (AbsoluteFamily RelativeFamily ReducedFamily Laws)
open JointGeometry.Transgression.Specs (ordinaryToReduced)
open JointGeometry.TransgressiveBasis.Specs (Cohomology Grade Total)

namespace JointGeometry.EMRing.Specs

/-- Apply the squares in composition order, starting at the right of the list. -/
def iteratedSquare (A : AbsoluteFamily.{u}) (X : TopCat.{u}) (n : ℕ)
    (a : Cohomology X n) : (I : List ℕ) → Cohomology X (n + I.sum)
  | [] => a
  | j :: I => cast (congrArg (fun k : ℕ => (Cohomology X k : Type u))
      (show (n + I.sum) + j = n + (j :: I).sum by simp [Nat.add_left_comm, Nat.add_comm]))
      (A X (n + I.sum) j (iteratedSquare A X n a I))

abbrev Generators (n : ℕ) := {I : AdmissibleSequence // excess I < n}

def generator (A : AbsoluteFamily.{u}) {X : TopCat.{u}} {n : ℕ} (a : Cohomology X n)
    (I : AdmissibleSequence) : Total X :=
  DirectSum.of (Grade X) (n + weight I) (iteratedSquare A X n a I.val)

namespace Expected

/-- All positive levels of a representing family have the polynomial cup
algebra on the indicated iterated squares of the fundamental class. -/
def polynomialPresentation : Prop :=
  ∀ (K : ℕ → BasedCW.{0}) (ι : ∀ n : ℕ, reducedHC F₂ (K n).space n)
    (f : ∀ n : ℕ, BasedMap (suspension (K n).toBasedSpace) (K (n+1)).toBasedSpace)
    (s : ∀ (X : BasedCW.{0}) (k : ℤ),
      reducedHC F₂ X.space k ≅ reducedHC F₂ (suspension X.toBasedSpace).space (k+1)),
    (∀ n, HasHomotopyGroups n (K n)) →
    (∀ n, Represents n (K n) (ι n)) →
    (∀ X k, IsSuspensionComparison X k (s X k)) →
    (∀ n, HasBasedInverse (loopAdjoint (f n)) ∧
      pullback F₂ ((n : ℤ)+1) (f n) (ι (n+1)) = (s (K n) n).hom (ι n)) →
    ∀ (T : ∀ j, Operation.{0} j) (A : AbsoluteFamily.{0})
      (R : RelativeFamily.{0}) (U : ReducedFamily.{0}),
    Coherent T → IsAlexanderWhitney (T 0) → Laws T A R U →
    ∀ n : ℕ, 1 ≤ n →
      (∀ q : ℕ, Set.Finite {I : Generators n | n + weight I.val = q}) ∧
      (∀ q : ℕ, FiniteDimensional F₂ (Cohomology (K n).space q)) ∧
      ∃ (a : Cohomology (K n).space n)
        (e : MvPolynomial (Generators n) F₂ ≃ₐ[F₂] Total (K n).space),
        ordinaryToReduced (K n).space (n : ℤ) a = ι n ∧
        ∀ I, e (MvPolynomial.X I) = generator A a I.val

end Expected
end JointGeometry.EMRing.Specs
