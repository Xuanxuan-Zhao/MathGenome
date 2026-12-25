import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_ResolutionDefs
import MathGenome.Internal.AlgebraCore.Specs.P103.Ch06.LinearGradedNormalization

namespace Specs.JointGeometry.GEO02.GradedPieces

open ModuleDefs ResolutionDefs _root_.P103.Graded
open P103.Specs.Ch06.LinearGradedNormalization (Connected)

noncomputable section

variable {k : Type*} [Field k] {n r : ℕ}

/-- Total-degree pieces, with zero pieces in negative degrees. -/
def polynomialPiece (k : Type*) [Field k] (n : ℕ) (d : ℤ) :
    Submodule k (Polynomial k n) :=
  if d < 0 then ⊥ else MvPolynomial.homogeneousSubmodule (Fin n) k d.toNat

/-- Evaluation at the sole coordinate identifies the unshifted rank-one module with S. -/
def rankOneEval (k : Type*) [Field k] (n : ℕ) :
    FreeModule k n 1 ≃ₗ[Polynomial k n] Polynomial k n :=
  LinearEquiv.funUnique (Fin 1) (Polynomial k n) (Polynomial k n)

/-- The inverse image of an ideal under the rank-one identification. -/
def rankOneSubmodule (I : Ideal (Polynomial k n)) :
    Submodule (Polynomial k n) (FreeModule k n 1) :=
  Submodule.comap (rankOneEval k n).toLinearMap (I : Submodule (Polynomial k n) (Polynomial k n))

/-- The identification descends to the ordinary ideal quotient. -/
def rankOneQuotientEquiv (I : Ideal (Polynomial k n)) :
    (FreeModule k n 1 ⧸ rankOneSubmodule I) ≃ₗ[Polynomial k n] (Polynomial k n ⧸ I) :=
  Submodule.Quotient.equiv _ _ (rankOneEval k n)
    (Submodule.map_comap_eq_of_surjective (rankOneEval k n).surjective I)

/-- The image in S/I of a total-degree piece of S. -/
def idealQuotientPiece (I : Ideal (Polynomial k n)) (d : ℤ) :
    Submodule k (Polynomial k n ⧸ I) :=
  (polynomialPiece k n d).map ((I : Submodule _ _).mkQ.restrictScalars k)

def polynomialGradingType : Prop :=
  ∀ (k : Type*) [Field k] (n : ℕ), ∃ G : NonnegativeGrading (Polynomial k n),
    (∀ d, G.piece d = (polynomialPiece k n d).toAddSubgroup) ∧
    Connected k G ∧ Specs.P103.Graded.standardValue G ∧
    ∀ d, Module.Finite k (polynomialPiece k n d)

def freeGradingType : Prop :=
  ∀ {k : Type*} [Field k] {n r : ℕ} (G : NonnegativeGrading (Polynomial k n)),
    (∀ d, G.piece d = (polynomialPiece k n d).toAddSubgroup) →
    ∀ shifts : Fin r → ℤ, ∃ U : ModuleGrading G (FreeModule k n r),
      (∀ d, U.piece d = (freeDegreePiece shifts d).toAddSubgroup) ∧
      ∀ d, Module.Finite k (freeDegreePiece (k := k) (n := n) shifts d)

def quotientGradingType : Prop :=
  ∀ {k : Type*} [Field k] {n r : ℕ} (G : NonnegativeGrading (Polynomial k n)),
    (∀ d, G.piece d = (polynomialPiece k n d).toAddSubgroup) →
    ∀ (shifts : Fin r → ℤ) (N : Submodule (Polynomial k n) (FreeModule k n r)),
      isHomogeneousSubmodule shifts N →
      ∃ U : ModuleGrading G (FreeModule k n r ⧸ N),
        (∀ d, U.piece d = (quotientDegreePiece shifts N d).toAddSubgroup) ∧
        ∀ d, Module.Finite k (quotientDegreePiece shifts N d)

def idealQuotientGradingType : Prop :=
  ∀ {k : Type*} [Field k] {n : ℕ} (G : NonnegativeGrading (Polynomial k n)),
    (∀ d, G.piece d = (polynomialPiece k n d).toAddSubgroup) →
    ∀ (I : Ideal (Polynomial k n)),
      (∀ (e : ℕ) (f : Polynomial k n), f ∈ I → MvPolynomial.homogeneousComponent e f ∈ I) →
      isHomogeneousSubmodule (fun _ : Fin 1 => 0) (rankOneSubmodule I) ∧
      ∃ U : ModuleGrading G (Polynomial k n ⧸ I),
        (∀ d, U.piece d = (idealQuotientPiece I d).toAddSubgroup) ∧
        (∀ d, (quotientDegreePiece (fun _ : Fin 1 => 0) (rankOneSubmodule I) d).map
            ((rankOneQuotientEquiv I).toLinearMap.restrictScalars k) = idealQuotientPiece I d) ∧
        ∀ d, Module.Finite k (idealQuotientPiece I d)

end

end Specs.JointGeometry.GEO02.GradedPieces
