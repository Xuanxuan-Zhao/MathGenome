import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.Serre
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Degree.Defs

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open SchemeFoundations.LineBundleSpecs (unit ModuleStalk StalkRing)
universe u
noncomputable section

namespace GeoVolumeTwo
variable {k : Type u} [Field k] {X : Scheme.{u}}

/-- The Euler characteristic is required at every integral twist. -/
def RepresentsHilbertPolynomial (p : X ⟶ Spec (CommRingCat.of k)) (L F : X.Modules)
    (P : Polynomial ℚ) : Prop :=
  ∀ m : ℤ, ∃ h : HasFiniteCohomology p (tensor F (intPower L m)),
    P.eval (m : ℚ) = (eulerCharacteristic p _ h : ℚ)

def sheafSupport (F : X.Modules) : Set X := {x | Nontrivial (ModuleStalk F x)}

/-- A basis over the local ring at the generic point (the function field). -/
def HasGenericRank [IsIntegral X] (F : X.Modules) (r : ℕ) : Prop :=
  Nonempty (Module.Basis (Fin r) (StalkRing (genericPoint X)) (ModuleStalk F (genericPoint X)))

end GeoVolumeTwo

namespace Specs.GeoVolumeTwo.HilbertPolynomial
open _root_.GeoVolumeTwo

def result : Prop :=
  ∀ {k : Type u} [Field k] {X : Scheme.{u}} [CompactSpace X]
    (p : X ⟶ Spec (CommRingCat.of k)), ClassicallyProjective p →
    ∀ L : LineBundle X, IsAmple L → ∀ F : X.Modules, IsCoherent F →
    ∃ P : Polynomial ℚ, RepresentsHilbertPolynomial p L.val F P ∧
      (∃ N : ℕ, ∀ n ≥ N, P.eval (n : ℚ) =
        (cohomologyDimension p (tensor F (intPower L.val n)) 0 : ℚ)) ∧
      (IsZero F → P = 0) ∧
      (¬ IsZero F → topologicalKrullDim (sheafSupport F) = P.natDegree ∧
        0 < P.leadingCoeff) ∧
      (∀ [IsIntegral X] (d r : ℕ), schemeDimension X = d → HasGenericRank F r →
        ∃ Q : Polynomial ℚ, RepresentsHilbertPolynomial p L.val (unit X) Q ∧
          P.coeff d = (r : ℚ) * Q.coeff d ∧
          (0 < r → P.natDegree = d ∧ Q.natDegree = d ∧
            P.leadingCoeff = (r : ℚ) * Q.leadingCoeff) ∧
          (r = 0 → ¬ IsZero F → P.natDegree < d)) ∧
      (∀ (K : Type u) [Field K] [Algebra k K],
        let g := Spec.map (CommRingCat.ofHom (algebraMap k K))
        let B := moduleBaseChange (Over.mk p) g
        RepresentsHilbertPolynomial (structureMap (Over.mk p) g) (B.obj L.val) (B.obj F) P) ∧
      ∀ a : ℤ, 1 ≤ a → RepresentsHilbertPolynomial p (intPower L.val a) F
        (P.comp (Polynomial.C (a : ℚ) * Polynomial.X))

end Specs.GeoVolumeTwo.HilbertPolynomial
