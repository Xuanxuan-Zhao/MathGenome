import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.DerivedSchemeSections
import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
import Mathlib.AlgebraicGeometry.Morphisms.Affine

open AlgebraicGeometry CategoryTheory Limits

universe u

namespace Specs.SchemeFoundations.AffineAcyclicity

open Specs.SchemeFoundations.DerivedSchemeSections

/-- Higher cohomology of any quasi-coherent module on an affine scheme vanishes. -/
def affineAcyclicityType : Prop :=
  ∀ (X : Scheme.{u}) [IsAffine X] (F : X.Modules) [F.IsQuasicoherent]
    (q : ℕ), 0 < q → IsZero ((cohomologyValue (⊤ : X.Opens) q).obj F)

/-- An affine morphism has vanishing higher direct images on quasi-coherent modules. -/
def affinePushforwardAcyclicityType : Prop :=
  ∀ {X Y : Scheme.{u}} (f : X ⟶ Y) [IsAffineHom f] (F : X.Modules)
    [F.IsQuasicoherent] (q : ℕ), 0 < q → IsZero ((higherDirectImageValue f q).obj F)

end Specs.SchemeFoundations.AffineAcyclicity
