import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.DerivedSchemeSections
import Mathlib.AlgebraicGeometry.Modules.Tilde
import Mathlib.AlgebraicGeometry.Limits

open AlgebraicGeometry CategoryTheory TopologicalSpace

universe u

namespace Specs.SchemeFoundations.VanishingIdealAffineNeighborhoods

/-- Vanishing of first cohomology for each quasi-coherent ideal of the
structure sheaf, presented by its inclusion as a sheaf of modules. -/
def IdealCohomologyVanishes (X : Scheme.{u}) : Prop :=
  ∀ (I : X.Modules) (ι : I ⟶ SheafOfModules.unit X.ringCatSheaf),
    Mono ι → I.IsQuasicoherent →
      Limits.IsZero
        ((Specs.SchemeFoundations.DerivedSchemeSections.cohomologyValue
          (⊤ : X.Opens) 1).obj I)

/-- Each affine neighborhood of a closed point contains an affine principal
neighborhood defined by a global section. -/
def closed_point_affine_neighborhood : Prop :=
  ∀ (X : Scheme.{u}) [CompactSpace X], IdealCohomologyVanishes X →
    ∀ (x : X) (U : X.Opens), IsClosed ({x} : Set X) → IsAffineOpen U → x ∈ U →
      ∃ f : Γ(X, ⊤),
        x ∈ X.basicOpen f ∧ X.basicOpen f ≤ U ∧ IsAffineOpen (X.basicOpen f)

/-- A quasi-compact scheme with this vanishing has a finite cover by affine
principal opens of global functions. The empty cover is allowed. -/
def finite_principal_affine_cover : Prop :=
  ∀ (X : Scheme.{u}) [CompactSpace X], IdealCohomologyVanishes X →
    ∃ (n : ℕ) (f : Fin n → Γ(X, ⊤)),
      (∀ i, IsAffineOpen (X.basicOpen (f i))) ∧
        (⨆ i, X.basicOpen (f i)) = ⊤

/-- The empty scheme is affine, including in the absence of any cohomological
hypothesis. -/
def empty_scheme_affine : Prop :=
  ∀ (X : Scheme.{u}) [IsEmpty X], IsAffine X

end Specs.SchemeFoundations.VanishingIdealAffineNeighborhoods
