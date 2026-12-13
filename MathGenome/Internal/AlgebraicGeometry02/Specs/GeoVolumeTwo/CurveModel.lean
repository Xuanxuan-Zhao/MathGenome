import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.Normalization
import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.NormalCurveFieldEquivalence
import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.NormalCurveExtension
import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.NormalCurvesOverPerfectFields
import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.FiniteProjectiveLineModel
import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.CartierAndWeilDivisors

open AlgebraicGeometry CategoryTheory TopologicalSpace
open SchemeFoundations.Specs.IntegralCurves
open Specs.SchemeFoundations.IntegralSchemeNormalization
open Specs.SchemeFoundations.NormalSchemes
open Specs.SchemeFoundations.RelativeProjectiveSpace (projectiveSpace)
open SchemeFoundations.Specs.IntegralSchemeDimension (functionFieldAlgebra)
universe u
namespace Specs.GeoVolumeTwo.CurveModel

def equivalence : Prop := Specs.SchemeFoundations.NormalCurveFieldEquivalence.antiEquivalenceType.{u}
def nonconstantIff : Prop := dominantIffNonconstantType.{u}
def uniqueHom : Prop := SchemeFoundations.Specs.NormalCurveExtension.existsUniqueCurveHomType.{u}
def projective : Prop := Specs.SchemeFoundations.NormalCurveFieldEquivalence.projectiveType.{u}
def finiteModel : Prop := Specs.SchemeFoundations.FiniteProjectiveLineModel.finiteModelType.{u}
def smooth : Prop := Specs.SchemeFoundations.NormalCurvesOverPerfectFields.smoothType.{u}
def orders : Prop := SchemeFoundations.DivisorSpecs.NormalizedOrder.{u}

def closedDVR : Prop :=
  ∀ {k : Type u} [Field k] {X : Scheme.{u}} (p : X ⟶ Spec (.of k)),
    (h : isCurve p) → isNormal X →
    letI := h.1
    ∀ x : X, IsClosed ({x} : Set X) →
      Order.coheight x = 1 ∧ IsDiscreteValuationRing (X.presheaf.stalk x)

def extend : Prop :=
  ∀ {k : Type u} [Field k] {X Y : Scheme.{u}} (p : X ⟶ Spec (.of k))
    (q : Y ⟶ Spec (.of k)) [IsProper q] (h : isCurve p), isNormal X →
    letI := h.1
    ∀ g : Spec X.functionField ⟶ Y, g ≫ q = genericPointMorphism X ≫ p →
      ∃! f : X ⟶ Y, f ≫ q = p ∧ genericPointMorphism X ≫ f = g

def finiteDominant : Prop :=
  ∀ {k : Type u} [Field k] {X Y : Scheme.{u}} (p : X ⟶ Spec (.of k))
    (q : Y ⟶ Spec (.of k)) [IsProper p] [IsProper q], isCurve p → isCurve q →
    ∀ f : X ⟶ Y, f ≫ q = p → IsDominant f → IsFinite f

def completion : Prop :=
  ∀ {k : Type u} [Field k] {X : Scheme.{u}} (p : X ⟶ Spec (.of k)) (h : isCurve p),
    letI := h.1
    letI := functionFieldAlgebra p
    ∃ C : NormalProperCurve k,
      (letI := functionFieldAlgebra C.structureMap
       Nonempty (C.scheme.functionField ≃ₐ[k] X.functionField)) ∧
      (IsSeparated p → ∃ j : normalization X ⟶ C.scheme,
        j ≫ C.structureMap = fromNormalization X ≫ p ∧ IsOpenImmersion j ∧
        Set.Finite (Set.range j)ᶜ)

def normalOpen : Prop :=
  ∀ {k : Type u} [Field k] {X : Scheme.{u}} (p : X ⟶ Spec (.of k))
    [IsSeparated p], isCurve p → isNormal X →
    ∃ (C : NormalProperCurve k) (j : X ⟶ C.scheme),
      j ≫ C.structureMap = p ∧ IsOpenImmersion j ∧ Set.Finite (Set.range j)ᶜ

def smoothConnected : Prop :=
  ∀ {k : Type u} [Field k] [IsAlgClosed k] {X : Scheme.{u}}
    (p : X ⟶ Spec (.of k)) [IsProper p] [Smooth p] [ConnectedSpace X],
    topologicalKrullDim X = 1 → IsIntegral X ∧ isNormal X ∧
      (∃ f : X ⟶ (projectiveSpace (Spec (.of k)) 1).left,
        f ≫ (projectiveSpace (Spec (.of k)) 1).hom = p ∧ IsFinite f ∧ IsDominant f) ∧
      ∃ (n : ℕ) (j : Over.mk p ⟶ projectiveSpace (Spec (.of k)) n), IsClosedImmersion j.left

end Specs.GeoVolumeTwo.CurveModel
