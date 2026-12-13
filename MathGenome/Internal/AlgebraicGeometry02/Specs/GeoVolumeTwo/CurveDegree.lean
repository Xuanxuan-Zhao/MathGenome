import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.Curves
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.LineMaps
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.Normalization
import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme

open AlgebraicGeometry CategoryTheory
open SchemeFoundations.LineBundleSpecs (unit IsLineBundle)
open SchemeFoundations.Specs.IntegralCurves (genericStalkMap)
open Specs.SchemeFoundations.RelativeProjectiveSpace (StandardCharts)
open Specs.SchemeFoundations.RepresentableProjectivePoints (Tuple IsUniversal)
open Specs.SchemeFoundations.IntegralSchemeNormalization (fromNormalization)
universe u
noncomputable section
namespace Specs.GeoVolumeTwo.CurveDegree
open _root_.GeoVolumeTwo

def comparison : Prop :=
  ∀ {k : Type u} [Field k] {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X]
    (p : X ⟶ Spec (.of k)) [IsProper p], IsIntegralCurve p →
    ∀ (D : CartierDiv X) (L : LineBundle X), Nonempty (associatedModule D ≅ L.val) →
      lineBundleDegree p L = cartierDegree p D

def additive : Prop :=
  ∀ {k : Type u} [Field k] {X : Scheme.{u}} (p : X ⟶ Spec (.of k)) [IsProper p],
    IsIntegralCurve p → ∀ (L M : LineBundle X) (h : IsLineBundle (tensor L.val M.val)),
    lineBundleDegree p ⟨_, h⟩ = lineBundleDegree p L + lineBundleDegree p M

def fieldExtension : Prop :=
  ∀ {k K : Type u} [Field k] [Field K] [Algebra k K] {X : Scheme.{u}}
    (p : X ⟶ Spec (.of k)) [IsProper p] (L : LineBundle X),
    let g := Spec.map (CommRingCat.ofHom (algebraMap k K))
    ∀ h : IsLineBundle ((moduleBaseChange (Over.mk p) g).obj L.val),
      lineBundleDegree (structureMap (Over.mk p) g) ⟨_, h⟩ = lineBundleDegree p L

def finitePullback : Prop :=
  ∀ {k : Type u} [Field k] {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y]
    (p : X ⟶ Spec (.of k)) [IsProper p] (q : Y ⟶ Spec (.of k)) [IsProper q],
    IsIntegralCurve p → IsIntegralCurve q →
    ∀ (f : X ⟶ Y) [IsFinite f] [IsDominant f], f ≫ q = p →
    ∀ (L : LineBundle Y) (h : IsLineBundle ((modulePullback f).obj L.val)),
      letI := (genericStalkMap f).hom.toAlgebra
      lineBundleDegree p ⟨_, h⟩ =
        (Module.finrank Y.functionField X.functionField : ℤ) * lineBundleDegree q L

def normalization : Prop :=
  ∀ {k : Type u} [Field k] {X : Scheme.{u}} [IsIntegral X]
    (p : X ⟶ Spec (.of k)) [IsProper p], IsIntegralCurve p →
    ∀ (L : LineBundle X) (h : IsLineBundle ((modulePullback (fromNormalization X)).obj L.val)),
      lineBundleDegree (fromNormalization X ≫ p) ⟨_, h⟩ = lineBundleDegree p L

/-- Length over the base field of the zero scheme of a regular section. -/
def sectionLength : Prop :=
  ∀ {k : Type u} [Field k] {X : Scheme.{u}} (p : X ⟶ Spec (.of k)) [IsProper p],
    IsIntegralCurve p → ∀ (s : LineMaps.RegularSection X) (D : EffectiveCartier X),
    LineMaps.Defines s D → ∀ h : IsLineBundle (dual s.M.val),
    IsFinite (D.val.subschemeι ≫ p) ∧
    lineBundleDegree p ⟨_, h⟩ =
      (cohomologyDimension (D.val.subschemeι ≫ p) (unit D.val.subscheme) 0 : ℤ)

def projectiveLine : Prop :=
  ∀ {k : Type u} [Field k] (C : StandardCharts (Spec (.of k)) 1)
    (q : Tuple (projectiveSpace (Spec (.of k)) 1).left 1), IsUniversal C q →
    lineBundleDegree (projectiveSpace (Spec (.of k)) 1).hom q.line = 1

end Specs.GeoVolumeTwo.CurveDegree
