import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.ModuleData
import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.CartierAndWeilDivisors
import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.ClassicalProjectiveMorphisms
import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.RepresentableProjectivePoints

open AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry
open Specs.SchemeFoundations
open Specs.SchemeFoundations.RelativeProj (QCGradedAlgebra Gluing)
open Specs.SchemeFoundations.ProjTwistingLine (GeneratedInDegreeOne TwistingData)
open Specs.SchemeFoundations.RepresentableProjectivePoints (Tuple IsUniversal pullSection)
open Specs.SchemeFoundations.RelativeProjectiveSpace (StandardCharts)

universe u
noncomputable section
namespace GeoVolumeTwo

variable {X S : Scheme.{u}}

abbrev LineBundle := SchemeFoundations.LineBundleSpecs.LineBundle.{u}
abbrev Pic := SchemeFoundations.LineBundleSpecs.Pic.{u}
abbrev picClass := @SchemeFoundations.LineBundleSpecs.picClass.{u}
abbrev tensor := @SchemeFoundations.LineBundleSpecs.tensor.{u}
abbrev dual := @SchemeFoundations.LineBundleSpecs.dual.{u}
abbrev intPower := @SchemeFoundations.LineBundleSpecs.intPower.{u}
abbrev IsAmple := @SchemeFoundations.LineBundleSpecs.IsAmple.{u}

/-- Affine neighborhoods of the base suffice. Quasi-compactness is local here. -/
def IsRelativelyAmple (f : X ⟶ S) (L : LineBundle X) : Prop :=
  ∀ s : S, ∃ U : S.affineOpens, s ∈ U.1 ∧
    ∃ (_hc : CompactSpace (f ⁻¹ᵁ U.1).toScheme)
      (h : SchemeFoundations.LineBundleSpecs.IsLineBundle (L.val.restrict (f ⁻¹ᵁ U.1).ι)),
      @IsAmple _ _hc ⟨_, h⟩

abbrev ClassicallyProjective := @ClassicalProjectiveMorphisms.ClassicallyProjective.{u}
abbrev projectiveSpace := RelativeProjectiveSpace.projectiveSpace.{u}
abbrev relativeProj := RelativeProj.relativeProj.{u}

/-- The framed degree-one module on relative Proj in the degree-one generated case. -/
abbrev twisting (S : Scheme.{u}) (B : QCGradedAlgebra S) (_h : GeneratedInDegreeOne B) :=
  ProjTwistingLine.twisting S B

/-- The quotient is fixed on degree-one generators over every affine of the base. -/
def IsTautologicalQuotient {B : QCGradedAlgebra S} (h : GeneratedInDegreeOne B)
    {G : Gluing B (relativeProj S B)} (T : TwistingData G (twisting S B h))
    (q : (modulePullback (relativeProj S B).hom).obj (B.degree 1) ⟶ twisting S B h) : Prop :=
  Epi q ∧ ∀ (U : S.affineOpens) (m : Γ(B.degree 1, U.1)),
    q.app ((relativeProj S B).hom ⁻¹ᵁ U.1) (pullSection (relativeProj S B).hom m) =
      T.sections U (B.degreeSections U.1 1 m)

/-- The universal tuple consists of the coordinate sections of O(1). -/
def IsVeryAmple [IsAffine S] (p : X ⟶ S) (L : LineBundle X) : Prop :=
  ∃ (n : ℕ) (C : StandardCharts S n)
    (q : Tuple (projectiveSpace S n).left n) (i : Over.mk p ⟶ projectiveSpace S n),
    IsUniversal C q ∧ IsClosedImmersion i.left ∧
      Nonempty ((modulePullback i.left).obj q.line.val ≅ L.val)

abbrev CartierDiv := SchemeFoundations.DivisorSpecs.CartierDiv.{u}
abbrev associatedModule := @SchemeFoundations.DivisorSpecs.associatedModule.{u}
abbrev IsEffectiveCartier := @SchemeFoundations.DivisorSpecs.IsEffectiveCartier.{u}
abbrev EffectiveCartier := SchemeFoundations.DivisorSpecs.EffectiveCartier.{u}

end GeoVolumeTwo

namespace Specs.GeoVolumeTwo.Lines
open _root_.GeoVolumeTwo

def LineBundleType := Scheme.{u} → Type (u+1)
def PicType := Scheme.{u} → Type (u+1)
def picClassType := ∀ {X : Scheme.{u}}, LineBundle X → Pic X
def tensorType := ∀ {X : Scheme.{u}}, X.Modules → X.Modules → X.Modules
def dualType := ∀ {X : Scheme.{u}}, X.Modules → X.Modules
def intPowerType := ∀ {X : Scheme.{u}}, X.Modules → ℤ → X.Modules
def IsAmpleType := ∀ {X : Scheme.{u}} [CompactSpace X], LineBundle X → Prop
def IsRelativelyAmpleType := ∀ {X S : Scheme.{u}}, (X ⟶ S) → LineBundle X → Prop
def ClassicallyProjectiveType := ∀ {X S : Scheme.{u}}, (X ⟶ S) → Prop
def projectiveSpaceType := ∀ S : Scheme.{u}, ℕ → Over S
def relativeProjType := ∀ S : Scheme.{u}, QCGradedAlgebra S → Over S
def twistingType := ∀ (S : Scheme.{u}) (B : QCGradedAlgebra S),
  GeneratedInDegreeOne B → (relativeProj S B).left.Modules
def IsTautologicalQuotientType := ∀ {S : Scheme.{u}} {B : QCGradedAlgebra S}
    (h : GeneratedInDegreeOne B) {G : Gluing B (relativeProj S B)},
    TwistingData G (twisting S B h) →
    ((modulePullback (relativeProj S B).hom).obj (B.degree 1) ⟶ twisting S B h) → Prop
def IsVeryAmpleType := ∀ {X S : Scheme.{u}} [IsAffine S], (X ⟶ S) → LineBundle X → Prop
def CartierDivType := ∀ X : Scheme.{u}, [IsIntegral X] → Type u
def associatedModuleType := ∀ {X : Scheme.{u}} [IsIntegral X], CartierDiv X → X.Modules
def IsEffectiveCartierType := ∀ {X : Scheme.{u}}, X.IdealSheafData → Prop
def EffectiveCartierType := Scheme.{u} → Type u

end Specs.GeoVolumeTwo.Lines
