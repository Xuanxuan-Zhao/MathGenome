import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.Lines
import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.CartierWeilComparison

open AlgebraicGeometry CategoryTheory Order
open SchemeFoundations SchemeFoundations.DivisorSpecs
universe u
noncomputable section

namespace Specs.GeoVolumeTwo.Divisors

def finiteSupport : Prop :=
  ∀ (X : Scheme.{u}) [AlgebraicGeometry.IsNoetherian X] (D : WeilDiv X),
    (Function.support (weilCoefficient D)).Finite ∧
    ∀ x : X, weilCoefficient D x ≠ 0 → coheight x = 1

def sectionCriterion : Prop :=
  ∀ (X : Scheme.{u}) [IsIntegral X] [IsLocallyNoetherian X],
    Specs.SchemeFoundations.NormalSchemes.isNormal X →
    ∀ w : CartierDiv X →+ WeilDiv X,
    (∀ (D : CartierDiv X) (V : X.Opens) (f : X.functionFieldˣ), HasEquation D V f →
      ∀ x : V, weilCoefficient (w D) x.1 = Scheme.ord f.val x.1) →
    ∀ (D : CartierDiv X) (U : X.Opens) (a : X.functionField),
    (∃ s : FractionalSection D U, ∀ x : U, fractionalValue s x = a) ↔
      a = 0 ∨ ∀ x : U, coheight x.1 = 1 →
        0 ≤ Scheme.ord a x.1 + weilCoefficient (w D) x.1

def sectionsIdentification : Prop :=
  ∀ (X : Scheme.{u}) [IsIntegral X] (D : CartierDiv X),
    IsIso (toAssociatedModule D) ∧
    ∀ (U : X.Opens) (s : FractionalSection D U),
      ∃ a : X.functionField, ∀ x : U, fractionalValue s x = a

def WeilDivType := SchemeFoundations.DivisorSpecs.weilDivType.{u}
def WeilDivValue : WeilDivType.{u} := @SchemeFoundations.DivisorSpecs.WeilDiv.{u}

def WeilClassGroupType := SchemeFoundations.DivisorSpecs.weilClassGroupType.{u}
def WeilClassGroupValue : WeilClassGroupType.{u} := @SchemeFoundations.DivisorSpecs.WeilClassGroup.{u}

def principalWeilSubgroupType := SchemeFoundations.DivisorSpecs.principalWeilSubgroupType.{u}
def principalWeilSubgroupValue : principalWeilSubgroupType.{u} := @SchemeFoundations.DivisorSpecs.PrincipalWeil.{u}

def weilCoefficientType := SchemeFoundations.DivisorSpecs.weilCoefficientType.{u}
def weilCoefficientValue : weilCoefficientType.{u} := @SchemeFoundations.DivisorSpecs.weilCoefficient.{u}

def cartierPicard : Prop := SchemeFoundations.CartierPicardSpecs.Comparison.{u}
def comparison : Prop := SchemeFoundations.CartierWeilSpecs.Comparison.{u}
def heightOneDVR : Prop := SchemeFoundations.CartierWeilSpecs.HeightOneDVR.{u}
def normalizedOrder : Prop := SchemeFoundations.DivisorSpecs.NormalizedOrder.{u}
def principalComparison : Prop := SchemeFoundations.DivisorSpecs.PrincipalWeilComparison.{u}
def associatedLine : Prop := SchemeFoundations.DivisorSpecs.AssociatedLine.{u}

end Specs.GeoVolumeTwo.Divisors
