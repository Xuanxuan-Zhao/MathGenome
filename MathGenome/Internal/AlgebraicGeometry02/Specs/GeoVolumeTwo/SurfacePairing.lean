import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.Intersection
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.Divisors
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.CurveDegree
import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.SurfaceHodgeIndex

open AlgebraicGeometry CategoryTheory
open Specs.SchemeFoundations.SurfaceDivisorIntersection
open Specs.SchemeFoundations.SurfaceHodgeIndex (IsAmpleDivisor)
open SchemeFoundations.LineBundleSpecs (IsLineBundle)
open Specs.SchemeFoundations.IntegralSchemeNormalization (fromNormalization)
universe u

namespace Specs.GeoVolumeTwo.SurfacePairing
open _root_.GeoVolumeTwo

def existence : Prop := surfaceChowExistsType.{u}
def bilinear : Prop := symmetricBilinearType.{u}
def restriction : Prop := curveRestrictionType.{u}
def lengths : Prop := effectiveLengthType.{u}

def degrees : Prop :=
  ∀ {k : Type u} [Field k] [IsAlgClosed k] {X : Scheme.{u}} [IsIntegral X] [IsNoetherian X]
    (p : X ⟶ Spec (.of k)) [Smooth p], ClassicallyProjective p →
    ∀ {hd : topologicalKrullDim X = 2} (A : SurfaceChow p hd)
      {C : Scheme.{u}} (i : C ⟶ X) [IsClosedImmersion i] [IsIntegral C],
      topologicalKrullDim C = 1 →
      ∀ (h : IsEffectiveCartier i.ker) (E : CartierDiv X), RepresentsEffective ⟨i.ker, h⟩ E →
      ∀ D : CartierDiv X,
        let M := (modulePullback i).obj (associatedModule D)
        let n := intersectionPairingValue A (divisorClass D) (divisorClass E)
        ∃ (hm : IsLineBundle M)
          (hn : IsLineBundle ((modulePullback (fromNormalization C)).obj M)),
          n = lineBundleDegree (i ≫ p) ⟨M, hm⟩ ∧
          n = lineBundleDegree (fromNormalization C ≫ i ≫ p) ⟨_, hn⟩

def positive : Prop :=
  ∀ {k : Type u} [Field k] [IsAlgClosed k] {X : Scheme.{u}} [IsIntegral X] [IsNoetherian X]
    (p : X ⟶ Spec (.of k)) [Smooth p], ClassicallyProjective p →
    ∀ {hd : topologicalKrullDim X = 2} (A : SurfaceChow p hd) (D : CartierDiv X),
      (IsAmpleDivisor D ∨ ∃ h : IsLineBundle (associatedModule D), IsVeryAmple p ⟨_, h⟩) →
      0 < intersectionPairingValue A (divisorClass D) (divisorClass D) ∧
      ∀ {C : Scheme.{u}} (i : C ⟶ X) [IsClosedImmersion i] [IsIntegral C],
        topologicalKrullDim C = 1 →
        ∀ (h : IsEffectiveCartier i.ker) (E : CartierDiv X), RepresentsEffective ⟨i.ker, h⟩ E →
          0 < intersectionPairingValue A (divisorClass D) (divisorClass E)

end Specs.GeoVolumeTwo.SurfacePairing
