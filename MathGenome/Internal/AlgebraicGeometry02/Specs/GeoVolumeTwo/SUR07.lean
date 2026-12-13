import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.SurfacePairing

open AlgebraicGeometry CategoryTheory
open Specs.SchemeFoundations.SurfaceDivisorIntersection
universe u

open Specs.SchemeFoundations.SurfaceHodgeIndex (IsAmpleDivisor)
namespace Specs.GeoVolumeTwo.SUR07
open _root_.GeoVolumeTwo
def criterion : Prop :=
  ∀ {k : Type u} [Field k] [IsAlgClosed k] {X : Scheme.{u}} [IsIntegral X] [IsNoetherian X]
    (p : X ⟶ Spec (.of k)) [Smooth p], ClassicallyProjective p →
    ∀ {hd : topologicalKrullDim X = 2} (A : SurfaceChow p hd) (D : CartierDiv X),
      IsAmpleDivisor D ↔
      0 < intersectionPairingValue A (divisorClass D) (divisorClass D) ∧
      ∀ {C : Scheme.{u}} (i : C ⟶ X) [IsClosedImmersion i] [IsIntegral C],
        topologicalKrullDim C = 1 →
        ∀ (h : IsEffectiveCartier i.ker) (E : CartierDiv X), RepresentsEffective ⟨i.ker, h⟩ E →
          0 < intersectionPairingValue A (divisorClass D) (divisorClass E)

end Specs.GeoVolumeTwo.SUR07
