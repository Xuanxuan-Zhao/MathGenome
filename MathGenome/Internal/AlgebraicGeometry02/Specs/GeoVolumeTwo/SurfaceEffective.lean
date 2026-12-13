import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.SurfacePairing

open AlgebraicGeometry CategoryTheory
open Specs.SchemeFoundations.SurfaceDivisorIntersection
universe u

namespace Specs.GeoVolumeTwo.SurfaceEffective
open _root_.GeoVolumeTwo

/-- The effective multiple in the converse of SUR07. -/
def effectiveMultiple : Prop :=
  ∀ {k : Type u} [Field k] [IsAlgClosed k] {X : Scheme.{u}} [IsIntegral X] [IsNoetherian X]
    (p : X ⟶ Spec (.of k)) [Smooth p], ClassicallyProjective p →
    ∀ {hd : topologicalKrullDim X = 2} (A : SurfaceChow p hd) (D : CartierDiv X),
      0 < intersectionPairingValue A (divisorClass D) (divisorClass D) →
      (∀ {C : Scheme.{u}} (i : C ⟶ X) [IsClosedImmersion i] [IsIntegral C],
        topologicalKrullDim C = 1 →
        ∀ (h : IsEffectiveCartier i.ker) (E : CartierDiv X), RepresentsEffective ⟨i.ker, h⟩ E →
          0 < intersectionPairingValue A (divisorClass D) (divisorClass E)) →
      ∃ n : ℕ, 0 < n ∧ ∃ (I : EffectiveCartier X) (E : CartierDiv X),
        Nonempty I.val.subscheme ∧ RepresentsEffective I E ∧
        divisorClass E = divisorClass (n • D)

end Specs.GeoVolumeTwo.SurfaceEffective
