import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.SurfaceRiemannRoch

open AlgebraicGeometry CategoryTheory

universe u

namespace Specs.SchemeFoundations.SurfaceHodgeIndex

open _root_.SchemeFoundations.DivisorSpecs (CartierDiv associatedModule)
open _root_.SchemeFoundations.LineBundleSpecs (IsAmple IsLineBundle)
open ClassicalProjectiveMorphisms (ClassicallyProjective)
open SurfaceDivisorIntersection
  (SurfaceChow RepresentsEffective divisorClass intersectionPairingValue)

/-- A Cartier divisor is ample when its associated invertible sheaf is ample. -/
def IsAmpleDivisor {X : Scheme.{u}} [IsIntegral X] [CompactSpace X]
    (H : CartierDiv X) : Prop :=
  ∃ h : IsLineBundle (associatedModule H), IsAmple ⟨associatedModule H, h⟩

/-- A divisor is numerically trivial when its intersection with every integral
closed curve is zero. The effective Cartier representative is specified by
its local equations. -/
def IsNumericallyTrivial {k : Type u} [Field k] {X : Scheme.{u}} [IsIntegral X]
    [IsNoetherian X] {p : X ⟶ Spec (.of k)} {hd : topologicalKrullDim X = 2}
    (A : SurfaceChow p hd) (D : CartierDiv X) : Prop :=
  ∀ {C : Scheme.{u}} (i : C ⟶ X) [IsClosedImmersion i] [IsIntegral C],
    topologicalKrullDim C = 1 →
    ∀ (h : _root_.SchemeFoundations.DivisorSpecs.IsEffectiveCartier i.ker)
      (E : CartierDiv X), RepresentsEffective ⟨i.ker, h⟩ E →
        intersectionPairingValue A (divisorClass D) (divisorClass E) = 0

/-- The Riemann–Roch formula in SUR03, with denominators cleared. -/
def RiemannRochStatement : Prop :=
  SurfaceRiemannRoch.RiemannRochStatement.{u}

/-- The Hodge index inequality and its equality criterion in SUR03.
There is no restriction on the characteristic. -/
def HodgeIndexStatement : Prop :=
  ∀ (k : Type u) [Field k] [IsAlgClosed k] (X : Scheme.{u}) [IsIntegral X]
    (p : X ⟶ Spec (.of k)) [Smooth p], ClassicallyProjective p →
    ∀ hd : topologicalKrullDim X = 2,
      ∃ hX : IsNoetherian X, letI := hX
      Nonempty (SurfaceChow p hd) ∧
        ∀ (A : SurfaceChow p hd) (H D : CartierDiv X), IsAmpleDivisor H →
          intersectionPairingValue A (divisorClass D) (divisorClass H) = 0 →
          intersectionPairingValue A (divisorClass D) (divisorClass D) ≤ 0 ∧
            (intersectionPairingValue A (divisorClass D) (divisorClass D) = 0 ↔
              IsNumericallyTrivial A D)

end Specs.SchemeFoundations.SurfaceHodgeIndex
