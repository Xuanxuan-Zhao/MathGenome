import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.SurfaceDivisorIntersection
import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.AssociatedAffineSheaves
import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.NormalSchemes

open AlgebraicGeometry CategoryTheory TopologicalSpace IsLocalRing
open scoped AlgebraicGeometry

universe u

namespace Specs.SchemeFoundations.ContractingLinearSystem

open AssociatedAffineSheaves (structureMap)
open ClassicalProjectiveMorphisms (ClassicallyProjective)
open NormalSchemes (isNormal)
open RelativeProjectiveSpace (projectiveSpace)
open SurfaceDivisorIntersection
open _root_.SchemeFoundations.DivisorSpecs (CartierDiv IsEffectiveCartier)

/-- Self-intersection of the Cartier divisor of the given closed curve in the Chow pairing. -/
def HasSelfIntersection {k : Type u} [Field k] {X E : Scheme.{u}} [IsIntegral X]
    (p : X ⟶ Spec (.of k)) (hn : topologicalKrullDim X = 2) (i : E ⟶ X)
    (n : ℤ) : Prop :=
  ∃ hX : IsNoetherian X, letI := hX
    ∃ (A : SurfaceChow p hn) (hI : IsEffectiveCartier i.ker) (D : CartierDiv X),
      RepresentsEffective ⟨i.ker, hI⟩ D ∧
        intersectionPairingValue A (divisorClass D) (divisorClass D) = n

/-- The specified morphism has the given curve as the set-theoretic fibre of a closed
rational point and restricts to an isomorphism on the complements. -/
structure IsContractionPoint {k : Type u} [Field k] {X E Y : Scheme.{u}}
    (i : E ⟶ X) (q : Y ⟶ Spec (.of k)) (g : X ⟶ Y)
    (y : Spec (.of k) ⟶ Y) : Prop where
  over : y ≫ q = 𝟙 _
  closed : IsClosed ({y (closedPoint k)} : Set Y)
  fiber : g ⁻¹' {y (closedPoint k)} = Set.range i
  off : IsIso (g ∣_ (⟨({y (closedPoint k)} : Set Y)ᶜ, closed.isOpen_compl⟩ : Y.Opens))

/-- Existence of the projective normal contraction in the first part of SUR-A04.
The dense open isomorphism of the specified map is given by `IsContractionPoint.off`.
The rational curve is presented by its isomorphism with the projective line over the base. -/
def contractionType : Prop :=
  ∀ {k : Type u} [Field k] [IsAlgClosed k] {X E : Scheme.{u}} [IsIntegral X]
    (p : X ⟶ Spec (.of k)) [Smooth p], ClassicallyProjective p →
    ∀ (hn : topologicalKrullDim X = 2) (i : E ⟶ X) [IsClosedImmersion i],
    Nonempty (Over.mk (i ≫ p) ≅ projectiveSpace (Spec (.of k)) 1) →
    HasSelfIntersection p hn i (-1) →
    ∃ (Y : Scheme.{u}) (q : Y ⟶ Spec (.of k)) (g : X ⟶ Y),
      g ≫ q = p ∧ IsIntegral Y ∧ isNormal Y ∧ topologicalKrullDim Y = 2 ∧
      ClassicallyProjective q ∧ IsProper g ∧ IsIso (structureMap g) ∧
      ∃! y : Spec (.of k) ⟶ Y, IsContractionPoint i q g y

end Specs.SchemeFoundations.ContractingLinearSystem
