import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.CartierRestrictionOfCycles

open AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry

universe u

namespace Specs.SchemeFoundations.FlatPullbackPrincipalDescent

open _root_.SchemeFoundations.ChowCycleSpecs
open _root_.SchemeFoundations.DivisorSpecs
open CartierRestrictionOfCycles (noetherianSource)

noncomputable section

/-- Flat pullback carries each principal divisor cycle to a rational relation. -/
def principalPullbackType : Prop :=
  ∀ {k : Type u} [Field k] {X Y : Scheme.{u}}
    (p : Y ⟶ Spec (.of k)) [LocallyOfFiniteType p] [QuasiCompact p]
    (f : X ⟶ Y) [Flat f] [LocallyOfFiniteType f] [QuasiCompact f]
    (e : ℕ) (he : PureRelativeDimension f e),
    letI := noetherianSource p
    letI := noetherianSource f
    ∀ {Z : Scheme.{u}} (i : Z ⟶ Y) [IsClosedImmersion i] [IsIntegral Z]
      (r : ℤ), HasDimension (topologicalKrullDim Z) (r + 1) →
      letI := LocallyOfFiniteType.isLocallyNoetherian i
      ∀ D ∈ PrincipalWeil Z,
        flatPull f r e he (principalImage r i D) ∈ RationalEquivalence X (r + (e : ℤ))

end
end Specs.SchemeFoundations.FlatPullbackPrincipalDescent
