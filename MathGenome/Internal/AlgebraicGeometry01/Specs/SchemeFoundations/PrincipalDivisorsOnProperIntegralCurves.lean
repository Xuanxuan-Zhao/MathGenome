import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.ChowCycleGroups

open AlgebraicGeometry CategoryTheory

universe u

namespace SchemeFoundations.Specs.PrincipalDivisorsOnProperIntegralCurves

/-- The sum of the local orders, weighted by the degrees of the residue fields
over the given ground field, is zero for every nonzero rational function on
a proper integral curve. The order is the length-defined order. -/
def principalDegreeZeroType : Prop :=
  ∀ {k : Type u} [Field k] {C : Scheme.{u}} [IsIntegral C]
    (p : C ⟶ Spec (.of k)) [IsProper p] (_ : topologicalKrullDim C = 1)
    (a : C.functionFieldˣ),
    letI : IsLocallyNoetherian C := LocallyOfFiniteType.isLocallyNoetherian p
    ∑ᶠ x : C, (p.residueDegree x : ℤ) * Scheme.ord a.val x = 0

/-- The weighted degree vanishes on the associated zero-cycle. -/
def principalCycleDegreeZeroType : Prop :=
  ∀ {k : Type u} [Field k] {C : Scheme.{u}} [IsIntegral C]
    (p : C ⟶ Spec (.of k)) [IsProper p] (_ : topologicalKrullDim C = 1),
    letI : IsLocallyNoetherian C := LocallyOfFiniteType.isLocallyNoetherian p
    letI : CompactSpace C := QuasiCompact.compactSpace_of_compactSpace p
    ∀ D ∈ DivisorSpecs.PrincipalWeil C,
      ChowCycleSpecs.degree p (ChowCycleSpecs.cutCycle 0 D.val) = 0

end SchemeFoundations.Specs.PrincipalDivisorsOnProperIntegralCurves
