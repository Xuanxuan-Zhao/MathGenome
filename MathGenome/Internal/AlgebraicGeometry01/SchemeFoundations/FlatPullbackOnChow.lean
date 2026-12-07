import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.FlatPullbackOnChow
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.FlatCycleFunctoriality
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.FlatPullbackPrincipalDescent

open AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry

universe u

namespace SchemeFoundations.FlatPullbackOnChow

open ChowCycleSpecs Specs.SchemeFoundations.FlatPullbackOnChow
open Specs.SchemeFoundations.CartierRestrictionOfCycles (noetherianSource)

noncomputable section

theorem inverseImageDominates : inverseImageDominatesType.{u} :=
  FlatCycleFunctoriality.inverseImageDominates

theorem inverseImageMultiplicity : inverseImageMultiplicityType.{u} :=
  FlatCycleFunctoriality.inverseImageMultiplicity

theorem fundamentalCyclePullback : fundamentalCyclePullbackType.{u} :=
  FlatCycleFunctoriality.fundamentalCyclePullback

theorem pureRelativeDimensionComp : pureRelativeDimensionCompType.{u} :=
  FlatCycleFunctoriality.pureRelativeDimensionComp

theorem cyclePullbackComp : cyclePullbackCompType.{u} :=
  FlatCycleFunctoriality.cyclePullbackComp

theorem principalPullback : principalPullbackType.{u} :=
  FlatPullbackPrincipalDescent.principalPullback

theorem preservesRelations : preservesRelationsType.{u} := by
  intro k _ X Y p _ _ f _ _ _ e he r
  letI := noetherianSource p
  letI := noetherianSource f
  change AddSubgroup.closure _ ≤ (RationalEquivalence X _).comap (flatPull f r e he)
  apply (AddSubgroup.closure_le _).mpr
  rintro c ⟨Z, i, hi, hZ, hdim, D, hD, rfl⟩
  letI := hi
  letI := hZ
  exact principalPullback p f e he i r hdim D hD

theorem chowPullback : chowPullbackType.{u} := by
  intro k _ X Y p _ _ f _ _ _ e he r
  letI := noetherianSource p
  letI := noetherianSource f
  refine ⟨quotientPull f r e he (preservesRelations p f e he r), fun c ↦ rfl, ?_⟩
  intro F hF
  ext q
  obtain ⟨c, rfl⟩ := QuotientAddGroup.mk'_surjective (RationalEquivalence Y r) q
  exact hF c

private theorem quotient_mk_cast {W : Scheme.{u}} [IsNoetherian W] {a b : ℤ}
    (h : a = b) (c : Cycles W a) :
    cast (congrArg (Chow W) h) (QuotientAddGroup.mk' (RationalEquivalence W a) c) =
      QuotientAddGroup.mk' (RationalEquivalence W b) (cast (congrArg (Cycles W) h) c) := by
  subst b
  rfl

theorem chowPullbackComp : chowPullbackCompType.{u} := by
  intro k _ X Y Z p _ _ f _ _ _ g _ _ _ e d he hd hcomp r hf hg hfg q
  letI := noetherianSource p
  letI := noetherianSource g
  letI := noetherianSource f
  obtain ⟨c, rfl⟩ := QuotientAddGroup.mk'_surjective (RationalEquivalence Z r) q
  let h : r + (↑(d + e) : ℤ) = (r + (d : ℤ)) + (e : ℤ) := by omega
  change cast (congrArg (Chow X) h)
    (QuotientAddGroup.mk' (RationalEquivalence X _) (flatPull (f ≫ g) r (d + e) hcomp c)) =
      QuotientAddGroup.mk' (RationalEquivalence X ((r + (d : ℤ)) + (e : ℤ)))
        (flatPull f (r + (d : ℤ)) e he (flatPull g r d hd c))
  rw [quotient_mk_cast (W := X) h]
  exact congrArg (QuotientAddGroup.mk' (RationalEquivalence X _))
    (cyclePullbackComp p f g e d he hd hcomp r c)

end
end SchemeFoundations.FlatPullbackOnChow
