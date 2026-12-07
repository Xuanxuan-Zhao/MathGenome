import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.ProperPushforwardOnChow
import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.FlatPullbackOnChow

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry

universe u

namespace Specs.SchemeFoundations.ProperFlatChowBaseChange

open _root_.SchemeFoundations.ChowCycleSpecs
open _root_.SchemeFoundations.Specs.ProperPushforwardOnChow (LiftsProperPush)
open FlatPullbackOnChow (PreservesRelations quotientPull)
open CartierRestrictionOfCycles (noetherianSource)

noncomputable section

local instance (X : Scheme.{u}) [IsNoetherian X] (r : ℤ) : AddCommGroup (Chow X r) :=
  inferInstanceAs (AddCommGroup (Cycles X r ⧸ RationalEquivalence X r))

/-- In a Cartesian square the flat pullback of the proper pushforward agrees
with the proper pushforward of the flat pullback on cycles. -/
def cycleBaseChangeType : Prop :=
  ∀ {k : Type u} [Field k] {X Y X' Y' : Scheme.{u}}
    (p : Y ⟶ Spec (.of k)) [LocallyOfFiniteType p] [QuasiCompact p]
    (f : X ⟶ Y) (g : Y' ⟶ Y) [IsProper f] [Flat g]
    [LocallyOfFiniteType g] [QuasiCompact g]
    (g' : X' ⟶ X) (f' : X' ⟶ Y') (sq : IsPullback g' f' f g),
    letI : Flat g' := MorphismProperty.of_isPullback (P := @Flat) sq.flip inferInstance
    letI : IsProper f' := MorphismProperty.of_isPullback (P := @IsProper) sq inferInstance
    letI := noetherianSource p
    letI := noetherianSource f
    letI := noetherianSource g
    letI := noetherianSource f'
    ∀ (e : ℕ) (he : PureRelativeDimension g e),
      ∃ he' : PureRelativeDimension g' e, ∀ r : ℤ,
        (flatPull g r e he).comp (properPush f r) =
          (properPush f' (r + (e : ℤ))).comp (flatPull g' r e he')

/-- The same identity for the induced operations on Chow groups. -/
def chowBaseChangeType : Prop :=
  ∀ {k : Type u} [Field k] {X Y X' Y' : Scheme.{u}}
    (p : Y ⟶ Spec (.of k)) [LocallyOfFiniteType p] [QuasiCompact p]
    (f : X ⟶ Y) (g : Y' ⟶ Y) [IsProper f] [Flat g]
    [LocallyOfFiniteType g] [QuasiCompact g]
    (g' : X' ⟶ X) (f' : X' ⟶ Y') (sq : IsPullback g' f' f g),
    letI : Flat g' := MorphismProperty.of_isPullback (P := @Flat) sq.flip inferInstance
    letI : IsProper f' := MorphismProperty.of_isPullback (P := @IsProper) sq inferInstance
    letI := noetherianSource p
    letI := noetherianSource f
    letI := noetherianSource g
    letI := noetherianSource f'
    ∀ (e : ℕ) (he : PureRelativeDimension g e),
      ∃ he' : PureRelativeDimension g' e, ∀ r : ℤ,
        ∃ (P : Chow X r →+ Chow Y r)
          (P' : Chow X' (r + (e : ℤ)) →+ Chow Y' (r + (e : ℤ)))
          (hg : PreservesRelations g r e he)
          (hg' : PreservesRelations g' r e he'),
          LiftsProperPush f r P ∧ LiftsProperPush f' (r + (e : ℤ)) P' ∧
            (quotientPull g r e he hg).comp P =
              P'.comp (quotientPull g' r e he' hg')

end

end Specs.SchemeFoundations.ProperFlatChowBaseChange
