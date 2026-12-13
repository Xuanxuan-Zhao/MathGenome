import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.EtaCurveLocalSystem

open AlgebraicGeometry CategoryTheory Limits GeoVolumeTwo GeoVolumeTwo.Etale
open GeoVolumeTwo.Etale.Derived
universe u
namespace Specs.GeoVolumeTwo.ETAA02
attribute [local instance] HasDerivedCategory.standard
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

/-- Field extension on small étale cohomology, with the canonical restriction
to the inverse image of a stalkwise torsion abelian sheaf. -/
def restriction : Prop :=
  ∀ {k : Type u} [Field k] [IsSepClosed k] {X : Scheme.{u}}
    (p : X ⟶ Spec (.of k)) [IsProper p], HasDimensionAtMostOne X →
    ∀ (K : Type u) [Field K] [IsSepClosed K] [Algebra k K]
      (F : AbSheaf X), torsionAb F → ∀ n : ℕ,
      let f := pullback.fst p (QC.specMap (k := k) K)
      ∀ {c : continuousChange.{u}} (s : Derived.System AddCommGrpCat.{u} c)
        (hf : IsIso (Derived.comparison (Slice.sectionsIso AddCommGrpCat.{u} c f))),
        IsIso (Slice.pullCohomology s f hf (M := F) (𝟙 _) n)

end Specs.GeoVolumeTwo.ETAA02
