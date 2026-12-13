import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.EtaCurveConstant

open AlgebraicGeometry CategoryTheory Limits GeoVolumeTwo GeoVolumeTwo.Etale
open GeoVolumeTwo.Etale.Derived
universe u
noncomputable section
attribute [local instance] HasDerivedCategory.standard
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

namespace Specs.GeoVolumeTwo.EtaCurveLocalSystem

/-- Prime-field coefficients are abelian sheaves killed by the prime.
The open immersion itself presents the smooth connected curve in X. -/
def restriction : Prop :=
  ∀ {k : Type u} [Field k] [IsAlgClosed k] {X : Scheme.{u}}
    (p : X ⟶ Spec (.of k)) [IsProper p], HasDimensionAtMostOne X →
    ∀ {U : Scheme.{u}} (j : U ⟶ X) [IsOpenImmersion j] [ConnectedSpace U],
      IsSmoothCurve (j ≫ p) →
      ∀ (K : Type u) [Field K] [IsAlgClosed K] [Algebra k K]
        (l : ℕ), l.Prime → ∀ L : AbSheaf U, finiteLocallyConstantAb L →
        l • 𝟙 L = 0 → ∀ n : ℕ,
        let f := pullback.fst p (QC.specMap (k := k) K)
        let M := (shriek AddCommGrpCat.{u} j).obj L
        ∀ {c : continuousChange.{u}} (s : Derived.System AddCommGrpCat.{u} c)
          (hf : IsIso (Derived.comparison (Slice.sectionsIso AddCommGrpCat.{u} c f))),
          IsIso (Slice.pullCohomology s f hf (M := M) (𝟙 _) n)

end Specs.GeoVolumeTwo.EtaCurveLocalSystem
