import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.EtaTrace
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.EtaQCoh

open AlgebraicGeometry CategoryTheory Limits GeoVolumeTwo GeoVolumeTwo.Etale
open GeoVolumeTwo.Etale.Derived
open scoped TensorProduct
universe u
noncomputable section
attribute [local instance] HasDerivedCategory.standard
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

namespace Specs.GeoVolumeTwo.EtaPrimeInvertible
def result : Prop :=
  ∀ {k : Type u} [Field k] [IsAlgClosed k] {X : Scheme.{u}}
      (π : X ⟶ Spec (.of k)) [ConnectedSpace X], IsSmoothProjectiveCurve π →
      ∀ (K : Type u) [Field K] [IsAlgClosed K] [Algebra k K]
        (l : ℕ), l.Prime → IsUnit (l : k) → ∀ n : ℕ,
        let f := pullback.fst π (QC.specMap (k := k) K)
        let M := (constantAb X).obj (AddCommGrpCat.of (cyclicCoefficients X l))
        ∀ {c : continuousChange.{u}} (s : Derived.System AddCommGrpCat.{u} c)
          (hf : IsIso (Derived.comparison (Slice.sectionsIso AddCommGrpCat.{u} c f))),
          IsIso (Slice.pullCohomology s f hf (M := M) (𝟙 _) n)
end Specs.GeoVolumeTwo.EtaPrimeInvertible
