import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.OrbitWords

open scoped NNReal

namespace Geo05.OrbitGeneralSpec

open SegmentSpec (Geodesic)
open Specs.Geo05 (IsOrbitNet HasFiniteDisplacements wordNormedGroup IsQuasiIsometry)

universe u v

/-- One net orbit with finite bounded displacement sets suffices for finite
generation and for every orbit map to be a quasi-isometry in every finite
generating-set word metric. The given basepoint supplies nonemptiness. -/
def orbitQuasiIsometry : Prop :=
  ∀ {G : Type u} {X : Type v}
    [Group G] [MetricSpace X] [MulAction G X] [IsIsometricSMul G X]
    (o : X) (R : ℝ≥0), Geodesic X → IsOrbitNet G o R →
    HasFiniteDisplacements G o →
    Group.FG G ∧
      ∀ (x : X) {T : Set G}, T.Finite → ∀ hT : Subgroup.closure T = ⊤,
        letI : NormedGroup G := wordNormedGroup hT
        IsQuasiIsometry (fun g : G => g • x)

end Geo05.OrbitGeneralSpec
