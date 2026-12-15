import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.OrbitChain
import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.Words
import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.Coarse
import Mathlib.GroupTheory.Finiteness

open scoped NNReal

namespace Geo05.OrbitWordsSpec

open Specs.Geo05 (displacementSet HasFiniteDisplacements IsOrbitNet
  wordDist wordNormedGroup IsQuasiIsometry)
open SegmentSpec (Geodesic)

universe u v

/-- The short displacement set is a finite generating set whose word metric
satisfies the stated bounds for the orbit map. -/
def orbitWordQuasiIsometry : Prop :=
  ∀ {G : Type u} {X : Type v}
    [Group G] [MetricSpace X] [MulAction G X] [IsIsometricSMul G X]
    (o : X) (R : ℝ≥0), Geodesic X → IsOrbitNet G o R →
    HasFiniteDisplacements G o →
    let S := displacementSet G o (2 * R + 1)
    S.Finite ∧ Group.FG G ∧
      ∃ hS : Subgroup.closure S = ⊤,
        (∀ g h : G, wordDist hS g h - 1 ≤ dist (g • o) (h • o) ∧
          dist (g • o) (h • o) ≤ (2 * (R : ℝ) + 1) * wordDist hS g h) ∧
        (letI : NormedGroup G := wordNormedGroup hS
         IsQuasiIsometry (fun g : G => g • o))

end Geo05.OrbitWordsSpec
