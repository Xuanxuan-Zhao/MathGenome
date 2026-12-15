import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.Actions
import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.Segments
import Mathlib.Algebra.BigOperators.Group.List.Defs
import Mathlib.Algebra.Group.Subgroup.Lattice

/-! The short displacement generators in the Švarc–Milnor argument. -/

open scoped NNReal

namespace Geo05.OrbitChainSpec

open Specs.Geo05 (displacementSet IsOrbitNet)
open SegmentSpec (Geodesic)

universe u v


/-- The displacement set of radius (2R+1) is closed under inversion. -/
def shortDisplacement_inv : Prop :=
  ∀ {G : Type u} {X : Type v}
    [Group G] [MetricSpace X] [MulAction G X] [IsIsometricSMul G X]
    (o : X) (R : ℝ≥0) (g : G),
    g ∈ displacementSet G o (2 * R + 1) → g⁻¹ ∈ displacementSet G o (2 * R + 1)

/-- Every element admits a short ordered word in the displacement set. -/
def exists_short_word : Prop :=
  ∀ {G : Type u} {X : Type v}
    [Group G] [MetricSpace X] [MulAction G X] [IsIsometricSMul G X]
    (o : X) (R : ℝ≥0), Geodesic X → IsOrbitNet G o R →
    ∀ g : G, ∃ w : List G,
      (∀ s ∈ w, s ∈ displacementSet G o (2 * R + 1)) ∧
      w.prod = g ∧ (w.length : ℝ) ≤ dist o (g • o) + 1

/-- These displacements generate the full group for a net orbit. -/
def shortDisplacement_closure : Prop :=
  ∀ {G : Type u} {X : Type v}
    [Group G] [MetricSpace X] [MulAction G X] [IsIsometricSMul G X]
    (o : X) (R : ℝ≥0), Geodesic X → IsOrbitNet G o R →
    Subgroup.closure (displacementSet G o (2 * R + 1)) = ⊤

end Geo05.OrbitChainSpec
