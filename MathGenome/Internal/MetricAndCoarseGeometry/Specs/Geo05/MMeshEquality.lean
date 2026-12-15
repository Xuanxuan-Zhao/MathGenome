import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.MCouplings
import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.Segments

/-! The mesh equality used in the converse displacement-plan construction of D03.02. -/

open MeasureTheory unitInterval
open Geo05.Specs.MCouplings

universe u

namespace Geo05.Specs.MMeshEquality

/-- Vertex `i` of the mesh with `n` subintervals, at time `i/n`. -/
noncomputable def meshTime {n : ℕ} (i : Fin (n + 1)) : I :=
  ⟨(i.val : ℝ) / n, div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _),
    div_le_one_of_le₀ (Nat.cast_le.mpr (Nat.lt_succ_iff.mp i.isLt)) (Nat.cast_nonneg _)⟩

/-- Any law on the mesh with the given marginals and optimal consecutive couplings has an
optimal endpoint coupling and is concentrated on constant-speed meshes. The Wasserstein
metric can be supplied by any instance with the prescribed distance. -/
def optimalMeshEndpoints : Prop :=
  ∀ {X : Type u} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [CompactSpace X]
    (m : MetricSpace (wassersteinSpaceValue X)),
    letI := m
    (∀ a b : wassersteinSpaceValue X,
      dist a b = w2Value (wassersteinEquivValue X a) (wassersteinEquivValue X b)) →
    ∀ {a b : wassersteinSpaceValue X} (p : SegmentSpec.GeodesicSegment a b)
      (n : ℕ), 0 < n →
    ∀ (P : ProbabilityMeasure (Fin (n + 1) → X)),
      (∀ i, P.map (fun z => z i) = wassersteinEquivValue X (p.val (meshTime i))) →
      (∀ i : Fin n, isOptimalCouplingValue
        (wassersteinEquivValue X (p.val (meshTime i.castSucc)))
        (wassersteinEquivValue X (p.val (meshTime i.succ)))
        (P.map (fun z => (z i.castSucc, z i.succ)))) →
      isOptimalCouplingValue (wassersteinEquivValue X a) (wassersteinEquivValue X b)
        (P.map (fun z => (z 0, z (Fin.last n)))) ∧
      (∀ᵐ z ∂P.toMeasure, ∀ i j : Fin (n + 1),
        dist (z i) (z j) =
          |(i.val : ℝ) - j.val| * dist (z 0) (z (Fin.last n)) / n)

end Geo05.Specs.MMeshEquality
