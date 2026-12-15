import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.KFirstVariation

open Filter Set
open scoped Topology

namespace Geo05.VariationEqualitySpec

open GermSpec HingeMonoSpec

universe u

/-- First variation at an interior point of a minimizing segment. The fixed
endpoints are those of `b` (toward `z`) and `c` (toward `w`). -/
def firstVariationEqOnType : Prop :=
  ∀ {X : Type u} [MetricSpace X] {p : X} {U : Set X},
    ComparisonSpec.cbbOn 0 U →
    ∀ (a b c : GermRepresentative p) {r : ℝ},
      staysThrough U a r →
      staysThrough U b b.length →
      staysThrough U c c.length →
      dist b.endpoint c.endpoint = b.length + c.length →
      Tendsto (fun s => (dist b.endpoint (a.point s) - dist b.endpoint p) / s)
        (𝓝[>] (0 : ℝ)) (𝓝 (-Real.cos (germAngle 0 a.toGerm b.toGerm)))

/-- The same equality with the minimizing extension given as a single
arclength-parametrized segment through the common basepoint. -/
def firstVariationEqOfExtensionOnType : Prop :=
  ∀ {X : Type u} [MetricSpace X] {p : X} {U : Set X},
    ComparisonSpec.cbbOn 0 U →
    ∀ (a b c : GermRepresentative p) {r : ℝ},
      staysThrough U a r →
      staysThrough U b b.length →
      staysThrough U c c.length →
      ∀ (σ : Icc (-c.length) b.length → X), Isometry σ →
        (∀ t (ht : t ∈ Icc 0 c.length),
          c.point t = σ ⟨-t, neg_le_neg ht.2, (neg_nonpos.mpr ht.1).trans b.length_pos.le⟩) →
        (∀ t (ht : t ∈ Icc 0 b.length),
          b.point t = σ ⟨t, (neg_nonpos.mpr c.length_pos.le).trans ht.1, ht.2⟩) →
        Tendsto (fun s => (dist b.endpoint (a.point s) - dist b.endpoint p) / s)
          (𝓝[>] (0 : ℝ)) (𝓝 (-Real.cos (germAngle 0 a.toGerm b.toGerm)))

end Geo05.VariationEqualitySpec
