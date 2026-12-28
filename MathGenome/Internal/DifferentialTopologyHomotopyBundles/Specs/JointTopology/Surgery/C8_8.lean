import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.C8_2
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.STubeShrink

namespace JointTopology.Whitney
open SmoothManifolds ModelData BundleData BundleMetricData Bundle TubeData Filter Topology ContDiff
universe u w z

/-- In charts of the upper and lower strata the pair has a smooth germ
with onto derivative. Both chart sources and the tube domain are open. -/
def TubeSubmersionAt {n r : ℕ} {k : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : Manifold n k M} (A B : Stratum S)
    {ι : Type w} {E : A.carrier → Type z}
    [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
    [TopologicalSpace (TotalSpace (Euclidean r) E)]
    {D : SmoothVectorBundle A.smooth r ι E} {g : SmoothFiberMetric D}
    (t : Tube A.smooth S Subtype.val g) (b : B.carrier) (hb : b.val ∈ t.domain) : Prop :=
  0 < t.rho ⟨b.val,hb⟩ ∧
  ∃ c ∈ B.smooth.smoothStructure.val, b ∈ c.source ∧
  ∃ d ∈ A.smooth.smoothStructure.val, t.pi ⟨b.val,hb⟩ ∈ d.source ∧
  ∃ F : Euclidean B.dim → Euclidean A.dim × ℝ,
    ContDiffAt ℝ ∞ F (c b).val ∧ Function.Surjective (fderiv ℝ F (c b).val) ∧
    ∀ᶠ y in 𝓝 b, ∃ h : y.val ∈ t.domain, t.pi ⟨y.val,h⟩ ∈ d.source ∧
      F (c y).val = ((d (t.pi ⟨y.val,h⟩)).val, t.rho ⟨y.val,h⟩)

/-- TOP02-8.8. Disjointness is the only frontier consequence needed. -/
def tubeRankType : Prop :=
  ∀ {n r : ℕ} {k : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : Manifold n k M} (A B : Stratum S),
    Disjoint A.carrier B.carrier →
    (∀ a : A.carrier, ∀ c ∈ S.smoothStructure.val, a.val ∈ c.source →
      ConditionA c A B a ∧ ConditionB c A B a) →
    ∀ {ι : Type w} {E : A.carrier → Type z}
    [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
    [TopologicalSpace (TotalSpace (Euclidean r) E)]
    {D : SmoothVectorBundle A.smooth r ι E} {g : SmoothFiberMetric D}
    (t : Tube A.smooth S Subtype.val g),
    ∃ q : Tube A.smooth S Subtype.val g,
      PartitionData.ScalarSmooth A.smooth.smoothStructure.val q.radius ∧
      q.domain ⊆ t.domain ∧
      (∀ (y : q.domain) (h : y.val ∈ t.domain),
        (q.chart.symm y).val = (t.chart.symm ⟨y.val,h⟩).val) ∧
      ∀ (b : B.carrier) (h : b.val ∈ q.domain), TubeSubmersionAt A B q b h

end JointTopology.Whitney
