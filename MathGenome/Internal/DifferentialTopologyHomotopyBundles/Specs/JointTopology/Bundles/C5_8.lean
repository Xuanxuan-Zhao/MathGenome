import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BGauge
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BConnectionCharts

namespace JointTopology.Bundles.Gauge
open SmoothManifolds SmoothManifolds.ModelData Specs.Geo0702.Core.Principal
open GaugeData FormData ConnectionCharts
universe u

def resultType : Prop :=
  ∀ {n d : ℕ} {M G P : Type u} [TopologicalSpace M] [TopologicalSpace G]
    [Group G] [TopologicalSpace P] {S : Manifold n .euclidean M}
    {L : Manifold d .euclidean G} {H : LieStructure L}
    (B : SmoothPrincipalBundle S L H P),
  ∃ (inst : Group (SmoothAdSection B)) (e : gaugeGroup B ≃* SmoothAdSection B)
    (pull : Connection B → gaugeGroup B → Connection B),
  (∀ a b : SmoothAdSection B, ∀ x, (a*b).val x = a.val x * b.val x) ∧
  (∀ ω f, (pull ω f).form = vectorPullback f.val f.property.1 ω.form) ∧
  (∀ ω, pull ω 1 = ω) ∧
  (∀ ω f g, pull ω (f*g) = pull (pull ω f) g) ∧
  (∀ f : gaugeGroup B, ∃! a : P → G,
    IsSmooth B.totalManifold L a ∧
    (∀ p, f.val p = B.action.act p (a p)) ∧
    (∀ p g, a (B.action.act p g) = g⁻¹ * a p * g) ∧
    (∀ x (p : Mark B x), (e f).val x = adMk B p (a p.val)) ∧
    ∀ (ω : Connection B) {U : Set M} {ho : IsOpen U} (s : LocalSection B U ho),
      ∃ ha : IsSmooth (openManifold S U ho) L (a ∘ s.toFun),
      ∀ x v, ev (localForm B (pull ω f) s) x v =
        principalAdjoint H (a (s.toFun x))⁻¹ (ev (localForm B ω s) x v) +
        theta H (a (s.toFun x)) (differential _ L _ ha x v)) ∧
  (ConnectedSpace M → ∀ {x : M} (p : Mark B x) (ω : Connection B)
    (f : basedGauge B p), pull ω f.val = ω → f = 1)

end JointTopology.Bundles.Gauge
