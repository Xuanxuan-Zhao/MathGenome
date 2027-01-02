import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.HandleTraceAssembly

noncomputable section
namespace IndexGeometry.TOP08.HandleBlockGeometry.Protected.Gluing
open Set Topology Filter Structures Classical JointTopology HandleData
open SmoothManifolds.CornerData SmoothManifolds.ModelData
open scoped unitInterval
def markedTraceBasesSpec : Prop :=
  ∀ {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
    {d : ℕ} {B : Atlas X (d+1)} {L U S : Set X} {c : ℕ → ℕ},
    Describes (tests B) B → ∀ D : Schedule B L U S c, SmoothSchedule D →
    ∀ (W : CornerManifold (d+1) X),
      (∀ n (s : Set (Euclidean n)) f x, tests B s f x ↔ tests (cornerAtlas W) s f x) →
      (∀ a ∈ W.atlas, ∀ x ∈ a.2.source,
        modelDepth (a.2 x) = (if x ∈ L ∪ U then 1 else 0) + (if x ∈ S then 1 else 0)) →
      ∀ i : Fin (d+2), c i.val ≠ 0 → ∀ C : AttachmentCharts (D.trace i),
        JointCut B S (D.trace i).low (range (Before D.initial D.after i).map) (D.trace i).region →
        JointCut B S (D.trace i).high (D.trace i).region (range (D.after i).map) →
        ∀ J : TraceCollars C, Nonempty (TraceBases J)

end IndexGeometry.TOP08.HandleBlockGeometry.Protected.Gluing
