import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN09.C04_01

open ExpandedFA.Unbounded Filter Topology
namespace FourVolumeAnalysis.AN09.GraphSpec

/-- The graph itself models the domain in the printed norm. The distance
formula avoids installing a second metric on the ambient domain subtype. -/
def graphTests : Prop :=
  ∀ {𝕜 X Y : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [CompleteSpace Y]
    (A : Operator 𝕜 X Y),
    Function.Bijective (graphPoint A) ∧
    (∀ x y : A.domain, dist (graphPoint A x) (graphPoint A y) =
      Real.sqrt (‖(x : X) - (y : X)‖ ^ 2 + ‖A x - A y‖ ^ 2)) ∧
    (∀ x : GraphDomain A, let p := graphPoint A (GraphDomain.toDomain A x)
      ‖p‖ ≤ ‖x‖ ∧ ‖x‖ ≤ Real.sqrt 2 * ‖p‖) ∧
    Topology.IsEmbedding (fun p : graphL2 A => p.val.ofLp) ∧
    Set.range (fun p : graphL2 A => p.val.ofLp) = (A.graph : Set (X × Y)) ∧
    (A.IsClosed ↔ CompleteSpace (graphL2 A)) ∧
    (A.IsClosable ↔ ∀ (x : ℕ → A.domain) (y : Y),
      Tendsto (fun n => (x n : X)) atTop (𝓝 0) →
      Tendsto (fun n => A (x n)) atTop (𝓝 y) → y = 0) ∧
    (A.IsClosable → IsLeast {B : Operator 𝕜 X Y | B.IsClosed ∧ A ≤ B} A.closure) ∧
    (A.IsClosed → ∀ D : Submodule 𝕜 X, D ≤ A.domain →
      (A.domRestrict D).IsClosable ∧
      (IsCore A D ↔ (A.domRestrict D).graph.topologicalClosure = A.graph) ∧
      (IsCore A D ↔ (A.domRestrict D).closure = A))

end FourVolumeAnalysis.AN09.GraphSpec
