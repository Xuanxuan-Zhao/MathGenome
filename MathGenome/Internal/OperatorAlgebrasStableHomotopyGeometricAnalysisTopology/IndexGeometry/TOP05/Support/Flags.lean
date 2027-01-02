import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.Flags
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.C2_11
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BMetric
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BNumerable
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Common.CWParacompact

open JointTopology JointTopology.Bundles Frames ProjectiveFormula FlagSplitting
open P202.Cellular
namespace IndexGeometry.TOP05.Flags
universe w
set_option maxHeartbeats 1000000

theorem projectiveBasis : FlagsSpec.projectiveBasis.{w} := by
  refine ⟨P202.CupProduct.cohomologyRing ℤ, P202.CupProduct.cohomologyRing ℚ, ?_⟩
  intro X _ V
  obtain ⟨π, hπ, c, q, hc, hq, hbasis⟩ := ProjectiveFormula.change X V ℚ
  refine ⟨π, hπ, c, q, hc, hq, ?_, hbasis⟩
  have eq : π = project V := by ext a; exact hπ a
  rw [eq]
  exact complex_basis V c hc c (fun f hf => by simpa only [Int.cast_id] using hf)

theorem splitOfMetric {X : Type w} [TopologicalSpace X] (V : JointTopology.VBundle ℂ X)
    (g : V.Metric) : FlagsSpec.splits V := by
  obtain ⟨p, hp, hz, _⟩ := (FlagSplitting.complex ℤ).1 X V g
  obtain ⟨q, hq, hqinj, _⟩ := (FlagSplitting.complex ℚ).1 X V g
  have eq : q = p := ContinuousMap.ext fun a => (hq a).trans (hp a).symm
  refine ⟨p, hp, hz, eq ▸ hqinj, ⟨g⟩, ?_⟩
  intro m
  obtain ⟨r, hr, _, hs⟩ := (FlagSplitting.complex ℤ).1 X V m
  have er : r = p := ContinuousMap.ext fun a => (hr a).trans (hp a).symm
  exact er ▸ hs

theorem splitParacompact (X : Type w) [TopologicalSpace X] [T2Space X]
    [ParacompactSpace X] (V : JointTopology.VBundle ℂ X) : FlagsSpec.splits V := by
  let e := fun x : X => trivializationAt V.F V.E x
  obtain ⟨g⟩ := exists_bundleMetric V ⟨X, fun x => (e x).baseSet,
    paracompactNumerable _ (fun x => (e x).open_baseSet)
      (fun x => ⟨x, FiberBundle.mem_baseSet_trivializationAt _ _ _⟩),
    fun x => ⟨e x, inferInstance, rfl⟩⟩
  exact splitOfMetric V g

theorem completeFlags : FlagsSpec.completeFlags.{w} := by
  refine ⟨?_, splitParacompact⟩
  intro X _ _ V
  let := CWParacompact.base X
  exact splitParacompact X V

end IndexGeometry.TOP05.Flags
