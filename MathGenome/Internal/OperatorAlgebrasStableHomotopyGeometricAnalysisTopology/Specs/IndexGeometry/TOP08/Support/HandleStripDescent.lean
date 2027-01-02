import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.HandleStripBlocks

noncomputable section
namespace IndexGeometry.TOP08.HandleBlockGeometry.Trace.Middle.Original.StripSmoothing
open JointTopology HandleData Topology Set Filter Classical SmoothManifolds.ModelData
open scoped ContDiff

namespace Cancellation
def stage_descentSpec : Prop :=
  ∀ {U B : Set Plane} {f : U → B} {d : U → ℝ} {u v : ℝ} {C : BandChart U d v}
    (A : BandMap f C u), IsOpen U → IsEmbedding f → Continuous d → 0 < u →
    (∀ x : U, d x = u → matchesAt (ambient Subtype.val) (ambient Subtype.val) f x) →
    Tilt.MorseOn A.level (range (Subtype.val ∘ f)) →
    Tilt.Distinct A.level (range (Subtype.val ∘ f)) →
    ∀ (D : Cuts A) (i : ℤ) (base : Plane → ℝ), D.Seed i base →
    ∀ g, D.Stage i base g → (D.remaining i g).Nonempty →
      ∀ x ∈ D.remaining i g, SaddleAt g (Cuts.point f x) →
        Branches g (D.edits i) (Cuts.point f x)

end Cancellation
end IndexGeometry.TOP08.HandleBlockGeometry.Trace.Middle.Original.StripSmoothing
