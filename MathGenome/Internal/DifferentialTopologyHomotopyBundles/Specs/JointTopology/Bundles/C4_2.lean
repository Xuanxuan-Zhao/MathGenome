import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BClutch
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BEuler

open CategoryTheory
namespace JointTopology.Bundles
open BOrientationSpec BundleOrientationSpec EulerSpec

def vanishingEulerWithoutSectionType : Prop :=
  ∃ (V : VBundle ℝ (Clutch.Sphere 4)) (h : V.rank = 3) (O : Orientation V),
    Nonempty (constLine ℤ (Clutch.Sphere 4) ≅ O.system) ∧
    integralEuler V O (by omega) = 0 ∧
    ¬ ∃ s : ∀ x, V.E x, Continuous (fun x => (⟨x, s x⟩ : V.Total)) ∧ ∀ x, s x ≠ 0

end JointTopology.Bundles
