import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BFrameNatural

noncomputable section
namespace JointTopology.Bundles.FrameNatural.Twisted
open P202.Cellular
universe u

/-- The local system and its absolute primary cocycle, without restrictions on components. -/
def existenceType : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] [CWStructure X]
      (V : VBundle ℝ X) (m : V.Metric) (j n : ℕ), V.rank = j+(n+3) →
      ∃ (M : Higher V m j n) (z : Z M.L (n+3)), Realizes M z

end JointTopology.Bundles.FrameNatural.Twisted
end
