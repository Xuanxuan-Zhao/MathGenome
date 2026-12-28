import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.C1_7
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HCylinder
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HPathFib

universe u v
namespace JointTopology.Homotopy.C1_7

/-- The two canonical replacements of a continuous map. -/
theorem replacements : Spec.replacementsType.{u,v} := by
  intro X Y _ _ _ _ f
  obtain ⟨cof, composite, slide⟩ := HCylinder.factor.{u,v} f
  obtain ⟨inc, proj, section_eq, H, h0, h1, fixed, _⟩ := HPathFib.shrink f
  refine ⟨cof, composite, slide, HPathFib.endpoint f, HReplacements.path_factor f,
    inc, proj, section_eq, ⟨H, h0, h1, fixed⟩, ?_⟩
  -- The homotopy fiber already carries the k-subspace topology of this fiber.
  intro y
  exact ⟨Homeomorph.refl _, fun _ => rfl⟩

end JointTopology.Homotopy.C1_7
