import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Common.DSard
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Ch04.Sard
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Ch03.BoundaryRegularLevels

namespace JointTopology.DSard
open SmoothManifolds SardData
universe u v

theorem criticalValues_chart : Contracts.DSard.criticalValues_chartType.{u,v} := by
  intro m n a b M N _ _ S T f hf d hd
  exact Sard.sard S T f hf d hd

/-- A point outside the image of the critical locus is regular, even for an empty fiber. -/
theorem regularValues_dense : Contracts.DSard.regularValues_denseType.{u,v} := by
  intro m n a b M N _ _ S T f hf
  have hnull : IsNull T (criticalValues S T f) := criticalValues_chart S T f hf
  apply (Sard.null_complement_dense T _ hnull).mono
  intro y hy x hxy
  by_contra hx
  exact hy ⟨x, hx, hxy⟩

theorem regularValues_zero : Contracts.DSard.regularValues_zeroType.{u,v} := by
  intro m a b M N _ _ S T f hf y x hxy
  by_contra hx
  have hy : y ∈ criticalValues S T f := ⟨x, hx, hxy⟩
  rw [Sard.criticalValues_target_zero S T f hf] at hy
  exact hy

/-- Use the face atlas as the source, so the differential tests only boundary tangents. -/
theorem boundary_sard : Contracts.DSard.boundary_sardType.{u,v} := by
  intro m n a b M N _ _ S T f hf
  refine ⟨BoundaryRegularLevels.natural_boundary_exists S, ?_⟩
  intro B hB
  have hg : IsSmooth B T (fun x => f x.val) :=
    manifoldContDiff_comp (⊤ : ℕ∞) _ _ _ S.smoothStructure.property.1.1 Subtype.val f hB.1 hf
  exact ⟨hg, criticalValues_chart B T _ hg, regularValues_dense B T _ hg⟩

end JointTopology.DSard
