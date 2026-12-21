import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C06.HaarProbability
import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Topology.Algebra.Module.ModuleTopology

namespace Specs.GeoEleven.C06.CompactInner

open MeasureTheory
open Specs.AN06.Groups.Haar (compactHaar_expected)

universe u v

/-- The normalized Haar average of a real inner product is an invariant inner product
for a continuous linear action of a compact Hausdorff group. -/
def exists_invariant_inner_product : Prop :=
  ∀ {G : Type u} [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
    [T2Space G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    {V : Type v} [AddCommGroup V] [Module ℝ V] [Module.Finite ℝ V]
    [TopologicalSpace V] [IsModuleTopology ℝ V]
    (ρ : G →* (V ≃ₗ[ℝ] V)),
    Continuous (fun p : G × V => ρ p.1 p.2) →
    ∀ (b : LinearMap.BilinForm ℝ V), b.IsSymm → (∀ x ≠ 0, 0 < b x x) →
    ∃ B : LinearMap.BilinForm ℝ V,
      (∀ x y, B x y = ∫ g, b (ρ g x) (ρ g y) ∂compactHaar_expected G) ∧
      B.IsSymm ∧ (∀ x ≠ 0, 0 < B x x) ∧
      (∀ g x y, B (ρ g x) (ρ g y) = B x y)

end Specs.GeoEleven.C06.CompactInner
