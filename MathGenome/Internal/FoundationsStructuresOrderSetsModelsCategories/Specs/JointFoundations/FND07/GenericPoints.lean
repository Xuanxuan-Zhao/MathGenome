import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND07.D02_02
import Mathlib.Topology.Homeomorph.Defs

universe u
namespace Specs.JointFoundations.FND07
open TopologicalSpace Frames PointTopology

def neighborhoodPointType := ∀ {X : Type u} [TopologicalSpace X], X → Point (Opens X)

def neighborhoodPoint {X : Type u} [TopologicalSpace X] (x : X) : Point (Opens X) where
  toFun U := x ∈ U
  map_top' := propext (iff_true_intro (Opens.mem_top x))
  map_inf' _ _ := rfl
  map_sSup' S := by
    apply propext
    rw [Opens.mem_sSup, sSup_Prop_eq, Set.exists_mem_image]

def neighborhoodHomeomorphType : Prop :=
  ∀ (X : Type u) [TopologicalSpace X],
    letI := pointTopology (Opens X)
    IsHomeomorph (neighborhoodPoint (X := X)) ↔ sober X

def pointsSoberType : Prop :=
  ∀ (L : Type u) [Order.Frame L],
    letI := pointTopology L
    sober (Point L)

def opensSpatialType : Prop :=
  ∀ (X : Type u) [TopologicalSpace X], Spatial (Opens X)

end Specs.JointFoundations.FND07
