import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.GHulls
import MathGenome.Internal.VariationalMethods.VariationalNotes.ConvexGeometry.Foundations

noncomputable section
universe u
namespace A056.Geometry

namespace GHulls

abbrev affineDirection {V : Type u} [AddCommGroup V] [Module ℝ V] (S : Set V) := A056.Geometry.affineDirection S

abbrev affineDim {V : Type u} [AddCommGroup V] [Module ℝ V] (S : Set V) := A056.Geometry.affineDim S

abbrev polarCone {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (S : Set V) := A056.Geometry.polarCone S

abbrev dualCone {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (S : Set V) := A056.Geometry.dualCone S

abbrev diamondPolar {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (S : Set V) := A056.Geometry.diamondPolar S

end GHulls

theorem affineHull_description :
  ∀ {V : Type u} [AddCommGroup V] [Module ℝ V] (S : Set V) (x : V), x ∈ affineSpan ℝ S ↔
    ∃ (t : Finset V) (w : V → ℝ), (↑t : Set V) ⊆ S ∧
      (∑ y ∈ t, w y) = 1 ∧ (∑ y ∈ t, w y • y) = x :=
  @VariationalNotes.ConvexGeometry.affineHull_description

theorem convexHull_description :
  ∀ {V : Type u} [AddCommGroup V] [Module ℝ V] (S : Set V) (x : V), x ∈ convexHull ℝ S ↔
    ∃ (t : Finset V) (w : V → ℝ), (↑t : Set V) ⊆ S ∧
      (∀ y ∈ t, 0 ≤ w y) ∧ (∑ y ∈ t, w y) = 1 ∧ (∑ y ∈ t, w y • y) = x :=
  @VariationalNotes.ConvexGeometry.convexHull_description

theorem conicHull_description :
  ∀ {V : Type u} [AddCommGroup V] [Module ℝ V] (S : Set V) (x : V), x ∈ PointedCone.hull ℝ S ↔
    ∃ (t : Finset V) (w : V → ℝ), (↑t : Set V) ⊆ S ∧
      (∀ y ∈ t, 0 ≤ w y) ∧ (∑ y ∈ t, w y • y) = x :=
  @VariationalNotes.ConvexGeometry.conicHull_description

theorem empty_hulls :
  ∀ {V : Type u} [AddCommGroup V] [Module ℝ V],
    (affineSpan ℝ (∅ : Set V) : Set V) = ∅ ∧ convexHull ℝ (∅ : Set V) = ∅ ∧
    (PointedCone.hull ℝ (∅ : Set V) : Set V) = {0} :=
  @VariationalNotes.ConvexGeometry.empty_hulls

theorem zero_mem_conicHull :
  ∀ {V : Type u} [AddCommGroup V] [Module ℝ V] (S : Set V), (0 : V) ∈ PointedCone.hull ℝ S := by
  intro V _ _ S
  exact (PointedCone.hull ℝ S).zero_mem

theorem relativeInterior_eq :
  ∀ {V : Type u} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] (S : Set V),
    intrinsicInterior ℝ S = (Subtype.val : affineSpan ℝ S → V) ''
      interior ((Subtype.val : affineSpan ℝ S → V) ⁻¹' S) :=
  @VariationalNotes.ConvexGeometry.relativeInterior_eq

end A056.Geometry
