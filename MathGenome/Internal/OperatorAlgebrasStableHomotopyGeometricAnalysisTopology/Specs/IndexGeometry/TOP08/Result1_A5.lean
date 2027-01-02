import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Result1_1

open Set
open scoped unitInterval
namespace Specs.IndexGeometry.TOP08.Comparison
open _root_.IndexGeometry.TOP08.Structures _root_.IndexGeometry.TOP08.Geometry

/-- The finite pieces of an identification after subdivision. The map
itself is forced by agreement of the two parametrizations. -/
def Agreement {V W : Type} {K : Complex V} {L : Complex W}
    {M : Space} (f : Triangulation K M) (g : Triangulation L M)
    (D : Set M) : Prop :=
  ∃ T : Set (Finset (V → ℝ)), T.Finite ∧
    (⋃ s ∈ T, convexHull ℝ (s : Set (V → ℝ))) = Subtype.val '' (f ⁻¹' D) ∧
    ∀ s ∈ T, ∃ a : (V → ℝ) →ᵃ[ℝ] (W → ℝ),
      ∀ x : ↥(realization K), x.val ∈ convexHull ℝ (s : Set (V → ℝ)) →
        a x.val = (g.symm (f x)).val

/-- Take D to be the common closed product collar and C the prescribed
smaller collar, or take both empty (empty family of pieces). Open diagonal
neighborhoods express arbitrary uniform closeness on the compact realization. -/
def comparison : Prop :=
  ∀ (V W : Type) (K : Complex V) (L : Complex W), K.faces.Finite → L.faces.Finite →
  ∀ (M : Space), CompactSpace M → ∀ (f : Triangulation K M) (g : Triangulation L M),
    SmoothTriangulation (patches M.presentation.smoothStructure.val) K f →
    SmoothTriangulation (patches M.presentation.smoothStructure.val) L g →
  ∀ C D : Set M, IsClosed C → C ⊆ interior D → Agreement f g D →
  ∀ U : Set (↥(realization L) × ↥(realization L)), IsOpen U → (∀ y, (y,y) ∈ U) →
    ∃ h : PLHomeomorphism K L,
      (∀ x, g (h.val x) ∈ M.model.boundary M ↔ f x ∈ M.model.boundary M) ∧
      (∀ x, (g.symm (f x), h.val x) ∈ U) ∧
      (∀ x, f x ∈ C → h.val x = g.symm (f x)) ∧
      ∃ H : I × ↥(realization K) → M, Continuous H ∧
        (∀ x, H (0,x) = g (h.val x)) ∧ (∀ x, H (1,x) = f x) ∧
        (∀ t x, f x ∈ M.model.boundary M → H (t,x) ∈ M.model.boundary M) ∧
        ∀ t x, f x ∈ C → H (t,x) = f x
end Specs.IndexGeometry.TOP08.Comparison
