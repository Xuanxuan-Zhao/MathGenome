import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.GFanMultilinear

noncomputable section
universe u
namespace A056.Geometry.GAlexMatrixSpec
open FanVolume
open scoped Classical

def center : Prop :=
  ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (K C : ConvexBody V), Actual K C →
    ∃ H : ConvexBody V, Actual K H ∧ (∃ b : V, (H : Set V) = (fun x => x + b) '' (C : Set V)) ∧
      0 ∈ interior (H : Set V) ∧ ∀ i, 0 < supportCoordinates K H i

def matrix : Prop :=
  ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] {m : ℕ}, Module.finrank ℝ V = m+3 →
    ∀ K : ConvexBody V, IsSimplePolytope (K : Set V) →
    ∀ B : Form K (m+3), Agrees K B →
    ∀ (H : ConvexBody V) (C : Fin m → ConvexBody V), Actual K H →
    (∀ i, 0 < supportCoordinates K H i) → (∀ j, Actual K (C j)) →
    ∃ D : ∀ i : unitFacetNormals K, Facet K (m+2) i,
      (∀ (x : Coord K) (y : Fin (m+2) → Coord K),
        ((m+3 : ℕ) : ℝ) * B (Fin.cons x y) =
          ∑ᶠ i : unitFacetNormals K, x i * (D i).B (fun j => (D i).T (y j))) ∧
      let h := supportCoordinates K H
      let c : Fin (m+1) → Coord K := Fin.cons h (supportCoordinates K ∘ C)
      let b := fun x y : Coord K => B (Fin.cons x (Fin.cons y c))
      let f := fun (i : unitFacetNormals K) (x : Coord K) =>
        (D i).B (fun j => (D i).T ((Fin.cons x c : Fin (m+2) → Coord K) j))
      let w := fun i => f i h
      let p := fun i => w i / (((m+3 : ℕ) : ℝ) * h i)
      let dot := fun x y : Coord K => ∑ᶠ i, p i * x i * y i
      (∀ i, 0 < w i) ∧ (∀ i, 0 < p i) ∧
      (unitFacetNormals K).Finite ∧ (unitFacetNormals K).Nonempty ∧
      (∀ i j, Relation.ReflTransGen (RidgeAdjacent K) i j) ∧
      (∀ y ∈ actualSupportVectors K, 0 < b y y) ∧
      ∃ A : Coord K →ₗ[ℝ] Coord K,
        (∀ x i, A x i = h i * f i x / w i) ∧ A h = h ∧
        (∀ x y, b x y = dot x (A y)) ∧ (∀ x y, dot (A x) y = dot x (A y)) ∧
        ∀ i j : unitFacetNormals K, i ≠ j →
          0 ≤ A (Pi.single j 1) i ∧ (0 < A (Pi.single j 1) i ↔ RidgeAdjacent K i j)
end A056.Geometry.GAlexMatrixSpec
