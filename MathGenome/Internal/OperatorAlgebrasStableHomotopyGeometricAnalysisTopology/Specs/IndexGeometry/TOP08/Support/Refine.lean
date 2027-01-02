import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Result1_1
import Mathlib.LinearAlgebra.AffineSpace.Centroid

noncomputable section
open Classical
namespace IndexGeometry.TOP08.Refinement
open Structures
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

def hull (s : Finset E) := convexHull ℝ (s : Set E)

def Poly (P : Set E) : Prop :=
  ∃ T : Set (Finset E), T.Finite ∧ (⋃ s ∈ T, hull s) = P

/-- Finite affine pieces, without requiring a compatible subdivision as input. -/
def Piecewise (P : Set E) (f : E → F) : Prop :=
  ∃ T : Set (Finset E), T.Finite ∧ (⋃ s ∈ T, hull s) = P ∧
    ∀ s ∈ T, ∃ L : E →ᵃ[ℝ] F, Set.EqOn f L (hull s)

/-- Straight triangulations use the points themselves as labels. -/
structure Mesh (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] extends Complex E where
  fin : faces.Finite
  indep : ∀ s ∈ faces, AffineIndependent ℝ (fun x : ↥s => x.val)
  meet : ∀ s ∈ faces, ∀ t ∈ faces, hull s ∩ hull t = hull (s ∩ t)

def space (K : Mesh E) := ⋃ s ∈ K.faces, hull s

def part (K : Mesh E) (A : Set E) := {s ∈ K.faces | hull s ⊆ A}

def Respects (K : Mesh E) (A : Set E) : Prop := (⋃ s ∈ part K A, hull s) = A

def Full (K : Mesh E) (A : Set E) : Prop :=
  Respects K A ∧ ∀ s ∈ K.faces, (s : Set E) ⊆ A → hull s ⊆ A

def Subdivision (K L : Mesh E) : Prop :=
  space L = space K ∧ (∀ t ∈ L.faces, ∃ s ∈ K.faces, hull t ⊆ hull s) ∧
    ∀ s ∈ K.faces, Respects L (hull s)

def chains (K : Mesh E) : Set (Finset (Finset E)) :=
  {c | (∀ s ∈ c, s ∈ K.faces ∧ s.Nonempty) ∧
    ∀ s ∈ c, ∀ t ∈ c, s ⊆ t ∨ t ⊆ s}

def baryFaces (K : Mesh E) :=
  (fun c : Finset (Finset E) => c.image (fun s => s.centroid ℝ id)) '' chains K

def Matched (K : Mesh E) (L : Mesh F) (A : Set E) (B : Set F) (f : E → F) : Prop :=
  (fun s : Finset E => s.image f) '' part K A = part L B ∧
    ∀ s ∈ part K A, ∃ g : E →ᵃ[ℝ] F, Set.EqOn f g (hull s)

def Family (P : Set E) (D : Set (Set E)) : Prop :=
  Poly P ∧ D.Finite ∧ ∀ A ∈ D, Poly A ∧ A ⊆ P

end IndexGeometry.TOP08.Refinement

namespace Specs.IndexGeometry.TOP08.Refine
open IndexGeometry.TOP08.Refinement
def inverseImage : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E],
  ∀ (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F],
  ∀ (P : Set E) (Q : Set F) (f : E → F), Piecewise P f → Poly Q → Poly (P ∩ f ⁻¹' Q)

def common : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E],
  ∀ (P : Set E) (D : Set (Set E)), Family P D →
    ∃ K : Mesh E, space K = P ∧ ∀ A ∈ D, Full K A

def barycentric : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E],
  ∀ K : Mesh E, ∃ L : Mesh E, L.faces = baryFaces K ∧ Subdivision K L ∧
    ∀ A, Respects K A → Full L A

def extend : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E],
  ∀ (K H L : Mesh E), H.faces ⊆ K.faces → Subdivision H L →
    ∃ M : Mesh E, Subdivision K M ∧ part M (space H) = L.faces

def simultaneous : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E],
  ∀ (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F],
  ∀ (P A : Set E) (Q B : Set F) (D : Set (Set E)) (G : Set (Set F)) (f : E → F),
    Family P D → Family Q G → A ⊆ P → B ⊆ Q → Piecewise A f → Set.BijOn f A B →
    ∃ (K : Mesh E) (L : Mesh F), space K = P ∧ space L = Q ∧
      (∀ U ∈ D, Full K U) ∧ (∀ U ∈ G, Full L U) ∧ Full K A ∧ Full L B ∧ Matched K L A B f
end Specs.IndexGeometry.TOP08.Refine
