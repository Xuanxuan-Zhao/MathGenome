import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.Refine
import Mathlib.Analysis.Calculus.MeanValue

noncomputable section
open Classical Filter Topology
open scoped ContDiff
namespace IndexGeometry.TOP08.PolyMetric
open Refinement Structures
variable {E F X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace X]

def ShortPaths (P : Set E) (C ρ : ℝ) : Prop :=
  ∀ x ∈ P, ∀ y ∈ P, dist x y < ρ →
    ∃ z, segment ℝ x z ⊆ P ∧ segment ℝ y z ⊆ P ∧
      dist x z + dist y z ≤ C * dist x y

def directions (S : Set E) := (affineSpan ℝ S).direction

def BoundedOnPieces (K : Mesh E) (u : E → F) (ε : ℝ) : Prop :=
  ∀ s ∈ K.faces, ∀ x ∈ hull s, ∃ D : E →L[ℝ] F,
    HasFDerivWithinAt u D (hull s) x ∧
    ∀ v ∈ directions (hull s), ‖D v‖ ≤ ε * ‖v‖

def BiAt (P : Set E) (f : E → F) (x : E) : Prop :=
  ∃ U ∈ 𝓝 x, ∃ c B : ℝ, 0 < c ∧ 0 < B ∧
    ∀ y ∈ P ∩ U, ∀ z ∈ P ∩ U,
      c * dist y z ≤ dist (f y) (f z) ∧ dist (f y) (f z) ≤ B * dist y z

/-- Local extensions in ambient coordinates as for SmoothTriangulation.
Only tangential derivatives enter the conditions. -/
def ExtensionAt (S : Set E) (f : E → F) (x : E) (g : E → F) : Prop :=
  (∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ g y) ∧ f =ᶠ[𝓝[S] x] g

/-- Charts may have image in a half-space. Coordinate changes are germs
of smooth ambient maps with invertible differentials. -/
def ChartFamily (A : Set (Patch X F)) : Prop :=
  (∀ x, ∃ a ∈ A, x ∈ a.dom) ∧
  (∀ a ∈ A, IsOpen a.dom ∧ Topology.IsEmbedding (a.dom.domRestrict a.coord)) ∧
  ∀ a ∈ A, ∀ b ∈ A, ∀ x ∈ a.dom ∩ b.dom,
    ∃ g : F → F, (∀ᶠ y in 𝓝 (a.coord x), ContDiffAt ℝ ∞ g y) ∧
      Function.Bijective (fderiv ℝ g (a.coord x)) ∧
      ∀ᶠ y in 𝓝 x, b.coord y = g (a.coord y)

def Admissible (A : Set (Patch X F)) (K : Mesh E) (f : E → X) : Prop :=
  Topology.IsEmbedding ((space K).domRestrict f) ∧
  ∀ a ∈ A, (∀ x ∈ space K, f x ∈ a.dom → BiAt (space K) (a.coord ∘ f) x) ∧
    ∀ s ∈ K.faces, ∀ x ∈ hull s, f x ∈ a.dom →
      ∃ g, ExtensionAt (hull s) (a.coord ∘ f) x g ∧
        Set.InjOn (fderiv ℝ g x) (directions (hull s))

def SmallChange (L : Mesh E) (u : E → F) (δ : ℝ) : Prop :=
  ContinuousOn u (space L) ∧ (∀ x ∈ space L, ‖u x‖ < δ) ∧
  ∀ s ∈ L.faces, ∀ x ∈ hull s, ∃ g, ExtensionAt (hull s) u x g ∧
    ∀ v ∈ directions (hull s), ‖fderiv ℝ g x v‖ ≤ δ * ‖v‖

def Changed (P D : Set E) (a : Patch X F) (f h : E → X) (u : E → F) : Prop :=
  (∀ x ∈ P \ D, u x = 0 ∧ h x = f x) ∧
  ∀ x ∈ D, h x ∈ a.dom ∧ a.coord (h x) = a.coord (f x) + u x

end IndexGeometry.TOP08.PolyMetric

namespace Specs.IndexGeometry.TOP08.PolyMetric
open _root_.IndexGeometry.TOP08.PolyMetric IndexGeometry.TOP08.Refinement _root_.IndexGeometry.TOP08.Structures

def metric : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E],
  ∀ P : Set E, Poly P → ∃ C ρ : ℝ, 0 < C ∧ 0 < ρ ∧ ShortPaths P C ρ ∧
    ∀ (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F],
    ∀ (K : Mesh E), space K = P → ∀ (u : E → F) (ε : ℝ), 0 ≤ ε →
      ContinuousOn u P → BoundedOnPieces K u ε →
      ∀ x ∈ P, ∀ y ∈ P, dist x y < ρ → dist (u x) (u y) ≤ C * ε * dist x y

def affine : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E],
  ∀ (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F],
  ∀ (P : Set E) (Q : Set F) (f : E → F) (g : F → E),
    Piecewise P f → Piecewise Q g → Set.MapsTo f P Q → Set.MapsTo g Q P →
    Set.InvOn g f P Q → (∀ x ∈ P, BiAt P f x) ∧ (∀ y ∈ Q, BiAt Q g y)

def stability : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E],
  ∀ (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F],
  ∀ (X : Type) [TopologicalSpace X] [T2Space X] (A : Set (Patch X F)), ChartFamily A →
  ∀ (K : Mesh E) (f : E → X), Admissible A K f →
  ∀ a ∈ A, ∀ D : Set E, IsCompact D → D ⊆ space K ∩ f ⁻¹' a.dom →
    ∃ δ : ℝ, 0 < δ ∧ ∀ L, Subdivision K L → ∀ u h,
      SmallChange L u δ → Changed (space K) D a f h u → Admissible A L h
end Specs.IndexGeometry.TOP08.PolyMetric
