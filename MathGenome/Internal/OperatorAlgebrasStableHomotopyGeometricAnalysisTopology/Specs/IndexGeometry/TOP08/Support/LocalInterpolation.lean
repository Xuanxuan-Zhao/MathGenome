import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.Refine

noncomputable section
open Classical Filter Topology
open scoped ContDiff
namespace IndexGeometry.TOP08.Interpolation
open Refinement
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Chart data on a single finite complex, possibly already glued along
identified subcomplexes. U and V are ambient open sets. In the ordinary
chart case take height zero and B the entire space. -/
structure LocalData (K : Mesh E) (f : E → F) (U C B : Set E) (V : Set F)
    (height : F →L[ℝ] ℝ) : Prop where
  source : IsOpen U
  target : IsOpen V
  compact : IsCompact C
  inside : C ⊆ space K ∩ U
  full : Full K B
  cont : ContinuousOn f (space K ∩ U)
  into : Set.MapsTo f (space K ∩ U) V
  positive : ∀ x ∈ space K ∩ U, 0 ≤ height (f x)
  boundary : ∀ x ∈ space K ∩ U, height (f x) = 0 ↔ x ∈ B
  smooth : ∀ s ∈ K.faces, ∀ x ∈ hull s ∩ U,
    ∃ g : E → F, (∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ g y) ∧ g =ᶠ[𝓝[hull s] x] f

def Small (A : Set E) (d : E → F) (ε : ℝ) : Prop :=
  ∀ x ∈ A, ‖d x‖ < ε ∧ ∃ g : E → F, (∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ g y) ∧
    g =ᶠ[𝓝[A] x] d ∧ ‖fderiv ℝ g x‖ < ε

def move (f p : E → F) (χ : E → ℝ) (t : ℝ) (x : E) :=
  (t * χ x) • (p x - f x)

def AffinePieces (L : Mesh E) (p : E → F) : Prop :=
  ∀ s ∈ L.faces, ∃ a : E →ᵃ[ℝ] F, Set.EqOn p a (hull s)

def Changes (K L : Mesh E) (f p : E → F) (χ : E → ℝ)
    (U C B : Set E) (V : Set F) (height : F →L[ℝ] ℝ) (ε : ℝ) : Prop :=
  Subdivision K L ∧ Full L B ∧
  AffinePieces L χ ∧ ContinuousOn χ (space K) ∧
  Set.MapsTo χ (space K) (Set.Icc 0 1) ∧
  (∃ W : Set E, IsOpen W ∧ C ⊆ W ∧ Set.EqOn χ (fun _ => 1) (space K ∩ W)) ∧
  (∃ S : Set E, IsCompact S ∧ S ⊆ space K ∩ U ∧ Set.EqOn χ (fun _ => 0) (space K \ S)) ∧
  AffinePieces L p ∧ (∀ s ∈ L.faces, ∀ v ∈ s, p v = f v) ∧
  ContinuousOn (fun z : ℝ × E => move f p χ z.1 z.2) (Set.Icc 0 1 ×ˢ space K) ∧
  ∀ t ∈ Set.Icc (0 : ℝ) 1,
    (∀ s ∈ L.faces, Small (hull s) (move f p χ t) ε) ∧
    ∀ x ∈ space K ∩ U, let y := f x + move f p χ t x
                       y ∈ V ∧ 0 ≤ height y ∧ (height y = 0 ↔ x ∈ B)

def Shapes (L : Mesh E) (T : Set (Finset E)) (r : ℝ) : Prop :=
  ∀ s ∈ L.faces, ∃ a ∈ T, ∃ b : E, s = a.image (fun x => b + r • x)
end IndexGeometry.TOP08.Interpolation

namespace Specs.IndexGeometry.TOP08.LocalInterpolation
open IndexGeometry.TOP08.Refinement IndexGeometry.TOP08.Interpolation

def localInterpolation : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E],
  ∀ (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F],
  ∀ (K : Mesh E) (f : E → F) (U C B : Set E) (V : Set F) (height : F →L[ℝ] ℝ),
    LocalData K f U C B V height →
    ∃ (T : Set (Finset E)) (χ : E → ℝ), T.Finite ∧
    ∀ ε : ℝ, 0 < ε → ∃ (L : Mesh E) (p : E → F) (r : ℝ),
      0 < r ∧ r < ε ∧ Shapes L T r ∧ Changes K L f p χ U C B V height ε
end Specs.IndexGeometry.TOP08.LocalInterpolation
