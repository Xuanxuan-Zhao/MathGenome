import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Common.Smooth
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-! Coordinate germs on boundaryless surfaces (TOP-02-01, chapter 4).
All functions represent germs, so their values outside a neighborhood are immaterial. -/
namespace JointTopology.SurfaceGerm
noncomputable section
open Filter Topology ContDiff

abbrev Plane := ℝ × ℝ

def SmoothNear {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (f : E → F) (p : E) : Prop :=
  ∀ᶠ x in 𝓝 p, ContDiffAt ℝ ∞ f x

def LocalChange (a : Plane → Plane) (p q : Plane) : Prop :=
  a p = q ∧ SmoothNear a p ∧ ∃ b : Plane → Plane, SmoothNear b q ∧
    (∀ᶠ x in 𝓝 p, b (a x) = x) ∧ (∀ᶠ y in 𝓝 q, a (b y) = y)

def RightLeft (f : Plane → Plane) (p : Plane) (h : Plane → Plane) (q : Plane) : Prop :=
  ∃ a b : Plane → Plane, LocalChange a p q ∧ LocalChange b (f p) (h q) ∧
    ∀ᶠ x in 𝓝 p, b (f x) = h (a x)

def IsFold (f : Plane → Plane) (p : Plane) : Prop :=
  RightLeft f p (fun z => (z.1, z.2 ^ 2)) 0

def IsCusp (f : Plane → Plane) (p : Plane) : Prop :=
  RightLeft f p (fun z => (z.1, z.1 * z.2 + z.2 ^ 3)) 0

/-- In dimension two rank one means nonzero with nontrivial kernel. -/
def RankOne (f : Plane → Plane) (p : Plane) : Prop :=
  fderiv ℝ f p ≠ 0 ∧ ∃ v : Plane, v ≠ 0 ∧ fderiv ℝ f p v = 0

/-- Tangent space via velocities, used where the rank-one locus is a smooth curve. -/
def LocusTangent (f : Plane → Plane) (p : Plane) : Submodule ℝ Plane :=
  Submodule.span ℝ {v | ∃ c : ℝ → Plane, c 0 = p ∧ SmoothNear c 0 ∧
    HasDerivAt c v 0 ∧ ∀ᶠ t in 𝓝 (0 : ℝ), RankOne f (c t)}

def KernelDimensions (f : Plane → Plane) (p : Plane) : ℕ × ℕ :=
  let D := (fderiv ℝ f p).toLinearMap
  (Module.finrank ℝ (LinearMap.ker D),
   Module.finrank ℝ (LinearMap.ker (D.domRestrict (LocusTangent f p))))

def GraphMap (g : Plane → ℝ) (z : Plane) : Plane := (z.1, g z)

namespace Contracts
def reduction : Prop :=
  ∀ (f : Plane → Plane) (p : Plane), SmoothNear f p → RankOne f p →
    ∃ g : Plane → ℝ, SmoothNear g 0 ∧ g 0 = 0 ∧ RightLeft f p (GraphMap g) 0 ∧
      fderiv ℝ g 0 (0,1) = 0

def locus : Prop :=
  ∀ (g : Plane → ℝ) (z : Plane), DifferentiableAt ℝ g z →
    (RankOne (GraphMap g) z ↔ fderiv ℝ g z (0,1) = 0)
-- CONTRACTS
def LocalChangeType := (Plane → Plane) → Plane → Plane → Prop
def LocalChangeValue : LocalChangeType := LocalChange
def RightLeftType := (Plane → Plane) → Plane → (Plane → Plane) → Plane → Prop
def RightLeftValue : RightLeftType := RightLeft
def IsFoldType := (Plane → Plane) → Plane → Prop
def IsFoldValue : IsFoldType := IsFold
def IsCuspType := (Plane → Plane) → Plane → Prop
def IsCuspValue : IsCuspType := IsCusp
def RankOneType := (Plane → Plane) → Plane → Prop
def RankOneValue : RankOneType := RankOne
def LocusTangentType := (Plane → Plane) → Plane → Submodule ℝ Plane
def LocusTangentValue : LocusTangentType := LocusTangent
def KernelDimensionsType := (Plane → Plane) → Plane → ℕ × ℕ
def KernelDimensionsValue : KernelDimensionsType := KernelDimensions
def GraphMapType := (Plane → ℝ) → Plane → Plane
def GraphMapValue : GraphMapType := GraphMap
end Contracts
end
end JointTopology.SurfaceGerm
