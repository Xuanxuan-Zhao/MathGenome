import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import MathGenome.Internal.SmoothManifolds.Specs.SmoothManifolds.Tangent.Models
import Mathlib.Algebra.Lie.Classical
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.LinearAlgebra.UnitaryGroup

set_option autoImplicit false

namespace Specs.Geo0702.Core.OrthogonalGroup

open Matrix SmoothManifolds.ModelData SmoothManifolds.AtlasData
  SmoothManifolds.TangentData Filter Set
open scoped Matrix Matrix.Norms.Elementwise ContDiff Topology

abbrev Mat (r : ℕ) := Matrix (Fin r) (Fin r) ℝ
abbrev O (r : ℕ) := ↥(Matrix.orthogonalGroup (Fin r) ℝ)
abbrev SO (r : ℕ) := ↥(Matrix.specialOrthogonalGroup (Fin r) ℝ)
abbrev Skew (r : ℕ) := ↥(LieAlgebra.Orthogonal.so (Fin r) ℝ)
abbrev Plane (r : ℕ) := {ij : Fin r × Fin r // ij.1 < ij.2}

noncomputable def planeGenerator {r : ℕ} (p : Plane r) : Mat r :=
  Matrix.single p.val.2 p.val.1 1 - Matrix.single p.val.1 p.val.2 1

noncomputable def rotate {r : ℕ} (p : Plane r) (t : ℝ) : Mat r :=
  1 + (Real.cos t - 1) •
    (Matrix.single p.val.1 p.val.1 1 + Matrix.single p.val.2 p.val.2 1) +
    Real.sin t • planeGenerator p

def PlaneBasis : Prop :=
  ∀ r : ℕ, ∃ b : Module.Basis (Plane r) ℝ (Skew r),
    ∀ p, (b p : Mat r) = planeGenerator p

def PlaneRotation : Prop :=
  ∀ (r : ℕ) (p : Plane r),
    (∀ t, rotate p t ∈ Matrix.specialOrthogonalGroup (Fin r) ℝ) ∧
      ContDiff ℝ ∞ (rotate p) ∧ HasDerivAt (rotate p) (planeGenerator p) 0

noncomputable def cayley {r : ℕ} (A : Mat r) : Mat r := (1 + A) * (1 - A)⁻¹
noncomputable def uncayley {r : ℕ} (Q : Mat r) : Mat r := (Q - 1) * (Q + 1)⁻¹

def CayleyIdentities : Prop :=
  ∀ r : ℕ,
    (∀ A : Mat r, Aᵀ = -A → (1 - A).det ≠ 0 →
      cayley A ∈ Matrix.specialOrthogonalGroup (Fin r) ℝ ∧
      (cayley A + 1).det ≠ 0 ∧ uncayley (cayley A) = A) ∧
    (∀ Q : O r, ((Q : Mat r) + 1).det ≠ 0 →
      (uncayley (Q : Mat r))ᵀ = -uncayley (Q : Mat r) ∧
      (1 - uncayley (Q : Mat r)).det ≠ 0 ∧ cayley (uncayley (Q : Mat r)) = Q)

abbrev dim (r : ℕ) := Fintype.card (Plane r)

/-- The Cayley atlas with its smooth group operations and its two matrix-vector
actions. Smoothness is tested on the whole generating chart cover. Products
use pairs of real coordinate tuples. -/
structure CayleyGroupAtlas (r : ℕ) (H : Submonoid (Mat r)) [Group ↥H] where
  manifold : SmoothManifold (dim r) .euclidean ↥H
  chart : ↥H → ModelChart (dim r) .euclidean ↥H
  skewCoordinates : Euclidean (dim r) ≃ₗ[ℝ] Skew r
  atlas_eq : manifold.topologicalManifold.atlas = range chart
  maximal_eq : manifold.smoothStructure.val = maximalExtension ⊤ (range chart)
  center : ∀ p, p ∈ (chart p).source
  source_eq : ∀ p, (chart p).source = {q : ↥H | ((p : Mat r)ᵀ * (q : Mat r) + 1).det ≠ 0}
  coord : ∀ p q, q ∈ (chart p).source →
    (skewCoordinates (chart p q).val : Mat r) = uncayley ((p : Mat r)ᵀ * (q : Mat r))
  param : ∀ p x, x ∈ (chart p).target →
    ((chart p).symm x : Mat r) = (p : Mat r) * cayley (skewCoordinates x.val : Mat r)
  inclusion_smooth : ∀ p x, x ∈ (chart p).target →
    ContDiffAt ℝ ∞ (fun z : Euclidean (dim r) =>
      ((chart p).symm ⟨z, mem_univ z⟩ : Mat r)) x.val
  mul_continuous : Continuous (fun xy : ↥H × ↥H => xy.1 * xy.2)
  inv_continuous : Continuous (fun q : ↥H => q⁻¹)
  mul_smooth : ∀ p q s x y, x ∈ (chart p).target → y ∈ (chart q).target →
    (chart p).symm x * (chart q).symm y ∈ (chart s).source →
    ContDiffAt ℝ ∞ (fun z : Euclidean (dim r) × Euclidean (dim r) =>
      (chart s ((chart p).symm ⟨z.1, mem_univ z.1⟩ *
        (chart q).symm ⟨z.2, mem_univ z.2⟩)).val) (x.val, y.val)
  inv_smooth : ∀ p q x, x ∈ (chart p).target → ((chart p).symm x)⁻¹ ∈ (chart q).source →
    ContDiffAt ℝ ∞ (fun z : Euclidean (dim r) =>
      (chart q (((chart p).symm ⟨z, mem_univ z⟩)⁻¹)).val) x.val
  mulVec_smooth : ∀ p x, x ∈ (chart p).target → ∀ v : Fin r → ℝ,
    ContDiffAt ℝ ∞ (fun z : Euclidean (dim r) × (Fin r → ℝ) =>
      ((chart p).symm ⟨z.1, mem_univ z.1⟩ : Mat r) *ᵥ z.2) (x.val, v)
  vecMul_smooth : ∀ p x, x ∈ (chart p).target → ∀ v : Fin r → ℝ,
    ContDiffAt ℝ ∞ (fun z : (Fin r → ℝ) × Euclidean (dim r) =>
      z.1 ᵥ* ((chart p).symm ⟨z.2, mem_univ z.2⟩ : Mat r)) (v, x.val)
  /-- The tangent identification is the differential of matrix inclusion,
  expressed by evaluation on the ambient matrix entry germs. -/
  tangent : TangentSpace manifold (1 : ↥H) ≃ₗ[ℝ] Skew r
  tangent_entries : ∀ i j : Fin r, ∃ g : SmoothGerm manifold (1 : ↥H),
    g.val = Germ.ofFun (fun q : ↥H => (q : Mat r) i j) ∧
      ∀ v : TangentSpace manifold (1 : ↥H), (tangent v : Mat r) i j = v.val g

def SmoothGroups : Prop :=
  ∀ r, Nonempty (CayleyGroupAtlas r (Matrix.orthogonalGroup (Fin r) ℝ)) ∧
    Nonempty (CayleyGroupAtlas r (Matrix.specialOrthogonalGroup (Fin r) ℝ))

/-- Tangent vectors at the identity are ambient velocities of locally smooth
group-valued curves. Both groups have the same velocities. The bracket is the
ambient differentiation of their left invariant fields. -/
def TangentAlgebra : Prop :=
  ∀ r : ℕ,
    (∀ A : Mat r, Aᵀ = -A ↔
      ∃ c : ℝ → Mat r, c 0 = 1 ∧ ContDiffAt ℝ ∞ c 0 ∧ HasDerivAt c A 0 ∧
        ∀ᶠ t in nhds (0 : ℝ), c t ∈ Matrix.orthogonalGroup (Fin r) ℝ) ∧
    (∀ A : Mat r, Aᵀ = -A ↔
      ∃ c : ℝ → Mat r, c 0 = 1 ∧ ContDiffAt ℝ ∞ c 0 ∧ HasDerivAt c A 0 ∧
        ∀ᶠ t in nhds (0 : ℝ), c t ∈ Matrix.specialOrthogonalGroup (Fin r) ℝ) ∧
    (∀ A B : Skew r,
      (fderiv ℝ (fun Q : Mat r => Q * (B : Mat r)) 1) (A : Mat r) -
        (fderiv ℝ (fun Q : Mat r => Q * (A : Mat r)) 1) (B : Mat r) =
          ((⁅A, B⁆ : Skew r) : Mat r))

def LowRanks : Prop :=
  Subsingleton (O 0) ∧ Subsingleton (SO 0) ∧
    DiscreteTopology (O 1) ∧ Nat.card (O 1) = 2 ∧ Subsingleton (SO 1)

end Specs.Geo0702.Core.OrthogonalGroup
