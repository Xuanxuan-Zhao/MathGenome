import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.Fans
import Mathlib.LinearAlgebra.Dimension.Finrank

noncomputable section
namespace GeoVolumeTwo.Toric
variable {N : Type*} [AddCommGroup N]

def bidualCone (σ : Set (RealSpace N)) : Set (RealSpace N) :=
  {x | ∀ m ∈ dualCone σ, 0 ≤ m x}

def normalFace (σ τ : Set (RealSpace N)) : Set (RealDual N) :=
  {m ∈ dualCone σ | ∀ x ∈ τ, m x = 0}

def primalFace (σ : Set (RealSpace N)) (F : Set (RealDual N)) : Set (RealSpace N) :=
  {x ∈ σ | ∀ m ∈ F, m x = 0}

def DualFaceOf (F : Set (RealDual N)) (σ : Set (RealSpace N)) : Prop :=
  ∃ x ∈ bidualCone σ, F = {m ∈ dualCone σ | m x = 0}

def FacetOf (τ σ : Set (RealSpace N)) : Prop :=
  FaceOf τ σ ∧ Module.finrank ℝ (Submodule.span ℝ τ) + 1 =
    Module.finrank ℝ (Submodule.span ℝ σ)

def RationalPoint (x : RealSpace N) : Prop :=
  ∃ d : ℕ, 0 < d ∧ ∃ v : N, d • x = toReal N v

end GeoVolumeTwo.Toric

namespace GeoVolumeTwo.ConeDualSpec
open Toric
universe u

def generators : Prop :=
  ∀ {N : Type u} [AddCommGroup N], IsLattice N →
  ∀ {σ : Set (RealSpace N)}, RationalPolyhedral σ →
  ∃ r : ℕ, ∃ w : Fin r → Character N,
    dualCone σ = {m | ∃ a : Fin r → ℝ, (∀ i, 0 ≤ a i) ∧
      m = ∑ i, a i • extendCharacter N (w i)}

def bidual : Prop :=
  ∀ {N : Type u} [AddCommGroup N], IsLattice N →
  ∀ {σ : Set (RealSpace N)}, RationalPolyhedral σ → bidualCone σ = σ

def facets : Prop :=
  ∀ {N : Type u} [AddCommGroup N], IsLattice N →
  ∀ {σ : Set (RealSpace N)}, RationalPolyhedral σ →
  ∃ S : Finset (Character N),
    (∀ m ∈ S, FacetOf {x ∈ σ | extendCharacter N m x = 0} σ) ∧
    σ = {x ∈ Submodule.span ℝ σ | ∀ m ∈ S, 0 ≤ extendCharacter N m x}

def expose : Prop :=
  ∀ {N : Type u} [AddCommGroup N], IsLattice N →
  ∀ {σ τ : Set (RealSpace N)}, RationalPolyhedral σ → FaceOf τ σ →
  RationalPolyhedral τ ∧ ∃ m ∈ chartMonoid σ,
    (∀ x ∈ τ, extendCharacter N m x = 0) ∧
    ∀ x ∈ σ \ τ, 0 < extendCharacter N m x

def correspondence : Prop :=
  ∀ {N : Type u} [AddCommGroup N], IsLattice N →
  ∀ {σ : Set (RealSpace N)}, RationalPolyhedral σ →
  (∀ τ, FaceOf τ σ → DualFaceOf (normalFace σ τ) σ ∧
    primalFace σ (normalFace σ τ) = τ) ∧
  (∀ F, DualFaceOf F σ → FaceOf (primalFace σ F) σ ∧
    normalFace σ (primalFace σ F) = F) ∧
  ∀ τ ρ, FaceOf τ σ → FaceOf ρ σ → (τ ⊆ ρ ↔ normalFace σ ρ ⊆ normalFace σ τ)

/-- Simultaneous rational feasibility, preserving all affine signs including equalities. -/
def feasibility : Prop :=
  ∀ {n r : ℕ} (A : Fin r → Fin n → ℚ) (b : Fin r → ℚ) (x : Fin n → ℝ),
    ∃ y : Fin n → ℚ, ∀ i,
      ((∑ j, A i j * y j) ≤ b i ↔ (∑ j, (A i j : ℝ) * x j) ≤ (b i : ℝ)) ∧
      ((∑ j, A i j * y j) ≥ b i ↔ (∑ j, (A i j : ℝ) * x j) ≥ (b i : ℝ))

def density : Prop :=
  ∀ {N : Type u} [AddCommGroup N], IsLattice N →
  ∀ {σ : Set (RealSpace N)}, RationalPolyhedral σ →
  letI := moduleTopology ℝ (RealSpace N)
  σ ⊆ closure {x ∈ relint σ | RationalPoint x}

def starFan : Prop :=
  ∀ {N : Type u} [AddCommGroup N] {Δ : Set (Set (RealSpace N))}, IsFan Δ →
  ∀ {τ}, τ ∈ Δ → IsFan (star Δ τ) ∧
    LinearMap.ker (realMap (spanLattice τ).mkQ) = Submodule.span ℝ τ

def separator : Prop :=
  ∀ {N : Type u} [AddCommGroup N], IsLattice N →
  ∀ {σ ρ : Set (RealSpace N)}, IsCone σ → IsCone ρ →
    FaceOf (σ ∩ ρ) σ → FaceOf (σ ∩ ρ) ρ →
    ∃ m : Character N, (∀ x ∈ σ ∩ ρ, extendCharacter N m x = 0) ∧
      (∀ x ∈ σ \ ρ, 0 < extendCharacter N m x) ∧
      ∀ x ∈ ρ \ σ, extendCharacter N m x < 0

end GeoVolumeTwo.ConeDualSpec
