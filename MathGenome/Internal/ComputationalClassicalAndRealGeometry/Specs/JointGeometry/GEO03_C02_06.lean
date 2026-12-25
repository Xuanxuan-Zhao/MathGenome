import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO03_C02_06_Axes

namespace JointGeometry.SemilinearCollineationSpec

open FrameSpec
local instance {F : Type*} [Field F] (σ : F ≃+* F) :
    RingHomInvPair σ.toRingHom σ.symm.toRingHom := RingHomInvPair.of_ringEquiv σ

local instance {F : Type*} [Field F] (σ : F ≃+* F) :
    RingHomInvPair σ.symm.toRingHom σ.toRingHom := RingHomInvPair.of_ringEquiv_symm σ

/-- Homogeneous coordinates with the first coordinate split off. -/
abbrev Coordinates (F : Type*) (n : ℕ) := F × (Fin n → F)

/-- Apply the same field automorphism to every homogeneous coordinate. -/
def entrywise {F : Type*} [Field F] {n : ℕ} (σ : F ≃+* F) :
    Coordinates F n ≃ₛₗ[σ.toRingHom] Coordinates F n where
  toFun v := (σ v.1, fun i => σ (v.2 i))
  invFun v := (σ.symm v.1, fun i => σ.symm (v.2 i))
  left_inv v := Prod.ext (σ.symm_apply_apply v.1) (funext fun i => σ.symm_apply_apply (v.2 i))
  right_inv v := Prod.ext (σ.apply_symm_apply v.1) (funext fun i => σ.apply_symm_apply (v.2 i))
  map_add' v w := Prod.ext (σ.map_add v.1 w.1) (funext fun i => σ.map_add (v.2 i) (w.2 i))
  map_smul' a v := Prod.ext (σ.map_mul a v.1) (funext fun i => σ.map_mul a (v.2 i))

/-- The point action of the formula `v ↦ M (σ(v))`. In the split standard
basis an invertible linear map `M` is an element of the general linear group. -/
def action {F : Type*} [Field F] {n : ℕ} (M : Coordinates F n ≃ₗ[F] Coordinates F n)
    (σ : F ≃+* F) : Projectivization F (Coordinates F n) → Projectivization F (Coordinates F n) :=
  ProjectiveSpec.projectivity M ∘
    Projectivization.map (entrywise (n := n) σ).toLinearMap (entrywise σ).injective

/-- Every line-preserving point bijection in projective dimension at least two
has a semilinear formula in the fixed coordinates. -/
def existence : Prop :=
  ∀ {F : Type*} [Field F] {n : ℕ}, 2 ≤ n →
    ∀ f : Projectivization F (Coordinates F n) ≃ Projectivization F (Coordinates F n),
      IsCollineation f → ∃ (M : Coordinates F n ≃ₗ[F] Coordinates F n) (σ : F ≃+* F),
        ∀ p, f p = action M σ p

/-- The automorphism is determined, and the linear factor is determined up to
a single nonzero scalar on the homogeneous vector space. -/
def uniqueness : Prop :=
  ∀ {F : Type*} [Field F] {n : ℕ}, 2 ≤ n →
    ∀ (M N : Coordinates F n ≃ₗ[F] Coordinates F n) (σ τ : F ≃+* F),
      (∀ p, action M σ p = action N τ p) →
      σ = τ ∧ ∃ a : F, a ≠ 0 ∧ ∀ v, M v = a • N v

/-- The formula itself induces a bijection carrying every line onto a line. -/
def converse : Prop :=
  ∀ {F : Type*} [Field F] {n : ℕ}
    (M : Coordinates F n ≃ₗ[F] Coordinates F n) (σ : F ≃+* F),
    ∃ f : Projectivization F (Coordinates F n) ≃ Projectivization F (Coordinates F n),
      IsCollineation f ∧ ∀ p, f p = action M σ p

end JointGeometry.SemilinearCollineationSpec
