import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_D03_A02_Residual
import Mathlib.RingTheory.Adjoin.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Localization.Algebra

namespace Specs.JointGeometry.GEO02.Interpolation

open _root_.Specs.JointGeometry.Residual
noncomputable section

universe v
attribute [local instance] MvPolynomial.gradedAlgebra
variable {K : Type v} [Field K] {n : ℕ}

abbrev quotientMap (H : Ideal (S K n)) : S K n →ₐ[K] S K n ⧸ H :=
  Ideal.Quotient.mkₐ K H

abbrev ChartLocalization (H : Ideal (S K n)) (u : S K n) :=
  Localization.Away (quotientMap H u)

/-- Evaluation at the coordinate ratios in the full localization. -/
def chartMap (H : Ideal (S K n)) (u : S K n) :
    S K n →ₐ[K] ChartLocalization H u :=
  MvPolynomial.aeval fun i =>
    algebraMap (S K n ⧸ H) (ChartLocalization H u) (quotientMap H (MvPolynomial.X i)) *
      IsLocalization.Away.invSelf (quotientMap H u)

/-- The coordinate-ratio algebra, shown to consist of exactly the degree-zero fractions. -/
def chart (H : Ideal (S K n)) (u : S K n) : Subalgebra K (ChartLocalization H u) :=
  (chartMap H u).range

/-- The degree-j piece of the homogeneous quotient. -/
def quotientPiece (H : Ideal (S K n)) (j : ℕ) : Submodule K (S K n ⧸ H) :=
  (degreePiece K n j).map (quotientMap H).toLinearMap

/-- Division by the j-th power of the chart parameter. -/
def fraction (H : Ideal (S K n)) (u : S K n) (j : ℕ) :
    (S K n ⧸ H) →ₗ[K] ChartLocalization H u :=
  (LinearMap.mulRight K (IsLocalization.Away.invSelf (S := ChartLocalization H u)
    (quotientMap H u) ^ j)).comp
      (IsScalarTower.toAlgHom K (S K n ⧸ H) (ChartLocalization H u)).toLinearMap

def layer (H : Ideal (S K n)) (u : S K n) (j : ℕ) :
    Submodule K (ChartLocalization H u) :=
  (quotientPiece H j).map (fraction H u j)

def chartMapType := {K : Type v} → [Field K] → {n : ℕ} →
  (H : Ideal (S K n)) → (u : S K n) → S K n →ₐ[K] ChartLocalization H u

def chartType := {K : Type v} → [Field K] → {n : ℕ} →
  (H : Ideal (S K n)) → (u : S K n) → Subalgebra K (ChartLocalization H u)

def quotientPieceType := {K : Type v} → [Field K] → {n : ℕ} →
  (H : Ideal (S K n)) → ℕ → Submodule K (S K n ⧸ H)

def fractionType := {K : Type v} → [Field K] → {n : ℕ} →
  (H : Ideal (S K n)) → (u : S K n) → ℕ → (S K n ⧸ H) →ₗ[K] ChartLocalization H u

def layerType := {K : Type v} → [Field K] → {n : ℕ} →
  (H : Ideal (S K n)) → (u : S K n) → ℕ → Submodule K (ChartLocalization H u)

def degreeZeroType : Prop :=
  ∀ {K : Type v} [Field K] {n : ℕ} (H : Ideal (S K n)) (u : S K n),
    u.IsHomogeneous 1 → ⨆ j : ℕ, layer H u j = (chart H u).toSubmodule

def fractionInjectiveType : Prop :=
  ∀ {K : Type v} [Field K] {n : ℕ} (H : Ideal (S K n)) (u : S K n),
    Function.Injective ((quotientMap H u) * ·) →
    ∀ j, Function.Injective (fraction H u j)

def layerStableType : Prop :=
  ∀ {K : Type v} [Field K] {n : ℕ} (H : Ideal (S K n)) (u : S K n),
    u.IsHomogeneous 1 → ∀ j, layer H u j = layer H u (j + 1) →
    layer H u j = (chart H u).toSubmodule

def interpolationType : Prop :=
  ∀ {K : Type v} [Field K] {n : ℕ} (H : Ideal (S K n)) (u : S K n),
    H.IsHomogeneous (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) K) →
    ringKrullDim (S K n ⧸ H) = (1 : WithBot ℕ∞) →
    u.IsHomogeneous 1 → Function.Injective ((quotientMap H u) * ·) →
    let m := degree (quotientMap H)
    0 < m ∧ Module.Finite K (chart H u) ∧ Module.finrank K (chart H u) = m ∧
      ∀ j ≥ m - 1, layer H u j = (chart H u).toSubmodule

def chartPointsType : Prop :=
  ∀ {K : Type v} [Field K] {n : ℕ} (H : Ideal (S K n)) (u : S K n),
    H.IsHomogeneous (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) K) →
    u.IsHomogeneous 1 →
    ∃ e : ((chart H u) →ₐ[K] K) ≃
        {x : Fin (n + 1) → K // MvPolynomial.eval x u = 1 ∧
          ∀ f ∈ H, MvPolynomial.eval x f = 0},
      ∀ (φ : (chart H u) →ₐ[K] K) (f : S K n),
        φ ((chartMap H u).rangeRestrict f) = MvPolynomial.eval (e φ).val f

end
end Specs.JointGeometry.GEO02.Interpolation
