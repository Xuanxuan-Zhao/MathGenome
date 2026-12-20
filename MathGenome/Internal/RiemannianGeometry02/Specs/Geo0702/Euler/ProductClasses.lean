import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Euler.DeRhamBridge
import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Core.Metric

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Specs.Geo0702.Euler.ProductClasses

open scoped DirectSum TensorProduct
open SmoothManifolds.AtlasData P202.MetricData
open P202Specs.AlexanderWhitney (Diagonal productSpace firstProjection secondProjection)
open _root_.Geo0702.Cohomology.Spec (Absolute pullback)
open _root_.Specs.Geo0702.Euler.DeRhamBridge (calculus comparisonValue cup)
open _root_.Specs.Geo0702.Euler.ExteriorCalculus
open _root_.Specs.Geo06.ProductTangentSpaces (IsOrdinaryProduct)

universe u

abbrev singularDegree (X : TopCat.{u}) (p : ℕ) := Absolute ℝ X (p : ℤ)

abbrev singularTensorSum (X Y : TopCat.{u}) (k : ℕ) :=
  ⨁ i : Diagonal k, singularDegree X i.val.1 ⊗[ℝ] singularDegree Y i.val.2

/-- The exterior cup is the cup of pullbacks by the two projections. -/
def singularSummand (X Y : TopCat.{u}) (p q : ℕ) :
    singularDegree X p ⊗[ℝ] singularDegree Y q →ₗ[ℝ]
      singularDegree (productSpace X Y) (p + q) :=
  TensorProduct.lift <| (cup (productSpace X Y) p q).compl₁₂
    (pullback ℝ (firstProjection X Y) (p : ℤ))
    (pullback ℝ (secondProjection X Y) (q : ℤ))

def singularExteriorMap (X Y : TopCat.{u}) (k : ℕ) :
    singularTensorSum X Y k →ₗ[ℝ] singularDegree (productSpace X Y) k :=
  DirectSum.toModule ℝ _ _ fun i => by
    rcases i with ⟨⟨p, q⟩, h⟩
    change p + q = k at h
    subst k
    exact singularSummand X Y p q

variable {n : ℕ} {M : Type u} [TopologicalSpace M]
variable (S : SmoothManifold n .euclidean M)
variable (P : SmoothManifold (n + n) .euclidean (M × M))

abbrev deRhamTensorSum (k : ℕ) :=
  ⨁ i : Diagonal k, deRhamValue S (i.val.1 : ℤ) ⊗[ℝ] deRhamValue S (i.val.2 : ℤ)

def comparisonSum (k : ℕ) : deRhamTensorSum S k ≃ₗ[ℝ]
    singularTensorSum (TopCat.of M) (TopCat.of M) k :=
  DirectSum.congrLinearEquiv fun i : Diagonal k =>
    TensorProduct.congr (comparisonValue S i.val.1) (comparisonValue S i.val.2)

/-- The smooth exterior product on cohomology, transported through integration.
Its formula on closed forms is part of the specification below. -/
def deRhamExteriorMap (k : ℕ) :
    deRhamTensorSum S k →ₗ[ℝ] deRhamValue P (k : ℤ) :=
  (comparisonValue P k).symm.toLinearMap.comp
    ((singularExteriorMap (TopCat.of M) (TopCat.of M) k).comp
      (comparisonSum S k).toLinearMap)

def SingularProductIsoType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] [CompactSpace M]
    (S : SmoothManifold n .euclidean M) (g : RiemannianMetric S) (k : ℕ),
    Function.Bijective (singularExteriorMap (TopCat.of M) (TopCat.of M) k)

def DeRhamProductIsoType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] [CompactSpace M]
    (S : SmoothManifold n .euclidean M) (g : RiemannianMetric S)
    (P : SmoothManifold (n + n) .euclidean (M × M)) (_ : IsOrdinaryProduct S S P)
    (k : ℕ),
    Function.Bijective (deRhamExteriorMap S P k)

def DeRhamProductRepresentativesType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M]
    (S : SmoothManifold n .euclidean M)
    (P : SmoothManifold (n + n) .euclidean (M × M)) (hP : IsOrdinaryProduct S S P)
    (p q : ℕ) (α : (calculus S).closed p) (β : (calculus S).closed q),
    ∃ γ : (calculus P).closed (p + q),
      γ.val = exteriorProductValue hP α.val β.val ∧
      deRhamExteriorMap S P (p + q)
        (DirectSum.lof ℝ _ _ (⟨(p, q), rfl⟩ : Diagonal (p + q))
          (deRhamClassValue S p α ⊗ₜ[ℝ] deRhamClassValue S q β)) =
        deRhamClassValue P (p + q) γ

end Specs.Geo0702.Euler.ProductClasses
