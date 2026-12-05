import MathGenome.Internal.SmoothManifolds.Specs.SmoothManifolds.Orientations.Boundary

/-! Pointwise determinant comparisons for the two resolved fiber-product sheets. -/

set_option autoImplicit false

noncomputable section

namespace Specs.Geo06.CornerFiberProductFaceDeterminants

open Module
open SmoothManifolds.OrientationData (IsPositive)
open SmoothManifolds.OrientationProductData (orderedWedge)
open SmoothManifolds.BoundaryOrientationData (castExterior normalWedge)

universe u

/-- The product ray is tested by concatenating positive determinants in factor order. -/
def IsOrderedProductRay {V W : Type u} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W] {m n : ℕ}
    (rV : Ray ℝ (⋀[ℝ]^m V)) (rW : Ray ℝ (⋀[ℝ]^n W))
    (r : Ray ℝ (⋀[ℝ]^(m + n) (V × W))) : Prop :=
  ∀ α β, IsPositive rV α → IsPositive rW β →
    IsPositive r (orderedWedge m n V W α β)

/-- The kernel-first test using a common positive target determinant and a chosen lift. -/
def IsKernelFirstRay {K T V : Type u}
    [AddCommGroup K] [Module ℝ K] [AddCommGroup T] [Module ℝ T]
    [AddCommGroup V] [Module ℝ V] {k p d : ℕ}
    (hd : k + p = d) (I : K →ₗ[ℝ] V) (s : T →ₗ[ℝ] V) (τ : ⋀[ℝ]^p T)
    (r : Ray ℝ (⋀[ℝ]^d V)) (q : Ray ℝ (⋀[ℝ]^k K)) : Prop :=
  ∀ ξ, IsPositive q ξ ↔
    IsPositive r (castExterior hd
      (exteriorPower.map (k + p) (I.coprod s) (orderedWedge k p K T ξ τ)))

/-- On the first-factor sheet, its kernel-first orientation agrees with the
outward-first boundary orientation of the bulk kernel. -/
def faceDeterminantLeftType : Prop :=
  ∀ {A V W B F K T : Type u}
    [AddCommGroup A] [Module ℝ A] [FiniteDimensional ℝ A]
    [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W]
    [AddCommGroup B] [Module ℝ B] [FiniteDimensional ℝ B]
    [AddCommGroup F] [Module ℝ F] [FiniteDimensional ℝ F]
    [AddCommGroup K] [Module ℝ K] [FiniteDimensional ℝ K]
    [AddCommGroup T] [Module ℝ T] [FiniteDimensional ℝ T]
    {m n k p : ℕ},
    finrank ℝ A = m → finrank ℝ V = m + 1 → finrank ℝ W = n →
    finrank ℝ B = k → finrank ℝ F = k → finrank ℝ K = k + 1 →
    finrank ℝ T = p →
    ∀ (hFace : k + p = m + n) (hBulk : (k + 1) + p = (m + 1) + n)
      (a : A →ₗ[ℝ] V), Function.Injective a →
    ∀ (I : K →ₗ[ℝ] V × W) (G : B →ₗ[ℝ] A × W)
      (P : F →ₗ[ℝ] K) (J : B ≃ₗ[ℝ] F)
      (L : V × W →ₗ[ℝ] T) (s : T →ₗ[ℝ] A × W),
    let D := a.prodMap (LinearMap.id : W →ₗ[ℝ] W)
    I.comp (P.comp J.toLinearMap) = D.comp G →
    (∀ y, L (D (s y)) = y) →
    ∀ (v : K) (τ : ⋀[ℝ]^p T), τ ≠ 0 →
    ∀ (rA : Ray ℝ (⋀[ℝ]^m A)) (rV : Ray ℝ (⋀[ℝ]^(m + 1) V))
      (rW : Ray ℝ (⋀[ℝ]^n W)) (rFace : Ray ℝ (⋀[ℝ]^(m + n) (A × W)))
      (rBulk : Ray ℝ (⋀[ℝ]^((m + 1) + n) (V × W)))
      (qB : Ray ℝ (⋀[ℝ]^k B)) (qF : Ray ℝ (⋀[ℝ]^k F))
      (qK : Ray ℝ (⋀[ℝ]^(k + 1) K)),
    (∀ α, IsPositive rA α ↔ IsPositive rV (normalWedge a (I v).1 α)) →
    IsOrderedProductRay rA rW rFace → IsOrderedProductRay rV rW rBulk →
    IsKernelFirstRay hFace G s τ rFace qB →
    IsKernelFirstRay hBulk I (D.comp s) τ rBulk qK →
    (∀ η, IsPositive qF η ↔ IsPositive qK (normalWedge P v η)) →
    ∀ ξ, IsPositive qB ξ ↔ IsPositive qF (exteriorPower.map k J.toLinearMap ξ)

/-- On the second-factor sheet, multiplying its kernel determinant by
`(-1)^m` gives the comparison with the outward-first boundary orientation. -/
def faceDeterminantRightType : Prop :=
  ∀ {A V W B F K T : Type u}
    [AddCommGroup A] [Module ℝ A] [FiniteDimensional ℝ A]
    [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W]
    [AddCommGroup B] [Module ℝ B] [FiniteDimensional ℝ B]
    [AddCommGroup F] [Module ℝ F] [FiniteDimensional ℝ F]
    [AddCommGroup K] [Module ℝ K] [FiniteDimensional ℝ K]
    [AddCommGroup T] [Module ℝ T] [FiniteDimensional ℝ T]
    {m n k p : ℕ},
    finrank ℝ A = n → finrank ℝ V = m → finrank ℝ W = n + 1 →
    finrank ℝ B = k → finrank ℝ F = k → finrank ℝ K = k + 1 →
    finrank ℝ T = p →
    ∀ (hFace : k + p = m + n) (hBulk : (k + 1) + p = m + (n + 1))
      (a : A →ₗ[ℝ] W), Function.Injective a →
    ∀ (I : K →ₗ[ℝ] V × W) (G : B →ₗ[ℝ] V × A)
      (P : F →ₗ[ℝ] K) (J : B ≃ₗ[ℝ] F)
      (L : V × W →ₗ[ℝ] T) (s : T →ₗ[ℝ] V × A),
    let D := (LinearMap.id : V →ₗ[ℝ] V).prodMap a
    I.comp (P.comp J.toLinearMap) = D.comp G →
    (∀ y, L (D (s y)) = y) →
    ∀ (v : K) (τ : ⋀[ℝ]^p T), τ ≠ 0 →
    ∀ (rA : Ray ℝ (⋀[ℝ]^n A)) (rV : Ray ℝ (⋀[ℝ]^m V))
      (rW : Ray ℝ (⋀[ℝ]^(n + 1) W)) (rFace : Ray ℝ (⋀[ℝ]^(m + n) (V × A)))
      (rBulk : Ray ℝ (⋀[ℝ]^(m + (n + 1)) (V × W)))
      (qB : Ray ℝ (⋀[ℝ]^k B)) (qF : Ray ℝ (⋀[ℝ]^k F))
      (qK : Ray ℝ (⋀[ℝ]^(k + 1) K)),
    (∀ β, IsPositive rA β ↔ IsPositive rW (normalWedge a (I v).2 β)) →
    IsOrderedProductRay rV rA rFace → IsOrderedProductRay rV rW rBulk →
    IsKernelFirstRay hFace G s τ rFace qB →
    IsKernelFirstRay hBulk I (D.comp s) τ rBulk qK →
    (∀ η, IsPositive qF η ↔ IsPositive qK (normalWedge P v η)) →
    ∀ ξ, IsPositive qB ξ ↔
      IsPositive qF (exteriorPower.map k J.toLinearMap ((-1 : ℝ)^m • ξ))

end Specs.Geo06.CornerFiberProductFaceDeterminants
