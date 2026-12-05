import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.CornerFiberProductFaceDeterminants
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Orientations.Boundary

/-! Kernel-first determinant signs for the resolved boundary of a fiber product. -/

set_option autoImplicit false

noncomputable section

namespace Geo06.CornerFiberProductFaceDeterminants

open Module
open Specs.Geo06.CornerFiberProductFaceDeterminants
open SmoothManifolds.OrientationData (IsPositive)
open SmoothManifolds.OrientationProductData (determinantMap orderedWedge)
open SmoothManifolds.BoundaryOrientationData (castExterior normalWedge)
open SmoothManifolds.BoundaryOrientations
  (castExterior_smul coe_castExterior coe_normalWedge coe_orderedWedge exteriorMap_comp_apply
    face_positive_left face_positive_right)

universe u

/-- The commutative inclusion square identifies the two orders of combining
normal insertion and target lifts. -/
private theorem normalWedge_kernelFirst {V Y K B F T : Type u}
    [AddCommGroup V] [Module ℝ V] [AddCommGroup Y] [Module ℝ Y]
    [AddCommGroup K] [Module ℝ K] [AddCommGroup B] [Module ℝ B]
    [AddCommGroup F] [Module ℝ F] [AddCommGroup T] [Module ℝ T]
    {k p e d : ℕ} (hFace : k + p = e) (hBulk : (k + 1) + p = d) (hNormal : e + 1 = d)
    (I : K →ₗ[ℝ] V) (G : B →ₗ[ℝ] Y) (D : Y →ₗ[ℝ] V)
    (P : F →ₗ[ℝ] K) (J : B ≃ₗ[ℝ] F) (s : T →ₗ[ℝ] Y)
    (hSquare : I.comp (P.comp J.toLinearMap) = D.comp G)
    (v : K) (ξ : ⋀[ℝ]^k B) (τ : ⋀[ℝ]^p T) :
    castExterior hNormal (normalWedge D (I v) (castExterior hFace
      (exteriorPower.map (k + p) (G.coprod s) (orderedWedge k p B T ξ τ)))) =
    castExterior hBulk (exteriorPower.map ((k + 1) + p) (I.coprod (D.comp s))
      (orderedWedge (k + 1) p K T
        (normalWedge P v (exteriorPower.map k J.toLinearMap ξ)) τ)) := by
  apply Subtype.ext
  have hInl : (I.coprod (D.comp s)).comp (LinearMap.inl ℝ K T) = I :=
    LinearMap.coprod_inl I (D.comp s)
  have hVector : (I.coprod (D.comp s)) (LinearMap.inl ℝ K T v) = I v :=
    LinearMap.congr_fun hInl v
  have hChain :
      (I.coprod (D.comp s)).comp ((LinearMap.inl ℝ K T).comp (P.comp J.toLinearMap)) =
        D.comp G := by
    rw [← LinearMap.comp_assoc, hInl, hSquare]
  simp only [coe_castExterior, coe_normalWedge, exteriorPower.coe_map, coe_orderedWedge,
    map_mul, exteriorMap_comp_apply, LinearMap.coprod_inl, LinearMap.coprod_inr,
    ExteriorAlgebra.map_apply_ι, hVector, hChain, mul_assoc]

private theorem transferFaceSign {V Y K B F T : Type u}
    [AddCommGroup V] [Module ℝ V] [AddCommGroup Y] [Module ℝ Y]
    [AddCommGroup K] [Module ℝ K] [AddCommGroup B] [Module ℝ B]
    [AddCommGroup F] [Module ℝ F] [AddCommGroup T] [Module ℝ T]
    {k p e d : ℕ} (hFace : k + p = e) (hBulk : (k + 1) + p = d) (hNormal : e + 1 = d)
    {I : K →ₗ[ℝ] V} {G : B →ₗ[ℝ] Y} {D : Y →ₗ[ℝ] V}
    {P : F →ₗ[ℝ] K} {J : B ≃ₗ[ℝ] F} {s : T →ₗ[ℝ] Y}
    (hSquare : I.comp (P.comp J.toLinearMap) = D.comp G)
    {v : K} {τ : ⋀[ℝ]^p T} {ε : ℝ}
    {rFace : Ray ℝ (⋀[ℝ]^e Y)} {rBulk : Ray ℝ (⋀[ℝ]^d V)}
    {qB : Ray ℝ (⋀[ℝ]^k B)} {qF : Ray ℝ (⋀[ℝ]^k F)}
    {qK : Ray ℝ (⋀[ℝ]^(k + 1) K)}
    (hBranch : IsKernelFirstRay hFace G s τ rFace qB)
    (hKernel : IsKernelFirstRay hBulk I (D.comp s) τ rBulk qK)
    (hOut : ∀ η, IsPositive qF η ↔ IsPositive qK (normalWedge P v η))
    (hSign : ∀ ζ, IsPositive rFace ζ ↔
      IsPositive rBulk (castExterior hNormal (normalWedge D (I v) (ε • ζ))))
    (ξ : ⋀[ℝ]^k B) :
    IsPositive qB ξ ↔ IsPositive qF (exteriorPower.map k J.toLinearMap (ε • ξ)) := by
  have hScale :
      castExterior hFace
        (exteriorPower.map (k + p) (G.coprod s) (orderedWedge k p B T (ε • ξ) τ)) =
      ε • castExterior hFace
        (exteriorPower.map (k + p) (G.coprod s) (orderedWedge k p B T ξ τ)) := by
    rw [LinearMap.map_smul₂ (orderedWedge k p B T), map_smul, castExterior_smul]
  rw [hBranch ξ, hSign, hOut, hKernel]
  rw [← hScale, normalWedge_kernelFirst hFace hBulk hNormal I G D P J s hSquare]

@[simp] private theorem determinantMap_refl_apply {V : Type u}
    [AddCommGroup V] [Module ℝ V] (d : ℕ) (ξ : ⋀[ℝ]^d V) :
    determinantMap d (LinearEquiv.refl ℝ V) ξ = ξ := by
  change exteriorPower.map d (LinearMap.id : V →ₗ[ℝ] V) ξ = ξ
  simp

private theorem positive_neg_neg {V : Type u} [AddCommGroup V] [Module ℝ V]
    (r : Ray ℝ V) (x : V) : IsPositive (-r) (-x) ↔ IsPositive r x := by
  have negate {s : Ray ℝ V} {y : V} (hy : IsPositive s y) : IsPositive (-s) (-y) := by
    obtain ⟨h, hr⟩ := hy
    exact ⟨neg_ne_zero.mpr h, by rw [← neg_rayOfNeZero ℝ y h, hr]⟩
  exact ⟨fun h => by simpa only [neg_neg] using negate h, negate⟩

theorem faceDeterminantLeft : faceDeterminantLeftType.{u} := by
  intro A V W B F K T _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    m n k p hA _ hW _ _ _ _ hFace hBulk a _ I G P J L s D hSquare _
    v τ _ rA rV rW rFace rBulk qB qF qK hFactor hFaceProduct hBulkProduct
    hBranch hKernel hOut ξ
  have hDim : finrank ℝ (A × W) = m + n := by rw [finrank_prod, hA, hW]
  have hSign (ζ : ⋀[ℝ]^(m + n) (A × W)) :
      IsPositive rFace ζ ↔ IsPositive rBulk
        (castExterior (Nat.add_right_comm m n 1) (normalWedge D (I v) ((1 : ℝ) • ζ))) := by
    rw [one_smul]
    apply face_positive_left m n hDim a D
      (LinearEquiv.refl ℝ (V × W)) (LinearEquiv.refl ℝ (A × W))
      (fun z => by simp [D, LinearMap.prodMap_apply]) (I v) rA rV rW rFace rBulk hFactor
    · intro α β hα hβ
      simpa using hFaceProduct α β hα hβ
    · intro α β hα hβ
      simpa using hBulkProduct α β hα hβ
  simpa only [one_smul] using transferFaceSign hFace hBulk (Nat.add_right_comm m n 1)
    hSquare hBranch hKernel hOut hSign ξ

theorem faceDeterminantRight : faceDeterminantRightType.{u} := by
  classical
  intro A V W B F K T _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    m n k p hA hV _ _ _ _ _ hFace hBulk a _ I G P J L s D hSquare _
    v τ _ rA rV rW rFace rBulk qB qF qK hFactor hFaceProduct hBulkProduct
    hBranch hKernel hOut ξ
  have hDim : finrank ℝ (V × A) = m + n := by rw [finrank_prod, hV, hA]
  have hAmbient := face_positive_right m n hDim a D
    (LinearEquiv.refl ℝ (V × W)) (LinearEquiv.refl ℝ (V × A))
    (fun z => by simp [D, LinearMap.prodMap_apply]) (I v) rA rV rW rFace rBulk hFactor
    (fun α β hα hβ => by simpa using hFaceProduct α β hα hβ)
    (fun α β hα hβ => by simpa using hBulkProduct α β hα hβ)
  have hSign (ζ : ⋀[ℝ]^(m + n) (V × A)) :
      IsPositive rFace ζ ↔ IsPositive rBulk
        (castExterior (Nat.add_assoc m n 1) (normalWedge D (I v) ((-1 : ℝ)^m • ζ))) := by
    rw [← hAmbient]
    rcases m.even_or_odd with hm | hm
    · simp only [ite_eq_left hm, hm.neg_one_pow, one_smul]
    · rw [ite_eq_right (Nat.not_even_iff_odd.mpr hm), hm.neg_one_pow]
      have hNeg : ((-1 : ℝ) • ζ) = -ζ := neg_one_smul ℝ ζ
      rw [hNeg]
      exact (positive_neg_neg rFace ζ).symm
  exact transferFaceSign hFace hBulk (Nat.add_assoc m n 1) hSquare hBranch hKernel hOut hSign ξ

end Geo06.CornerFiberProductFaceDeterminants
