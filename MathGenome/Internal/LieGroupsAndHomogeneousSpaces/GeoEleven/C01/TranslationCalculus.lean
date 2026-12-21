import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C01.LieGroups
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C01.TranslationCalculus

open scoped ContDiff Manifold
open Specs.GeoEleven.TranslationCalculus

namespace GeoEleven

theorem leftTranslation_isDiffeomorph : leftTranslation_isDiffeomorphType := by
  intro E G _ _ _ _ _ _ _ _ _ _ g
  let I := 𝓘(ℝ, E)
  let e : Diffeomorph I I G G ∞ :=
    { toEquiv := Equiv.mulLeft g
      contMDiff_toFun := contMDiff_mul_left
      contMDiff_invFun := contMDiff_mul_left }
  exact ⟨e, rfl⟩

theorem rightTranslation_isDiffeomorph : rightTranslation_isDiffeomorphType := by
  intro E G _ _ _ _ _ _ _ _ _ _ g
  let I := 𝓘(ℝ, E)
  let e : Diffeomorph I I G G ∞ :=
    { toEquiv := Equiv.mulRight g
      contMDiff_toFun := contMDiff_mul_right
      contMDiff_invFun := contMDiff_mul_right }
  exact ⟨e, rfl⟩

theorem inv_isDiffeomorph : inv_isDiffeomorphType := by
  intro E G _ _ _ _ _ _ _ _ _ _
  let I := 𝓘(ℝ, E)
  let e : Diffeomorph I I G G ∞ :=
    { toEquiv := Equiv.inv G
      contMDiff_toFun := contMDiff_inv I ∞
      contMDiff_invFun := contMDiff_inv I ∞ }
  exact ⟨e, rfl⟩

theorem conjugation_isDiffeomorph : conjugation_isDiffeomorphType := by
  intro E G _ _ _ _ _ _ _ _ _ _ g
  obtain ⟨L, hL⟩ := leftTranslation_isDiffeomorph (E := E) g
  obtain ⟨R, hR⟩ := rightTranslation_isDiffeomorph (E := E) g⁻¹
  refine ⟨L.trans R, ?_⟩
  change ⇑(L.trans R) = conjugation g
  rw [Diffeomorph.coe_trans, hL, hR]
  rfl

theorem mfderiv_mul_apply : mfderiv_mul_applyType := by
  intro E G _ _ _ _ _ _ _ _ _ _ g h u v
  exact mfderiv_prod_eq_add_apply
    ((contMDiff_mul 𝓘(ℝ, E) ∞).mdifferentiableAt (by simp))

theorem mfderiv_mul_one_apply : mfderiv_mul_one_applyType := by
  intro E G _ _ _ _ _ _ _ _ _ _ u v
  have hR : rightTranslation (1 : G) = id :=
    funext mul_one
  have hL : leftTranslation (1 : G) = id :=
    funext one_mul
  let I := 𝓘(ℝ, E)
  have derivative_id (f : G → G) (hf : f = id) (w : TangentSpace I (1 : G)) :
      (show TangentSpace I (1 : G) from mfderiv I I f 1 w) = w := by
    subst f
    rw [mfderiv_id]
    rfl
  exact (mfderiv_mul_apply (E := E) (1 : G) 1 u v).trans
    (congrArg₂ (fun (a b : TangentSpace I (1 : G)) => a + b)
      (derivative_id _ hR u) (derivative_id _ hL v))

theorem mfderiv_inv_one : mfderiv_inv_oneType := by
  intro E G _ _ _ _ _ _ _ _ _ _
  let I := 𝓘(ℝ, E)
  let m : G × G → G := fun p => p.1 * p.2
  let f : G → G × G := fun x => (x, x⁻¹)
  have hm : MDifferentiableAt (I.prod I) I m (1, 1) :=
    (contMDiff_mul I ∞).mdifferentiableAt (by simp)
  have hi : MDifferentiableAt I I (fun x : G => x⁻¹) 1 :=
    (contMDiff_inv I ∞).mdifferentiableAt (by simp)
  have hf : MDifferentiableAt I (I.prod I) f 1 := mdifferentiableAt_id.prodMk hi
  have hpoint : f 1 = (1, 1) := by simp [f]
  have hconst : m ∘ f = fun _ : G => (1 : G) := by
    funext x
    exact mul_inv_cancel x
  have hpair : mfderiv I (I.prod I) f 1 =
      (ContinuousLinearMap.id ℝ (TangentSpace I (1 : G))).prod
        (mfderiv I I (fun x : G => x⁻¹) 1) := by
    exact (mfderiv_prodMk mdifferentiableAt_id hi).trans (by rw [mfderiv_id])
  apply ContinuousLinearMap.ext
  intro u
  have hu := mfderiv_comp_apply_of_eq (1 : G) hm hf hpoint u
  rw [hconst, mfderiv_const, hpair] at hu
  change (0 : TangentSpace I (1 : G)) =
    mfderiv (I.prod I) I m (1, 1) (u, mfderiv I I (fun x : G => x⁻¹) 1 u) at hu
  have hsum := hu.trans (mfderiv_mul_one_apply (E := E) (G := G) u
    (mfderiv I I (fun x : G => x⁻¹) 1 u))
  change (show TangentSpace I (1 : G) from mfderiv I I (fun x : G => x⁻¹) 1 u) = -u
  exact eq_neg_of_add_eq_zero_right hsum.symm

end GeoEleven
