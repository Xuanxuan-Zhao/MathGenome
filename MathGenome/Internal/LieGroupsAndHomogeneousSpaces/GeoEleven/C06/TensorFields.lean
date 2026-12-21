import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C06.TensorFields
import Mathlib.Geometry.Manifold.Algebra.Monoid

open scoped ContDiff Manifold BigOperators
open Module

namespace GeoEleven

open Specs.GeoEleven.TensorFields

abbrev TensorSlot : TensorSlotType := @TensorSlotValue
abbrev Tensor : TensorType := @TensorValue
abbrev tensorTransport : tensorTransportType := @tensorTransportValue
abbrev TensorField : TensorFieldType := @TensorFieldValue
noncomputable abbrev tensorInTangentChart : tensorInTangentChartType := @tensorInTangentChartValue
abbrev TensorFieldSmooth : TensorFieldSmoothType := @TensorFieldSmoothValue
abbrev SmoothTensorField : SmoothTensorFieldType := @SmoothTensorFieldValue
noncomputable abbrev tensorPullback : tensorPullbackType := @tensorPullbackValue
abbrev TensorFieldInvariantUnder : TensorFieldInvariantUnderType := @TensorFieldInvariantUnderValue
noncomputable abbrev diagonalSignForm : diagonalSignFormType := @diagonalSignFormValue
abbrev HasTensorInertia : HasTensorInertiaType := @HasTensorInertiaValue

theorem tensorTransport_trans : tensorTransport_transType := by
  intro r s V W Z _ _ _ _ _ _ e f T
  apply MultilinearMap.ext
  intro q
  simp only [tensorTransportValue, LinearEquiv.multilinearMapCongrLeft_apply,
    MultilinearMap.compLinearMap_apply]
  congr 1
  funext i
  cases i <;> rfl

theorem tensorTransport_refl : tensorTransport_reflType := by
  intro r s V _ _ T
  apply MultilinearMap.ext
  intro q
  simp only [tensorTransportValue, LinearEquiv.multilinearMapCongrLeft_apply,
    MultilinearMap.compLinearMap_apply]
  congr 1
  funext i
  cases i <;> rfl

theorem tensorFieldSmooth_iff_components : tensorFieldSmooth_iff_componentsType := by
  classical
  intro r s E M ι _ _ _ _ _ _ b T
  refine ⟨fun h a j => h a _, ?_⟩
  intro h a q
  let B := tensorSlotBasis (r := r) (s := s) b
  let c := fun i j => (B i).repr (q i) j
  have hq : q = fun i => ∑ j, c i j • B i j := by
    funext i
    exact ((B i).sum_repr (q i)).symm
  have hexpand (x : M) :
      tensorInTangentChartValue T a x q =
        ∑ j : Fin r ⊕ Fin s → ι, (∏ i, c i (j i)) *
          tensorInTangentChartValue T a x (fun i => B i (j i)) := by
    conv_lhs => rw [hq]
    rw [MultilinearMap.map_sum]
    simp only [MultilinearMap.map_smul_univ, smul_eq_mul]
  refine (contMDiffOn_finsetSum (t := Finset.univ) ?_).congr
    (fun x _ => hexpand x)
  intro j _
  have hmul : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (fun y : ℝ => (∏ i, c i (j i)) * y) :=
    contMDiff_iff_contDiff.mpr (contDiff_const.mul contDiff_id)
  exact hmul.comp_contMDiffOn (h a j)

theorem tensorFieldInvariantUnder_iff_transport : tensorFieldInvariantUnder_iff_transportType := by
  intro r s E M _ _ _ _ f T
  constructor
  · intro h x
    have hx := congrFun h x
    let e := (f.mfderivToContinuousLinearEquiv (by simp) x).toLinearEquiv
    change tensorTransport e.symm (T (f x)) = T x at hx
    change tensorTransport e (T x) = T (f x)
    rw [← hx, tensorTransport_trans, LinearEquiv.symm_trans_self, tensorTransport_refl]
  · intro h
    funext x
    let e := (f.mfderivToContinuousLinearEquiv (by simp) x).toLinearEquiv
    change tensorTransport e.symm (T (f x)) = T x
    rw [← h x, tensorTransport_trans, LinearEquiv.self_trans_symm, tensorTransport_refl]

theorem hasTensorInertia_congr : hasTensorInertia_congrType := by
  intro V W _ _ _ _ e B p q z
  constructor
  · rintro ⟨f, hf⟩
    exact ⟨e.trans f, (LinearMap.BilinForm.congr_congr f e B).symm.trans hf⟩
  · rintro ⟨f, hf⟩
    refine ⟨e.symm.trans f, ?_⟩
    rw [LinearMap.BilinForm.congr_congr, ← LinearEquiv.trans_assoc, LinearEquiv.self_trans_symm,
      LinearEquiv.refl_trans]
    exact hf

end GeoEleven
