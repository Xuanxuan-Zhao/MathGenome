import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Holonomy.NonclosedExample
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Holonomy.IrrationalTransport
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Batteries.Tactic.OpenPrivate

import MathGenome.Internal.RiemannianGeometry02.Geo0702.Holonomy.HolonomyLieGroups
set_option autoImplicit false

noncomputable section

namespace Geo0702.Holonomy.NonclosedExample

open Set Matrix
open SmoothManifolds.ModelData SmoothManifolds.AtlasData
open SmoothManifolds.BundleData SmoothManifolds.BundleMetricData
open Geo0702.FrameData
open Specs.Geo0702.Core.OrthogonalGroup (Mat O)
open Specs.Geo0702.Holonomy.HolonomyLieGroups
open Specs.Geo0702.Holonomy.IrrationalTransport
open Specs.Geo0702.Holonomy.ImmersedGroup
open Specs.Geo0702.Holonomy.LoopSets
open Specs.Geo0702.Holonomy.NonclosedExample
open scoped Matrix
open scoped Specs.Geo0702.Holonomy.IrrationalTransport

open private rotation_transpose from MathGenome.Internal.RiemannianGeometry02.Geo0702.Holonomy.IrrationalTransport

private theorem continuous_torusMatrix : Continuous torusMatrix := by
  apply continuous_matrix
  intro i j
  fin_cases i <;> fin_cases j <;> simp [torusMatrix] <;> fun_prop

private theorem rotation_eq_torusMatrix (rate t : ℝ) :
    rotationValue rate t = torusMatrix (Circle.exp t, Circle.exp (rate * t)) := by
  have components (x : ℝ) :
      ((Circle.exp x : ℂ).re = Real.cos x) ∧ ((Circle.exp x : ℂ).im = Real.sin x) := by
    rw [Circle.coe_exp, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      mul_zero, mul_one, add_zero, zero_add, sub_zero, and_self]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rotationValue, torusMatrix, -Circle.coe_exp, (components t).1, (components t).2,
      (components (rate * t)).1, (components (rate * t)).2]

private theorem closure_range_rotations {rate : ℝ} (hirr : Irrational rate) :
    closure (range (rotationValue rate)) = range torusMatrix := by
  apply subset_antisymm
  · apply closure_minimal _ (isCompact_range continuous_torusMatrix).isClosed
    rintro _ ⟨t, rfl⟩
    exact ⟨_, (rotation_eq_torusMatrix rate t).symm⟩
  · let τ := 2 * Real.pi
    have hτ : τ ≠ 0 := by dsimp [τ]; positivity
    have hd : Dense (↑(AddSubgroup.closure {rate * τ, τ}) : Set ℝ) :=
      dense_addSubgroupClosure_pair_iff.mpr (by rwa [mul_div_cancel_right₀ _ hτ])
    rintro _ ⟨⟨z, w⟩, rfl⟩
    obtain ⟨s, rfl⟩ := Circle.exp_surjective z
    obtain ⟨t, rfl⟩ := Circle.exp_surjective w
    let f (x : ℝ) := torusMatrix (Circle.exp s, Circle.exp (rate * s + x))
    have hf : Continuous f := continuous_torusMatrix.comp
      (continuous_const.prodMk (Circle.exp.continuous.comp (continuous_const.add continuous_id)))
    have hpre : IsClosed (f ⁻¹' closure (range (rotationValue rate))) :=
      isClosed_closure.preimage hf
    have hsub : (↑(AddSubgroup.closure {rate * τ, τ}) : Set ℝ) ⊆
        f ⁻¹' closure (range (rotationValue rate)) := by
      intro x hx
      obtain ⟨m, n, h⟩ := AddSubgroup.mem_closure_pair.mp hx
      apply subset_closure
      refine ⟨s + m * τ, ?_⟩
      rw [rotation_eq_torusMatrix]
      have hfirst : Circle.exp (s + m * τ) = Circle.exp s :=
        Circle.exp_eq_exp.mpr ⟨m, rfl⟩
      have hsecond : Circle.exp (rate * s + x) = Circle.exp (rate * (s + m * τ)) := by
        apply Circle.exp_eq_exp.mpr
        refine ⟨n, ?_⟩
        rw [← h, zsmul_eq_mul, zsmul_eq_mul]
        change rate * s + ((m : ℝ) * (rate * τ) + n * τ) =
          rate * (s + m * τ) + n * τ
        ring
      rw [hfirst, ← hsecond]
    have ht := hpre.closure_subset_iff.mpr hsub (hd (t - rate * s))
    change torusMatrix (Circle.exp s, Circle.exp (rate * s + (t - rate * s))) ∈
      closure (range (rotationValue rate)) at ht
    rwa [show rate * s + (t - rate * s) = t by ring] at ht

private theorem ambient_closure {rate : ℝ} (hirr : Irrational rate) (A : Set (O 4))
    (hA : (fun k : O 4 => (k : Mat 4)) '' A = range (rotationValue rate)) :
    closure A = rotationTorus ∧ A ⊂ rotationTorus ∧ ¬ IsClosed A := by
  have hclosure : closure A = rotationTorus := by
    rw [Topology.IsInducing.subtypeVal.closure_eq_preimage_closure_image]
    change (fun k : O 4 => (k : Mat 4)) ⁻¹' closure ((fun k : O 4 => (k : Mat 4)) '' A) = _
    rw [hA, closure_range_rotations hirr]
    rfl
  have hOrth : IsClosed (↑(Matrix.orthogonalGroup (Fin 4) ℝ) : Set (Mat 4)) := by
    have heq : (↑(Matrix.orthogonalGroup (Fin 4) ℝ) : Set (Mat 4)) =
        {B | B * Bᵀ = 1} := by
      ext B
      exact Matrix.mem_orthogonalGroup_iff (Fin 4) ℝ
    rw [heq]
    exact isClosed_eq (continuous_id.mul continuous_id.matrix_transpose) continuous_const
  have hn : ¬ IsClosed A := by
    intro hc
    have he : Topology.IsClosedEmbedding (fun k : O 4 => (k : Mat 4)) :=
      hOrth.isClosedEmbedding_subtypeVal
    exact IrrationalTransport.rotations_not_closed rate hirr (hA ▸ he.isClosedMap A hc)
  refine ⟨hclosure, ?_, hn⟩
  rw [← hclosure]
  refine ssubset_of_subset_of_ne subset_closure (fun h => hn ?_)
  rw [h]
  exact isClosed_closure

private theorem toMatrix_eq_matrixOf (J : Euclidean 4 ≃ₗ[ℝ] Euclidean 4) :
    LinearMap.toMatrix' J.toLinearMap = matrixOf J := by
  ext i j
  rw [LinearMap.toMatrix'_apply]
  rfl

private theorem matrixOf_injective : Function.Injective matrixOf := by
  intro J N h
  apply LinearEquiv.toLinearMap_injective
  apply LinearMap.toMatrix'.injective
  rwa [toMatrix_eq_matrixOf, toMatrix_eq_matrixOf]

set_option linter.style.haveILetI false in
theorem connectedNonclosedHolonomy_conditional
    (lieGroups : OrthonormalHolonomyLieGroups.{0, 0}) : NonclosedExampleType := by
  refine ⟨IrrationalTransport.exists_connection, ?_⟩
  intro rate hirr b C g hC hb hform hg
  obtain ⟨L, H, F, ω, X, hX⟩ := lieGroups g C hC
  letI := F.topology
  refine ⟨L, H, F, ω, X, ?_⟩
  intro p
  let q : Subtype (fun _ : FrameTotal g => True) :=
    ⟨⟨p, ⟨LinearEquiv.refl ℝ (Euclidean 4), hg p⟩⟩, trivial⟩
  obtain ⟨D, _, _, _, _, K, hK, hcomponent⟩ := hX q
  obtain ⟨hfull, hrestricted⟩ := IrrationalTransport.holonomy_eq_rotations
    rate b C g hC hb hform hg p
  have hfr : fullHolonomyValue C g hC p = restrictedHolonomyValue C g hC p := by
    apply Set.image_injective.mpr (matrixOf_injective.comp Subtype.val_injective)
    exact hfull.trans hrestricted.symm
  have hcarrier : (K.subgroup : Set _) = restrictedMatrices hC q := by
    rw [K.carrier_eq]
    unfold matrixHolonomy restrictedMatrices
    change {k | ∃ J, J ∈ fullHolonomyValue C g hC p ∧ _} =
      {k | ∃ J, J ∈ restrictedHolonomyValue C g hC p ∧ _}
    rw [hfr]
  have hconnected : @ConnectedSpace K.subgroup K.topology := by
    letI := K.topology
    apply connectedSpace_iff_connectedComponent.mpr
    refine ⟨1, eq_univ_of_univ_subset ?_⟩
    intro k _
    exact (hcomponent k).mpr (hcarrier ▸ k.property)
  let ambient := ULift.down '' (K.subgroup : Set (ULift.{0} (O 4)))
  have hA : (fun k : O 4 => (k : Mat 4)) '' ambient = range (rotationValue rate) := by
    rw [← hfull]
    ext A
    constructor
    · rintro ⟨_, ⟨k, hk, rfl⟩, rfl⟩
      rw [K.carrier_eq] at hk
      obtain ⟨J, hJ, hact⟩ := hk
      refine ⟨J, hJ, ?_⟩
      ext i j
      change J.val (Pi.single j 1) i = _
      have h := congrFun (hact (Pi.single j 1)) i
      change J.val (Pi.single j 1) i = ((k.down : Mat 4) *ᵥ Pi.single j 1) i at h
      simpa only [Matrix.mulVec_single_one, Matrix.col_apply] using h
    · rintro ⟨J, hJ, rfl⟩
      have hjRange : matrixOf J.val ∈ range (rotationValue rate) := by
        rw [← hfull]
        exact mem_image_of_mem _ hJ
      obtain ⟨t, ht⟩ := hjRange
      have horth : matrixOf J.val ∈ Matrix.orthogonalGroup (Fin 4) ℝ := by
        rw [← ht, Matrix.mem_orthogonalGroup_iff]
        rw [rotation_transpose, ← (IrrationalTransport.rotations_one_parameter rate).2.1,
          add_neg_cancel, (IrrationalTransport.rotations_one_parameter rate).1]
      let k : ULift.{0} (O 4) := ⟨⟨matrixOf J.val, horth⟩⟩
      refine ⟨k.down, ⟨k, ?_, rfl⟩, rfl⟩
      rw [K.carrier_eq]
      refine ⟨J, hJ, fun z => ?_⟩
      change J.val z = (matrixOf J.val) *ᵥ z
      rw [← toMatrix_eq_matrixOf, ← Matrix.toLin'_apply, Matrix.toLin'_toMatrix']
      rfl
  exact ⟨D, K, hK, hconnected, hA, ambient_closure hirr ambient hA⟩

end Geo0702.Holonomy.NonclosedExample

theorem _root_.«Geo0702».«Holonomy».«NonclosedExample».«connectedNonclosedHolonomy» : _root_.«Specs».«Geo0702».«Holonomy».«NonclosedExample».«NonclosedExampleType» :=
  @_root_.«Geo0702».«Holonomy».«NonclosedExample».«connectedNonclosedHolonomy_conditional» (@_root_.«Geo0702».«Holonomy».«HolonomyLieGroups».«orthonormalHolonomyLieGroups».{0, 0})
