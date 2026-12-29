import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.C06_04
import MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.GCroftonValuation
import MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.C06_02
import Batteries.Tactic.OpenPrivate

noncomputable section
open MeasureTheory Metric
open scoped Pointwise InnerProductSpace
namespace A056.Geometry.C06_04
open private diskMoment ballVolume from MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.C04_06
set_option maxHeartbeats 800000

variable {n k j : ℕ}

private lemma unitValue {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
    (hd : Module.finrank ℝ X = k) (hj : j ≤ k) :
    intrinsicVolume j (unitBody X) =
      (k.choose j : ℝ) * (κ k).toReal / (κ (k-j)).toReal := by
  have hv : volume.real (unitBody X : Set X) = (κ k).toReal := by
    change (volume (closedBall (0 : X) 1)).toReal = _
    rw [ballVolume hd zero_le_one]
    simp
  apply (eq_div_iff (kappaReal_pos _).ne').mpr
  rw [mul_comm, intrinsicVolume_coeff hd hj]
  simp only [ite_self, mixedVolume_diagonal hd, hv]

private lemma embed (U : Submodule ℝ (E n)) (b : E n) (A : ConvexBody U) :
    intrinsicVolumeSet j ((fun x : U => (x : E n) + b) '' (A : Set U)) =
      intrinsicVolume j A := by
  let e := U.subtypeₗᵢ
  let B : ConvexBody (E n) :=
    ⟨(fun x => e x + b) '' (A : Set U), by
      simpa only [Set.image_image, add_comm b] using!
        (A.convex.linear_image e.toLinearMap).translate b,
      A.isCompact.image (e.continuous.add continuous_const), A.nonempty.image _⟩
  exact (intrinsicVolumeSet_coe j B).trans (C04_06.intrinsicVolume_embedding e b A B rfl j)

private lemma slice (V : G n k) (hj : j ≤ k) (y : (planeSubspace V)ᗮ) :
    intrinsicVolumeSet j ((unitBody (E n) : Set (E n)) ∩ affinePlane V y) =
      (closedBall (0 : (planeSubspace V)ᗮ) 1).indicator
        (fun z => Real.sqrt (1^2 - ‖z‖^2) ^ j * intrinsicVolume j (unitBody (planeSubspace V))) y := by
  let U := planeSubspace V
  have he : (unitBody (E n) : Set (E n)) ∩ affinePlane V y =
      (fun x : U => (x : E n) + y.val) ''
        {x : U | y.val + (x : E n) ∈ closedBall (0 : E n) 1} := by
    ext z
    constructor
    · rintro ⟨hz,hu⟩
      exact ⟨⟨z-y.val,hu⟩, by
        change y.val + (z-y.val) ∈ closedBall (0 : E n) 1
        rw [add_comm, sub_add_cancel]
        exact hz, sub_add_cancel _ _⟩
    · rintro ⟨x,hx,rfl⟩
      exact ⟨by change (x : E n) + y.val ∈ closedBall (0 : E n) 1; rw [add_comm]; exact hx, by
        change (x : E n) + y.val - y.val ∈ U
        rw [add_sub_cancel_right]
        exact x.property⟩
  rw [he, GOrthogonalSlices.disk_section U y zero_le_one]
  by_cases h : ‖y‖ ≤ 1
  · rw [ite_eq_left h, Set.indicator_of_mem (by simpa [mem_closedBall] using h)]
    let r := Real.sqrt (1^2 - ‖y‖^2)
    have hr : 0 ≤ r := Real.sqrt_nonneg _
    have hs : closedBall (0 : U) r = ((r • unitBody U : ConvexBody U) : Set U) := by
      rw [ConvexBody.coe_smul]
      change _ = r • closedBall (0 : U) 1
      rw [smul_closedBall r _ zero_le_one, smul_zero, Real.norm_eq_abs, abs_of_nonneg hr, mul_one]
    rw [hs, embed, intrinsicVolume_smul (show Module.finrank ℝ U = k from V.property.2) hj _ r hr]
  · rw [ite_eq_right h, Set.image_empty, intrinsicVolumeSet_empty,
      Set.indicator_of_notMem (by simpa [mem_closedBall] using h)]

private lemma average (V : G n k) (hj : j ≤ k) :
    affineIntegral V (fun F => intrinsicVolumeSet j ((unitBody (E n) : Set (E n)) ∩ F)) =
      (κ (n-k+j)).toReal / (κ j).toReal *
        ((k.choose j : ℝ) * (κ k).toReal / (κ (k-j)).toReal) := by
  unfold affineIntegral translationVolume
  have inner (W : G n k) :
      (∫ y, intrinsicVolumeSet j ((unitBody (E n) : Set (E n)) ∩ affinePlane W y)) =
        (κ (n-k+j)).toReal / (κ j).toReal *
          ((k.choose j : ℝ) * (κ k).toReal / (κ (k-j)).toReal) := by
    have hu : Module.finrank ℝ (planeSubspace W) = k := W.property.2
    have hd : Module.finrank ℝ (planeSubspace W)ᗮ = n-k := by
      have h := (planeSubspace W).finrank_add_finrank_orthogonal
      rw [hu, finrank_euclideanSpace_fin] at h
      omega
    simp_rw [slice W hj]
    rw [integral_indicator measurableSet_closedBall, integral_mul_const, unitValue hu hj]
    congr 1
    apply (eq_div_iff (kappaReal_pos _).ne').mpr
    rw [mul_comm]
    have h := diskMoment (planeSubspace W)ᗮ j zero_le_one
    rw [hd, add_comm j, one_pow (n-k+j), mul_one] at h
    exact h
  simp_rw [inner]
  simp

theorem crofton : C06_04Spec.crofton := by
  intro n k j hj hk V K
  have hd : n-k+j ≤ n := by omega
  obtain ⟨hv, hs⟩ := crofton_valuation hj hk V
  obtain ⟨c,hc⟩ := C06_02.homogeneous hv hd
    (fun S hS hC t ht => hs S hS hC t ht.le)
  have hB := hc _ (unitBody (E n)).isCompact (unitBody (E n)).convex
  rw [average V hj, intrinsicVolumeSet_coe, unitValue finrank_euclideanSpace_fin hd,
    Nat.choose_symm_of_eq_add (show n = (n-k+j) + (k-j) by omega),
    show n-(n-k+j) = k-j by omega] at hB
  rw [hc K K.isCompact K.convex, intrinsicVolumeSet_coe]
  congr 1
  have hn : (n.choose (k-j) : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (show k-j ≤ n by omega)).ne'
  have hp := (kappaReal_pos n).ne'
  have hq := (kappaReal_pos j).ne'
  have hr := (kappaReal_pos (k-j)).ne'
  field_simp at hB ⊢
  exact hB.symm

end A056.Geometry.C06_04
