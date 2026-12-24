import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Foundations.Density
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Null
import Mathlib.MeasureTheory.Covering.DensityTheorem
import Batteries.Tactic.OpenPrivate

noncomputable section

open Set Filter MeasureTheory Metric Function
open scoped ENNReal Topology

namespace YeChenII.Density

open DiskSpec (disk planeArea)
open DensitySpec (plane_lebesgue_points_type chart_lebesgue_points_type
  centered_maximal_weak11_type)

abbrev LebesguePoint := DensitySpec.LebesguePoint

private theorem disk_area (y : ℂ) {r : ℝ} (hr : 0 ≤ r) :
    planeArea (disk y r) = ENNReal.ofReal (Real.pi * r ^ 2) := by
  change volume (ball y r) = _
  rw [Complex.volume_ball,
    ENNReal.ofReal_mul Real.pi_nonneg, ENNReal.ofReal_pow hr,
    ← NNReal.coe_real_pi, ENNReal.ofReal_coe_nnreal, mul_comm]

private theorem closedBall_average (f : ℂ → ℝ) (y : ℂ) {r : ℝ} (hr : 0 < r) :
    (⨍ z in closedBall y r, f z ∂planeArea) =
      (∫ z in disk y r, f z ∂planeArea) / (Real.pi * r ^ 2) := by
  have hs : planeArea (sphere y r) = 0 :=
    Measure.addHaar_sphere_of_ne_zero volume y hr.ne'
  have hrestrict : planeArea.restrict (closedBall y r) = planeArea.restrict (ball y r) := by
    rw [← ball_union_sphere, Measure.restrict_union sphere_disjoint_ball.symm
      isClosed_sphere.measurableSet, Measure.restrict_eq_zero.mpr hs, add_zero]
  change (⨍ z in closedBall y r, f z ∂planeArea) =
    (∫ z in ball y r, f z ∂planeArea) / (Real.pi * r ^ 2)
  rw [average_eq, hrestrict, Measure.real, Measure.restrict_apply_univ,
    ← show disk y r = ball y r from rfl, disk_area y hr.le,
    ENNReal.toReal_ofReal (by positivity), smul_eq_mul, div_eq_mul_inv, mul_comm]

private theorem global_lebesgue_points {f : ℂ → ℂ} (hf : LocallyIntegrable f planeArea) :
    ∀ᵐ x ∂planeArea, LebesguePoint f x := by
  have h (n : ℕ) := IsUnifLocDoublingMeasure.ae_tendsto_average_norm_sub
    (μ := (volume : Measure ℂ)) hf (n : ℝ)
  filter_upwards [ae_all_iff.mpr h] with x hx
  intro K hK ε hε
  obtain ⟨n, hn⟩ := exists_nat_ge K
  let s : Set (ℂ × ℝ) := {p | dist x p.1 ≤ (n : ℝ) * p.2}
  let l := comap (Prod.snd : ℂ × ℝ → ℝ) (𝓝[>] (0 : ℝ)) ⊓ 𝓟 s
  have ht : Tendsto Prod.snd l (𝓝[>] (0 : ℝ)) := tendsto_comap.mono_left inf_le_left
  have hd : ∀ᶠ p in l, x ∈ closedBall p.1 ((n : ℝ) * p.2) :=
    (show l ≤ 𝓟 s from inf_le_right) (mem_principal_self s)
  have he : ∀ᶠ p in l, (⨍ z in closedBall p.1 p.2, ‖f z - f x‖ ∂planeArea) < ε :=
    (hx n Prod.fst Prod.snd ht hd).eventually (gt_mem_nhds hε)
  change {p : ℂ × ℝ | _} ∈ _ ⊓ 𝓟 s at he
  have he' := eventually_comap.mp (mem_inf_principal.mp he)
  obtain ⟨δ, hδ, hδsub⟩ := Metric.mem_nhdsWithin_iff.mp he'
  refine ⟨δ, hδ, fun y r hr hrδ hxy => ?_⟩
  have hb : r ∈ ball (0 : ℝ) δ ∩ Ioi 0 :=
    ⟨by simpa [Real.dist_eq, abs_of_pos hr] using hrδ, hr⟩
  have hav := hδsub hb (y, r) rfl
    (show (y, r) ∈ s from hxy.trans (mul_le_mul_of_nonneg_right hn hr.le))
  change (⨍ z in closedBall y r, ‖f z - f x‖ ∂planeArea) < ε at hav
  rwa [closedBall_average _ _ hr] at hav

private theorem lebesguePoint_congr {f g : ℂ → ℂ} {W : Set ℂ} {x : ℂ}
    (hW : IsOpen W) (hx : x ∈ W) (heq : EqOn f g W)
    (hf : LebesguePoint f x) : LebesguePoint g x := by
  intro K hK ε hε
  obtain ⟨δ, hδ, hδsub⟩ := hf K hK ε hε
  obtain ⟨a, ha, haW⟩ := Metric.isOpen_iff.mp hW x hx
  refine ⟨min δ (a / (K + 1)), lt_min hδ (div_pos ha (by positivity)),
    fun y r hr hsmall hxy => ?_⟩
  have hrδ := hsmall.trans_le (min_le_left _ _)
  have hra := (lt_div_iff₀ (show 0 < K + 1 by positivity)).mp
    (hsmall.trans_le (min_le_right _ _))
  have hball : ball y r ⊆ W := by
    intro z hz
    apply haW
    rw [mem_ball] at hz ⊢
    have ht := dist_triangle z y x
    rw [dist_comm y x] at ht
    linarith
  have heqInt : (∫ z in disk y r, ‖f z - f x‖ ∂planeArea) =
      ∫ z in disk y r, ‖g z - g x‖ ∂planeArea :=
    setIntegral_congr_fun measurableSet_ball (fun z hz => by rw [heq (hball hz), heq hx])
  rw [← heqInt]
  exact hδsub y r hr hrδ hxy

theorem plane_lebesgue_points : plane_lebesgue_points_type := by
  classical
  intro U f hU hf
  obtain ⟨W, hW, hcover, hint⟩ := hf.exists_nat_integrableOn
  refine ae_mono (Measure.restrict_mono (s := U) (s' := ⋃ n, W n ∩ U) ?_ le_rfl) ?_
  · intro x hx
    obtain ⟨n, hn⟩ := mem_iUnion.mp (hcover hx)
    exact mem_iUnion.mpr ⟨n, hn, hx⟩
  apply (ae_restrict_iUnion_iff _ _).mpr
  intro n
  have ho := (hW n).inter hU
  have hfi := (hint n).integrable_indicator ho.measurableSet
  have hae := global_lebesgue_points hfi.locallyIntegrable
  filter_upwards [ae_restrict_of_ae hae, ae_restrict_mem ho.measurableSet] with x hx hxW
  exact lebesguePoint_congr ho hxW (fun z hz => indicator_of_mem hz f) hx

open private chart_image_null_iff from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Null
open private chartBorel from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Change

local instance (M : GermSpec.Model) : BorelSpace M.Point := chartBorel M

theorem chart_lebesgue_points : chart_lebesgue_points_type := by
  intro M e U f he hU hsub hf
  have hbad : planeArea ({z | ¬ LebesguePoint f z} ∩ U) = 0 := by
    have hh := ae_iff.mp (plane_lebesgue_points hU hf)
    rwa [Measure.restrict_apply₀' hU.measurableSet.nullMeasurableSet] at hh
  rw [ae_iff, Measure.restrict_apply₀'
    (e.isOpen_inter_preimage hU).measurableSet.nullMeasurableSet]
  apply (chart_image_null_iff e he (by intro x hx; exact hx.2.1)).mp
  exact measure_mono_null (by rintro _ ⟨x, hx, rfl⟩; exact ⟨hx.1, hx.2.2⟩) hbad

theorem centered_maximal_weak11 : centered_maximal_weak11_type := by
  intro u hu hp t ht
  let I := ∫ z, u z ∂planeArea
  let T : Set (ℂ × ℝ) := {p | 0 < p.2 ∧
    t < (∫ z in disk p.1 p.2, u z ∂planeArea) / (Real.pi * p.2 ^ 2)}
  have hmass (p : ℂ × ℝ) (hp' : p ∈ T) :
      Real.pi * p.2 ^ 2 * t < ∫ z in disk p.1 p.2, u z ∂planeArea := by
    have h := (lt_div_iff₀ (mul_pos Real.pi_pos (sq_pos_of_pos hp'.1))).mp hp'.2
    simpa only [mul_comm t] using h
  have hradius (p : ℂ × ℝ) (hp' : p ∈ T) : p.2 ≤ max 1 (I / (Real.pi * t)) := by
    rcases le_or_gt p.2 1 with h | h
    · exact h.trans (le_max_left _ _)
    apply le_trans _ (le_max_right _ _)
    apply (le_div_iff₀ (mul_pos Real.pi_pos ht)).mpr
    have htotal : (∫ z in disk p.1 p.2, u z ∂planeArea) ≤ I :=
      setIntegral_le_integral hu hp
    have hsq : p.2 ≤ p.2 ^ 2 := by nlinarith [mul_nonneg (sub_nonneg.mpr h.le) hp'.1.le]
    calc
      p.2 * (Real.pi * t) ≤ p.2 ^ 2 * (Real.pi * t) :=
        mul_le_mul_of_nonneg_right hsq (by positivity)
      _ ≤ I := by simpa only [mul_assoc, mul_left_comm] using (hmass p hp').le.trans htotal
  obtain ⟨B, hBT, hdisj, hcover⟩ :=
    Vitali.exists_disjoint_subfamily_covering_enlargement_ball T Prod.fst Prod.snd
      (max 1 (I / (Real.pi * t))) hradius 5 (by norm_num)
  let small (p : B) := disk p.val.1 p.val.2
  let large (p : B) := disk p.val.1 (5 * p.val.2)
  have hBc : B.Countable := hdisj.countable_of_nonempty_interior (fun p hp' => by
    rw [isOpen_ball.interior_eq]
    exact ⟨p.1, mem_ball_self (hBT hp').1⟩)
  let : Countable B := hBc.to_subtype
  have hsub : {x | ∃ r : ℝ, 0 < r ∧
      t < (∫ z in disk x r, u z ∂planeArea) / (Real.pi * r ^ 2)} ⊆ ⋃ p : B, large p := by
    rintro x ⟨r, hr, hav⟩
    obtain ⟨p, hp', hball⟩ := hcover (x, r) ⟨hr, hav⟩
    exact mem_iUnion.mpr ⟨⟨p, hp'⟩, hball (mem_ball_self hr)⟩
  let L (z : ℂ) := ENNReal.ofReal (u z)
  have hlocal (p : B) :
      planeArea (small p) * ENNReal.ofReal t ≤ ∫⁻ z in small p, L z ∂planeArea := by
    rw [← ofReal_integral_eq_lintegral_ofReal hu.integrableOn (ae_restrict_of_ae hp)]
    change planeArea (disk p.val.1 p.val.2) * ENNReal.ofReal t ≤ _
    rw [disk_area _ (hBT p.property).1.le,
      ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal (hmass p (hBT p.property)).le
  have hlarge (p : B) : planeArea (large p) = 25 * planeArea (small p) := by
    have hr := (hBT p.property).1
    change planeArea (disk p.val.1 (5 * p.val.2)) = 25 * planeArea (disk p.val.1 p.val.2)
    rw [disk_area _ (by positivity), disk_area _ hr.le,
      ← ENNReal.ofReal_ofNat 25, ← ENNReal.ofReal_mul (by norm_num)]
    congr 1
    ring
  have hsum := ENNReal.tsum_le_tsum hlocal
  rw [ENNReal.tsum_mul_right] at hsum
  have hunion : (∑' p : B, ∫⁻ z in small p, L z ∂planeArea) ≤
      ENNReal.ofReal I := by
    have hdisjoint : Pairwise (Disjoint on small) := hdisj.subtype _ _
    rw [← lintegral_iUnion (μ := planeArea)
      (fun p : B => show MeasurableSet (small p) from measurableSet_ball) hdisjoint L,
      ofReal_integral_eq_lintegral_ofReal hu hp]
    exact setLIntegral_le_lintegral _ _
  apply (ENNReal.le_div_iff_mul_le
    (Or.inl (ENNReal.ofReal_pos.mpr ht).ne') (Or.inl ENNReal.ofReal_ne_top)).mpr
  calc
    _ ≤ planeArea (⋃ p : B, large p) * ENNReal.ofReal t :=
      mul_le_mul_of_nonneg_right (measure_mono hsub) (by positivity)
    _ ≤ (∑' p : B, planeArea (large p)) * ENNReal.ofReal t :=
      mul_le_mul_of_nonneg_right (measure_iUnion_le _) (by positivity)
    _ ≤ 25 * ENNReal.ofReal I := by
      simp_rw [hlarge, ENNReal.tsum_mul_left, mul_assoc]
      exact mul_le_mul_of_nonneg_left (hsum.trans hunion) (by positivity)

end YeChenII.Density
