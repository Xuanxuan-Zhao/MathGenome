import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.AreaDefect
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.PuncturedArea
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Area
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.DenseOrbit
import Mathlib.MeasureTheory.Integral.Lebesgue.Sub
import Batteries.Tactic.OpenPrivate

open Set Function Filter MeasureTheory
open scoped ENNReal Topology

namespace YeChenExp

open Specs.YeChenExp.AreaDefect
open private hyperbolicComponent_of_two_omissions from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.ArrayMetric

theorem dense_forward_invariant_punctures : dense_forward_invariant_punctures_type := by
  intro c hc hJ
  obtain ⟨k₁, k₂, _, _, _, _, k, _, _, _, p, _, hp, _, hrep, hpavoid⟩ :=
    two_bands hc (∅ : Set ℂ) isCompact_empty
  obtain ⟨Z, hm, hZ, hUnion, hd⟩ := backward_orbit_exhaustion hc hp
  have hzero := (backward_orbit_properties hc hrep hpavoid).2.1
  refine ⟨Z, hm, fun n => ⟨(hZ n).2.2.1, ?_, (hZ n).2.2.2⟩, hd hJ⟩
  intro hz
  apply hzero
  rw [← hUnion]
  exact mem_iUnion.mpr ⟨n, hz⟩

private theorem open_punctured (Z : Finset ℂ) : IsOpen (↑Z : Set ℂ)ᶜ :=
  Z.finite_toSet.isClosed.isOpen_compl

private theorem hyperbolic_punctured {Z : Finset ℂ} (hZ : 2 ≤ Z.card) {z : ℂ}
    (hz : z ∈ (↑Z : Set ℂ)ᶜ) : IsHyperbolicComponent (↑Z : Set ℂ)ᶜ z := by
  obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp hZ
  exact hyperbolicComponent_of_two_omissions (open_punctured Z) huv (by simpa)
    (by simpa) hz

private theorem density_punctured_measurable {Z : Finset ℂ} (hZ : 2 ≤ Z.card) :
    Measurable (hyperbolicAreaDensity (↑Z : Set ℂ)ᶜ) := by
  have hc := (hyperbolicDensity_contDiffOn (open_punctured Z)
    (fun _ hz => hyperbolic_punctured hZ hz)).continuousOn
  exact ((hc.pow 2).measurable_of_countable_compl (by simpa using Z.finite_toSet.countable)).ennreal_ofReal

private theorem ae_mem_punctured (Z : Finset ℂ) :
    ∀ᵐ z ∂planeArea, z ∈ (↑Z : Set ℂ)ᶜ := by
  rw [ae_iff]
  simpa using Z.finite_toSet.countable.measure_zero (μ := planeArea)

private theorem punctured_restrict (Z : Finset ℂ) :
    planeArea.restrict (↑Z : Set ℂ)ᶜ = planeArea :=
  Measure.restrict_eq_self_of_ae_mem (ae_mem_punctured Z)

private theorem total_punctured_area_ne_top {Z : Finset ℂ} (hZ : 2 ≤ Z.card) :
    (∫⁻ z, hyperbolicAreaDensity (↑Z : Set ℂ)ᶜ z ∂planeArea) ≠ ∞ := by
  rw [← punctured_restrict Z, puncturedPlane_area Z hZ]
  exact ENNReal.ofReal_ne_top

private theorem density_except_preimage {c : ℂ} (hc : c ≠ 0) (Z : Finset ℂ)
    (hZ : 2 ≤ Z.card) (hmap : MapsTo (f c) (↑Z) (↑Z)) :
    ∀ᵐ z ∂planeArea, hyperbolicDensity (↑Z : Set ℂ)ᶜ z ≤
      hyperbolicDensity (↑(insert 0 Z : Finset ℂ) : Set ℂ)ᶜ (f c z) * ‖deriv (f c) z‖ := by
  classical
  let W : Finset ℂ := insert 0 Z
  let V : Set ℂ := (↑W)ᶜ
  let S := (f c) ⁻¹' V
  have hZW : Z ⊆ W := Finset.subset_insert _ _
  have hW : 2 ≤ W.card := hZ.trans (Finset.card_le_card hZW)
  have hoV := open_punctured W
  have hoS : IsOpen S := hoV.preimage (continuous_iff_continuousAt.mpr fun z => (hasDerivAt_f c z).continuousAt)
  have hVS : V ⊆ ({0} : Set ℂ)ᶜ := by
    intro z hz he
    have hz' : z ∉ W := hz
    exact hz' (by simp [W, mem_singleton_iff.mp he])
  have hsub : S ⊆ (↑Z : Set ℂ)ᶜ :=
    fun z hz hzZ => hz (hZW (hmap hzZ))
  have hconn : IsConnected V :=
    (W.finite_toSet.countable).isConnected_compl_of_one_lt_rank (by
      rw [Complex.rank_real_complex]
      norm_num)
  have hnull : planeArea ((f c) ⁻¹' (↑W : Set ℂ)) = 0 := by
    simpa only [iterate_one] using
      (iterate_preimage_countable hc 1 W.finite_toSet.countable).measure_zero (μ := planeArea)
  have hae : ∀ᵐ z ∂planeArea, z ∈ S := by
    rw [ae_iff]
    change planeArea Sᶜ = 0
    rw [show Sᶜ = (f c) ⁻¹' (↑W : Set ℂ) by ext z; simp [S, V]]
    exact hnull
  filter_upwards [hae] with z hz
  obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp hZ
  have hsHyp := hyperbolicComponent_of_two_omissions hoS huv
    (fun huS => hsub huS hu) (fun hvS => hsub hvS hv) hz
  have hcover := Cover.holomorphic_cover_component Cover.plane_atlas Cover.plane_atlas
    (f_universal_cover hc).1 hoV hconn hVS (mem_univ z) hz
  rw [univ_inter] at hcover
  have hpull := hyperbolicDensity_pullback_cover hoV hsHyp
    (by rwa [hconn.2.connectedComponentIn hz])
  exact (hyperbolicDensity_mono hsub hsHyp (hyperbolic_punctured hZ (hsub hz))).trans hpull.ge

theorem puncture_density_comparison : puncture_density_comparison_type := by
  classical
  intro c hc Z hZ hz hmap
  dsimp only
  let W : Finset ℂ := insert 0 Z
  let U : Set ℂ := (↑Z)ᶜ
  let V : Set ℂ := (↑W)ᶜ
  have hZW : Z ⊆ W := Finset.subset_insert _ _
  have hW := hZ.trans (Finset.card_le_card hZW)
  have hVU : V ⊆ U := fun _ hy hx => hy (hZW hx)
  have hmono (z : ℂ) (h : z ∈ V) : hyperbolicDensity U z ≤ hyperbolicDensity V z :=
    hyperbolicDensity_mono hVU (hyperbolic_punctured hW h) (hyperbolic_punctured hZ (hVU h))
  have hsquare : hyperbolicAreaDensity U ≤ᵐ[planeArea] hyperbolicAreaDensity V := by
    filter_upwards [ae_mem_punctured W] with z h
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀
      (hyperbolicDensity_pos (hyperbolic_punctured hZ (hVU h))).le (hmono z h) 2)
  refine ⟨density_except_preimage hc Z hZ hmap, hmono, ?_⟩
  change (∫⁻ z, (hyperbolicAreaDensity V z - hyperbolicAreaDensity U z) ∂planeArea) = _
  rw [lintegral_sub (density_punctured_measurable hZ) (total_punctured_area_ne_top hZ) hsquare]
  have harea := puncturedPlane_area_insert Z 0 hZ hz
  change (∫⁻ z in V, hyperbolicAreaDensity V z ∂planeArea) =
    (∫⁻ z in U, hyperbolicAreaDensity U z ∂planeArea) + _ at harea
  rw [show V = (↑W : Set ℂ)ᶜ from rfl, show U = (↑Z : Set ℂ)ᶜ from rfl,
    punctured_restrict W, punctured_restrict Z] at harea
  rw [harea]
  exact ENNReal.add_sub_cancel_left (total_punctured_area_ne_top hZ)

private theorem measurable_image_exp {c : ℂ} (hc : c ≠ 0) {Y : Set ℂ}
    (hY : MeasurableSet Y) : MeasurableSet (f c '' Y) := by
  refine measurable_image univ (f c) isOpen_univ
    (fun z _ => (hasDerivAt_f c z).continuousAt.continuousWithinAt) ?_ Y (subset_univ _) hY
  intro z _
  have hs : HasStrictDerivAt (f c) (f c z) z := (Complex.hasStrictDerivAt_exp z).const_mul c
  obtain ⟨V, hV, hVo, hzV⟩ := mem_nhds_iff.mp (hs.eventually_left_inverse (f_ne_zero hc z))
  refine ⟨V, hVo, hzV, subset_univ _, ?_⟩
  intro a ha b hb hab
  exact (hV ha).symm.trans ((congrArg _ hab).trans (hV hb))

theorem puncture_area_defect_bound : puncture_area_defect_bound_type := by
  classical
  intro c hc Z hZ hz hmap Y hY hYmap hYinj
  let U : Set ℂ := (↑Z)ᶜ
  let W : Finset ℂ := insert 0 Z
  let V : Set ℂ := (↑W)ᶜ
  let a := hyperbolicAreaDensity U
  let b := hyperbolicAreaDensity V
  let F := f c '' Y
  have hF : MeasurableSet F := measurable_image_exp hc hY
  have hsub : F ⊆ Y := hYmap.image_subset
  obtain ⟨hpull, hmono, harea⟩ := puncture_density_comparison hc Z hZ hz hmap
  have hnonneg : ∀ z, 0 ≤ hyperbolicDensity U z := fun _ => div_nonneg (by norm_num) (norm_nonneg _)
  have hfirst : (∫⁻ z in Y, a z ∂planeArea) ≤ ∫⁻ z in F, b z ∂planeArea := by
    rw [conformal_change univ Y (f c) ⟨isOpen_univ, fun z _ => (hasDerivAt_f c z).differentiableAt⟩
      (subset_univ _) hY.nullMeasurableSet hYinj b]
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_of_ae hpull] with z H
    change ENNReal.ofReal (hyperbolicDensity U z ^ 2) ≤
      ENNReal.ofReal (‖deriv (f c) z‖ ^ 2) * ENNReal.ofReal (hyperbolicDensity V (f c z) ^ 2)
    rw [← ENNReal.ofReal_mul (sq_nonneg _), ← mul_pow, mul_comm ‖deriv (f c) z‖]
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (hnonneg z) H 2)
  have hsecond : (∫⁻ z in F, b z ∂planeArea) ≤
      (∫⁻ z in F, a z ∂planeArea) + ENNReal.ofReal (2 * Real.pi) := by
    calc
      _ = ∫⁻ z in F, a z + (b z - a z) ∂planeArea := by
        apply lintegral_congr_ae
        filter_upwards [ae_restrict_of_ae (ae_mem_punctured W)] with z h
        exact (add_tsub_cancel_of_le
          (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (hnonneg z) (hmono z h) 2))).symm
      _ = (∫⁻ z in F, a z ∂planeArea) + ∫⁻ z in F, (b z - a z) ∂planeArea :=
        lintegral_add_left (density_punctured_measurable hZ) _
      _ ≤ _ := by
        rw [← harea]
        exact add_le_add_right (lintegral_mono' Measure.restrict_le_self le_rfl) _
  have hsplit := lintegral_inter_add_sdiff a Y hF (μ := planeArea)
  rw [inter_eq_right.mpr hsub] at hsplit
  have hfinite : (∫⁻ z in F, a z ∂planeArea) ≠ ∞ :=
    ne_top_of_le_ne_top (total_punctured_area_ne_top hZ)
      (lintegral_mono' Measure.restrict_le_self le_rfl)
  exact (ENNReal.add_le_add_iff_left hfinite).mp (hsplit.trans_le (hfirst.trans hsecond))

theorem dense_punctures_density_tendsto : dense_punctures_density_tendsto_type := by
  intro Z hZ _ hd z hz
  let K := Metric.closedBall (1 / 2 : ℂ) (1 / 4)
  have hK : IsCompact K := isCompact_closedBall _ _
  have hKV : K ⊆ ({0, 1} : Set ℂ)ᶜ := by
    intro w hw
    simp only [mem_compl_iff, mem_insert_iff, mem_singleton_iff]
    rintro (rfl | rfl)
    · have h : ‖(0 : ℂ) - 1 / 2‖ ≤ (1 / 4 : ℝ) := by simpa only [dist_eq_norm] using Metric.mem_closedBall.mp hw
      rw [← Complex.ofReal_zero, ← Complex.ofReal_one, ← Complex.ofReal_ofNat,
        ← Complex.ofReal_div, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at h
      norm_num at h
    · have h : ‖(1 : ℂ) - 1 / 2‖ ≤ (1 / 4 : ℝ) := by simpa only [dist_eq_norm] using Metric.mem_closedBall.mp hw
      rw [← Complex.ofReal_one, ← Complex.ofReal_ofNat,
        ← Complex.ofReal_div, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at h
      norm_num at h
  obtain ⟨C, hC, hbound⟩ := hyperbolicDensity_two_omissions hK hKV
  apply tendsto_atTop.mpr
  intro M
  let r := C / (3 * (max M 0 + 1))
  have hM : 0 < max M 0 + 1 := by linarith [le_max_right M (0 : ℝ)]
  have hr : 0 < r := div_pos hC (by positivity)
  let x := z - (r : ℂ)
  let y := z + (r : ℂ)
  obtain ⟨u, hu, huclose⟩ := Metric.mem_closure_iff.mp (hd x) (r / 4) (by positivity)
  obtain ⟨v, hv, hvclose⟩ := Metric.mem_closure_iff.mp (hd y) (r / 4) (by positivity)
  obtain ⟨i, hi⟩ := mem_iUnion.mp hu
  obtain ⟨j, hj⟩ := mem_iUnion.mp hv
  have hxz : dist x z = r := by
    rw [dist_eq_norm, show x - z = -(r : ℂ) by dsimp [x]; ring]
    simp [hr.le]
  have hyz : dist y z = r := by
    rw [dist_eq_norm, show y - z = (r : ℂ) by dsimp [y]; ring]
    simp [hr.le]
  have hyx : dist y x = 2 * r := by
    rw [dist_eq_norm, show y - x = ((2 * r : ℝ) : ℂ) by push_cast; dsimp [x, y]; ring,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have huvlo : r ≤ ‖v - u‖ := by
    rw [← dist_eq_norm]
    linarith [dist_triangle4 y v u x, dist_comm u x]
  have huvhi : ‖v - u‖ ≤ 3 * r := by
    rw [← dist_eq_norm]
    linarith [dist_triangle4 v y x u, dist_comm v y]
  have hden : 0 < ‖v - u‖ := hr.trans_le huvlo
  have huv : u ≠ v := by intro e; simp [e] at hden
  have hnorm : (z - u) / (v - u) ∈ K := by
    have hsub : (z - u) / (v - u) - 1 / 2 = ((x - u) + (y - v)) / (2 * (v - u)) := by
      dsimp [x, y]
      field_simp [sub_ne_zero.mpr huv.symm]
      ring
    apply Metric.mem_closedBall.mpr
    rw [dist_eq_norm, hsub, norm_div, norm_mul, Complex.norm_ofNat,
      div_le_iff₀ (by positivity)]
    have ht := norm_add_le (x - u) (y - v)
    rw [dist_eq_norm] at huclose hvclose
    linarith
  refine eventually_atTop.mpr ⟨max i j, fun n hn => ?_⟩
  have huZ : u ∈ Z n := hZ ((le_max_left _ _).trans hn) hi
  have hvZ : v ∈ Z n := hZ ((le_max_right _ _).trans hn) hj
  have hzZ : z ∈ (↑(Z n) : Set ℂ)ᶜ := fun h => hz (mem_iUnion.mpr ⟨n, h⟩)
  calc
    M ≤ max M 0 + 1 := by linarith [le_max_left M (0 : ℝ)]
    _ = C / (3 * r) := by dsimp [r]; field_simp [hC.ne', hM.ne']
    _ ≤ C / ‖v - u‖ := div_le_div_of_nonneg_left hC.le hden huvhi
    _ ≤ hyperbolicDensity (↑(Z n) : Set ℂ)ᶜ z :=
      hbound (open_punctured _) huv (by simpa) (by simpa) hzZ hnorm

theorem injective_forward_invariant_diff_null : injective_forward_invariant_diff_null_type := by
  intro c hc hJ Y hY hmap hinj
  obtain ⟨Z, hZ, hfin, hd⟩ := dense_forward_invariant_punctures hc hJ
  let D := Y \ f c '' Y
  change planeArea D = 0
  let μ := planeArea.restrict D
  let a := fun n => hyperbolicAreaDensity (↑(Z n) : Set ℂ)ᶜ
  let C := ENNReal.ofReal (2 * Real.pi)
  have hbound (n : ℕ) : (∫⁻ z, a n z ∂μ) ≤ C :=
    puncture_area_defect_bound hc (Z n) (hfin n).1 (hfin n).2.1 (hfin n).2.2 Y hY hmap hinj
  have hcount : (⋃ n, (↑(Z n) : Set ℂ)).Countable :=
    countable_iUnion fun n => (Z n).finite_toSet.countable
  have hae : ∀ᵐ z ∂μ, z ∉ ⋃ n, (↑(Z n) : Set ℂ) := by
    apply ae_restrict_of_ae
    rw [ae_iff]
    change planeArea {z | ¬ z ∉ ⋃ n, (↑(Z n) : Set ℂ)} = 0
    simpa only [not_not, ofPred_mem_eq] using hcount.measure_zero planeArea
  have htop : ∀ᵐ z ∂μ, liminf (fun n => a n z) atTop = ∞ := by
    filter_upwards [hae] with z hz
    have ht := dense_punctures_density_tendsto Z hZ (fun n => (hfin n).1) hd z hz
    apply top_unique
    apply (le_liminf_iff).mpr
    intro b hb
    let t := max b.toReal 1 + 1
    have ht0 : 0 ≤ t := by dsimp [t]; linarith [le_max_right b.toReal (1 : ℝ)]
    have hbt : b.toReal < t ^ 2 := by
      dsimp [t]
      nlinarith [le_max_left b.toReal (1 : ℝ), le_max_right b.toReal (1 : ℝ),
        sq_nonneg (max b.toReal 1)]
    filter_upwards [(tendsto_atTop.mp ht) t] with n hn
    change b < ENNReal.ofReal (hyperbolicDensity (↑(Z n) : Set ℂ)ᶜ z ^ 2)
    rw [← ENNReal.ofReal_toReal hb.ne]
    have hlt := hbt.trans_le (pow_le_pow_left₀ ht0 hn 2)
    exact (ENNReal.ofReal_lt_ofReal_iff (ENNReal.toReal_nonneg.trans_lt hlt)).mpr hlt
  have hfatou := lintegral_liminf_le (μ := μ) (u := atTop)
    (fun n => density_punctured_measurable (hfin n).1 : ∀ n, Measurable (a n))
  have htopBound : (∫⁻ _ : ℂ, (∞ : ℝ≥0∞) ∂μ) ≤ C := calc
    _ = ∫⁻ z, liminf (fun n => a n z) atTop ∂μ := lintegral_congr_ae (htop.mono fun _ h => h.symm)
    _ ≤ _ := hfatou
    _ ≤ C := liminf_le_of_frequently_le' (Eventually.of_forall hbound).frequently
  rw [lintegral_const, Measure.restrict_apply_univ] at htopBound
  by_contra hn
  rw [ENNReal.top_mul hn] at htopBound
  exact ENNReal.ofReal_ne_top (top_le_iff.mp htopBound)

end YeChenExp
