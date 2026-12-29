import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ02.LevinsonOperator
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN01.C03_09
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.Complex.Basic

noncomputable section
open Set Filter MeasureTheory Topology
namespace FourVolumes.EQ02.Levinson
variable {n : ℕ} {a C T : ℝ} {L : Fin n → ℝ → ℂ}
  {R : ℝ → ((Fin n → ℂ) →L[ℂ] (Fin n → ℂ))} {k : Fin n} {S : Set (Fin n)}

theorem weight_bound (hL : ∀ i, ContinuousOn (L i) (Ici a))
    (hs : Separation L k a C S) (j : Fin n) {t u : ℝ} (ht : a ≤ t) (hu : a ≤ u) :
    ‖weight L k S j t u‖ ≤ Real.exp C := by
  have hi : IntervalIntegrable (fun x => L j x - L k x) volume u t :=
    ContinuousOn.intervalIntegrable (((hL j).sub (hL k)).mono (fun _ hx =>
      show a ≤ _ from le_trans (le_min hu ht) hx.1))
  have he : ‖kernel L k j t u‖ = Real.exp (∫ x in u..t, (L j x - L k x).re) := by
    rw [kernel, Complex.norm_exp]
    exact congrArg Real.exp (intervalIntegral.intervalIntegral_re hi).symm
  unfold weight
  split
  next hj =>
    split
    next h => rw [he, Real.exp_le_exp]; exact ((hs j).1 hj).2 u t hu h
    next => rw [norm_zero]; exact (Real.exp_pos _).le
  next hj =>
    split
    next h =>
      rw [norm_neg, he, Real.exp_le_exp, intervalIntegral.integral_symm]
      exact neg_le.mp ((hs j).2 hj t u ht h)
    next => rw [norm_zero]; exact (Real.exp_pos _).le

private theorem kernel_cont (hL : ∀ i, ContinuousOn (L i) (Ici a))
    (hT : a ≤ T) (k j : Fin n) :
    Continuous (fun p : Ici T × Ici T => kernel L k j p.1 p.2) := by
  let f := fun x => L j (max a x) - L k (max a x)
  have hf : Continuous f := ((hL j).sub (hL k)).comp_continuous
    (continuous_const.max continuous_id) (fun x => le_max_left a x)
  have hc := intervalIntegral.continuous_primitive (μ := volume) hf.intervalIntegrable a
  have H := ((hc.comp (continuous_subtype_val.comp (continuous_fst
    (X := Ici T) (Y := Ici T)))).sub
    (hc.comp (continuous_subtype_val.comp continuous_snd))).cexp
  apply H.congr
  intro p
  change Complex.exp ((∫ x in a..↑p.1, f x) - ∫ x in a..↑p.2, f x) = _
  rw [intervalIntegral.integral_interval_sub_left (hf.intervalIntegrable _ _)
    (hf.intervalIntegrable _ _)]
  apply congrArg Complex.exp
  apply intervalIntegral.integral_congr
  intro x hx
  have hx' : a ≤ x := le_trans (hT.trans (le_min p.2.property p.1.property)) hx.1
  simp [f, max_eq_right hx']

private theorem weight_cont (hL : ∀ i, ContinuousOn (L i) (Ici a))
    (hT : a ≤ T) (k j : Fin n) (S : Set (Fin n)) (t u : Ici T) (hne : u.val ≠ t.val) :
    ContinuousAt (fun s : Ici T => weight L k S j s u) t := by
  have hc : ContinuousAt (fun s : Ici T => kernel L k j s u) t :=
    ((kernel_cont hL hT k j).comp (continuous_id.prodMk (continuous_const (y := u)))).continuousAt
  rcases lt_or_gt_of_ne hne with h|h
  · have he := continuous_subtype_val.continuousAt.eventually (lt_mem_nhds h)
    by_cases hj : j ∈ S
    · apply hc.congr
      filter_upwards [he] with s hs
      simp [weight, hj, hs.le]
    · apply (continuousAt_const (y := (0 : ℂ))).congr
      filter_upwards [he] with s hs
      simp [weight, hj, hs.not_ge]
  · have he := continuous_subtype_val.continuousAt.eventually (gt_mem_nhds h)
    by_cases hj : j ∈ S
    · apply (continuousAt_const (y := (0 : ℂ))).congr
      filter_upwards [he] with s hs
      simp [weight, hj, hs.not_ge]
    · apply hc.neg.congr
      filter_upwards [he] with s hs
      simp [weight, hj, hs.le]

private def integrand (L : Fin n → ℝ → ℂ) (R : ℝ → ((Fin n → ℂ) →L[ℂ] (Fin n → ℂ)))
    (k : Fin n) (S : Set (Fin n)) (z : Column n T) (j : Fin n) (t : Ici T) (u : ℝ) :=
  weight L k S j t u * (R u (value z u)) j

private theorem meas (hL : ∀ i, ContinuousOn (L i) (Ici a))
    (hT : a ≤ T) (hR : IntegrableOn R (Ici T)) (k : Fin n) (S : Set (Fin n))
    (z : Column n T) (j : Fin n) (t : Ici T) :
    AEStronglyMeasurable (integrand L R k S z j t) (volume.restrict (Ici T)) := by
  have hc : ContinuousOn (kernel L k j t) (Ici T) :=
    continuousOn_iff_continuous_domRestrict.mpr
      ((kernel_cont hL hT k j).comp (continuous_const.prodMk continuous_id))
  have hw : AEStronglyMeasurable (weight L k S j t) (volume.restrict (Ici T)) := by
    have hm := hc.aestronglyMeasurable (μ := volume) measurableSet_Ici
    by_cases hj : j ∈ S
    · rw [show weight L k S j t = (Iic t.val).indicator (kernel L k j t) by
        ext u; simp [weight, hj, Set.indicator]]
      exact hm.indicator measurableSet_Iic
    · rw [show weight L k S j t = (Ici t.val).indicator (-kernel L k j t) by
        ext u; simp [weight, hj, Set.indicator]]
      exact hm.neg.indicator measurableSet_Ici
  have hz : Continuous (value z) :=
    z.continuous.comp ((continuous_const.max continuous_id).subtype_mk (fun u => le_max_left T u))
  have ev : Continuous (fun p : ((Fin n → ℂ) →L[ℂ] (Fin n → ℂ)) × (Fin n → ℂ) =>
      p.1 p.2 j) := (continuous_apply j).comp (continuous_fst.clm_apply continuous_snd)
  exact hw.mul (ev.comp_aestronglyMeasurable (hR.aestronglyMeasurable.prodMk
    hz.aestronglyMeasurable))

private theorem bounds (hL : ∀ i, ContinuousOn (L i) (Ici a))
    (hT : a ≤ T) (hR : IntegrableOn R (Ici T)) (hs : Separation L k a C S)
    (z : Column n T) (j : Fin n) :
    Continuous (fun t => ∫ u in Ici T, integrand L R k S z j t u) ∧
    ∀ t, IntegrableOn (integrand L R k S z j t) (Ici T) ∧
      ‖∫ u in Ici T, integrand L R k S z j t u‖ ≤ rate R C T * ‖z‖ := by
  let b := fun u => Real.exp C * ‖R u‖ * ‖z‖
  have hb : Integrable b (volume.restrict (Ici T)) :=
    (hR.norm.const_mul _).mul_const _
  have hd : ∀ t, ∀ᵐ u ∂volume.restrict (Ici T),
      ‖integrand L R k S z j t u‖ ≤ b u := by
    intro t
    filter_upwards [ae_restrict_mem measurableSet_Ici] with u hu
    rw [integrand, norm_mul]
    have hv : ‖value z u‖ ≤ ‖z‖ := z.norm_coe_le_norm _
    dsimp [b]
    rw [mul_assoc]
    exact mul_le_mul (weight_bound hL hs j (hT.trans t.property) (hT.trans hu))
      ((norm_le_pi_norm _ j).trans (((R u).le_opNorm _).trans
        (mul_le_mul_of_nonneg_left hv (norm_nonneg _)))) (norm_nonneg _) (Real.exp_pos _).le
  have hm := meas hL hT hR k S z j
  constructor
  · rw [continuous_iff_continuousAt]
    intro t
    apply continuousAt_of_dominated (Eventually.of_forall hm) (Eventually.of_forall hd) hb
    filter_upwards [ae_restrict_mem measurableSet_Ici,
      (volume.restrict (Ici T)).ae_ne t.val] with u hu hne
    exact (weight_cont hL hT k j S t ⟨u, hu⟩ hne).mul continuousAt_const
  · intro t
    refine ⟨hb.mono' (hm t) (hd t), ?_⟩
    have h := norm_integral_le_of_norm_le hb (hd t)
    dsimp [b] at h
    rw [integral_mul_const, integral_const_mul] at h
    exact h

end FourVolumes.EQ02.Levinson
open FourVolumes.EQ02.Levinson

theorem FourVolumes.EQ02.levinsonOperator
    {n : ℕ} (L : Fin n → ℝ → ℂ) (R : ℝ → ((Fin n → ℂ) →L[ℂ] (Fin n → ℂ)))
    (k : Fin n) (a C : ℝ) (S : Set (Fin n)) (_hC : 0 ≤ C)
    (hL : ∀ j, ContinuousOn (L j) (Ici a)) (hR : IntegrableOn R (Ici a))
    (hs : Separation L k a C S) :
    ∃ T : ℝ, a ≤ T ∧ rate R C T < 1 ∧
      ∃ F : Column n T → Column n T,
        (∀ z t j, F z t j = entry L R k S z t j) ∧
        (∀ z w, dist (F z) (F w) ≤ rate R C T * dist z w) ∧
        ∃ z, F z = z := by
  have hlim : Tendsto (rate R C) atTop (𝓝 0) := by
    simpa only [rate, mul_zero] using!
      (tendsto_integral_Ici_zero (μ := volume) (f := fun u => ‖R u‖)
        (show Tendsto (fun x : ℝ => x) atTop atTop from tendsto_id)).const_mul (Real.exp C)
  obtain ⟨T, hT, hq⟩ := ((eventually_ge_atTop a).and
    (hlim.eventually (gt_mem_nhds zero_lt_one))).exists
  have hq0 : 0 ≤ rate R C T :=
    mul_nonneg (Real.exp_pos _).le (integral_nonneg (fun _ => norm_nonneg _))
  have H := bounds hL hT (hR.mono_set (Ici_subset_Ici.mpr hT)) hs
  have hc : ∀ z : Column n T, Continuous (entry L R k S z) := by
    intro z
    exact continuous_pi fun j => continuous_const.add (H z j).1
  have hb : ∀ (z : Column n T) t, ‖entry L R k S z t‖ ≤ 1 + rate R C T * ‖z‖ := by
    intro z t
    apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro j
    exact (norm_add_le _ _).trans (add_le_add (by split <;> simp) ((H z j).2 t).2)
  let F := fun z : Column n T => BoundedContinuousFunction.ofNormedAddCommGroup
    (entry L R k S z) (hc z) _ (hb z)
  have hf : ∀ z w, dist (F z) (F w) ≤ rate R C T * dist z w := by
    intro z w
    rw [dist_eq_norm z w]
    have hp := mul_nonneg hq0 (norm_nonneg (z - w))
    apply (BoundedContinuousFunction.dist_le hp).mpr
    intro t
    rw [dist_eq_norm]
    apply (pi_norm_le_iff_of_nonneg hp).mpr
    intro j
    change ‖entry L R k S z t j - entry L R k S w t j‖ ≤ _
    change ‖(_ + ∫ u in Ici T, integrand L R k S z j t u) -
      (_ + ∫ u in Ici T, integrand L R k S w j t u)‖ ≤ _
    rw [add_sub_add_left_eq_sub, ← integral_sub ((H z j).2 t).1 ((H w j).2 t).1]
    have he : (fun u => integrand L R k S z j t u - integrand L R k S w j t u) =
        integrand L R k S (z - w) j t := by
      funext u
      simp [integrand, value, map_sub, mul_sub]
    rw [he]
    exact ((H (z - w) j).2 t).2
  obtain ⟨z, hz, _⟩ := FourVolumes.AN01.contractionPrinciple F _ hq0 hq hf
  exact ⟨T, hT, hq, F, fun _ _ _ => rfl, hf, z, hz⟩
