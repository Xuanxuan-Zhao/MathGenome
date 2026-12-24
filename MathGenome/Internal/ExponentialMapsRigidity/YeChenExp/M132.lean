import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.M132
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MHorizontalLimit
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MHorizontalLift
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace YeChenExp

open Specs.YeChenExp.M132
open Specs.YeChenExp.MHorizontalLift (endpoint stretchJacobian)

open Specs.YeChenExp.M131
open Specs.YeChenExp.MHorizontal.HorizontalChart (B)
open Specs.YeChenExp.Limits (FreeUltrafilter freeFilter)
open private chart_deriv_ne_zero from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.M131
open private leftHalfPlane_isDomain horizontalChartDomain_real horizontalChartDomain_mono
  uniformDiskError_const horizontal_iterate_eq horizontalAffine
  limit_horizontal_pullback_affine deriv_tendsto_of_compactConvergesOn from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MHorizontalLimit

private theorem charts_exhaust_halfPlane {S : ℕ → ℝ≥0∞}
    (hS : Tendsto S atTop (𝓝 ∞)) {K : Set ℂ} (hK : IsCompact K)
    (hKH : K ⊆ leftHalfPlane) :
    ∀ᶠ n in atTop, K ⊆ horizontalChartDomain (S n) := by
  let q (z : ℂ) := (z.re ^ 2 + z.im ^ 2 + 1) / (-2 * z.re)
  have hq : ContinuousOn q K := by
    apply ContinuousOn.div (by fun_prop) (by fun_prop)
    intro z hz
    have : z.re < 0 := hKH hz
    linarith
  obtain ⟨C, hC⟩ := hK.bddAbove_image hq
  have hg := Real.tendsto_exp_atTop.atTop_div_const (by norm_num : (0 : ℝ) < 2)
  obtain ⟨s, hs, hCs⟩ :=
    ((eventually_ge_atTop (0 : ℝ)).and (hg.eventually_gt_atTop C)).exists
  have hsub : K ⊆ horizontalChartDomain (ENNReal.ofReal s) := by
    rw [horizontalChartDomain_real s hs]
    intro z hz
    have hz' : z.re < 0 := hKH hz
    have hlt : q z < Real.cosh s := by
      have hzC := hC (mem_image_of_mem q hz)
      rw [Real.cosh_eq]
      linarith [Real.exp_pos (-s)]
    have hmul := (div_lt_iff₀ (by linarith : 0 < -2 * z.re)).mp hlt
    rw [Metric.mem_ball, Complex.dist_eq,
      ← sq_lt_sq₀ (norm_nonneg _) (Real.sinh_nonneg_iff.mpr hs),
      Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, sub_zero]
    nlinarith [Real.cosh_sq_sub_sinh_sq s]
  filter_upwards [hS.eventually (lt_mem_nhds ENNReal.ofReal_lt_top)] with n hn
  exact hsub.trans (horizontalChartDomain_mono hn.le)

private theorem stretch_returns_to_zero {c : Specs.YeChenExp.Exp.Parameter} {x : ℂ}
    (A : ℕ → HorizontalChart c x)
    (hh : Tendsto (fun n => (A n).h) atTop atBot)
    (hB : Tendsto (fun n => B (A n)) atTop atTop)
    (hS : Tendsto (fun n => (A n).S) atTop (𝓝 ∞)) :
    TendstoLocallyUniformlyOn (fun n => (f c)^[(A n).k + 1] ∘ (A n).P)
      (fun _ => 0) atTop leftHalfPlane := by
  apply (tendstoLocallyUniformlyOn_iff_forall_isCompact leftHalfPlane_isDomain.2.1).mpr
  intro K hKH hK
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  have hsmall : Tendsto (fun n => ‖(c : ℂ)‖ * Real.exp (A n).h) atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_atBot.comp hh).const_mul ‖(c : ℂ)‖
  filter_upwards [charts_exhaust_halfPlane hS hK hKH, hB.eventually_ge_atTop 0,
    hsmall.eventually (gt_mem_nhds hε)] with n hKn hb hεn z hz
  have hre : (horizontalAffine (A n) z).re ≤ (A n).h := by
    have hz' : z.re < 0 := hKH hz
    simpa [horizontalAffine, Complex.mul_re] using mul_nonpos_of_nonneg_of_nonpos hb hz'.le
  rw [horizontal_iterate_eq (A n) (hKn hz)]
  simp only [dist_zero_left, Function.comp_apply, f, norm_mul, Complex.norm_exp]
  exact (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hre) (norm_nonneg _)).trans_lt hεn

theorem horizontal_stretch_limits : horizontal_stretch_limits_type := by
  intro c R μ E P h x N hN
  let A := fun n => P n x
  let O := fun n => horizontalChartDomain (A n).S
  let I := fun n => (A n).P
  let a : ℕ → ℂ := fun _ => -1
  let m := fun n => (A n).k + 1
  let z : ℂ := -(N : ℂ)
  have hx : (x : ℂ) ∈ Specs.YeChenExp.Julia.J c := (h.subset x.property).1
  have ha : (-1 : ℂ) ∈ leftHalfPlane := by change (-1 : ℂ).re < 0; norm_num
  have hz : z ∈ leftHalfPlane := by
    change (-(N : ℂ)).re < 0
    simpa using (show -N < 0 by linarith)
  have hmark (n : ℕ) : I n (-1) = x := (A n).mark
  have hO (K : Set ℂ) (hc : IsCompact K) (hs : K ⊆ leftHalfPlane) :
      ∀ᶠ n in atTop, K ⊆ O n := charts_exhaust_halfPlane (h.radius x) hc hs
  have hret := stretch_returns_to_zero A (h.height x) (h.depth x) (h.radius x)
  have hdata (l : Filter ℕ) (hl : l ≤ atTop) :
      ChartPullbackData l c O leftHalfPlane I a (-1) m μ := by
    refine ⟨c.property, leftHalfPlane_isDomain, ha, fun K hc hs => hl (hO K hc hs),
      Eventually.of_forall (fun n => (A n).univalent), tendsto_const_nhds,
      Eventually.of_forall (fun n => ?_), ⟨‖(x : ℂ)‖, Eventually.of_forall (fun n => ?_)⟩,
      ⟨leftHalfPlane, leftHalfPlane_isDomain.2.1, ha, Or.inl (fun t ht w hw => by
        obtain ⟨u, hu, htu⟩ := hret t ht w hw
        exact ⟨u, hu, hl htu⟩)⟩,
      h.invariant.1.1, fun n => ?_, ?_⟩
    · simpa only [a, hmark] using hx
    · simp only [a, hmark, le_refl]
    · simpa only [a, hmark] using h.unit x
    · simpa only [a, hmark] using uniformDiskError_const (h.lebesguePoint x)
  have hAlong (u : Ultrafilter ℕ) (hu : (u : Filter ℕ) ≤ atTop) :
      Tendsto (fun n => I n z) u (𝓝 (x : ℂ)) ∧
      Tendsto (fun n => deriv (I n) z / deriv (I n) (-1)) u (𝓝 1) := by
    let l : Filter ℕ := u
    let U : FreeUltrafilter := ⟨u, hu⟩
    let : l.NeBot := u.neBot
    have hd := hdata l hu
    obtain ⟨Q, ω, hQ, _, hfield⟩ :=
      lebesgue_chart_pullback_ultralimit U c O leftHalfPlane I a (-1) m μ hd
    obtain ⟨b, e, hAffine⟩ := limit_horizontal_pullback_affine A h.invariant.2 (h.depth x) hu hfield
    have hderiv (w : ℂ) (hw : w ∈ leftHalfPlane) : deriv Q w = b := by
      rw [(hAffine.eventuallyEq_of_mem (leftHalfPlane_isDomain.2.1.mem_nhds hw)).deriv_eq]
      simp
    have hb : b = 1 := (hderiv (-1) ha).symm.trans hfield.2.2.1
    have hsmall := (lebesgue_chart_pullback l c O leftHalfPlane I a (-1) m μ hd).1
    have hval : Tendsto (fun n => normalizedChart I a n z) l (𝓝 (Q z)) :=
      (hQ isCompact_singleton (singleton_subset_iff.mpr hz)).2.tendsto_at (mem_singleton z)
    have hmarks (w : ℂ) (hw : w ∈ leftHalfPlane) : ∀ᶠ n in l, w ∈ O n :=
      hu ((hO {w} isCompact_singleton (singleton_subset_iff.mpr hw)).mono
        fun _ hn => hn (mem_singleton w))
    have hnzero : ∀ᶠ n in l, chartScale I a n ≠ 0 := by
      filter_upwards [hmarks (-1) ha] with n hn
      exact chart_deriv_ne_zero (A n).univalent hn
    constructor
    · have ht : Tendsto (fun n => normalizedChart I a n z * chartScale I a n + (x : ℂ))
          l (𝓝 (x : ℂ)) := by simpa using (hval.mul hsmall).add_const (x : ℂ)
      apply ht.congr'
      filter_upwards [hnzero] with n hn
      simp [normalizedChart, a, hmark, div_mul_cancel₀ _ hn]
    · have hnorm : ∀ᶠ n in l, D12Complex.HolomorphicOn (O n) (normalizedChart I a n) :=
        Eventually.of_forall fun n =>
          ⟨(A n).univalent.1.1, fun w hw =>
            (((A n).univalent.1.2 w hw).sub_const _).div_const _⟩
      have ht := deriv_tendsto_of_compactConvergesOn hz hnorm hQ
      rw [hderiv z hz, hb] at ht
      apply ht.congr'
      filter_upwards [hmarks z hz] with n hn
      exact ((((A n).univalent.1.2 z hn).hasDerivAt.sub_const _).div_const _).deriv
  exact ⟨(tendsto_iff_ultrafilter _ _ _).2 (fun u hu => (hAlong u hu).1),
    (tendsto_iff_ultrafilter _ _ _).2 (fun u hu => (hAlong u hu).2)⟩

private def stretchData {c : Specs.YeChenExp.Exp.Parameter} {E : Set ℂ}
    {P : Charts c E} {N : ℝ} {K : ℕ} {A : ℕ → Set ℂ}
    (s : StretchHypotheses P N K A) (n : ℕ) : MHorizontalLift.StretchData c N where
  one_lt := s.one_lt
  A := A n
  measurable_A := s.measurable_A n
  chart x := P n ⟨x, s.subset n x.property⟩
  radius := s.radius n
  countable_labels := (s.countable_labels n).mono (by
    rintro _ ⟨x, rfl⟩
    exact ⟨⟨x, s.subset n x.property⟩, rfl⟩)
  measurable_fiber l := by
    convert (s.measurable_A n).inter (s.measurable_fiber n l) using 1
    ext x
    constructor
    · rintro ⟨hx, hl⟩
      exact ⟨hx, s.subset n hx, hl⟩
    · rintro ⟨hx, _, hl⟩
      exact ⟨hx, hl⟩

private theorem disk_area_bound (r : ℝ) :
    planeArea (disk 0 r) ≤ ENNReal.ofReal (Real.pi * r ^ 2) := by
  change volume (Metric.ball (0 : ℂ) r) ≤ _
  rw [Complex.volume_ball, ENNReal.ofReal_mul Real.pi_pos.le, mul_comm]
  by_cases hr : 0 ≤ r
  · rw [ENNReal.ofReal_pow hr, ← NNReal.coe_real_pi, ENNReal.ofReal_coe_nnreal]
  · simp [ENNReal.ofReal_eq_zero.mpr (le_of_not_ge hr)]

theorem horizontal_stretch_area : horizontal_stretch_area_type := by
  intro c R μ E P h N K A s
  classical
  let D := disk 0 (R + 1)
  let d (n : ℕ) := stretchData s n
  let weight : ℂ → ℝ≥0∞ := D.indicator (fun _ => 1)
  let J (n : ℕ) (x : ℂ) := ENNReal.ofReal (stretchJacobian (d n) x)
  let F (n : ℕ) : ℂ → ℝ≥0∞ :=
    (A n).indicator (fun x => J n x * weight (endpoint (d n) x))
  have hD : IsOpen D := Metric.isOpen_ball
  have hweight : Measurable weight := measurable_const.indicator hD.measurableSet
  have hF (n : ℕ) : AEMeasurable (F n) planeArea := by
    obtain ⟨he, hj⟩ := MHorizontalLift.aemeasurable_stretch (d n)
    exact ((ENNReal.continuous_ofReal.measurable.comp_aemeasurable hj).mul
      (hweight.comp_aemeasurable he)).indicator₀ (s.measurable_A n)
  have hbound (n : ℕ) : (∫⁻ x, F n x ∂planeArea) ≤ (K : ℝ≥0∞) * planeArea D := by
    dsimp only [F]
    rw [lintegral_indicator₀ (s.measurable_A n)]
    apply MHorizontalLift.area_bound (d n) D K hD.measurableSet
    intro y _
    refine (encard_le_encard ?_).trans (s.multiplicity n y)
    rintro x ⟨hx, he⟩
    rw [endpoint, dite_eq_left hx] at he
    exact ⟨hx, he⟩
  have hpoint : ∀ᵐ x ∂planeArea,
      E.indicator (fun _ : ℂ => ENNReal.ofReal N) x ≤ liminf (fun n => F n x) atTop := by
    filter_upwards [ae_imp_of_ae_restrict s.eventually_mem] with x hx
    by_cases hxE : x ∈ E
    · have hxD : x ∈ D := Metric.ball_subset_ball (by linarith) (h.subset hxE).2
      obtain ⟨he, hj⟩ := horizontal_stretch_limits c R μ E P h ⟨x, hxE⟩ N s.one_lt
      have hJ := ENNReal.tendsto_ofReal ((hj.norm.pow 2).const_mul N)
      have hlimit : Tendsto (fun n => F n x) atTop (𝓝 (ENNReal.ofReal N)) := by
        have hJ' : Tendsto (fun n : ℕ =>
            ENNReal.ofReal (N * ‖deriv (P n ⟨x, hxE⟩).P (-(N : ℂ)) /
              deriv (P n ⟨x, hxE⟩).P (-1)‖ ^ 2)) atTop (𝓝 (ENNReal.ofReal N)) := by
          simpa only [norm_one, one_pow, mul_one] using hJ
        apply hJ'.congr'
        filter_upwards [hx hxE, he.eventually (hD.mem_nhds hxD)] with n hn hend
        change (P n ⟨x, hxE⟩).P (-(N : ℂ)) ∈ D at hend
        change ENNReal.ofReal _ =
          (A n).indicator (fun x => J n x * weight (endpoint (d n) x)) x
        rw [indicator_of_mem hn]
        have hdn : x ∈ (d n).A := hn
        simp only [J, weight, stretchJacobian, endpoint, dite_eq_left hdn]
        change ENNReal.ofReal _ = ENNReal.ofReal _ *
          D.indicator (fun _ => 1) ((P n ⟨x, hxE⟩).P (-(N : ℂ)))
        rw [indicator_of_mem hend, mul_one]
        rfl
      rw [indicator_of_mem hxE, hlimit.liminf_eq]
    · rw [indicator_of_notMem hxE]
      exact zero_le
  calc
    ENNReal.ofReal N * planeArea E =
        ∫⁻ x, E.indicator (fun _ : ℂ => ENNReal.ofReal N) x ∂planeArea := by
      rw [lintegral_indicator₀ h.measurableSet, lintegral_const, Measure.restrict_apply_univ]
    _ ≤ ∫⁻ x, liminf (fun n => F n x) atTop ∂planeArea := lintegral_mono_ae hpoint
    _ ≤ liminf (fun n => ∫⁻ x, F n x ∂planeArea) atTop := lintegral_liminf_le' hF
    _ ≤ (K : ℝ≥0∞) * planeArea D :=
      liminf_le_of_frequently_le' (Frequently.of_forall hbound)
    _ ≤ _ := by gcongr; exact disk_area_bound (R + 1)

theorem horizontal_stretch_null : horizontal_stretch_null_type := by
  intro c R μ E K h
  by_contra hn
  let C := (K : ℝ≥0∞) * ENNReal.ofReal (Real.pi * (R + 1) ^ 2)
  have hC : C ≠ ∞ := ENNReal.mul_ne_top (by simp) ENNReal.ofReal_ne_top
  have hq : C / planeArea E ≠ ∞ := ENNReal.div_ne_top hC hn
  obtain ⟨N, hN, P, A, hp, hs⟩ := h (C / planeArea E).toReal
  have hlt : C / planeArea E < ENNReal.ofReal N := by
    rw [← ENNReal.ofReal_toReal hq]
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg ENNReal.toReal_nonneg).2 hN
  have hgt := (ENNReal.div_lt_iff (Or.inl hn) (Or.inr hC)).mp hlt
  exact hgt.not_ge (horizontal_stretch_area c R μ E P hp N K A hs)

end YeChenExp
