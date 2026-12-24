import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MThreeMetric
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MThreeEdges
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.PositiveComparison
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

noncomputable section

open Filter Set InnerProductSpace Laplacian
open scoped Asymptotics Topology

namespace YeChenExp

open ThreeMarkedOrbitData Specs.YeChenExp.MThreeMetric
open private eventually_edgeScale open_X open_Y third_array finite_punctures
  zero_not_X third_not_X from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MThreeEdges
open private hyperbolicComponent_of_two_omissions from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.ArrayMetric

private def logDensityRatio (U V : Set ℂ) (z : ℂ) : ℝ :=
  Real.log (hyperbolicDensity U z / hyperbolicDensity V z)

private theorem expFiber_discrete (c : Parameter) (w : ℂ) :
    IsDiscrete (f (c : ℂ) ⁻¹' {w}) := by
  by_cases hw : w = 0
  · have he : f (c : ℂ) ⁻¹' {w} = ∅ := by
      rw [hw]
      ext z
      simp [f, c.property, Complex.exp_ne_zero]
    rw [he]
    exact (finite_empty : (∅ : Set ℂ).Finite).isDiscrete
  · have he : f (c : ℂ) ⁻¹' {w} = Complex.exp ⁻¹' {w / (c : ℂ)} := by
      ext z
      simp only [mem_preimage, mem_singleton_iff, f]
      rw [eq_div_iff c.property, mul_comm]
    rw [he, isDiscrete_iff_discreteTopology]
    exact (Complex.isCoveringMapOn_exp _ (div_ne_zero hw c.property)).discreteTopology_fiber

private theorem yComplement_discrete (c : Parameter) (s : ThreeMarkedOrbitData) :
    IsDiscrete (Y c s)ᶜ := by
  rw [Y, ← preimage_compl, X, compl_compl]
  exact (finite_punctures c s).isDiscrete.preimage'
    (continuous_const.mul Complex.continuous_exp).continuousOn (expFiber_discrete c)

private theorem isolated_puncture {U : Set ℂ} (hU : IsDiscrete Uᶜ) {p : ℂ} (hp : p ∉ U) :
    ∃ R : ℝ, 0 < R ∧ {z : ℂ | 0 < ‖z - p‖ ∧ ‖z - p‖ < R} ⊆ U := by
  obtain ⟨W, hW, he⟩ := isDiscrete_iff_forall_mem_exists_isOpen.mp hU p hp
  have hpW : p ∈ W := (show p ∈ W ∩ Uᶜ from he.symm ▸ mem_singleton p).1
  obtain ⟨R, hR, hb⟩ := Metric.isOpen_iff.mp hW p hpW
  refine ⟨R, hR, ?_⟩
  intro z hz
  by_contra hzU
  have hzp : z ∈ ({p} : Set ℂ) := he ▸
    (show z ∈ W ∩ Uᶜ from ⟨hb (by simpa [Metric.mem_ball, dist_eq_norm] using hz.2), hzU⟩)
  have : z = p := mem_singleton_iff.mp hzp
  simpa [this] using hz.1

private theorem array_two_omissions {V : Set ℂ} {h α : ℝ}
    (ha : ∀ n : ℤ, (h : ℂ) + (α + 2 * Real.pi * (n : ℝ) : ℝ) * Complex.I ∉ V) :
    ∃ p ∉ V, ∃ q ∉ V, p ≠ q := by
  refine ⟨_, ha 0, _, ha 1, ?_⟩
  intro he
  have him := congrArg Complex.im he
  simp [Complex.mul_im] at him

private theorem hyperbolic_of_two {U : Set ℂ} (hU : IsOpen U)
    (homit : ∃ p ∉ U, ∃ q ∉ U, p ≠ q) :
    ∀ z ∈ U, IsHyperbolicComponent U z := by
  obtain ⟨p, hp, q, hq, hpq⟩ := homit
  exact fun z hz => hyperbolicComponent_of_two_omissions hU hpq hp hq hz

private theorem finiteCusp_of_discrete {U : Set ℂ} (hU : IsOpen U)
    (hdis : IsDiscrete Uᶜ) (homit : ∃ a ∉ U, ∃ b ∉ U, a ≠ b) {p : ℂ} (hp : p ∉ U) :
    ∃ ε c C : ℝ, 0 < ε ∧ ε < 1 ∧ 0 < c ∧ 0 < C ∧
      ∀ z : ℂ, 0 < ‖z - p‖ → ‖z - p‖ < ε →
        z ∈ U ∧
        c / (‖z - p‖ * Real.log (1 / ‖z - p‖)) ≤ hyperbolicDensity U z ∧
        hyperbolicDensity U z ≤ C / (‖z - p‖ * Real.log (1 / ‖z - p‖)) := by
  obtain ⟨a, ha, b, hb, hab⟩ := homit
  have hq : ∃ q ∉ U, p ≠ q := by
    by_cases h : p = a
    · exact ⟨b, hb, h ▸ hab⟩
    · exact ⟨a, ha, h⟩
  obtain ⟨q, hq, hpq⟩ := hq
  exact hyperbolicDensity_finite_cusp hU hpq hp hq (isolated_puncture hdis hp)

private theorem cuspFactor_pos {r : ℝ} (hr : 0 < r) (hr' : r < 1) :
    0 < r * Real.log (1 / r) :=
  mul_pos hr (Real.log_pos ((lt_div_iff₀ hr).mpr (by simpa using hr')))

private theorem logRatio_at_infinity {U V : Set ℂ} {b : ℝ}
    (hU : Uᶜ.Finite) (homit : ∃ p ∉ U, ∃ q ∉ U, p ≠ q)
    (hpU : ∀ z ∈ U, 0 < hyperbolicDensity U z)
    {m : ℝ} (hm : 0 < m)
    (hV : ∀ z ∈ V, m / (1 + |z.re - b|) ≤ hyperbolicDensity V z) :
    ∀ M : ℝ, ∃ R : ℝ, ∀ z ∈ U ∩ V, R < ‖z‖ → logDensityRatio U V z < M := by
  obtain ⟨R₀, c, C, hR₀, _, hC, hcusp⟩ := hyperbolicDensity_infinite_cusp hU homit
  rw [compl_compl] at hcusp
  intro M
  let K : ℝ := 2 + |b|
  refine ⟨max R₀ (Real.exp (C * K / (m * Real.exp M))), ?_⟩
  intro z hz hR
  have hzR := (le_max_left _ _).trans_lt hR
  have hz1 : 1 < ‖z‖ := hR₀.trans hzR
  have hlog := Real.log_pos hz1
  have hd : 0 < 1 + |z.re - b| := by positivity
  have hpV := (div_pos hm hd).trans_le (hV z hz.2)
  have hK : 1 + |z.re - b| ≤ K * ‖z‖ := by
    have habs := (abs_sub z.re b).trans (add_le_add_left (Complex.abs_re_le_norm z) _)
    have hmul : 0 ≤ (1 + |b|) * (‖z‖ - 1) := mul_nonneg (by positivity) (by linarith)
    dsimp [K]
    linarith
  have hlarge : C * K / (m * Real.exp M) < Real.log ‖z‖ :=
    (Real.lt_log_iff_exp_lt (by positivity)).mpr ((le_max_right _ _).trans_lt hR)
  apply (Real.log_lt_iff_lt_exp (div_pos (hpU z hz.1) hpV)).mpr
  calc
    hyperbolicDensity U z / hyperbolicDensity V z
        ≤ (C / (‖z‖ * Real.log ‖z‖)) / (m / (1 + |z.re - b|)) :=
          div_le_div₀ (by positivity) (hcusp z hzR).2.2 (div_pos hm hd) (hV z hz.2)
    _ ≤ C * K / (m * Real.log ‖z‖) := by
      rw [div_div_eq_mul_div, div_mul_eq_mul_div₀, div_div, div_le_div_iff₀
        (mul_pos (mul_pos (by positivity : 0 < ‖z‖) hlog) hm) (mul_pos hm hlog)]
      have H := mul_le_mul_of_nonneg_left hK (show 0 ≤ C * (m * Real.log ‖z‖) by positivity)
      convert H using 1 <;> ring
    _ < Real.exp M := by
      apply (div_lt_iff₀ (mul_pos hm hlog)).mpr
      have H := (div_lt_iff₀ (mul_pos hm (Real.exp_pos M))).mp hlarge
      exact H.trans_eq (by ring)

private theorem logRatio_at_yOnly {U V : Set ℂ} {p : ℂ}
    (hU : IsOpen U) (hU' : ∀ z ∈ U, IsHyperbolicComponent U z)
    (hV' : ∀ z ∈ V, IsHyperbolicComponent V z)
    (hp : p ∈ U \ V)
    {ε c : ℝ} (hε : 0 < ε) (hε' : ε < 1) (hc : 0 < c)
    (hlower : ∀ z : ℂ, 0 < ‖z - p‖ → ‖z - p‖ < ε →
      c / (‖z - p‖ * Real.log (1 / ‖z - p‖)) ≤ hyperbolicDensity V z) :
    Tendsto (logDensityRatio U V) (𝓝[V] p) atBot := by
  have hnorm : Continuous fun z : ℂ => ‖z - p‖ := (continuous_id.sub continuous_const).norm
  have hfactor : Continuous fun z : ℂ => ‖z - p‖ * Real.log (1 / ‖z - p‖) := by
    rw [show (fun z : ℂ => ‖z - p‖ * Real.log (1 / ‖z - p‖)) =
        -(fun z : ℂ => ‖z - p‖ * Real.log ‖z - p‖) by
      ext z
      simp [Real.log_inv]]
    exact (Real.Continuous.mul_log hnorm).neg
  have hρ := ((hyperbolicDensity_contDiffOn hU hU').continuousOn p hp.1).continuousAt
    (hU.mem_nhds hp.1)
  have ht : Tendsto (fun z => hyperbolicDensity U z *
      (‖z - p‖ * Real.log (1 / ‖z - p‖))) (𝓝 p) (𝓝 0) := by
    simpa only [sub_self, norm_zero, zero_mul, mul_zero] using
      hρ.tendsto.mul (hfactor.continuousAt (x := p)).tendsto
  apply tendsto_atBot.mpr
  intro M
  filter_upwards [self_mem_nhdsWithin,
    (eventually_nhdsWithin_of_eventually_nhds (hU.mem_nhds hp.1)),
    eventually_nhdsWithin_of_eventually_nhds
      (show ∀ᶠ z in 𝓝 p, ‖z - p‖ < ε from
        hnorm.continuousAt.eventually_lt continuousAt_const (by simpa using hε)),
    eventually_nhdsWithin_of_eventually_nhds
      (ht.eventually_lt_const (mul_pos hc (Real.exp_pos M)))] with z hzV hzU hzε hzsmall
  have hr : 0 < ‖z - p‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (ne_of_mem_of_not_mem hzV hp.2))
  have hden := cuspFactor_pos hr (hzε.trans hε')
  have hx := hyperbolicDensity_pos (hU' z hzU)
  have hy := hyperbolicDensity_pos (hV' z hzV)
  have hl := (div_le_iff₀ hden).mp (hlower z hr hzε)
  refine ((Real.log_lt_iff_lt_exp (div_pos hx hy)).mpr ((div_lt_iff₀ hy).mpr ?_)).le
  apply lt_of_lt_of_le (b := c * Real.exp M / (‖z - p‖ * Real.log (1 / ‖z - p‖)))
  · exact (lt_div_iff₀ hden).mpr hzsmall
  · apply (div_le_iff₀ hden).mpr
    exact (mul_le_mul_of_nonneg_right hl (Real.exp_pos M).le).trans_eq (by ring)

private theorem logRatio_at_common {U V : Set ℂ} {p : ℂ}
    (hpU : p ∉ U)
    (hU' : ∀ z ∈ U, IsHyperbolicComponent U z)
    (hV' : ∀ z ∈ V, IsHyperbolicComponent V z)
    {ε δ C c : ℝ} (hε : 0 < ε) (hδ : 0 < δ) (hδ' : δ < 1) (hc : 0 < c)
    (hupper : ∀ z : ℂ, 0 < ‖z - p‖ → ‖z - p‖ < ε →
      hyperbolicDensity U z ≤ C / (‖z - p‖ * Real.log (1 / ‖z - p‖)))
    (hlower : ∀ z : ℂ, 0 < ‖z - p‖ → ‖z - p‖ < δ →
      c / (‖z - p‖ * Real.log (1 / ‖z - p‖)) ≤ hyperbolicDensity V z) :
    ∃ M : ℝ, ∀ᶠ z in 𝓝[U ∩ V] p, logDensityRatio U V z ≤ M := by
  refine ⟨Real.log (C / c), ?_⟩
  have hnorm : Continuous fun z : ℂ => ‖z - p‖ := (continuous_id.sub continuous_const).norm
  have hsmall : ∀ᶠ z in 𝓝 p, ‖z - p‖ < min ε δ :=
    hnorm.continuousAt.eventually_lt continuousAt_const (by simpa using lt_min hε hδ)
  filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds hsmall] with z hz hs
  have hr : 0 < ‖z - p‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (ne_of_mem_of_not_mem hz.1 hpU))
  have hden := cuspFactor_pos hr (hs.trans_le (min_le_right _ _) |>.trans hδ')
  have hx := hyperbolicDensity_pos (hU' z hz.1)
  have hy := hyperbolicDensity_pos (hV' z hz.2)
  apply Real.log_le_log (div_pos hx hy)
  have h₁ := (le_div_iff₀ hden).mp (hupper z hr (hs.trans_le (min_le_left _ _)))
  have h₂ := (div_le_iff₀ hden).mp (hlower z hr (hs.trans_le (min_le_right _ _)))
  calc
    hyperbolicDensity U z / hyperbolicDensity V z =
        (hyperbolicDensity U z * (‖z - p‖ * Real.log (1 / ‖z - p‖))) /
        (hyperbolicDensity V z * (‖z - p‖ * Real.log (1 / ‖z - p‖))) := by
      rw [mul_div_mul_right _ _ hden.ne']
    _ ≤ C / c := div_le_div₀ ((mul_pos hx hden).le.trans h₁) h₁ hc h₂

private theorem x_two_omissions {c : Parameter} {s : ThreeMarkedOrbitData} (hJ : 0 < J s) :
    ∃ p ∉ X c s, ∃ q ∉ X c s, p ≠ q := by
  refine ⟨0, zero_not_X c s, s.z 2, third_not_X c s, ?_⟩
  intro he
  have hlog : 0 < Real.log (‖s.z 2‖ / d s) := hJ.trans_le (min_le_left _ _)
  simp [← he] at hlog

theorem threeMarked_metricEnds : threeMarked_metricEnds_type := by
  intro c l s hs
  filter_upwards [eventually_edgeScale hs, (threeMarked_logGap hs).eventually_gt_atTop 0] with k hk hj
  obtain ⟨α, harray⟩ := third_array hk
  have hX := open_X c (s k)
  have hY := open_Y c (s k)
  have hZ := finite_punctures c (s k)
  have hx := x_two_omissions (c := c) (s := s k) hj
  have hy := array_two_omissions harray
  have hHX := hyperbolic_of_two hX hx
  have hHY := hyperbolic_of_two hY hy
  have hdiscY := yComplement_discrete c (s k)
  obtain ⟨m, hm, hlower⟩ := hyperbolicDensity_vertical_array
  change (∀ M : ℝ, ∃ R : ℝ, ∀ z ∈ X c (s k) ∩ Y c (s k), R < ‖z‖ →
      logDensityRatio (X c (s k)) (Y c (s k)) z < M) ∧ _ ∧ _
  refine ⟨logRatio_at_infinity (by simpa [X] using hZ) hx
    (fun z hz => hyperbolicDensity_pos (hHX z hz)) hm (hlower hY harray), ?_, ?_⟩
  · intro p hp
    obtain ⟨ε, m, M, hε, hε', hm, _, hcusp⟩ := finiteCusp_of_discrete hY hdiscY hy hp.2
    exact logRatio_at_yOnly hX hHX hHY hp hε hε' hm (fun z hz hr => (hcusp z hz hr).2.1)
  · intro p hpX hpY
    have hdiscX : IsDiscrete (X c (s k))ᶜ := by simpa [X] using hZ.isDiscrete
    obtain ⟨ε, m, M, hε, _, _, _, hcuspX⟩ := finiteCusp_of_discrete hX hdiscX hx hpX
    obtain ⟨δ, n, N, hδ, hδ', hn, _, hcuspY⟩ := finiteCusp_of_discrete hY hdiscY hy hpY
    exact logRatio_at_common hpX hHX hHY hε hδ hδ' hn
      (fun z hz hr => (hcuspX z hz hr).2.2) (fun z hz hr => (hcuspY z hz hr).2.1)


private theorem logRatio_contDiffAt {U V : Set ℂ} {z : ℂ}
    (hU : IsOpen U) (hV : IsOpen V)
    (hHU : ∀ w ∈ U, IsHyperbolicComponent U w)
    (hHV : ∀ w ∈ V, IsHyperbolicComponent V w) (hz : z ∈ U ∩ V) :
    ContDiffAt ℝ 2 (logDensityRatio U V) z ∧
      laplacian (logDensityRatio U V) z =
        hyperbolicDensity U z ^ 2 - hyperbolicDensity V z ^ 2 := by
  have hρU : ContDiffAt ℝ 2 (hyperbolicDensity U) z :=
    ((hyperbolicDensity_contDiffOn hU hHU).contDiffAt (hU.mem_nhds hz.1)).of_le (by simp)
  have hρV : ContDiffAt ℝ 2 (hyperbolicDensity V) z :=
    ((hyperbolicDensity_contDiffOn hV hHV).contDiffAt (hV.mem_nhds hz.2)).of_le (by simp)
  have hpU := hyperbolicDensity_pos (hHU z hz.1)
  have hpV := hyperbolicDensity_pos (hHV z hz.2)
  refine ⟨(hρU.div hρV hpV.ne').log (div_pos hpU hpV).ne', ?_⟩
  have he : logDensityRatio U V =ᶠ[𝓝 z]
      (fun w => Real.log (hyperbolicDensity U w)) -
        (fun w => Real.log (hyperbolicDensity V w)) := by
    filter_upwards [hU.mem_nhds hz.1, hV.mem_nhds hz.2] with w hwU hwV
    exact Real.log_div (hyperbolicDensity_pos (hHU w hwU)).ne'
      (hyperbolicDensity_pos (hHV w hwV)).ne'
  rw [(laplacian_congr_nhds he).self_of_nhds,
    (hρU.log hpU.ne').laplacian_sub (hρV.log hpV.ne')]
  rw [laplacian_log_hyperbolicDensity hU hHU z hz.1,
    laplacian_log_hyperbolicDensity hV hHV z hz.2]

private theorem compare_on_closed_region {U V : Set ℂ} {r b : ℝ}
    (hU : IsOpen U) (hV : IsOpen V) (hdisc : IsDiscrete Vᶜ)
    (hHU : ∀ w ∈ U, IsHyperbolicComponent U w)
    (hHV : ∀ w ∈ V, IsHyperbolicComponent V w)
    (hregion : ∀ w ∈ V, r ≤ ‖w‖ → b ≤ w.re → w ∈ U)
    (hcommon : ∀ w, w ∉ U → w ∉ V → ‖w‖ ≠ r ∧ w.re ≠ b)
    (hedge : ∀ w ∈ V, (‖w‖ = r ∨ w.re = b) → hyperbolicDensity U w ≤ hyperbolicDensity V w)
    (hinfty : ∃ R : ℝ, ∀ w ∈ U ∩ V, R < ‖w‖ → logDensityRatio U V w < 0)
    (hyOnly : ∀ p ∈ U \ V, Tendsto (logDensityRatio U V) (𝓝[V] p) atBot)
    (hbounded : ∀ p, p ∉ U → p ∉ V →
      ∃ M : ℝ, ∀ᶠ w in 𝓝[U ∩ V] p, logDensityRatio U V w ≤ M) :
    ∀ z ∈ V, r ≤ ‖z‖ → b ≤ z.re → hyperbolicDensity U z ≤ hyperbolicDensity V z := by
  intro z hz hzr hzb
  by_cases he : ‖z‖ = r ∨ z.re = b
  · exact hedge z hz he
  obtain ⟨R₀, hR₀⟩ := hinfty
  -- The outer circle lies strictly beyond the radius for the estimate at infinity.
  let R := max R₀ ‖z‖ + 1
  have hR₁ : R₀ < R := (le_max_left _ _).trans_lt (lt_add_one _)
  have hR₂ : ‖z‖ < R := (le_max_right _ _).trans_lt (lt_add_one _)
  let D := {w : ℂ | r < ‖w‖ ∧ b < w.re ∧ ‖w‖ < R}
  -- All omitted points inside the truncation are isolated and form a finite set.
  let P := D ∩ Vᶜ
  have hD : IsOpen D := (isOpen_lt continuous_const continuous_norm).inter
    ((isOpen_lt continuous_const Complex.continuous_re).inter (isOpen_lt continuous_norm continuous_const))
  have hDb : Bornology.IsBounded D := Metric.isBounded_ball.subset
    (show D ⊆ Metric.ball (0 : ℂ) R from fun w hw => by simpa [Metric.mem_ball, dist_zero_right] using hw.2.2)
  have hPf : P.Finite := Metric.finite_isBounded_inter_isClosed hdisc hDb hV.isClosed_compl
  have hsubV : D \ P ⊆ V := fun w hw => by
    by_contra h
    exact hw.2 ⟨hw.1, h⟩
  have hsub : D \ P ⊆ U ∩ V :=
    fun w hw => ⟨hregion w (hsubV hw) hw.1.1.le hw.1.2.1.le, hsubV hw⟩
  have hdif (w) (hw : w ∈ D \ P) :=
    logRatio_contDiffAt hU hV hHU hHV (hsub hw)
  have hu : ∀ w ∈ D \ P, logDensityRatio U V w ≤ 0 := by
    apply positiveComparison D P (logDensityRatio U V) hD hDb hPf inter_subset_left
    · exact fun w hw => (hdif w hw).1.continuousAt.continuousWithinAt
    · intro w hw hwpos
      obtain ⟨hsmooth, hΔ⟩ := hdif w hw
      refine ⟨hsmooth, ?_⟩
      have hPos := hyperbolicDensity_pos (hHV w (hsubV hw))
      have hlt : hyperbolicDensity V w < hyperbolicDensity U w := by
        simpa only [one_mul] using (lt_div_iff₀ hPos).mp ((Real.log_pos_iff (div_nonneg
          (hyperbolicDensity_pos (hHU w (hsub hw).1)).le hPos.le)).mp hwpos)
      rw [hΔ]
      nlinarith
    · intro p hp ε hε
      have hpclosure := frontier_subset_closure hp
      have hclosed : IsClosed {w : ℂ | r ≤ ‖w‖ ∧ b ≤ w.re ∧ ‖w‖ ≤ R} :=
        (isClosed_le continuous_const continuous_norm).inter
          ((isClosed_le continuous_const Complex.continuous_re).inter
            (isClosed_le continuous_norm continuous_const))
      have hDsub : D ⊆ {w : ℂ | r ≤ ‖w‖ ∧ b ≤ w.re ∧ ‖w‖ ≤ R} :=
        fun w hw => ⟨hw.1.le, hw.2.1.le, hw.2.2.le⟩
      obtain ⟨hpr, hpb, hpR⟩ := closure_minimal hDsub hclosed hpclosure
      have hpD : p ∉ D := by
        simpa [frontier, hD.interior_eq] using hp.2
      by_cases houter : ‖p‖ = R
      · have hnear : ∀ᶠ w in 𝓝 p, R₀ < ‖w‖ :=
          continuousAt_const.eventually_lt continuous_norm.continuousAt (by simpa only [houter] using hR₁)
        filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds hnear]
          with w hw hnorm
        exact (hR₀ w (hsub hw) hnorm).trans hε
      have hpedge : ‖p‖ = r ∨ p.re = b := by
        by_contra! h
        exact hpD ⟨lt_of_le_of_ne hpr h.1.symm, lt_of_le_of_ne hpb h.2.symm,
          lt_of_le_of_ne hpR houter⟩
      by_cases hpV : p ∈ V
      · have hpU := hregion p hpV hpr hpb
        have hcont := (logRatio_contDiffAt hU hV hHU hHV ⟨hpU, hpV⟩).1.continuousAt
        have hpos := hyperbolicDensity_pos (hHV p hpV)
        have hle : logDensityRatio U V p ≤ 0 := Real.log_nonpos
          (div_nonneg (hyperbolicDensity_pos (hHU p hpU)).le hpos.le)
          ((div_le_one hpos).mpr (hedge p hpV hpedge))
        exact eventually_nhdsWithin_of_eventually_nhds
          (hcont.eventually_lt continuousAt_const (hle.trans_lt hε))
      · have hpU : p ∈ U := by
          by_contra h
          exact hpedge.elim (hcommon p h hpV).1 (hcommon p h hpV).2
        exact ((hyOnly p ⟨hpU, hpV⟩).eventually_lt_atBot ε).filter_mono
          (nhdsWithin_mono p hsubV)
    · intro p hp
      by_cases hpU : p ∈ U
      · exact ⟨0, (tendsto_atBot.mp (hyOnly p ⟨hpU, hp.2⟩) 0).filter_mono
          (nhdsWithin_mono p hsubV)⟩
      · obtain ⟨M, hM⟩ := hbounded p hpU hp.2
        exact ⟨M, hM.filter_mono (nhdsWithin_mono p hsub)⟩
  have hzD : z ∈ D :=
    ⟨lt_of_le_of_ne hzr (fun h => he (Or.inl h.symm)),
      lt_of_le_of_ne hzb (fun h => he (Or.inr h.symm)), hR₂⟩
  have hUz := hregion z hz hzr hzb
  have hρV := hyperbolicDensity_pos (hHV z hz)
  have ht := hu z ⟨hzD, fun h => h.2 hz⟩
  apply (div_le_one hρV).mp
  exact (Real.log_nonpos_iff (div_nonneg (hyperbolicDensity_pos (hHU z hUz)).le hρV.le)).mp ht

theorem threeMarked_metricComparison : threeMarked_metricComparison_type := by
  intro c l s A hs hA hAJ
  filter_upwards [eventually_edgeScale hs, threeMarked_region hs hA hAJ,
    threeMarked_edgeComparison hs hA hAJ, threeMarked_metricEnds hs,
    (threeMarked_logGap hs).eventually_gt_atTop 0] with k hk hregion hedge hends hj
  obtain ⟨α, harray⟩ := third_array hk
  have hX := open_X c (s k)
  have hY := open_Y c (s k)
  have hx := x_two_omissions (c := c) (s := s k) hj
  exact compare_on_closed_region hX hY (yComplement_discrete c (s k))
    (hyperbolic_of_two hX hx) (hyperbolic_of_two hY (array_two_omissions harray))
    hregion.1 hregion.2 hedge (hends.1 0) hends.2.1 hends.2.2

end YeChenExp
