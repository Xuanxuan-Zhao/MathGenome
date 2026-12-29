import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.C02_10
noncomputable section
namespace FourVolumes.EQ01.Viscosity
open Spec Set Filter Topology Metric
abbrev Subsolution : SolutionType := @Spec.Subsolution
abbrev Supersolution : SolutionType := @Spec.Supersolution
abbrev Solution : SolutionType := @Spec.Solution

theorem classical : classicalType := by
  intro n Q H u hb hc he
  have hd := fun z hz => (hc.contDiffAt (isOpen_interior.mem_nhds (x := z) hz)).differentiableAt
    (by norm_num)
  constructor
  · refine ⟨hb, ?_⟩
    intro z hz φ hp hm
    have h := hm.hasFDerivAt_eq_zero ((hd z hz).hasFDerivAt.sub
      (hp.differentiableAt (by norm_num)).hasFDerivAt)
    rw [← sub_eq_zero.mp h, he z hz]
  · refine ⟨hb, ?_⟩
    intro z hz φ hp hm
    have h := hm.hasFDerivAt_eq_zero ((hd z hz).hasFDerivAt.sub
      (hp.differentiableAt (by norm_num)).hasFDerivAt)
    rw [← sub_eq_zero.mp h, he z hz]

private theorem upper {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [ProperSpace E] {s : Set E} {x : E} {u : E → ℝ} {p : E →L[ℝ] ℝ}
    (hs : s ∈ 𝓝 x) (hu : ContinuousOn u s) (hd : HasFDerivAt u p x)
    (F : E × (E →L[ℝ] ℝ) → ℝ) (hf : ContinuousAt F (x,p))
    (test : ∀ y ∈ s, ∀ φ : E → ℝ, ContDiffAt ℝ 1 φ y →
      IsLocalMax (u - φ) y → F (y, fderiv ℝ φ y) ≤ 0) : F (x,p) ≤ 0 := by
  by_contra! h
  obtain ⟨ε, he, hpos⟩ := Metric.mem_nhds_iff.mp
    (continuousAt_const.eventually_lt hf h)
  obtain ⟨r, hr, hb⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (inter_mem (inter_mem hs (ball_mem_nhds x he))
      (hd.isLittleO.bound (show 0 < ε / 8 by positivity)))
  let c := ε / 4 / r
  have hc : 0 < c := by unfold c; positivity
  let φ := fun y : E => p y + c * ‖y - x‖ ^ 2
  have hφ : ContDiff ℝ 1 φ :=
    p.contDiff.add (contDiff_const.mul ((contDiff_id.sub contDiff_const).norm_sq ℝ))
  have hsub : closedBall x r ⊆ s := fun y hy => (hb hy).1.1
  obtain ⟨y, hy, hm⟩ := (isCompact_closedBall x r).exists_isMaxOn
    ⟨x, mem_closedBall_self hr.le⟩ ((hu.mono hsub).sub hφ.continuous.continuousOn)
  have hy' : ‖y - x‖ < r := by
    have hy₁ := mem_closedBall.mp hy
    rw [dist_eq_norm] at hy₁
    refine hy₁.lt_of_ne fun eq => ?_
    have ha : ‖u y - u x - p (y - x)‖ ≤ ε / 8 * ‖y - x‖ := (hb hy).2
    rw [Real.norm_eq_abs, map_sub, eq] at ha
    have hx : u x - φ x ≤ u y - φ y := hm (mem_closedBall_self hr.le)
    have hcr : c * r ^ 2 = ε / 4 * r := by unfold c; field_simp
    simp only [φ, sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, mul_zero, add_zero, eq, hcr] at hx
    linarith [le_abs_self (u y - u x - (p y - p x)), mul_pos he hr]
  have hloc : IsLocalMax (u - φ) y := hm.isLocalMax
    (mem_of_superset (isOpen_ball.mem_nhds (show y ∈ ball x r by
      rwa [mem_ball, dist_eq_norm])) ball_subset_closedBall)
  apply (test y (hsub hy) φ hφ.contDiffAt hloc).not_gt
  apply hpos
  rw [mem_ball, Prod.dist_eq, max_lt_iff]
  refine ⟨(hb hy).1.2, ?_⟩
  change dist (fderiv ℝ φ y) p < ε
  have hder := (p.hasFDerivAt (x := y)).add
    (((hasFDerivAt_id y).sub_const x).norm_sq.const_mul c)
  unfold φ
  erw [hder.fderiv, dist_eq_norm, add_sub_cancel_left, norm_smul,
    Real.norm_eq_abs, abs_of_pos hc]
  simp only [id_eq, ContinuousLinearMap.comp_id, two_smul]
  rw [← two_smul ℝ, norm_smul, innerSL_apply_norm, Real.norm_ofNat]
  have hcr : c * r = ε / 4 := div_mul_cancel₀ _ hr.ne'
  nlinarith [mul_lt_mul_of_pos_left hy' hc]

theorem differentiable : differentiableType := by
  intro n Q H u hH hsol z hz hd
  let F := fun a : Point n × Jet n => Spec.residual H a.1 a.2
  have hf : ContinuousAt F (z, fderiv ℝ u z) := by
    have hs : Continuous (spatialPart (n := n)) := by
      unfold spatialPart
      apply (PiLp.continuous_toLp 2 (fun _ : Fin n => ℝ)).comp
      exact continuous_pi fun i => continuous_id.clm_apply continuous_const
    have hh : ContinuousAt H (z, spatialPart (fderiv ℝ u z)) :=
      hH.continuousAt ((isOpen_interior.prod isOpen_univ).mem_nhds ⟨hz, mem_univ _⟩)
    exact (continuous_snd.clm_apply continuous_const).continuousAt.add
      (hh.comp (f := fun a : Point n × Jet n => (a.1, spatialPart a.2)) (continuous_fst.prodMk (hs.comp continuous_snd)).continuousAt)
  have hu := hsol.1.1.2.continuousOn.mono interior_subset
  have hq := isOpen_interior.mem_nhds hz
  refine le_antisymm (upper hq hu hd.hasFDerivAt F hf hsol.1.2) ?_
  let G := fun a : Point n × Jet n => -F (a.1, -a.2)
  have hg : ContinuousAt G (z, -fderiv ℝ u z) := by
    have hp : Continuous (fun a : Point n × Jet n => (a.1, -a.2)) :=
      continuous_fst.prodMk continuous_snd.neg
    apply ContinuousAt.neg
    apply ContinuousAt.comp (g := F) (f := fun a : Point n × Jet n => (a.1, -a.2))
    · simpa using hf
    · exact hp.continuousAt
  have ht : ∀ y ∈ interior Q, ∀ φ : Point n → ℝ, ContDiffAt ℝ 1 φ y →
      IsLocalMax (-u - φ) y → G (y, fderiv ℝ φ y) ≤ 0 := by
    intro y hy φ hp hm
    have hl : IsLocalMin (u - -φ) y := by
      filter_upwards [hm] with w hw
      change -u w - φ w ≤ -u y - φ y at hw
      change u y - -φ y ≤ u w - -φ w
      linarith
    have hmin := hsol.2.2 y hy (-φ) hp.neg hl
    rw [(hp.differentiableAt (by norm_num)).hasFDerivAt.neg.fderiv] at hmin
    exact neg_nonpos.mpr hmin
  simpa [G, F] using upper hq hu.neg hd.hasFDerivAt.neg G hg ht

end FourVolumes.EQ01.Viscosity
