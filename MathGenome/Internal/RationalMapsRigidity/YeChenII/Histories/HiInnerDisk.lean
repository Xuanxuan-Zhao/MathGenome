import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Histories.HiInnerDisk
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.InnerRotation
import MathGenome.Internal.ComplexAnalysis.D12Complex.Ch06.DiskAutomorphisms
import Mathlib.Analysis.Complex.Harmonic.MeanValue
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
import Batteries.Tactic.OpenPrivate

noncomputable section

namespace YeChenII

open Set Filter MeasureTheory
open scoped Topology
open DiskSpec (unitDisk)
open D12Complex (DiskPhi DiskPhiInv)
open private norm_difference_identity rotation_pair from
  MathGenome.Internal.ComplexAnalysis.D12Complex.Ch06.DiskAutomorphisms

abbrev HasInnerBoundaryValues := HiInnerDiskSpec.HasInnerBoundaryValues

private lemma norm_lt_one_of_mem {z : ℂ} (hz : z ∈ unitDisk) : ‖z‖ < 1 :=
  mem_ball_zero_iff.mp hz

private lemma eventually_positive_lt_one :
    ∀ᶠ r : ℝ in 𝓝[<] 1, 0 < r ∧ r < 1 := by
  have h : ∀ᶠ r : ℝ in 𝓝[<] 1, 0 < r :=
    mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (by norm_num : (0 : ℝ) < 1))
  exact h.and eventually_mem_nhdsWithin

private lemma circleMap_mem_disk {r : ℝ} (hr : 0 ≤ r) (hr' : r < 1) (θ : ℝ) :
    circleMap 0 r θ ∈ unitDisk := by
  apply mem_ball_zero_iff.mpr
  rwa [norm_circleMap_zero, abs_of_nonneg hr]

private lemma radial_tendsto_stolz (θ : ℝ) :
    Tendsto (fun r : ℝ => circleMap 0 r θ) (𝓝[<] 1)
      (𝓝[{z ∈ unitDisk | dist z (circleMap 0 1 θ) ≤ 2 * (1 - ‖z‖)}]
        (circleMap 0 1 θ)) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · exact ((show Continuous (fun r : ℝ => circleMap 0 r θ) by
              unfold circleMap
              fun_prop).tendsto 1).mono_left nhdsWithin_le_nhds
  · filter_upwards [eventually_positive_lt_one] with r hr
    refine ⟨circleMap_mem_disk hr.1.le hr.2 θ, ?_⟩
    have hdist : dist (circleMap 0 r θ) (circleMap 0 1 θ) = 1 - r := by
      rw [dist_comm, dist_eq_norm]
      simp only [circleMap_zero, ← sub_mul, ← Complex.ofReal_sub, norm_mul,
        Complex.norm_real, Real.norm_eq_abs]
      rw [abs_of_nonneg (by linarith : 0 ≤ 1 - r)]
      simp
    rw [hdist, norm_circleMap_zero, abs_of_pos hr.1]
    linarith

private lemma radial_boundary_values {f : ℂ → ℂ} (hf : HasInnerBoundaryValues f) :
    ∀ᵐ θ ∂(volume.restrict (Ioc (0 : ℝ) (2 * Real.pi))),
      ∃ w : ℂ, ‖w‖ = 1 ∧
        Tendsto (fun r => f (circleMap 0 r θ)) (𝓝[<] (1 : ℝ)) (𝓝 w) := by
  filter_upwards [hf] with θ hθ
  obtain ⟨w, hw, hlim⟩ := hθ
  exact ⟨w, hw, (hlim 2 (by norm_num)).comp (radial_tendsto_stolz θ)⟩

private lemma diskPhi_denominator_bound {a z : ℂ} (ha : a ∈ unitDisk) (hz : ‖z‖ ≤ 1) :
    ‖star a * z‖ < 1 := by
  rw [norm_mul, norm_star]
  exact (mul_le_of_le_one_right (norm_nonneg _) hz).trans_lt (norm_lt_one_of_mem ha)

private lemma diskPhi_boundary {a w : ℂ} (ha : a ∈ unitDisk) (hw : ‖w‖ = 1) :
    ContinuousAt (DiskPhi a) w ∧ ‖DiskPhi a w‖ = 1 := by
  have hlt := diskPhi_denominator_bound ha hw.le
  have hd : 1 - star a * w ≠ 0 := by
    intro h
    rw [(sub_eq_zero.mp h).symm, norm_one] at hlt
    exact (lt_irrefl _ hlt)
  refine ⟨?_, ?_⟩
  · unfold DiskPhi
    exact ContinuousAt.div (by fun_prop) (by fun_prop) hd
  · have he := norm_difference_identity a w
    rw [hw] at he
    have hn : ‖w - a‖ = ‖1 - star a * w‖ := by
      nlinarith [norm_nonneg (w - a), norm_nonneg (1 - star a * w)]
    rw [DiskPhi, norm_div, hn, div_self (norm_ne_zero_iff.mpr hd)]

private lemma diskPhi_preserves_boundary {f : ℂ → ℂ} {a : ℂ}
    (ha : a ∈ unitDisk) (hf : HasInnerBoundaryValues f) :
    HasInnerBoundaryValues (DiskPhi a ∘ f) := by
  filter_upwards [hf] with θ hθ
  obtain ⟨w, hw, hlim⟩ := hθ
  obtain ⟨hc, hn⟩ := diskPhi_boundary ha hw
  exact ⟨DiskPhi a w, hn, fun K hK => hc.tendsto.comp (hlim K hK)⟩

private lemma diskPhi_comp_holomorphic {a : ℂ} {f : ℂ → ℂ}
    (ha : a ∈ unitDisk) (hf : DiskSpec.HolomorphicOn unitDisk f)
    (hm : MapsTo f unitDisk unitDisk) :
    DiskSpec.HolomorphicOn unitDisk (DiskPhi a ∘ f) := by
  have hp := D12Complex.DiskAutomorphisms.phi_biholomorphicPair a ha
  exact ⟨hf.1, fun z hz => (hp.1.2 _ (hm hz)).comp z (hf.2 z hz)⟩

/-- Dominated convergence for a continuous scalar function of the modulus,
bounded on the range inside the disk. -/
private lemma inner_circleAverage {f : ℂ → ℂ} {u : ℝ → ℝ} {B : ℝ}
    (hf : DiskSpec.HolomorphicOn unitDisk f) (hb : HasInnerBoundaryValues f)
    (hu : Continuous u)
    (hbound : ∀ z ∈ unitDisk, ‖u ‖f z‖‖ ≤ B) :
    Tendsto (fun r => Real.circleAverage (fun z => u ‖f z‖) 0 r)
      (𝓝[<] (1 : ℝ)) (𝓝 (u 1)) := by
  let T : ℝ := 2 * Real.pi
  have hT : 0 ≤ T := by dsimp [T]; positivity
  have hne : T ≠ 0 := by dsimp [T]; positivity
  have hdct : Tendsto (fun r : ℝ => ∫ θ in Ioc (0 : ℝ) T, u ‖f (circleMap 0 r θ)‖)
      (𝓝[<] 1) (𝓝 (∫ _ in Ioc (0 : ℝ) T, u 1)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun _ => B)
    · filter_upwards [eventually_positive_lt_one] with r hr
      have hc : Continuous (fun θ => f (circleMap 0 r θ)) := by
        apply continuous_iff_continuousAt.mpr
        intro θ
        exact (hf.2 _ (circleMap_mem_disk hr.1.le hr.2 θ)).continuousAt.comp
          ((continuous_circleMap 0 r).continuousAt)
      exact (hu.comp hc.norm).aestronglyMeasurable
    · filter_upwards [eventually_positive_lt_one] with r hr
      exact Eventually.of_forall fun θ => hbound _ (circleMap_mem_disk hr.1.le hr.2 θ)
    · exact integrable_const B
    · filter_upwards [radial_boundary_values hb] with θ hθ
      obtain ⟨w, hw, hl⟩ := hθ
      change Tendsto (u ∘ fun r => ‖f (circleMap 0 r θ)‖) _ _
      have h := (hu.tendsto ‖w‖).comp hl.norm
      rwa [hw] at h
  have hv : (∫ _ in Ioc (0 : ℝ) T, u 1) = T * u 1 := by
    rw [setIntegral_const, Real.volume_real_Ioc_of_le hT, sub_zero, smul_eq_mul]
  rw [hv] at hdct
  have h := hdct.const_mul T⁻¹
  rw [← mul_assoc, inv_mul_cancel₀ hne, one_mul] at h
  simpa only [T, Real.circleAverage, smul_eq_mul, intervalIntegral.integral_of_le hT] using h

theorem innerDisk_dense : HiInnerDiskSpec.innerDisk_dense_type := by
  intro f hf hm hb a ha
  by_contra hmiss
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp
    (isClosed_closure.isOpen_compl.mem_nhds (show a ∈ (closure (f '' unitDisk))ᶜ from hmiss))
  let g := DiskPhi a ∘ f
  have hg := diskPhi_comp_holomorphic ha hf hm
  have hgb := diskPhi_preserves_boundary ha hb
  have hgm : MapsTo g unitDisk unitDisk :=
    (D12Complex.DiskAutomorphisms.phi_biholomorphicPair a ha).2.2.1.comp hm
  have hlow : ∀ z ∈ unitDisk, ε / 2 ≤ ‖g z‖ := by
    intro z hz
    have hd : ε ≤ ‖f z - a‖ := by
      apply le_of_not_gt
      intro hlt
      exact hball (show f z ∈ Metric.ball a ε from Metric.mem_ball.mpr (by rwa [dist_eq_norm]))
        (subset_closure (mem_image_of_mem f hz))
    have hdn := diskPhi_denominator_bound ha (norm_lt_one_of_mem (hm hz)).le
    have hupper : ‖1 - star a * f z‖ ≤ 2 := by
      linarith [norm_sub_le (1 : ℂ) (star a * f z), norm_one (α := ℂ)]
    have hpos : 0 < ‖1 - star a * f z‖ := by
      apply norm_pos_iff.mpr
      intro h
      rw [(sub_eq_zero.mp h).symm, norm_one] at hdn
      exact (lt_irrefl _ hdn)
    change ε / 2 ≤ ‖DiskPhi a (f z)‖
    rw [DiskPhi, norm_div, le_div_iff₀ hpos]
    nlinarith
  have hzero : ∀ z ∈ unitDisk, g z ≠ 0 := by
    intro z hz he
    simpa [he, not_le.mpr (half_pos hε)] using hlow z hz
  let u (x : ℝ) := Real.log (max (ε / 2) x)
  have hu : Continuous u := by
    apply (continuous_const.max continuous_id).log
    intro x
    exact ne_of_gt ((half_pos hε).trans_le (le_max_left _ x))
  have hug (z : ℂ) (hz : z ∈ unitDisk) : u ‖g z‖ = Real.log ‖g z‖ :=
    congrArg Real.log (max_eq_right (hlow z hz))
  have h0 : (0 : ℂ) ∈ unitDisk := Metric.mem_ball_self zero_lt_one
  have hε1 : ε / 2 ≤ 1 := (hlow 0 h0).trans (norm_lt_one_of_mem (hgm h0)).le
  have havg := inner_circleAverage hg hgb hu (B := -Real.log (ε / 2)) (by
    intro z hz
    rw [hug z hz, Real.norm_eq_abs, abs_of_nonpos
      (Real.log_nonpos (norm_nonneg _) (norm_lt_one_of_mem (hgm hz)).le)]
    exact neg_le_neg (Real.log_le_log (half_pos hε) (hlow z hz)))
  have hu1 : u 1 = 0 := by simp [u, max_eq_right hε1]
  rw [hu1] at havg
  have heq : ∀ᶠ r : ℝ in 𝓝[<] 1,
      Real.circleAverage (fun z => u ‖g z‖) 0 r = Real.log ‖g 0‖ := by
    filter_upwards [eventually_positive_lt_one] with r hr
    have hsub : Metric.closedBall (0 : ℂ) |r| ⊆ unitDisk := by
      intro z hz
      exact mem_ball_zero_iff.mpr
        ((mem_closedBall_zero_iff.mp hz).trans_lt (by simpa only [abs_of_pos hr.1] using hr.2))
    have hh : InnerProductSpace.HarmonicOnNhd (fun z => Real.log ‖g z‖)
        (Metric.closedBall (0 : ℂ) |r|) := fun z hz =>
          (((Complex.analyticOnNhd_iff_differentiableOn hg.1).mpr
            (fun x hx => (hg.2 x hx).differentiableWithinAt)) z (hsub hz)).harmonicAt_log_norm
              (hzero z (hsub hz))
    rw [← InnerProductSpace.HarmonicOnNhd.circleAverage_eq hh]
    apply Real.circleAverage_congr_sphere
    intro z hz
    exact hug z (hsub (Metric.sphere_subset_closedBall hz))
  have hlog : Real.log ‖g 0‖ = 0 :=
    tendsto_nhds_unique_of_eventuallyEq tendsto_const_nhds havg (heq.mono fun _ h => h.symm)
  exact (Real.log_neg (norm_pos_iff.mpr (hzero 0 h0)) (norm_lt_one_of_mem (hgm h0))).ne hlog

theorem innerDisk_automorphism : HiInnerDiskSpec.innerDisk_automorphism_type := by
  intro f hf hm hb
  have h0 : (0 : ℂ) ∈ unitDisk := Metric.mem_ball_self zero_lt_one
  let a := f 0
  have ha : a ∈ unitDisk := hm h0
  let g := DiskPhi a ∘ f
  have hp := D12Complex.DiskAutomorphisms.phi_biholomorphicPair a ha
  have hg := diskPhi_comp_holomorphic ha hf.1 hm
  have hgb := diskPhi_preserves_boundary ha hb
  have hgm : MapsTo g unitDisk unitDisk := hp.2.2.1.comp hm
  have hgi : InjOn g unitDisk := hp.2.2.2.2.1.injOn.comp hf.2 hm
  have hg0 : g 0 = 0 := by simp [g, a, DiskPhi]
  have hmean := inner_circleAverage hg hgb (u := fun x => x ^ 2) (B := 1)
    (continuous_id.pow 2) (by
      intro z hz
      have hn := norm_lt_one_of_mem (hgm hz)
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      nlinarith [norm_nonneg (g z)])
  obtain ⟨c, hc, heq⟩ := innerRotation g ⟨hg, hgi⟩ hgm hg0 (by simpa only [one_pow] using hmean)
  have hp' : D12Complex.BiholomorphicPair unitDisk unitDisk (DiskPhiInv a) (DiskPhi a) :=
    ⟨hp.2.1, hp.1, hp.2.2.2.1, hp.2.2.1, hp.2.2.2.2.2, hp.2.2.2.2.1⟩
  have hpair := D12Complex.DiskAutomorphisms.biholomorphicPair_comp (rotation_pair c hc) hp'
  obtain ⟨_, hhol, _, hmap, hleft, hright⟩ := hpair
  have hfg : EqOn f (DiskPhiInv a ∘ fun z => c * z) unitDisk := by
    intro z hz
    have hz_eq : g z = c * z := heq hz
    rw [Function.comp_apply, ← hz_eq]
    exact (hp.2.2.2.2.1 (hm hz)).symm
  refine ⟨_, hf.1, hhol, hm, hmap, ?_, ?_⟩
  · intro z hz
    rw [hfg hz]
    exact hleft hz
  · intro z hz
    rw [hfg (hmap hz)]
    exact hright hz

end YeChenII
