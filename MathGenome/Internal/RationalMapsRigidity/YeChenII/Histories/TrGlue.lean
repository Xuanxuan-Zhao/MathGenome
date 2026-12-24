import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Histories.TrGlue
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Koebe
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.BaseTransport
import Mathlib.Analysis.Calculus.Deriv.CompMul
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

open Set Filter MeasureTheory Metric
open scoped Topology Pointwise ENNReal
open D12Complex (SphereCoordinate)

noncomputable section

namespace YeChenII

open private localL1_unique from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.BaseTransport
open private univalent_deriv_ne deriv_holomorphic from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Koebe

private theorem chartPull_dilate (c : SphereCoordinate) (u : DiskSpec.UnitPhase)
    (p : DiskSpec.S) (s k : ℝ) (hk : 0 < k) (v : DiskSpec.S → ℂ) (z : ℂ) :
    CoefficientSpec.planeSphereBeltramiPull (DiskSpec.A c u p (k * s)) v (k⁻¹ • z) =
      CoefficientSpec.planeSphereBeltramiPull (DiskSpec.A c u p s) v z := by
  have hkC : (k : ℂ) ≠ 0 := by exact_mod_cast hk.ne'
  have hchart : DiskSpec.A c u p (k * s) = fun w => DiskSpec.A c u p s ((k : ℂ) * w) := by
    funext w
    simp only [DiskSpec.A, Complex.ofReal_mul]
    rw [mul_comm (k : ℂ) (s : ℂ), mul_assoc]
  have hz : (k : ℂ) * (k⁻¹ • z) = z := by
    rw [Complex.real_smul, Complex.ofReal_inv, ← mul_assoc, mul_inv_cancel₀ hkC, one_mul]
  have heval : DiskSpec.A c u p (k * s) (k⁻¹ • z) = DiskSpec.A c u p s z := by
    simp only [hchart, hz]
  unfold CoefficientSpec.planeSphereBeltramiPull CoefficientSpec.planeSphereBeltramiFactor
  by_cases hp : DiskSpec.A c u p s z = DiskSpec.sphereInfty
  · rw [ite_eq_left (heval.trans hp), ite_eq_left hp, heval]
  · rw [ite_eq_right (fun h => hp (heval.symm.trans h)), ite_eq_right hp, heval, hchart]
    change v (DiskSpec.A c u p s z) * CoefficientSpec.beltramiPullValue
        (deriv (fun w => (DiskSpec.finiteChart ∘ DiskSpec.A c u p s) ((k : ℂ) * w)) (k⁻¹ • z)) 1 =
      v (DiskSpec.A c u p s z) * CoefficientSpec.beltramiPullValue
        (deriv (DiskSpec.finiteChart ∘ DiskSpec.A c u p s) z) 1
    rw [deriv_comp_mul_left, hz]
    simp only [smul_eq_mul, CoefficientSpec.beltramiPullValue, star_mul', Complex.star_def,
      Complex.conj_ofReal, one_mul]
    exact congrArg (v (DiskSpec.A c u p s z) * ·)
      (mul_div_mul_left _ _ hkC)

private theorem integrableOn_dilate {f : ℂ → ℂ} {K : Set ℂ} {r : ℝ} (hr : 0 < r)
    (h : IntegrableOn f (r • K) DiskSpec.planeArea) :
    IntegrableOn (fun z => f (r • z)) K DiskSpec.planeArea := by
  let e : ℂ ≃ᵐ ℂ := (Homeomorph.smul (Units.mk0 r hr.ne')).toMeasurableEquiv
  have he : e ⁻¹' (r • K) = K := by
    ext z
    change r • z ∈ r • K ↔ z ∈ K
    rw [mem_smul_set_iff_inv_smul_mem₀ hr.ne', inv_smul_smul₀ hr.ne']
  have hm : DiskSpec.planeArea.map e =
      ENNReal.ofReal |(r ^ Module.finrank ℝ ℂ)⁻¹| • DiskSpec.planeArea :=
    Measure.map_addHaar_smul (volume : Measure ℂ) hr.ne'
  have hh : IntegrableOn f (r • K) (DiskSpec.planeArea.map e) := by
    rw [hm, IntegrableOn, Measure.restrict_smul]
    exact h.smul_measure ENNReal.ofReal_ne_top
  have hcomp := (integrableOn_map_equiv e).mp hh
  rw [he] at hcomp
  exact hcomp

private theorem localL1_dilate {ι : Type*} {l : Filter ι} {F : ι → ℂ → ℂ}
    {ν : ℂ → ℂ} {θ k : ℝ} (hk : 0 < k)
    (h : CoefficientSpec.CoefficientTendstoLocallyL1 l (fun _ => univ) F
      (DiskSpec.disk 0 θ) ν) :
    CoefficientSpec.CoefficientTendstoLocallyL1 l (fun _ => univ)
      (fun i z => F i (k⁻¹ • z)) (DiskSpec.disk 0 (k * θ)) (fun z => ν (k⁻¹ • z)) := by
  refine ⟨fun _ _ _ => Eventually.of_forall fun _ => subset_univ _, ?_⟩
  intro K hK hKD
  have hpos := inv_pos.mpr hk
  have hs : k⁻¹ • K ⊆ DiskSpec.disk 0 θ := by
    rintro _ ⟨z, hz, rfl⟩
    have hz' := mem_ball_zero_iff.mp (hKD hz)
    rw [DiskSpec.disk, mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos hpos,
      inv_mul_eq_div]
    exact (div_lt_iff₀ hk).2 (by simpa [mul_comm] using hz')
  have hcompact : IsCompact (k⁻¹ • K) := hK.image (continuous_const_smul _)
  obtain ⟨hν, hF, ht⟩ := h.2 _ hcompact hs
  refine ⟨integrableOn_dilate hpos hν, hF.mono fun i hi => integrableOn_dilate hpos hi, ?_⟩
  have ht' := ht.const_mul (((k⁻¹) ^ Module.finrank ℝ ℂ)⁻¹)
  rw [mul_zero] at ht'
  apply ht'.congr'
  exact Eventually.of_forall fun i =>
    (Measure.setIntegral_comp_smul_of_pos (volume : Measure ℂ) (fun z => ‖F i z - ν z‖) K hpos).symm

private theorem localL1_restrict {ι : Type*} {l : Filter ι} {F : ι → ℂ → ℂ}
    {ν : ℂ → ℂ} {U V : Set ℂ} (hUV : U ⊆ V)
    (h : CoefficientSpec.CoefficientTendstoLocallyL1 l (fun _ => univ) F V ν) :
    CoefficientSpec.CoefficientTendstoLocallyL1 l (fun _ => univ) F U ν :=
  ⟨fun K hK hKU => h.1 K hK (hKU.trans hUV), fun K hK hKU => h.2 K hK (hKU.trans hUV)⟩

private theorem regularLimit_continuous {G : ℂ → ℂ} {ω : DiskSpec.UnitPhase}
    {k θ : ℝ} (hk : 0 < k) (hθ : 0 < θ) (hG : DiskSpec.UnivalentOn (DiskSpec.disk 0 θ) G) :
    ContinuousOn (fun z => CoefficientSpec.planeBeltramiPull G (fun _ => (ω : ℂ)) (k⁻¹ • z))
      (DiskSpec.disk 0 (k * θ)) := by
  have hmap : MapsTo (fun z : ℂ => k⁻¹ • z) (DiskSpec.disk 0 (k * θ)) (DiskSpec.disk 0 θ) := by
    intro z hz
    have h := mem_ball_zero_iff.mp hz
    rw [DiskSpec.disk, mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hk),
      inv_mul_eq_div]
    exact (div_lt_iff₀ hk).2 (by simpa [mul_comm] using h)
  have hd : ContinuousOn (deriv G) (DiskSpec.disk 0 θ) :=
    fun z hz => ((deriv_holomorphic hG.1).2 z hz).continuousAt.continuousWithinAt
  have hfield : ContinuousOn (CoefficientSpec.planeBeltramiPull G (fun _ => (ω : ℂ)))
      (DiskSpec.disk 0 θ) := by
    exact continuousOn_const.mul ((continuous_star.comp_continuousOn hd).div hd
      fun z hz => univalent_deriv_ne hθ hG hz)
  exact hfield.comp (continuous_const_smul _).continuousOn hmap

/-- Glue the regular limits at fixed dilations of the original scale. -/
theorem trGlue : TrGlueSpec.trGlue_type := by
  intro ι l _ c u p μ θ lower upper hinterval _ hregular s hs hratio
  let k (n : ℕ) : ℝ := (n : ℝ) + 1
  have hk (n : ℕ) : 0 < k n := by dsimp [k]; positivity
  have hscales (n : ℕ) : ∀ᶠ i in l, lower i ≤ k n * s i ∧ k n * s i ≤ upper i := by
    have hsmall : ∀ᶠ i in l, s i / upper i < (k n)⁻¹ :=
      hratio.eventually (gt_mem_nhds (inv_pos.mpr (hk n)))
    filter_upwards [hinterval, hs, hsmall] with i hi hsi hqi
    have hspos := hi.1.trans_le hsi.1
    have hup := hi.1.trans_le hi.2
    have hkn : 1 ≤ k n := by
      dsimp [k]
      linarith [Nat.cast_nonneg (α := ℝ) n]
    refine ⟨hsi.1.trans ?_, ?_⟩
    · simpa using mul_le_mul_of_nonneg_right hkn hspos.le
    · have := (div_lt_iff₀ hup).mp hqi
      have h := mul_lt_mul_of_pos_left this (hk n)
      rw [← mul_assoc, mul_inv_cancel₀ (hk n).ne', one_mul] at h
      exact h.le
  have hreg n := (hregular (fun i => k n * s i) (hscales n)).2.2.2
  have hθ := (hregular s hs).2.2.1
  choose ω G hG hGzero hGder hlim using hreg
  let D n := DiskSpec.disk 0 (k n * θ)
  let ν (n : ℕ) (z : ℂ) :=
    CoefficientSpec.planeBeltramiPull (G n) (fun _ => (ω n : ℂ)) ((k n)⁻¹ • z)
  let F (i : ι) := CoefficientSpec.planeSphereBeltramiPull (DiskSpec.A c u p (s i)) μ
  have hlocal n : CoefficientSpec.CoefficientTendstoLocallyL1 l (fun _ => univ) F (D n) (ν n) := by
    have h := localL1_dilate (hk n) (hlim n)
    have he : (fun i z => CoefficientSpec.planeSphereBeltramiPull
        (DiskSpec.A c u p (k n * s i)) μ ((k n)⁻¹ • z)) = F :=
      funext fun i => funext fun z => chartPull_dilate c u p (s i) (k n) (hk n) μ z
    rw [he] at h
    exact h
  -- Uniqueness of the local limits gives pointwise agreement by continuity.
  have hagree (m n : ℕ) :
      EqOn (ν m) (ν n) (D m ∩ D n) := by
    have hD : IsOpen (D m ∩ D n) := isOpen_ball.inter isOpen_ball
    have hae := localL1_unique (M := GermSpec.Model.plane) hD
      (localL1_restrict inter_subset_left (hlocal m))
      (localL1_restrict inter_subset_right (hlocal n))
      (Eventually.of_forall fun _ => ae_eq_refl _)
    exact Measure.eqOn_open_of_ae_eq (μ := volume) hae hD
      ((regularLimit_continuous (hk m) hθ (hG m)).mono inter_subset_left)
      ((regularLimit_continuous (hk n) hθ (hG n)).mono inter_subset_right)
  have hzero n : (0 : ℂ) ∈ D n := mem_ball_self (mul_pos (hk n) hθ)
  have hphase n : (ω n : ℂ) = (ω 0 : ℂ) := by
    simpa [ν, CoefficientSpec.planeBeltramiPull, CoefficientSpec.beltramiPullValue, hGder]
      using hagree n 0 ⟨hzero n, hzero 0⟩
  -- Only after the data limits have been identified do the dilations tend to infinity.
  have hkTop : Tendsto k atTop atTop := by
    exact tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop
  have hinv : Tendsto (fun n => (k n)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hkTop
  have hsmall (z : ℂ) : Tendsto (fun n => ‖(k n)⁻¹ • z‖) atTop (𝓝 0) := by
    simpa using ((hinv.smul (tendsto_const_nhds (x := z))).norm)
  have hd (z : ℂ) : Tendsto (fun n => deriv (G n) ((k n)⁻¹ • z)) atTop (𝓝 1) := by
    obtain ⟨C, hC, hdist⟩ := koebeHalfDiskQuotients
    have hb : ∀ᶠ n in atTop, ‖(k n)⁻¹ • z‖ ≤ θ / 2 :=
      (hsmall z).eventually (ge_mem_nhds (half_pos hθ))
    have hbound : ∀ᶠ n in atTop, ‖deriv (G n) ((k n)⁻¹ • z) - 1‖ ≤
        (C / θ) * ‖(k n)⁻¹ • z‖ := by
      filter_upwards [hb] with n hn
      have hz : (k n)⁻¹ • z ∈ closedBall (0 : ℂ) (θ / 2) :=
        mem_closedBall_zero_iff.mpr hn
      have h0 : (0 : ℂ) ∈ closedBall (0 : ℂ) (θ / 2) := mem_closedBall_self (by positivity)
      have h := (hdist (G n) 0 θ hθ (hG n) _ hz 0 h0).1
      simpa [hGder, div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm] using h
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) hbound
      (by simpa using (hsmall z).const_mul (C / θ))
  have hνt (z : ℂ) : Tendsto (fun n => ν n z) atTop (𝓝 (ω 0 : ℂ)) := by
    have h := (tendsto_const_nhds (x := (ω 0 : ℂ))).mul (((continuous_star.tendsto (1 : ℂ)).comp (hd z)).div
      (hd z) one_ne_zero)
    simpa [ν, CoefficientSpec.planeBeltramiPull, CoefficientSpec.beltramiPullValue, hphase]
      using (h : Tendsto _ atTop (𝓝 ((ω 0 : ℂ) * (star (1 : ℂ) / 1))))
  have hmem (z : ℂ) : ∀ᶠ n in atTop, z ∈ D n := by
    have h := hkTop.eventually_gt_atTop (‖z‖ / θ)
    filter_upwards [h] with n hn
    exact mem_ball_zero_iff.mpr ((div_lt_iff₀ hθ).mp hn)
  have hconst (m : ℕ) : EqOn (ν m) (fun _ => (ω 0 : ℂ)) (D m) := by
    intro z hz
    have ht : Tendsto (fun n => ν n z) atTop (𝓝 (ν m z)) :=
      tendsto_const_nhds.congr' ((hmem z).mono fun n hn => hagree m n ⟨hz, hn⟩)
    exact tendsto_nhds_unique ht (hνt z)
  refine ⟨ω 0, ⟨fun _ _ _ => Eventually.of_forall fun _ => subset_univ _, ?_⟩⟩
  intro K hK _
  obtain ⟨R, hR⟩ := hK.isBounded.subset_ball (0 : ℂ)
  obtain ⟨m, hm⟩ := (hkTop.eventually_gt_atTop (R / θ)).exists
  have hKD : K ⊆ D m := hR.trans (ball_subset_ball ((div_lt_iff₀ hθ).mp hm).le)
  obtain ⟨hI, hFi, ht⟩ := (hlocal m).2 K hK hKD
  have he : ν m =ᵐ[DiskSpec.planeArea.restrict K] (fun _ => (ω 0 : ℂ)) :=
    (ae_restrict_mem hK.measurableSet).mono fun z hz => hconst m (hKD hz)
  refine ⟨hI.congr he, hFi, ht.congr' (Eventually.of_forall fun i => integral_congr_ae ?_)⟩
  exact he.mono fun z hz => congrArg (fun w => ‖F i z - w‖) hz

end YeChenII
