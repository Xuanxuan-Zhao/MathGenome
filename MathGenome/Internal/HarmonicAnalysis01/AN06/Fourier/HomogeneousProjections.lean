import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.Fourier.HomogeneousProjections
import MathGenome.Internal.HarmonicAnalysis01.AN06.Convolution.Young
import MathGenome.Internal.HarmonicAnalysis01.AN06.Fourier.SchwartzFourier
import MathGenome.Internal.FourierSobolev.P102.U3.LittlewoodPaleyUpper

/-! Identification of the smooth homogeneous Littlewood–Paley blocks
with the integral projections of the paper. -/

noncomputable section

open MeasureTheory Filter
open scoped ContDiff ENNReal Topology

namespace AN06.Fourier.HomogeneousProjections

open P102.U3.Mihlin
open P102.U3.LittlewoodPaley
open P102.U2.CZLpData (Exponent StrongOperator)

abbrev Cutoff := @Specs.AN06.Fourier.HomogeneousProjections.Cutoff
abbrev blockKernel := @Specs.AN06.Fourier.HomogeneousProjections.blockKernel

private theorem isCutoff {d : ℕ} {χ : Euclidean d → ℝ} (hχ : Cutoff χ) :
    IsCutoff χ := by
  rcases hχ with ⟨hsmooth, hmono, hrange, hone, hzero⟩
  exact ⟨hsmooth, fun x y he => le_antisymm (hmono y x he.ge) (hmono x y he.le),
    hrange, hone, hzero⟩

theorem cutoff_partition :
    Specs.AN06.Fourier.HomogeneousProjections.cutoffPartitionType := by
  intro d _ χ hχ
  have hc := isCutoff hχ
  -- For a radius between two consecutive dyadic scales, block_hasSum
  -- telescopes the only two possible terms, including the boundary radii.
  exact ⟨hc, annulus_support hc, block_hasSum hc, block_finite_support hc,
    ⟨2, block_overlap hc⟩⟩

theorem locally_finite_blocks :
    Specs.AN06.Fourier.HomogeneousProjections.locallyFiniteBlocksType := by
  intro d _ χ hχ ξ hξ
  have hc := isCutoff hχ
  obtain ⟨k, hlo, hhi, _⟩ := block_support_pair hc ξ hξ
  have hscale : StrictMono scale :=
    zpow_right_strictMono₀ (by norm_num : (1 : ℝ) < 2)
  have hleft : scale (k - 1) < ‖ξ‖ := (hscale (by omega)).trans_le hlo
  have hright : ‖ξ‖ < scale (k + 2) := hhi.trans (hscale (by omega))
  have hleft' : ∀ᶠ ζ in 𝓝 ξ, scale (k - 1) < ‖ζ‖ :=
    (isOpen_lt continuous_const continuous_norm).mem_nhds hleft
  have hright' : ∀ᶠ ζ in 𝓝 ξ, ‖ζ‖ < scale (k + 2) :=
    (isOpen_lt continuous_norm continuous_const).mem_nhds hright
  refine ⟨Finset.Icc (k - 1) (k + 2), ?_⟩
  filter_upwards [hleft', hright'] with ζ hζlo hζhi j hj
  by_cases hjlo : j < k - 1
  · exact block_eq_zero_above hc j ζ
      ((scale_mono (show j + 1 ≤ k - 1 by omega)).trans hζlo.le)
  · have hjhi : k + 2 < j := by
      by_contra! hn
      exact hj (Finset.mem_Icc.mpr ⟨le_of_not_gt hjlo, hn⟩)
    exact block_eq_zero_below hc j ζ
      (hζhi.le.trans (scale_mono (show k + 2 ≤ j - 1 by omega)))

theorem smooth_compact_symbol :
    Specs.AN06.Fourier.HomogeneousProjections.smoothCompactSymbolType := by
  intro d _ χ hχ j
  have hη := annulus_annular (isCutoff hχ)
  exact ⟨symbol_smooth hη j,
    (isCompact_closedBall (0 : Euclidean d) (4 * scale j)).of_isClosed_subset
      isClosed_closure (symbol_tsupport hη j)⟩

theorem schwartz_block_kernel :
    Specs.AN06.Fourier.HomogeneousProjections.schwartzBlockKernelType := by
  intro d hd χ hχ j
  obtain ⟨hsmooth, hcompact⟩ := smooth_compact_symbol hd χ hχ j
  let g := hcompact.toSchwartzMap hsmooth
  let K := (schwartzFourier d).symm g
  have hK : (K : Euclidean d → ℂ) = blockKernel χ j :=
    funext (schwartzFourierInv_apply g)
  refine ⟨?_, K, hK, ?_⟩
  · exact K.integrable.congr (Eventually.of_forall (congrFun hK))
  · intro ξ
    change schwartzFourier d ((schwartzFourier d).symm g) ξ = _
    rw [ContinuousLinearEquiv.apply_symm_apply]
    rfl

section Convolution

variable {d : ℕ} {p : ℝ≥0∞}

private theorem convolution_congr_right {k f g : Euclidean d → ℂ}
    (hfg : f =ᵐ[volume] g) :
    Convolution.convolution k f = Convolution.convolution k g := by
  rw [Convolution.convolution_eq_measureTheory, Convolution.convolution_eq_measureTheory]
  exact MeasureTheory.convolution_congr _ EventuallyEq.rfl hfg

private theorem convolution_memLp (hd : 0 < d) (hp : 1 ≤ p)
    {k f : Euclidean d → ℂ} (hk : Integrable k volume) (hf : MemLp f p volume) :
    (∀ᵐ x ∂volume, Convolution.convolutionExistsAt k f x) ∧
      MemLp (Convolution.convolution k f) p volume ∧
      eLpNorm (Convolution.convolution k f) p volume ≤
        eLpNorm k 1 volume * eLpNorm f p volume :=
  Convolution.young hd 1 p p le_rfl hp hp (by simp) k f
    (memLp_one_iff_integrable.mpr hk) hf

variable [Fact (1 ≤ p)]

private def convolutionLpValue (hd : 0 < d) {k : Euclidean d → ℂ}
    (hk : Integrable k volume) (f : Lp (α := Euclidean d) ℂ p volume) :
    Lp (α := Euclidean d) ℂ p volume :=
  (convolution_memLp hd Fact.out hk (Lp.memLp f)).2.1.toLp (Convolution.convolution k f)

private theorem convolutionLpValue_ae (hd : 0 < d) {k : Euclidean d → ℂ}
    (hk : Integrable k volume) (f : Lp (α := Euclidean d) ℂ p volume) :
    (convolutionLpValue hd hk f : Euclidean d → ℂ) =ᵐ[volume]
      Convolution.convolution k f :=
  MemLp.coeFn_toLp _

/-- Young's inequality makes convolution by the fixed integrable kernel
continuous on Lᵖ. -/
private def convolutionLp (hd : 0 < d) {k : Euclidean d → ℂ} (hk : Integrable k volume) :
    Lp (α := Euclidean d) ℂ p volume →L[ℂ] Lp (α := Euclidean d) ℂ p volume := by
  refine LinearMap.mkContinuous
    { toFun := convolutionLpValue hd hk
      map_add' := ?_
      map_smul' := ?_ }
    (eLpNorm k 1 volume).toReal ?_
  · intro f g
    apply Lp.ext
    have hrep := convolution_congr_right (k := k) (Lp.coeFn_add f g)
    filter_upwards [convolutionLpValue_ae hd hk (f + g),
      convolutionLpValue_ae hd hk f, convolutionLpValue_ae hd hk g,
      Lp.coeFn_add (convolutionLpValue hd hk f) (convolutionLpValue hd hk g),
      (convolution_memLp hd Fact.out hk (Lp.memLp f)).1,
      (convolution_memLp hd Fact.out hk (Lp.memLp g)).1] with x hfg hf hg hadd hif hig
    rw [hfg, hrep, hadd, Pi.add_apply, hf, hg]
    rw [Convolution.convolutionExistsAt_iff_measureTheory] at hif hig
    simpa only [Convolution.convolution_eq_measureTheory] using hif.distrib_add hig
  · intro c f
    apply Lp.ext
    have hrep := convolution_congr_right (k := k) (Lp.coeFn_smul c f)
    filter_upwards [convolutionLpValue_ae hd hk (c • f), convolutionLpValue_ae hd hk f,
      Lp.coeFn_smul c (convolutionLpValue hd hk f)] with x hcf hf hsmul
    change convolutionLpValue hd hk (c • f) x = (c • convolutionLpValue hd hk f) x
    rw [hcf, hrep, hsmul, Pi.smul_apply, hf]
    simp only [Convolution.convolution_eq_measureTheory, MeasureTheory.convolution_smul,
      Pi.smul_apply]
  · intro f
    change ‖convolutionLpValue hd hk f‖ ≤ _
    unfold convolutionLpValue
    rw [Lp.norm_toLp, Lp.norm_def, ← ENNReal.toReal_mul]
    apply ENNReal.toReal_mono
    · exact ENNReal.mul_ne_top (memLp_one_iff_integrable.mpr hk).eLpNorm_ne_top
        (Lp.memLp f).eLpNorm_ne_top
    · exact (convolution_memLp hd Fact.out hk (Lp.memLp f)).2.2

private theorem convolutionLp_ae (hd : 0 < d) {k : Euclidean d → ℂ}
    (hk : Integrable k volume) {f : Euclidean d → ℂ} (hf : MemLp f p volume) :
    (convolutionLp hd hk (hf.toLp f) : Euclidean d → ℂ) =ᵐ[volume]
      Convolution.convolution k f := by
  change (convolutionLpValue hd hk (hf.toLp f) : Euclidean d → ℂ) =ᵐ[volume] _
  exact (convolutionLpValue_ae hd hk (hf.toLp f)).trans
    (convolution_congr_right hf.coeFn_toLp).eventuallyEq

end Convolution

/-- The released Lᵖ projection and the convolution have the same Schwartz
inputs by agreement with the L² multiplier and injectivity of Plancherel. -/
private theorem projection_schwartz {d : ℕ} {χ : Euclidean d → ℝ}
    (p : Exponent) (j : ℤ) (hproj : HasLpSymbol p (symbol (annulus χ) j)
      (projection p (annulus χ) j)) (K f : Schwartz d)
    (hK : ∀ ξ, schwartzFourier d K ξ = (block χ j ξ : ℂ)) :
    (projection p (annulus χ) j (f.toLp p.val volume) : Euclidean d → ℂ)
      =ᵐ[volume] Convolution.convolution (⇑K) (⇑f) := by
  obtain ⟨T, hT, hA⟩ := hproj
  let u := schwartzConvolution K f
  have hFourier : ∀ ξ, schwartzFourier d u ξ =
      (block χ j ξ : ℂ) * schwartzFourier d f ξ := by
    intro ξ
    rw [schwartzFourier_apply u, schwartzFourier_apply f, ← hK ξ, schwartzFourier_apply K,
      show (u : Euclidean d → ℂ) = Convolution.convolution (⇑K) (⇑f) from
        funext (schwartzConvolution_apply K f)]
    exact schwartz_fourier_convolution K f ξ
  have hTu : T (f.toLp 2 volume) = u.toLp 2 volume := by
    apply (l2Fourier d).injective
    apply Lp.ext
    have hTf := hT (f.toLp 2 volume)
    change ((l2Fourier d (T (f.toLp 2 volume))) : Euclidean d → ℂ) =ᵐ[volume]
      (fun ξ => (block χ j ξ : ℂ) * l2Fourier d (f.toLp 2 volume) ξ) at hTf
    rw [l2Fourier_toLp f] at hTf
    rw [l2Fourier_toLp u]
    filter_upwards [hTf, (schwartzFourier d f).coeFn_toLp 2 volume,
      (schwartzFourier d u).coeFn_toLp 2 volume] with ξ hξ hfξ huξ
    rw [hξ, hfξ, huξ, hFourier ξ]
  have hAgree : (projection p (annulus χ) j (f.toLp p.val volume) : Euclidean d → ℂ)
      =ᵐ[volume] T (f.toLp 2 volume) :=
    hA f (f.memLp p.val volume) (f.memLp 2 volume)
  rw [hTu] at hAgree
  exact hAgree.trans ((u.coeFn_toLp 2 volume).trans
    (Filter.Eventually.of_forall (schwartzConvolution_apply K f)))

theorem projection_eq_convolution :
    Specs.AN06.Fourier.HomogeneousProjections.projectionEqConvolutionType := by
  intro d hd χ hχ p j f hf
  obtain ⟨hk, K, hK, hFourier⟩ := schwartz_block_kernel hd χ hχ j
  have hproj := projections d hd (annulus χ)
    (annulus_annular (isCutoff hχ)) p j
  have hDense : DenseRange (fun g : Schwartz d => g.toLp p.val volume) :=
    SchwartzMap.denseRange_toLpCLM p.lt_top.ne
  let C : StrongOperator d p := convolutionLp hd hk
  have hEq : (projection p (annulus χ) j : StrongOperator d p) = C := by
    apply ContinuousLinearMap.ext
    have hm := hDense.equalizer (projection p (annulus χ) j).continuous C.continuous
      (show (fun g : Schwartz d => projection p (annulus χ) j (g.toLp p.val volume)) =
          (fun g : Schwartz d => C (g.toLp p.val volume)) by
        funext g
        apply Lp.ext
        have h := projection_schwartz p j hproj K g hFourier
        rw [hK] at h
        exact h.trans (convolutionLp_ae hd hk (g.memLp p.val volume)).symm)
    exact congrFun hm
  refine ⟨(convolution_memLp hd p.one_lt.le hk hf).1, ?_⟩
  rw [hEq]
  exact convolutionLp_ae hd hk hf

end AN06.Fourier.HomogeneousProjections
