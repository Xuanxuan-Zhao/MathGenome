import MathGenome.Internal.HarmonicAnalysis01.AN06.Maximal.HardyLittlewood
import MathGenome.Internal.HarmonicAnalysis01.AN06.SingularIntegrals.Cotlar
import MathGenome.Internal.HarmonicAnalysis01.AN06.SingularIntegrals.StandardBounds
import MathGenome.Internal.HarmonicAnalysis01.AN06.SingularIntegrals.TruncationRealization
import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.SingularIntegrals.StrongTruncation
import Mathlib.Analysis.Normed.Lp.SmoothApprox

/-! Strong bounds for the radial maximal truncation of a two-variable standard kernel. -/

open MeasureTheory Filter
open scoped ContDiff ENNReal NNReal Topology

namespace AN06.SingularIntegrals

open AN06.Fourier (Euclidean)
open AN06.Maximal (centeredBallMaximal centeredBallMaximal_measurable
  centeredBallMaximal_strong_finite centeredBall_cube_maximal_comparison)

noncomputable section

variable {d : ℕ}

/-- The centered-ball bound in terms of the seminorm of the extended-valued function. -/
private theorem scaled_centered_ball_bound (hd : 0 < d) (r : ℝ) (hr : 1 < r)
    (B : ℝ≥0) :
    ∃ C : ℝ≥0, ∀ (f : Euclidean d → ℂ), MemLp f (ENNReal.ofReal r) volume →
      eLpNorm (fun x => (B : ℝ≥0∞) * centeredBallMaximal f x) (ENNReal.ofReal r) volume ≤
        (C : ℝ≥0∞) * eLpNorm f (ENNReal.ofReal r) volume := by
  obtain ⟨M, hM⟩ := centeredBallMaximal_strong_finite d hd r hr
  refine ⟨B * M, fun f hf => ?_⟩
  have hm := (centeredBallMaximal_measurable d hd f).aestronglyMeasurable (μ := volume)
  have hr₀ : 0 < r := zero_lt_one.trans hr
  rw [eLpNorm_const_mul_ennreal hm,
    eLpNorm_eq_lintegral_rpow_enorm_toReal (ENNReal.ofReal_pos.mpr hr₀).ne'
      ENNReal.ofReal_ne_top hm, ENNReal.toReal_ofReal hr₀.le, ENNReal.coe_mul, mul_assoc]
  simp only [enorm_eq_self]
  exact mul_le_mul' le_rfl (hM f hf).1

/-- The complex scalar representative of the positive power of the modulus. -/
private theorem norm_rpow_memLp {p q : ℝ≥0∞} {g : Euclidean d → ℂ}
    (hg : MemLp g p volume) {δ : ℝ} (hδ : 0 < δ)
    (hq : q * ENNReal.ofReal δ = p) :
    let gδ : Euclidean d → ℂ := fun x => ((‖g x‖ ^ δ : ℝ) : ℂ)
    MemLp gδ q volume ∧ eLpNorm gδ q volume = (eLpNorm g p volume) ^ δ := by
  dsimp only
  have hm := (hg.aestronglyMeasurable.norm.aemeasurable.pow_const δ).aestronglyMeasurable
  have hmc := Complex.continuous_ofReal.comp_aestronglyMeasurable hm
  have heq :
      eLpNorm (fun x => ((‖g x‖ ^ δ : ℝ) : ℂ)) q volume = (eLpNorm g p volume) ^ δ := by
    rw [← hq, ← eLpNorm_norm_rpow g hg.aestronglyMeasurable hδ]
    exact eLpNorm_congr_norm_ae hmc hm (Eventually.of_forall fun x => Complex.norm_real _)
  exact ⟨heq.trans_lt ((ENNReal.rpow_lt_top_iff_of_pos hδ).mpr hg.eLpNorm_lt_top), heq⟩

/-- Cotlar's estimate and the strong operator bound give a common constant on tests. -/
private theorem maximal_truncation_bound_on_tests
    (hd : 0 < d) {T : Operator d} {K : Kernel d} {α : ℝ} {A : ℝ≥0}
    (hK : StandardKernel T K α A) (p : Exponent) :
    ∃ C : ℝ≥0, ∀ (f : Euclidean d → ℂ), ContDiff ℝ ((⊤ : ℕ∞) : ℕ∞ω) f → HasCompactSupport f →
      eLpNorm (maximalTruncation K f) p.val volume ≤ (C : ℝ≥0∞) * eLpNorm f p.val volume := by
  obtain ⟨_, B, _, _, _, hB, hcomp⟩ := centeredBall_cube_maximal_comparison hd
  obtain ⟨C₀, _, hCotlar⟩ := cotlar_inequality d hd T K α A hK (1 / 2) (by norm_num) (by norm_num)
  obtain ⟨_, _, hstrong⟩ := standard_bounds
  obtain ⟨_, R, _, _, _, hR, _, _⟩ := hstrong d hd T K α A hK
  let Rₚ : StrongOperator d p := R p
  have hp : 1 < p.val.toReal := by
    simpa using (ENNReal.toReal_lt_toReal ENNReal.one_ne_top p.lt_top.ne).mpr p.one_lt
  let q := ENNReal.ofReal (p.val.toReal * 2)
  have hpval := ENNReal.ofReal_toReal p.lt_top.ne
  have hq₂ : q = p.val * ENNReal.ofReal 2 := by
    dsimp only [q]
    rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, hpval]
  have hqδ : q * ENNReal.ofReal (1 / 2) = p.val := by
    dsimp only [q]
    rw [← ENNReal.ofReal_mul (by positivity), show p.val.toReal * 2 * (1 / 2) =
      p.val.toReal by ring, hpval]
  let b := B.toNNReal
  have hb : (b : ℝ≥0∞) = B := ENNReal.coe_toNNReal hB.ne
  obtain ⟨C₁, hC₁⟩ := scaled_centered_ball_bound hd p.val.toReal hp b
  obtain ⟨C₂, hC₂⟩ := scaled_centered_ball_bound hd (p.val.toReal * 2) (by linarith) b
  refine ⟨C₀ * (C₂ ^ 2 * ‖Rₚ‖₊ + C₁), fun f hfs hfc => ?_⟩
  have hf : MemLp f p.val volume := hfs.continuous.memLp_of_hasCompactSupport hfc
  have hf₂ : MemLp f 2 volume := hfs.continuous.memLp_of_hasCompactSupport hfc
  let g : Euclidean d → ℂ := Rₚ (hf.toLp f)
  let gδ : Euclidean d → ℂ := fun x => ((‖g x‖ ^ (1 / 2 : ℝ) : ℝ) : ℂ)
  obtain ⟨hgδ, hnormδ⟩ := norm_rpow_memLp (Lp.memLp (Rₚ (hf.toLp f)))
    (by norm_num : (0 : ℝ) < 1 / 2) hqδ
  let F : Euclidean d → ℝ≥0∞ := fun x => (b : ℝ≥0∞) * centeredBallMaximal f x
  let G : Euclidean d → ℝ≥0∞ := fun x => (b : ℝ≥0∞) * centeredBallMaximal gδ x
  let G₂ : Euclidean d → ℝ≥0∞ := fun x => G x ^ (2 : ℝ)
  have hF : eLpNorm F p.val volume ≤ (C₁ : ℝ≥0∞) * eLpNorm f p.val volume := by
    simpa only [hpval] using hC₁ f (hpval.symm ▸ hf)
  have hG : eLpNorm G q volume ≤ (C₂ : ℝ≥0∞) * (eLpNorm g p.val volume) ^ (1 / 2 : ℝ) :=
    (hC₂ gδ hgδ).trans_eq (congrArg (fun u : ℝ≥0∞ => (C₂ : ℝ≥0∞) * u) hnormδ)
  have hGm : Measurable G := measurable_const.mul (centeredBallMaximal_measurable d hd gδ)
  have hG₂ : eLpNorm G₂ p.val volume ≤ (C₂ : ℝ≥0∞) ^ 2 * eLpNorm g p.val volume := by
    have heq : eLpNorm G₂ p.val volume = (eLpNorm G q volume) ^ (2 : ℝ) := by
      simpa only [G₂, enorm_eq_self, hq₂] using eLpNorm_enorm_rpow (p := p.val) G
        (hGm.aestronglyMeasurable (μ := volume)) (by norm_num : (0 : ℝ) < 2)
    rw [heq]
    refine (ENNReal.rpow_le_rpow hG (by norm_num)).trans_eq ?_
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul,
      show (1 / 2 : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one, ENNReal.rpow_two]
  have hgnorm : eLpNorm g p.val volume ≤ ‖Rₚ‖ₑ * eLpNorm f p.val volume := by
    change eLpNorm (⇑(Rₚ (hf.toLp f))) p.val volume ≤ _
    rw [← Lp.enorm_def, ← Lp.enorm_toLp hf]
    exact Rₚ.le_opENorm (hf.toLp f)
  have hcube (u : Euclidean d → ℂ) (x : Euclidean d) :
      Specs.AN06.Geometry.cubeMaximalValue u x ≤ (b : ℝ≥0∞) * centeredBallMaximal u x := by
    rw [hb]
    exact (hcomp u x).2
  have hpoint (x : Euclidean d) :
      maximalTruncation K f x ≤ (C₀ : ℝ≥0∞) * (G₂ + F) x := by
    have h := hCotlar f hfs hfc x
    dsimp only at h
    rw [← cubeMaximal_norm_rpow_congr (hR p f hf hf₂) (1 / 2),
      show (1 / (1 / 2) : ℝ) = 2 by norm_num] at h
    refine h.trans (mul_le_mul' le_rfl (add_le_add ?_ ?_))
    · exact ENNReal.rpow_le_rpow (hcube gδ x) (by norm_num)
    · exact hcube f x
  have hFm : Measurable F := measurable_const.mul (centeredBallMaximal_measurable d hd f)
  have hsum : Measurable (G₂ + F) := (hGm.pow_const (2 : ℝ)).add hFm
  have hmax := maximalTruncation_measurable hd hK.measurable hK.size p.one_lt.le p.lt_top hf
  calc
    eLpNorm (maximalTruncation K f) p.val volume ≤
        eLpNorm (fun x => (C₀ : ℝ≥0∞) * (G₂ + F) x) p.val volume :=
      eLpNorm_mono_enorm_ae hmax.aestronglyMeasurable
        (Eventually.of_forall fun x => by simpa only [enorm_eq_self] using hpoint x)
    _ = (C₀ : ℝ≥0∞) * eLpNorm (G₂ + F) p.val volume :=
      eLpNorm_const_mul_ennreal hsum.aestronglyMeasurable
    _ ≤ (C₀ : ℝ≥0∞) * (eLpNorm G₂ p.val volume + eLpNorm F p.val volume) :=
      mul_le_mul' le_rfl (eLpNorm_add_le p.one_lt.le)
    _ ≤ (C₀ : ℝ≥0∞) * (((C₂ : ℝ≥0∞) ^ 2 * ‖Rₚ‖ₑ) * eLpNorm f p.val volume +
        (C₁ : ℝ≥0∞) * eLpNorm f p.val volume) := by
      rw [mul_assoc ((C₂ : ℝ≥0∞) ^ 2)]
      exact mul_le_mul' le_rfl (add_le_add (hG₂.trans (mul_le_mul' le_rfl hgnorm)) hF)
    _ = ((C₀ * (C₂ ^ 2 * ‖Rₚ‖₊ + C₁) : ℝ≥0) : ℝ≥0∞) * eLpNorm f p.val volume := by
      rw [ENNReal.coe_mul, ENNReal.coe_add, ENNReal.coe_mul, ENNReal.coe_pow,
        mul_assoc (C₀ : ℝ≥0∞), add_mul]
      rfl

/-- Fatou passes the test bound to the same integral supremum on all inputs. -/
private theorem maximal_truncation_bound_of_tests (hd : 0 < d)
    {K : Kernel d} {A : ℝ≥0} (hm : KernelMeasurable K) (hs : KernelSize K A)
    (p : Exponent) {C : ℝ≥0}
    (hC : ∀ (g : Euclidean d → ℂ), ContDiff ℝ ((⊤ : ℕ∞) : ℕ∞ω) g → HasCompactSupport g →
      eLpNorm (maximalTruncation K g) p.val volume ≤ (C : ℝ≥0∞) * eLpNorm g p.val volume)
    {f : Euclidean d → ℂ} (hf : MemLp f p.val volume) :
    eLpNorm (maximalTruncation K f) p.val volume ≤ (C : ℝ≥0∞) * eLpNorm f p.val volume := by
  have hp₀ := (zero_lt_one.trans p.one_lt).ne'
  have hr := ENNReal.toReal_pos hp₀ p.lt_top.ne
  obtain ⟨v, hv, hvl⟩ := mem_closure_iff_seq_limit.mp
    (Lp.dense_hasCompactSupport_contDiff (F := ℂ) (μ := (volume : Measure (Euclidean d)))
      p.lt_top.ne (hf.toLp f))
  choose g hgv hgc hgs using hv
  have hg (n : ℕ) : MemLp (g n) p.val volume :=
    (hgs n).continuous.memLp_of_hasCompactSupport (hgc n)
  have hvg (n : ℕ) : (hg n).toLp (g n) = v n :=
    Lp.ext ((hg n).coeFn_toLp.trans (hgv n).symm)
  have hgl : Tendsto (fun n => (hg n).toLp (g n)) atTop (𝓝 (hf.toLp f)) := by
    simpa only [hvg] using hvl
  have hnorm : Tendsto (fun n => eLpNorm (g n) p.val volume) atTop
      (𝓝 (eLpNorm f p.val volume)) := by
    simpa only [Lp.enorm_toLp] using hgl.enorm
  have hmeas {u : Euclidean d → ℂ} (hu : MemLp u p.val volume) :=
    maximalTruncation_measurable hd hm hs p.one_lt.le p.lt_top hu
  have hmoment {u : Euclidean d → ℂ} (hu : MemLp u p.val volume) :
      eLpNorm (maximalTruncation K u) p.val volume =
        (∫⁻ x, maximalTruncation K u x ^ p.val.toReal) ^ p.val.toReal⁻¹ := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp₀ p.lt_top.ne (hmeas hu).aestronglyMeasurable]
    simp only [enorm_eq_self, one_div]
  have hpoint (x : Euclidean d) : maximalTruncation K f x ^ p.val.toReal ≤
      liminf (fun n => maximalTruncation K (g n) x ^ p.val.toReal) atTop := by
    have heq : (liminf (fun n => maximalTruncation K (g n) x) atTop) ^ p.val.toReal =
        liminf (fun n => maximalTruncation K (g n) x ^ p.val.toReal) atTop :=
      (ENNReal.orderIsoRpow p.val.toReal hr).liminf_apply
        (by isBoundedDefault) (by isBoundedDefault) (by isBoundedDefault) (by isBoundedDefault)
    rw [← heq]
    exact ENNReal.rpow_le_rpow
      (maximalTruncation_le_liminf hd hm hs p.one_lt.le p.lt_top g hg hf hgl x) hr.le
  have hlim := (ENNReal.continuous_rpow_const (y := p.val.toReal)).tendsto
    ((C : ℝ≥0∞) * eLpNorm f p.val volume) |>.comp
      (ENNReal.Tendsto.const_mul hnorm (Or.inr ENNReal.coe_ne_top))
  rw [hmoment hf, ENNReal.rpow_inv_le_iff hr]
  calc
    (∫⁻ x, maximalTruncation K f x ^ p.val.toReal) ≤
        ∫⁻ x, liminf (fun n => maximalTruncation K (g n) x ^ p.val.toReal) atTop :=
      lintegral_mono hpoint
    _ ≤ liminf (fun n => ∫⁻ x, maximalTruncation K (g n) x ^ p.val.toReal) atTop :=
      lintegral_liminf_le fun n => (hmeas (hg n)).pow_const _
    _ ≤ liminf (fun n => ((C : ℝ≥0∞) * eLpNorm (g n) p.val volume) ^ p.val.toReal) atTop :=
      liminf_le_liminf (Eventually.of_forall fun n =>
        (ENNReal.rpow_inv_le_iff hr).mp ((hmoment (hg n)).symm ▸ hC (g n) (hgs n) (hgc n)))
    _ = _ := hlim.liminf_eq

/-- Strong `L^p` bounds for the integral supremum and each positive-radius cutoff. -/
theorem strong_truncation : Specs.AN06.SingularIntegrals.strongTruncationType := by
  intro d hd T K α A hK p
  obtain ⟨C, hC⟩ := maximal_truncation_bound_on_tests hd hK p
  refine ⟨C, fun f hf => ?_⟩
  have hm := maximalTruncation_measurable hd hK.measurable hK.size p.one_lt.le p.lt_top hf
  have hb := maximal_truncation_bound_of_tests hd hK.measurable hK.size p hC hf
  have hbfin := hb.trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top hf.eLpNorm_lt_top)
  have hp₀ := (zero_lt_one.trans p.one_lt).ne'
  have hr := ENNReal.toReal_pos hp₀ p.lt_top.ne
  have hint : (∫⁻ x, maximalTruncation K f x ^ p.val.toReal) < (⊤ : ℝ≥0∞) := by
    simpa only [enorm_eq_self] using lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top
      hp₀ p.lt_top.ne hbfin
  have hfinite : ∀ᵐ x ∂volume, maximalTruncation K f x < (⊤ : ℝ≥0∞) := by
    filter_upwards [ae_lt_top (hm.pow_const p.val.toReal) hint.ne] with x hx
    exact (ENNReal.rpow_lt_top_iff_of_pos hr).mp hx
  have hreal := hm.ennreal_toReal.aestronglyMeasurable (μ := volume)
  have hnorm : eLpNorm (fun x => (maximalTruncation K f x).toReal) p.val volume =
      eLpNorm (maximalTruncation K f) p.val volume :=
    eLpNorm_congr_enorm_ae hreal hm.aestronglyMeasurable
      (hfinite.mono fun x hx => by rw [Real.enorm_toReal hx.ne, enorm_eq_self])
  refine ⟨hm, hfinite, hnorm.trans_lt hbfin, hnorm.trans_le hb, fun ε hε => ?_⟩
  have hrad : Measurable (radialTruncation K f ε) :=
    radialTruncation_measurable hK.measurable hf.aestronglyMeasurable hε
  have hle : eLpNorm (radialTruncation K f ε) p.val volume ≤
      eLpNorm (maximalTruncation K f) p.val volume :=
    eLpNorm_mono_enorm_ae hrad.aestronglyMeasurable (Eventually.of_forall fun x => by
      rw [enorm_eq_self]
      exact le_iSup₂_of_le ε hε le_rfl)
  exact ⟨hle.trans_lt hbfin, hle.trans hb⟩

end

end AN06.SingularIntegrals
