import MathGenome.Internal.HarmonicAnalysis02.Specs.FourierAN06.Scales.WaveletSynthesisBound
import MathGenome.Internal.HarmonicAnalysis02.FourierAN06.Scales.WaveletCoefficients
import MathGenome.Internal.HarmonicAnalysis01.AN06.Maximal.VectorFeffermanStein
import MathGenome.Internal.FunctionalAnalysis.ExpandedFA.PartIV.HardyWeightedKernel
import Batteries.Tactic.OpenPrivate

/-! Estimates for finite synthesis with the Meyer wavelets. -/

noncomputable section

open MeasureTheory Set
open scoped ENNReal NNReal FourierTransform RealInnerProductSpace

namespace FourierAN06.Scales

open Specs.AN06.Fourier
open Specs.FourierAN06.Scales (CompactSymbol AnnularSymbol blockFun frequencyTest dyadicWeight)
open _root_.FourierAN06.Meyer.Spec
  (Translation BinaryType WaveletType HomogeneousIndex InhomogeneousIndex
    EuclideanL2 LineFunctions TensorMultiresolution translationVector)

abbrev homogeneousFiniteSynthesis := @Specs.FourierAN06.Scales.homogeneousFiniteSynthesis
abbrev inhomogeneousFiniteSynthesis := @Specs.FourierAN06.Scales.inhomogeneousFiniteSynthesis

variable {d : ℕ}

/-! ## Fourier projection and spatial decay -/

private def character (v w : Euclidean d) : ℂ :=
  Complex.exp (↑(-2 * Real.pi * inner ℝ v w) * Complex.I)

private theorem fourier_dyadicSchwartz (j : ℤ) (k : Translation d) (u : Schwartz d)
    (ξ : Euclidean d) :
    (𝓕 (Meyer.dyadicSchwartz j k u) : Schwartz d) ξ =
      (((2 : ℝ) ^ ((j : ℝ) * (d : ℝ) / 2)) * (((2 : ℝ) ^ j) ^ d)⁻¹) •
        (character (translationVector k) ((2 : ℝ) ^ (-j) • ξ) *
          (𝓕 u : Schwartz d) ((2 : ℝ) ^ (-j) • ξ)) := by
  let a : ℝ := 2 ^ j
  let c : ℝ := 2 ^ ((j : ℝ) * (d : ℝ) / 2)
  let v : Euclidean d := translationVector k
  have ha : 0 < a := by dsimp [a]; positivity
  have hz : (2 : ℝ) ^ (-j) = a⁻¹ := zpow_neg _ _
  rw [congrFun (SchwartzMap.fourier_coe _) ξ, hz,
    congrFun (SchwartzMap.fourier_coe _) (a⁻¹ • ξ)]
  change 𝓕 (fun x => c • u (a • x - v)) ξ = _
  have hscale : 𝓕 (fun x => c • u (a • x - v)) ξ =
      (c * (a ^ d)⁻¹) • 𝓕 (fun x => u (x - v)) (a⁻¹ • ξ) := by
    rw [Real.fourier_eq', Real.fourier_eq']
    let g (y : Euclidean d) : ℂ := character y (a⁻¹ • ξ) * u (y - v)
    have hfun (x : Euclidean d) :
        character x ξ • (c • u (a • x - v)) = c • g (a • x) := by
      have harg : inner ℝ (a • x) (a⁻¹ • ξ) = inner ℝ x ξ := by
        rw [real_inner_smul_left, real_inner_smul_right, ← mul_assoc, mul_inv_cancel₀ ha.ne',
          one_mul]
      simp only [g, character, harg, smul_comm (M := ℂ) _ c, smul_eq_mul]
    change (∫ x, character x ξ • (c • u (a • x - v))) =
      (c * (a ^ d)⁻¹) • ∫ x, character x (a⁻¹ • ξ) • u (x - v)
    simp only [hfun]
    rw [integral_smul, Measure.integral_comp_smul_of_nonneg volume g a (hR := ha.le), smul_smul]
    simp [g, smul_eq_mul]
  rw [hscale, Real.fourier_eq', Real.fourier_eq']
  congr 1
  let w := a⁻¹ • ξ
  change (∫ x, character x w * u (x - v)) =
    character v w * ∫ x, character x w * u x
  rw [← integral_const_mul,
    ← integral_sub_right_eq_self (fun x => character v w * (character x w * u x)) v
      (μ := volume)]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun x => by
    have hχ : character x w = character v w * character (x - v) w := by
      simp only [character, ← Complex.exp_add, inner_sub_left]
      congr 1
      push_cast
      ring
    dsimp only
    rw [hχ, mul_assoc]

private def project (m : CompactSymbol d) : Schwartz d →L[ℂ] Schwartz d :=
  SchwartzMap.fourierMultiplierCLM ℂ (m : Euclidean d → ℂ)

private theorem fourier_project (m : CompactSymbol d) (u : Schwartz d) (ξ : Euclidean d) :
    (𝓕 (project m u) : Schwartz d) ξ = m ξ * (𝓕 u : Schwartz d) ξ := by
  unfold project
  rw [SchwartzMap.fourierMultiplierCLM_apply, FourierTransform.fourier_fourierInv_eq,
    SchwartzMap.smulLeftCLM_apply_apply (m.compactSupport.hasTemperateGrowth m.smooth)]
  rfl

private theorem project_dyadicSchwartz (m n : CompactSymbol d) (j : ℤ) (k : Translation d)
    (u : Schwartz d) (hm : ∀ ξ, m ξ = n ((2 : ℝ) ^ (-j) • ξ)) :
    project m (Meyer.dyadicSchwartz j k u) = Meyer.dyadicSchwartz j k (project n u) := by
  apply (FourierTransform.fourierCLE ℂ (Schwartz d)).injective
  ext1 ξ
  change (𝓕 (project m (Meyer.dyadicSchwartz j k u)) : Schwartz d) ξ =
    (𝓕 (Meyer.dyadicSchwartz j k (project n u)) : Schwartz d) ξ
  rw [fourier_project, fourier_dyadicSchwartz, fourier_dyadicSchwartz, fourier_project, hm]
  simp only [Complex.real_smul]
  ring

private theorem project_dyadicSchwartz_eq_zero (m : CompactSymbol d) (j : ℤ)
    (k : Translation d) (u : Schwartz d)
    (hm : ∀ ξ, m ξ = 0 ∨ (𝓕 u : Schwartz d) ((2 : ℝ) ^ (-j) • ξ) = 0) :
    project m (Meyer.dyadicSchwartz j k u) = 0 := by
  apply (FourierTransform.fourierCLE ℂ (Schwartz d)).injective
  ext1 ξ
  change (𝓕 (project m (Meyer.dyadicSchwartz j k u)) : Schwartz d) ξ =
    (𝓕 (0 : Schwartz d) : Schwartz d) ξ
  rw [fourier_project, fourier_dyadicSchwartz, FourierTransform.fourier_zero,
    zero_apply]
  rcases hm ξ with h | h <;> simp only [h, mul_zero, zero_mul, smul_zero]

private theorem blockFun_of_schwartz (m : CompactSymbol d) (u : Schwartz d) (x : Euclidean d) :
    blockFun m (u : Tempered.Distribution d) x = project m u x := by
  change (𝓕 (u : Tempered.Distribution d) : Tempered.Distribution d) (frequencyTest m x) = _
  rw [TemperedDistribution.fourier_toTemperedDistributionCLM_eq]
  have h := SchwartzMap.toTemperedDistributionCLM_apply_apply
    volume (𝓕 u : Schwartz d) (frequencyTest m x)
  refine h.trans ?_
  unfold project
  rw [SchwartzMap.fourierMultiplierCLM_apply, congrFun (SchwartzMap.fourierInv_coe _) x,
    Real.fourierInv_eq']
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun ξ => by
    change frequencyTest m x ξ • (𝓕 u : Schwartz d) ξ =
      Complex.exp (↑(2 * Real.pi * inner ℝ ξ x) * Complex.I) •
        SchwartzMap.smulLeftCLM ℂ (m : Euclidean d → ℂ) (𝓕 u) ξ
    have htest : frequencyTest m x ξ =
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (dot x ξ : ℝ)) * m ξ := rfl
    rw [htest, SchwartzMap.smulLeftCLM_apply_apply
      (m.compactSupport.hasTemperateGrowth m.smooth)]
    have harg : 2 * (Real.pi : ℂ) * Complex.I * (dot x ξ : ℝ) =
        (↑(2 * Real.pi * inner ℝ ξ x) : ℂ) * Complex.I := by
      rw [show dot x ξ = inner ℝ ξ x from real_inner_comm _ _]
      push_cast
      ring
    rw [harg]
    simp only [smul_eq_mul, mul_assoc]

private theorem dyadicDilate_rescale (m : CompactSymbol d) (l j : ℤ) (ξ : Euclidean d) :
    m.dyadicDilate l ξ = m.dyadicDilate (l - j) ((2 : ℝ) ^ (-j) • ξ) := by
  change m ((2 : ℝ) ^ (-l) • ξ) = m ((2 : ℝ) ^ (-(l - j)) • ((2 : ℝ) ^ (-j) • ξ))
  rw [smul_smul, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
  congr 3
  omega

private theorem norm_dyadic_rescale (l j : ℤ) (ξ : Euclidean d) :
    ‖(2 : ℝ) ^ (-l) • ξ‖ = (2 : ℝ) ^ (j - l) * ‖(2 : ℝ) ^ (-j) • ξ‖ := by
  rw [← Real.norm_of_nonneg (by positivity : 0 ≤ (2 : ℝ) ^ (j - l)), ← norm_smul,
    smul_smul, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
  rw [show j - l + -j = -l by omega]

private theorem scale_gap_of_overlap {r R : ℝ} {l j B : ℤ} {ξ : Euclidean d}
    (hr : 0 < r) (hB : R < (2 : ℝ) ^ B * r)
    (hl : r ≤ ‖(2 : ℝ) ^ (-l) • ξ‖) (hj : ‖(2 : ℝ) ^ (-j) • ξ‖ ≤ R) :
    l - j ≤ B := by
  by_contra! hlt
  have hs : (2 : ℝ) ^ B ≤ (2 : ℝ) ^ (l - j) :=
    zpow_le_zpow_right₀ (by norm_num) hlt.le
  rw [norm_dyadic_rescale j l] at hj
  linarith [mul_le_mul_of_nonneg_right hs hr.le,
    mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ (2 : ℝ) ^ (l - j))]

private theorem exists_scale_gap (r R : ℝ) (hr : 0 < r) :
    ∃ B : ℕ, R < (2 : ℝ) ^ (B : ℤ) * r := by
  obtain ⟨B, hB⟩ := pow_unbounded_of_one_lt (R / r) (by norm_num : (1 : ℝ) < 2)
  exact ⟨B, by simpa using (div_lt_iff₀ hr).mp hB⟩

private theorem annular_project_zero_of_scale_gap
    (m : AnnularSymbol d) (u : Schwartz d) {r R : ℝ} (hr : 0 < r)
    (hu : ∀ ξ, (𝓕 u : Schwartz d) ξ ≠ 0 → r ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ R)
    {B l j : ℤ} (hB₁ : R < (2 : ℝ) ^ B * m.innerRadius)
    (hB₂ : m.outerRadius < (2 : ℝ) ^ B * r)
    (hgap : l - j ∉ Set.Icc (-B) B) (k : Translation d) :
    project (m.toCompactSymbol.dyadicDilate l) (Meyer.dyadicSchwartz j k u) = 0 := by
  apply project_dyadicSchwartz_eq_zero
  intro ξ
  by_contra! h
  obtain ⟨hm, hu'⟩ := h
  have hm' := m.support_subset
    (subset_closure (show (2 : ℝ) ^ (-l) • ξ ∈ Function.support m.toFun from hm))
  have h₁ := scale_gap_of_overlap m.innerRadius_pos hB₁ hm'.1 (hu _ hu').2
  have h₂ := scale_gap_of_overlap hr hB₂ (hu _ hu').1 hm'.2
  exact hgap ⟨by omega, h₁⟩

private theorem project_zero_of_low_symbol
    (m : CompactSymbol d) (u : Schwartz d) {r R : ℝ} (hr : 0 < r)
    (hm : ∀ ξ, m ξ ≠ 0 → ‖ξ‖ ≤ R)
    (hu : ∀ ξ, (𝓕 u : Schwartz d) ξ ≠ 0 → r ≤ ‖ξ‖)
    {B j : ℤ} (hB : R < (2 : ℝ) ^ B * r) (hj : B < j) (k : Translation d) :
    project m (Meyer.dyadicSchwartz j k u) = 0 := by
  apply project_dyadicSchwartz_eq_zero
  intro ξ
  by_contra! h
  have h₁ : ‖(2 : ℝ) ^ (-(0 : ℤ)) • ξ‖ ≤ R := by simpa using hm ξ h.1
  have h₂ := scale_gap_of_overlap hr hB (hu _ h.2) h₁
  omega

private theorem project_zero_of_low_wavelet
    (m : AnnularSymbol d) (u : Schwartz d) {R : ℝ}
    (hu : ∀ ξ, (𝓕 u : Schwartz d) ξ ≠ 0 → ‖ξ‖ ≤ R)
    {B l : ℤ} (hB : R < (2 : ℝ) ^ B * m.innerRadius) (hl : B < l) (k : Translation d) :
    project (m.toCompactSymbol.dyadicDilate l) (Meyer.dyadicSchwartz 0 k u) = 0 := by
  apply project_dyadicSchwartz_eq_zero
  intro ξ
  by_contra! h
  have hm := m.support_subset
    (subset_closure (show (2 : ℝ) ^ (-l) • ξ ∈ Function.support m.toFun from h.1))
  have h₂ := scale_gap_of_overlap m.innerRadius_pos hB hm.1 (hu _ h.2)
  omega

private theorem support_radius {f : Euclidean d → ℂ} (hf : HasCompactSupport f) :
    ∃ R : ℝ, ∀ ξ, f ξ ≠ 0 → ‖ξ‖ ≤ R := by
  obtain ⟨R, hR⟩ := hf.isBounded.subset_closedBall 0
  exact ⟨R, fun ξ h => by simpa using hR (subset_closure h)⟩

open private fourier_of_coordinate_product hasCompactSupport_coordinates
  from MathGenome.Internal.HarmonicAnalysis02.FourierAN06.Scales.MeyerSystem

private theorem scaling_support {φ ψ : SchwartzMap ℝ ℂ} {U : BinaryType d → Schwartz d}
    {V : ℤ → Submodule ℂ (EuclideanL2 d)} (hL : LineFunctions φ ψ)
    (hT : TensorMultiresolution φ ψ U V) :
    ∃ R : ℝ, ∀ ξ, (𝓕 (U fun _ => false) : Schwartz d) ξ ≠ 0 → ‖ξ‖ ≤ R := by
  apply support_radius
  have he : ((𝓕 (U fun _ => false) : Schwartz d) : Euclidean d → ℂ) =
      fun ξ => ∏ i : Fin d, (𝓕 φ : SchwartzMap ℝ ℂ) (ξ i) :=
    funext (fourier_of_coordinate_product _ _ (hT.tensor_apply (fun _ => false)))
  rw [he]
  exact hasCompactSupport_coordinates (fun _ => hL.scaling_frequency_compact)

private theorem schwartz_decay_finite_family {ι : Type*} (S : Finset ι)
    (f : ι → Schwartz d) (N : ℕ) :
    ∃ C : ℝ≥0, ∀ i ∈ S, ∀ x, ‖f i x‖ ≤ C / (1 + ‖x‖) ^ N := by
  classical
  let seminorms (u : Schwartz d) : ℝ :=
    2 ^ N * (Finset.Iic (N, 0)).sup
      (fun m => SchwartzMap.seminorm ℂ m.1 m.2) u
  let C : ℝ≥0 := ⟨∑ i ∈ S, seminorms (f i), Finset.sum_nonneg (fun i _ => by
    dsimp [seminorms]; exact mul_nonneg (by positivity) (apply_nonneg _ _))⟩
  refine ⟨C, fun i hi x => (le_div_iff₀ (by positivity)).mpr ?_⟩
  rw [mul_comm]
  have hb := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℂ) (m := (N, 0))
    (k := N) (n := 0) le_rfl le_rfl (f i) x
  rw [norm_iteratedFDeriv_zero] at hb
  exact hb.trans (Finset.single_le_sum (f := fun i => seminorms (f i))
    (fun t _ => by
      dsimp [seminorms]; exact mul_nonneg (by positivity) (apply_nonneg _ _)) hi)

private theorem dyadicSchwartz_decay
    (j : ℤ) (k : Translation d) (u : Schwartz d) (N : ℕ) (C : ℝ≥0)
    (h : ∀ z, ‖u z‖ ≤ C / (1 + ‖z‖) ^ N) (x : Euclidean d) :
    ‖Meyer.dyadicSchwartz j k u x‖ ≤
      C * (2 : ℝ) ^ ((j : ℝ) * (d : ℝ) / 2) /
        (1 + ‖(2 : ℝ) ^ j • x - translationVector k‖) ^ N := by
  rw [Meyer.dyadicSchwartz_apply, norm_smul, Real.norm_of_nonneg (by positivity)]
  rw [show (j : ℝ) * (d : ℝ) / 2 = (j : ℝ) * ((d : ℝ) / 2) by ring, mul_comm (C : ℝ),
    mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (h _) (by positivity)

private theorem homogeneous_project_decay (m : AnnularSymbol d)
    {φ ψ : SchwartzMap ℝ ℂ} {U : BinaryType d → Schwartz d}
    {V : ℤ → Submodule ℂ (EuclideanL2 d)} (hT : TensorMultiresolution φ ψ U V) (N : ℕ) :
    ∃ (B : ℕ) (C : ℝ≥0), ∀ (l j : ℤ) (e : WaveletType d) (k : Translation d) (x : Euclidean d),
      ‖project (m.toCompactSymbol.dyadicDilate l) (Meyer.dyadicSchwartz j k (U e)) x‖ ≤
        if l - j ∈ Finset.Icc (-(B : ℤ)) B then
          C * (2 : ℝ) ^ ((j : ℝ) * (d : ℝ) / 2) /
            (1 + ‖(2 : ℝ) ^ j • x - translationVector k‖) ^ N else 0 := by
  classical
  obtain ⟨r, R, hr, -, hU⟩ := hT.annular_support
  obtain ⟨B₁, hB₁⟩ := exists_scale_gap m.innerRadius R m.innerRadius_pos
  obtain ⟨B₂, hB₂⟩ := exists_scale_gap r m.outerRadius hr
  let B := max B₁ B₂
  have hpow : ∀ b : ℕ, b ≤ B → (2 : ℝ) ^ (b : ℤ) ≤ (2 : ℝ) ^ (B : ℤ) :=
    fun b hb => zpow_le_zpow_right₀ (by norm_num) (by exact_mod_cast hb)
  let S : Finset (ℤ × WaveletType d) := (Finset.Icc (-(B : ℤ)) B) ×ˢ Finset.univ
  obtain ⟨C, hC⟩ := schwartz_decay_finite_family S
    (fun i => project (m.toCompactSymbol.dyadicDilate i.1) (U i.2)) N
  refine ⟨B, C, fun l j e k x => ?_⟩
  split_ifs with hgap
  · rw [project_dyadicSchwartz _ _ j k _ (dyadicDilate_rescale _ l j)]
    exact dyadicSchwartz_decay j k _ N C
      (hC (l - j, e) (Finset.mem_product.mpr ⟨hgap, Finset.mem_univ _⟩)) x
  · rw [annular_project_zero_of_scale_gap m (U e) hr
      (fun ξ hξ => hU e (subset_closure hξ))
      (hB₁.trans_le (mul_le_mul_of_nonneg_right (hpow B₁ (le_max_left ..)) m.innerRadius_pos.le))
      (hB₂.trans_le (mul_le_mul_of_nonneg_right (hpow B₂ (le_max_right ..)) hr.le))
      (by simpa using hgap) k, zero_apply, norm_zero]

private theorem inhomogeneous_project_decay (m : Specs.FourierAN06.Scales.InhomogeneousResolution d)
    {φ ψ : SchwartzMap ℝ ℂ} {U : BinaryType d → Schwartz d}
    {V : ℤ → Submodule ℂ (EuclideanL2 d)} (hL : LineFunctions φ ψ)
    (hT : TensorMultiresolution φ ψ U V) (N : ℕ) :
    ∃ (B : ℕ) (C : ℝ≥0), ∀ (l j : ℕ) (e : InhomogeneousLevelType d j)
      (k : Translation d) (x : Euclidean d),
      ‖project (m.symbol l) (Meyer.dyadicSchwartz j k (U e)) x‖ ≤
        if (l : ℤ) - j ∈ Finset.Icc (-(B : ℤ)) B then
          C * (2 : ℝ) ^ ((j : ℝ) * (d : ℝ) / 2) /
            (1 + ‖(2 : ℝ) ^ (j : ℤ) • x - translationVector k‖) ^ N else 0 := by
  classical
  obtain ⟨r, R, hr, -, hU⟩ := hT.annular_support
  obtain ⟨R₀, hU₀⟩ := scaling_support hL hT
  obtain ⟨D₀, hm₀⟩ := support_radius m.low.compactSupport
  obtain ⟨B₁, hB₁⟩ := exists_scale_gap m.annular.innerRadius R m.annular.innerRadius_pos
  obtain ⟨B₂, hB₂⟩ := exists_scale_gap r m.annular.outerRadius hr
  obtain ⟨B₃, hB₃⟩ := exists_scale_gap r D₀ hr
  obtain ⟨B₄, hB₄⟩ := exists_scale_gap m.annular.innerRadius R₀ m.annular.innerRadius_pos
  let B := B₁ + B₂ + B₃ + B₄
  have hpow (b : ℕ) (hb : b ≤ B) {a c : ℝ} (ha : 0 ≤ a)
      (hc : c < (2 : ℝ) ^ (b : ℤ) * a) : c < (2 : ℝ) ^ (B : ℤ) * a :=
    hc.trans_le (mul_le_mul_of_nonneg_right
      (zpow_le_zpow_right₀ (by norm_num) (by exact_mod_cast hb)) ha)
  let base (b : Bool) : CompactSymbol d := if b then m.low else m.annular.toCompactSymbol
  let S : Finset (Bool × (ℤ × BinaryType d)) := Finset.univ ×ˢ
    ((Finset.Icc (-(B : ℤ)) B) ×ˢ Finset.univ)
  obtain ⟨C, hC⟩ := schwartz_decay_finite_family S
    (fun i => project ((base i.1).dyadicDilate i.2.1) (U i.2.2)) N
  have hsymbol (l : ℕ) (ξ : Euclidean d) :
      m.symbol l ξ = (base (decide (l = 0))).dyadicDilate l ξ := by
    cases l with
    | zero =>
      change m.low ξ = m.low ((2 : ℝ) ^ (-(0 : ℤ)) • ξ)
      simp
    | succ l => rfl
  refine ⟨B, C, fun l j e k x => ?_⟩
  split_ifs with hgap
  · rw [project_dyadicSchwartz _ _ j k _ fun ξ =>
      (hsymbol l ξ).trans (dyadicDilate_rescale _ l j ξ)]
    exact dyadicSchwartz_decay j k _ N C
      (hC (decide (l = 0), (l : ℤ) - j, e.val)
        (Finset.mem_product.mpr ⟨Finset.mem_univ _,
          Finset.mem_product.mpr ⟨hgap, Finset.mem_univ _⟩⟩)) x
  · have hout : ¬ (-(B : ℤ) ≤ (l : ℤ) - j ∧ (l : ℤ) - j ≤ B) := by
      simpa only [Finset.mem_Icc] using hgap
    have hz : project (m.symbol l) (Meyer.dyadicSchwartz j k (U e)) = 0 := by
      cases l with
      | zero =>
        have hB : (B : ℤ) < j := by
          have hBn : (0 : ℤ) ≤ B := by positivity
          omega
        have hne : e.val ≠ fun _ => false := e.property.resolve_left (by omega)
        exact project_zero_of_low_symbol m.low (U e) hr hm₀
          (fun ξ hξ => (hU ⟨e.val, hne⟩ (subset_closure hξ)).1)
          (hpow B₃ (by dsimp [B]; omega) hr.le hB₃) hB k
      | succ l =>
        change project (m.annular.toCompactSymbol.dyadicDilate ((l : ℤ) + 1))
          (Meyer.dyadicSchwartz j k (U e)) = 0
        by_cases he : e.val = fun _ => false
        · have hj : j = 0 := e.property.resolve_right (fun hn => hn he)
          have hB : (B : ℤ) < (l : ℤ) + 1 := by
            have hBn : (0 : ℤ) ≤ B := by positivity
            omega
          have hgen : U e = U (fun _ => false) := congrArg U he
          simp only [hj, Int.ofNat_zero, hgen]
          exact project_zero_of_low_wavelet m.annular _ hU₀
            (hpow B₄ (by dsimp [B]; omega) m.annular.innerRadius_pos.le hB₄) hB k
        · exact annular_project_zero_of_scale_gap m.annular _ hr
            (fun ξ hξ => hU ⟨e.val, he⟩ (subset_closure hξ))
            (hpow B₁ (by dsimp [B]; omega) m.annular.innerRadius_pos.le hB₁)
            (hpow B₂ (by dsimp [B]; omega) hr.le hB₂)
            (by simpa [Set.mem_Icc] using hout) k
    rw [hz, zero_apply, norm_zero]

/-! ## Cube estimates -/

private theorem cube_offset_le (j : ℤ) (k : Translation d) {y : Euclidean d}
    (hy : y ∈ waveletCube j k) : ‖(2 : ℝ) ^ j • y - translationVector k‖ ≤ (d : ℝ) + 1 := by
  have hpow : (2 : ℝ) ^ j * (2 : ℝ) ^ (-j) = 1 := by
    rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), add_neg_cancel, zpow_zero]
  have hcoord (i : Fin d) : 0 ≤ ((2 : ℝ) ^ j • y - translationVector k) i ∧
      ((2 : ℝ) ^ j • y - translationVector k) i ≤ 1 := by
    obtain ⟨ha, hb⟩ := (mem_waveletCube j k y).mp hy i
    have ha' := mul_le_mul_of_nonneg_left ha (by positivity : 0 ≤ (2 : ℝ) ^ j)
    have hb' := mul_le_mul_of_nonneg_left hb.le (by positivity : 0 ≤ (2 : ℝ) ^ j)
    rw [← mul_assoc, hpow, one_mul] at ha' hb'
    change 0 ≤ (2 : ℝ) ^ j * y i - (k i : ℝ) ∧
      (2 : ℝ) ^ j * y i - (k i : ℝ) ≤ 1
    exact ⟨by linarith, by linarith⟩
  rw [PiLp.norm_eq_of_L2]
  have hsum : ∑ i : Fin d, ‖((2 : ℝ) ^ j • y - translationVector k) i‖ ^ 2 ≤ (d : ℝ) := by
    calc
      _ ≤ ∑ _i : Fin d, (1 : ℝ) := Finset.sum_le_sum fun i _ => by
        rw [Real.norm_of_nonneg (hcoord i).1]
        nlinarith [(hcoord i).1, (hcoord i).2,
          mul_nonneg (hcoord i).1 (sub_nonneg.mpr (hcoord i).2)]
      _ = _ := by simp
  apply (Real.sqrt_le_sqrt hsum).trans
  exact (Real.sqrt_le_iff).mpr ⟨by positivity, by nlinarith [Nat.cast_nonneg (α := ℝ) d]⟩

private theorem cube_decay_comparison (j : ℤ) (k : Translation d) (x : Euclidean d)
    {y : Euclidean d} (hy : y ∈ waveletCube j k) (n : ℕ) :
    ((1 + ‖(2 : ℝ) ^ j • x - translationVector k‖) ^ n)⁻¹ ≤
      ((d : ℝ) + 2) ^ n * ((1 + ‖x - y‖ / (2 : ℝ) ^ (-j)) ^ n)⁻¹ := by
  have ht : (2 : ℝ) ^ j • (x - y) =
      ((2 : ℝ) ^ j • x - translationVector k) -
        ((2 : ℝ) ^ j • y - translationVector k) := by rw [smul_sub, sub_sub_sub_cancel_right]
  have hscale : ‖(2 : ℝ) ^ j • (x - y)‖ = ‖x - y‖ / (2 : ℝ) ^ (-j) := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), zpow_neg, div_inv_eq_mul, mul_comm]
  have h := norm_sub_le ((2 : ℝ) ^ j • x - translationVector k)
    ((2 : ℝ) ^ j • y - translationVector k)
  rw [← ht, hscale] at h
  have hb := cube_offset_le j k hy
  have hcomp : 1 + ‖x - y‖ / (2 : ℝ) ^ (-j) ≤
      ((d : ℝ) + 2) * (1 + ‖(2 : ℝ) ^ j • x - translationVector k‖) := by
    have hnon : 0 ≤ ‖(2 : ℝ) ^ j • x - translationVector k‖ := norm_nonneg _
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) d) hnon]
  rw [← div_eq_mul_inv, inv_eq_one_div]
  exact (div_le_div_iff₀ (by positivity) (by positivity)).2
    (by simpa [mul_pow] using pow_le_pow_left₀ (by positivity) hcomp n)

open Specs.AN06.Maximal (centeredBallMaximal)

private theorem waveletCube_volume_real_scale (j : ℤ) (k : Translation d) :
    volume (waveletCube j k) = ENNReal.ofReal (((2 : ℝ) ^ (-j)) ^ d) := by
  rw [waveletCube_volume, dyadicWeight, ← Real.rpow_intCast, ← Real.rpow_natCast,
    ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
  congr 2
  push_cast
  ring

private theorem centeredBallMaximal_ofReal (H : Euclidean d → ℝ) :
    centeredBallMaximal (fun y => (H y : ℂ)) = centeredBallMaximal H := by
  funext x
  unfold centeredBallMaximal Specs.AN06.Maximal.ballAverage
  simp_rw [← ofReal_norm, Complex.norm_real]

/-- Summing inverse-power weights against cube values is bounded by a ball maximal function. -/
private theorem weighted_cube_sum_le_maximal (hd : 0 < d) :
    ∃ C : ℝ≥0, ∀ (j : ℤ) (K : Finset (Translation d)) (H : Euclidean d → ℝ)
      (b : Translation d → ℝ), (∀ y, 0 ≤ H y) → LocallyIntegrable H volume →
      (∀ k ∈ K, 0 ≤ b k) → (∀ k ∈ K, ∀ y ∈ waveletCube j k, H y = b k) →
      ∀ x : Euclidean d,
        ENNReal.ofReal (∑ k ∈ K, b k /
          (1 + ‖(2 : ℝ) ^ j • x - translationVector k‖) ^ (d + 1)) ≤
          C * centeredBallMaximal H x := by
  classical
  open ExpandedFA.PartIV.HardyMaximalSpec in
  obtain ⟨A, hA, hbound⟩ :=
    ExpandedFA.PartIV.HardyWeightedKernel.shifted_average d hd 1 1 zero_lt_one zero_le_one
  let D : ℝ := ((d : ℝ) + 2) ^ (d + 1)
  let C : ℝ≥0 := ⟨D * A, mul_nonneg (by dsimp [D]; positivity) hA⟩
  refine ⟨C, ?_⟩
  intro j K H b hH hHi hb he x
  let t : ℝ := (2 : ℝ) ^ (-j)
  have ht : 0 < t := by dsimp [t]; positivity
  let P (z : Euclidean d) : ℝ := ((1 + ‖z‖) ^ (d + 1))⁻¹
  let w (k : Translation d) : ℝ :=
    b k / (1 + ‖(2 : ℝ) ^ j • x - translationVector k‖) ^ (d + 1)
  have hw (k) (hk : k ∈ K) : 0 ≤ w k := by
    dsimp [w]; exact div_nonneg (hb k hk) (by positivity)
  have hP (z : Euclidean d) : ‖P z‖ ≤ 1 * (1 + ‖z‖) ^ (-(d : ℝ) - 1) := by
    rw [show -(d : ℝ) - 1 = -((d + 1 : ℕ) : ℝ) by push_cast; ring,
      Real.rpow_neg (by positivity), Real.rpow_natCast, one_mul]
    exact Real.norm_of_nonneg (by dsimp [P]; positivity) |>.le
  let Q (y : Euclidean d) : ℝ≥0∞ :=
    ENNReal.ofReal (‖ExpandedFA.PartIV.HardyMaximalSpec.dilate t P (x - y)‖ * H y)
  have hQm : AEMeasurable Q volume := by
    have hp : Continuous P := by
      dsimp [P]
      exact ((continuous_const.add continuous_norm).pow _).inv₀ (fun (z : Euclidean d) => pow_ne_zero _ (by positivity : (1 + ‖z‖ : ℝ) ≠ 0))
    have hdil : Continuous fun y => ‖ExpandedFA.PartIV.HardyMaximalSpec.dilate t P (x - y)‖ := by
      unfold ExpandedFA.PartIV.HardyMaximalSpec.dilate
      exact ((hp.comp ((continuous_const.sub continuous_id).const_smul t⁻¹)).const_smul ((t ^ d)⁻¹ : ℝ)).norm
    exact (hdil.measurable.aemeasurable.mul hHi.aestronglyMeasurable.aemeasurable).ennreal_ofReal
  let f (k : Translation d) (y : Euclidean d) : ℝ≥0∞ :=
    (waveletCube j k).indicator (fun _ => ENNReal.ofReal ((t ^ d)⁻¹ * w k)) y
  have hf (k) : Measurable (f k) := measurable_const.indicator (measurableSet_waveletCube j k)
  have hint (k) (hk : k ∈ K) : ∫⁻ y, f k y = ENNReal.ofReal (w k) := by
    rw [show f k = _ from rfl, lintegral_indicator_const (measurableSet_waveletCube j k),
      waveletCube_volume_real_scale, ENNReal.ofReal_mul (by positivity : 0 ≤ (t ^ d)⁻¹),
      ENNReal.ofReal_inv_of_pos (by positivity : 0 < t ^ d)]
    rw [mul_right_comm, ENNReal.inv_mul_cancel (by positivity) ENNReal.ofReal_ne_top, one_mul]
  have hpoint (y : Euclidean d) : (∑ k ∈ K, f k y) ≤ ENNReal.ofReal D * Q y := by
    obtain ⟨k, hk, hu⟩ := waveletCube_partition j y
    by_cases hmem : k ∈ K
    · rw [Finset.sum_eq_single k
        (fun l _ hl => Set.indicator_of_notMem (fun hy => hl (hu l hy)) _)
        (fun h => (h hmem).elim)]
      simp only [Set.indicator_of_mem hk]
      dsimp only [Q]
      rw [← ENNReal.ofReal_mul (by dsimp [D]; positivity : 0 ≤ D)]
      apply ENNReal.ofReal_le_ofReal
      have hdec := cube_decay_comparison j k x hk (d + 1)
      have hvol : ‖ExpandedFA.PartIV.HardyMaximalSpec.dilate t P (x - y)‖ =
          (t ^ d)⁻¹ * ((1 + ‖x - y‖ / t) ^ (d + 1))⁻¹ := by
        rw [ExpandedFA.PartIV.HardyMaximalSpec.dilate, norm_smul, Real.norm_of_nonneg (by positivity)]
        rw [Real.norm_of_nonneg (by dsimp [P]; positivity)]
        simp [P, norm_smul, Real.norm_of_nonneg ht.le, div_eq_mul_inv, mul_comm]
      rw [hvol, he k hmem y hk, show w k = b k *
        ((1 + ‖(2 : ℝ) ^ j • x - translationVector k‖) ^ (d + 1))⁻¹ from rfl]
      calc
        _ ≤ (t ^ d)⁻¹ * (b k * (D * ((1 + ‖x - y‖ / t) ^ (d + 1))⁻¹)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hdec (hb k hmem)) (by positivity)
        _ = _ := by ring
    · rw [Finset.sum_eq_zero (fun l hl =>
        Set.indicator_of_notMem (fun hy => hmem (hu l hy ▸ hl)) _)]
      exact zero_le
  calc
    ENNReal.ofReal (∑ k ∈ K, w k) = ∫⁻ y, ∑ k ∈ K, f k y := by
      rw [ENNReal.ofReal_sum_of_nonneg hw, lintegral_finsetSum K (fun k _ => hf k)]
      exact Finset.sum_congr rfl fun k hk => (hint k hk).symm
    _ ≤ ∫⁻ y, ENNReal.ofReal D * Q y := lintegral_mono hpoint
    _ ≤ C * centeredBallMaximal H x := by
      rw [lintegral_const_mul'' _ hQm]
      have h := hbound P hP H hH hHi t ht x x
      simp only [sub_self, norm_zero, zero_div, add_zero, one_pow, mul_one] at h
      change (∫⁻ y, Q y) ≤ ENNReal.ofReal A * centeredBallMaximal H x at h
      rw [show (C : ℝ≥0∞) = ENNReal.ofReal (D * A) by
        exact (ENNReal.ofReal_coe_nnreal (p := C)).symm]
      rw [ENNReal.ofReal_mul (by dsimp [D]; positivity), mul_assoc]
      exact mul_le_mul_right h _

private def cubeValue {ε : Type} [Fintype ε] (j : ℤ)
    (a : ε → Translation d → ℂ) (k : Translation d) : ℝ :=
  (2 : ℝ) ^ ((j : ℝ) * (d : ℝ) / 2) * ∑ e, ‖a e k‖

private theorem cubeValue_nonneg {ε : Type} [Fintype ε] (j : ℤ)
    (a : ε → Translation d → ℂ) (k : Translation d) : 0 ≤ cubeValue j a k := by
  unfold cubeValue
  positivity

private theorem coefficientStep_eq_ofReal_cubeValue {ε : Type} [Fintype ε] (j : ℤ)
    (a : ε → Translation d → ℂ) {k : Translation d} {x : Euclidean d}
    (hx : x ∈ waveletCube j k) : coefficientStep j a x = ENNReal.ofReal (cubeValue j a k) := by
  change Specs.FourierAN06.Scales.coefficientStep j a x = _
  rw [coefficientStep_apply j a hx, cubeValue, dyadicWeight,
    ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_sum_of_nonneg (fun e _ => norm_nonneg _)]
  simp only [ofReal_norm]
  ring_nf

private def rootStep {ε : Type} [Fintype ε] (j : ℤ)
    (a : ε → Translation d → ℂ) (x : Euclidean d) : ℝ :=
  Real.sqrt (coefficientStep j a x).toReal

private theorem rootStep_on_cube {ε : Type} [Fintype ε] (j : ℤ)
    (a : ε → Translation d → ℂ) {k : Translation d} {x : Euclidean d}
    (hx : x ∈ waveletCube j k) : rootStep j a x = Real.sqrt (cubeValue j a k) := by
  rw [rootStep, coefficientStep_eq_ofReal_cubeValue j a hx,
    ENNReal.toReal_ofReal (cubeValue_nonneg j a k)]

private theorem rootStep_sq {ε : Type} [Fintype ε] (j : ℤ)
    (a : ε → Translation d → ℂ) (x : Euclidean d) :
    (‖rootStep j a x‖ₑ : ℝ≥0∞) ^ (2 : ℕ) = coefficientStep j a x := by
  obtain ⟨k, hk, -⟩ := waveletCube_partition j x
  rw [rootStep_on_cube j a hk, coefficientStep_eq_ofReal_cubeValue j a hk,
    ← ofReal_norm, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    ← ENNReal.ofReal_pow (Real.sqrt_nonneg _), Real.sq_sqrt (cubeValue_nonneg j a k)]

private theorem rootStep_integrable {ε : Type} [Fintype ε] (j : ℤ)
    (a : ε → Translation d → ℂ) (K : Finset (Translation d))
    (hK : ∀ k ∉ K, ∀ e, a e k = 0) : Integrable (rootStep j a) volume := by
  classical
  let f (k : Translation d) :=
    (waveletCube j k).indicator (fun _ => Real.sqrt (cubeValue j a k))
  have he : rootStep j a = ∑ k ∈ K, f k := by
    funext x
    obtain ⟨k, hk, hu⟩ := waveletCube_partition j x
    rw [rootStep_on_cube j a hk, Finset.sum_apply]
    by_cases hm : k ∈ K
    · rw [Finset.sum_eq_single k
        (fun l _ hl => Set.indicator_of_notMem (fun hx => hl (hu l hx)) _)
        (fun hh => (hh hm).elim)]
      exact (Set.indicator_of_mem hk (fun _ => Real.sqrt (cubeValue j a k))).symm
    · rw [Finset.sum_eq_zero (fun l hl =>
        Set.indicator_of_notMem (fun hx => hm (hu l hx ▸ hl)) _)]
      simp [cubeValue, hK k hm]
  rw [he]
  refine integrable_finsetSum' _ fun k _ => ?_
  exact (integrableOn_const (C := Real.sqrt (cubeValue j a k))
    (by rw [waveletCube_volume]; exact ENNReal.ofReal_ne_top)).integrable_indicator
      (measurableSet_waveletCube j k)

private def finiteLevelSum {ε : Type} [Fintype ε] (j : ℤ) (K : Finset (Translation d))
    (u : ε → Schwartz d) (a : ε → Translation d → ℂ) : Schwartz d :=
  ∑ k ∈ K, ∑ e, a e k • Meyer.dyadicSchwartz j k (u e)

/-- The powered maximal estimate for a projected finite level. -/
private theorem project_finiteLevelSum_le (hd : 0 < d) :
    ∃ A : ℝ≥0, ∀ {ε : Type} [Fintype ε] (C : ℝ≥0) (m : CompactSymbol d)
      (j : ℤ) (K : Finset (Translation d)) (u : ε → Schwartz d) (a : ε → Translation d → ℂ),
      (∀ k ∉ K, ∀ e, a e k = 0) →
      (∀ e k x, ‖project m (Meyer.dyadicSchwartz j k (u e)) x‖ ≤
        C * (2 : ℝ) ^ ((j : ℝ) * (d : ℝ) / 2) /
          (1 + ‖(2 : ℝ) ^ j • x - translationVector k‖) ^ (2 * (d + 1))) →
      ∀ x, ‖project m (finiteLevelSum j K u a) x‖ₑ ≤
        C * A ^ (2 : ℕ) * centeredBallMaximal (rootStep j a) x ^ (2 : ℕ) := by
  obtain ⟨A, hA⟩ := weighted_cube_sum_le_maximal hd
  refine ⟨A, ?_⟩
  intro ε _ C m j K u a hK hdec x
  let H := rootStep j a
  let den (k : Translation d) := (1 + ‖(2 : ℝ) ^ j • x - translationVector k‖) ^ (d + 1)
  let f (k : Translation d) := Real.sqrt (cubeValue j a k) / den k
  have hmax := hA j K H (fun k => Real.sqrt (cubeValue j a k))
    (fun _ => Real.sqrt_nonneg _) (rootStep_integrable j a K hK).locallyIntegrable
    (fun _ _ => Real.sqrt_nonneg _) (fun _ _ _ hy => rootStep_on_cube j a hy) x
  change ENNReal.ofReal (∑ k ∈ K, f k) ≤ A * centeredBallMaximal H x at hmax
  have hnorm : ‖project m (finiteLevelSum j K u a) x‖ ≤
      C * ∑ k ∈ K, f k ^ 2 := by
    simp only [finiteLevelSum, map_sum, map_smul, sum_apply, smul_apply]
    rw [Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
    refine (norm_sum_le _ _).trans ?_
    have hden : 0 < den k := by dsimp [den]; positivity
    have he : (C : ℝ) * f k ^ 2 =
        ∑ e, ‖a e k‖ * (C * (2 : ℝ) ^ ((j : ℝ) * (d : ℝ) / 2) /
          (1 + ‖(2 : ℝ) ^ j • x - translationVector k‖) ^ (2 * (d + 1))) := by
      rw [show f k ^ 2 = cubeValue j a k / den k ^ 2 by
        rw [div_pow, Real.sq_sqrt (cubeValue_nonneg j a k)]]
      rw [← Finset.sum_mul, cubeValue]
      simp only [den, pow_mul, Nat.mul_comm 2 (d + 1)]
      ring
    rw [he]
    exact Finset.sum_le_sum fun e _ => by
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_left (hdec e k x) (norm_nonneg _)
  have hf (k) : 0 ≤ f k := by dsimp [f, den]; positivity
  have hsq := Finset.sum_sq_le_sq_sum_of_nonneg (s := K) (f := f) (fun k _ => hf k)
  rw [← ofReal_norm]
  calc
    _ ≤ ENNReal.ofReal (C * (∑ k ∈ K, f k) ^ 2) :=
      ENNReal.ofReal_le_ofReal (hnorm.trans (mul_le_mul_of_nonneg_left hsq C.2))
    _ ≤ _ := by
      rw [ENNReal.ofReal_mul (p := (C : ℝ)) C.2,
        ENNReal.ofReal_pow (Finset.sum_nonneg (fun k _ => hf k)), ENNReal.ofReal_eq_coe_nnreal,
        mul_assoc, ← mul_pow]
      exact mul_le_mul_right (pow_le_pow_left' hmax 2) _

/-! ## Maximal estimates and scale shifts -/

private theorem eLpNorm_square {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {g : X → ℝ≥0∞} (hg : Measurable g) (p : ℝ≥0∞) :
    eLpNorm (fun x => g x ^ (2 : ℕ)) p μ = eLpNorm g (2 * p) μ ^ (2 : ℕ) := by
  simpa only [enorm_eq_self, ENNReal.rpow_two, ENNReal.ofReal_ofNat, mul_comm p 2] using
    eLpNorm_enorm_rpow g hg.aestronglyMeasurable (p := p) (by norm_num : (0 : ℝ) < 2)

private theorem eLpNorm_const_mul {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {g : X → ℝ≥0∞} (hg : Measurable g) (p : ℝ≥0∞) (hp : p ≠ 0) (hpt : p ≠ ∞)
    (C : ℝ≥0∞) :
    eLpNorm (fun x => C * g x) p μ = C * eLpNorm g p μ := by
  have hCg : Measurable fun x => C * g x := hg.const_mul C
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp hpt hCg.aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_enorm_toReal hp hpt hg.aestronglyMeasurable]
  simp only [enorm_eq_self, ENNReal.mul_rpow_of_nonneg _ _ ENNReal.toReal_nonneg]
  rw [lintegral_const_mul _ (hg.pow_const _), ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
    ← ENNReal.rpow_mul, mul_one_div_cancel (ENNReal.toReal_pos hp hpt).ne', ENNReal.rpow_one]

private theorem doubledExponent (p : ℝ≥0∞) (hp : 1 ≤ p) (hpt : p < ∞) :
    1 < 2 * p.toReal ∧ 2 * p = ENNReal.ofReal (2 * p.toReal) := by
  have hr := ENNReal.toReal_mono hpt.ne hp
  rw [ENNReal.toReal_one] at hr
  exact ⟨by linarith, by rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
    ENNReal.ofReal_toReal hpt.ne, ENNReal.ofReal_ofNat]⟩

private theorem centeredBallMaximal_square_scalar (hd : 0 < d) (p : ℝ≥0∞)
    (hp : 1 ≤ p) (hpt : p < ∞) :
    ∃ C : ℝ≥0, ∀ f : Euclidean d → ℂ, Measurable f →
      eLpNorm (fun x => centeredBallMaximal f x ^ (2 : ℕ)) p volume ≤
        C * eLpNorm (fun x => ‖f x‖ₑ ^ (2 : ℕ)) p volume := by
  obtain ⟨hp', hep⟩ := doubledExponent p hp hpt
  obtain ⟨C, hC⟩ := AN06.Maximal.centeredBallMaximal_strong_finite d hd (2 * p.toReal) hp'
  refine ⟨(C + 1) ^ 2, fun f hf => ?_⟩
  have hm : Measurable (centeredBallMaximal f) := AN06.Maximal.centeredBallMaximal_measurable d hd f
  rw [eLpNorm_square volume hm, eLpNorm_square volume hf.enorm, eLpNorm_enorm f hf.aestronglyMeasurable, hep]
  by_cases hn : eLpNorm f (ENNReal.ofReal (2 * p.toReal)) volume < ∞
  · have h := (hC f (memLp_iff.mpr hn)).1
    have he := eLpNorm_eq_lintegral_rpow_enorm_toReal
      (ENNReal.ofReal_ne_zero_iff.mpr (zero_lt_one.trans hp')) ENNReal.ofReal_ne_top
      hm.aestronglyMeasurable (μ := volume)
    simp only [ENNReal.toReal_ofReal (zero_lt_one.trans hp').le, enorm_eq_self] at he
    rw [he, ENNReal.coe_pow, ← mul_pow]
    apply pow_le_pow_left' (h.trans ?_) 2
    gcongr
    exact le_add_of_nonneg_right zero_le
  · rw [not_lt_top_iff.mp hn]
    simp [ENNReal.mul_top]

private def mixedNorm {ι : Type} [MeasurableSpace ι] (p q : ℝ≥0∞)
    (g : ι → Euclidean d → ℝ≥0∞) : ℝ≥0∞ :=
  eLpNorm (fun x => eLpNorm (fun j => g j x) q Measure.count) p volume

private theorem measurable_sequence_eLpNorm {ι : Type} [Countable ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] {g : ι → Euclidean d → ℝ≥0∞}
    (hg : ∀ j, Measurable (g j)) (q : ℝ≥0∞) (hq : q ≠ 0) (hqt : q < ∞) :
    Measurable (fun x => eLpNorm (fun j => g j x) q Measure.count) := by
  simp_rw [← coefficientSequenceNorm_eq_eLpNorm_count q _ hq hqt,
    Specs.FourierAN06.Scales.coefficientSequenceNorm]
  exact (Measurable.tsum fun j => (hg j).pow_const _).pow_const _

private theorem mixedNorm_square {ι : Type} [Countable ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] {g : ι → Euclidean d → ℝ≥0∞}
    (hg : ∀ j, Measurable (g j)) (p q : ℝ≥0∞) (hq : q ≠ 0) (hqt : q < ∞) :
    mixedNorm p q (fun j x => g j x ^ (2 : ℕ)) = mixedNorm (2 * p) (2 * q) g ^ (2 : ℕ) := by
  unfold mixedNorm
  simp_rw [eLpNorm_square Measure.count (Measurable.of_discrete : Measurable (fun j => g j _))]
  exact eLpNorm_square volume
    (measurable_sequence_eLpNorm hg _ (mul_ne_zero (by norm_num) hq)
      (ENNReal.mul_lt_top (by finiteness) hqt)) p

private theorem centeredBallMaximal_square_vector (hd : 0 < d) (p q : ℝ≥0∞)
    (hp : 1 ≤ p) (hpt : p < ∞) (hq : 1 ≤ q) (hqt : q < ∞) :
    ∃ C : ℝ≥0, ∀ {ι : Type} [Countable ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
      (f : ι → Euclidean d → ℂ), (∀ j, Measurable (f j)) →
      mixedNorm p q (fun j x => centeredBallMaximal (f j) x ^ (2 : ℕ)) ≤
        C * mixedNorm p q (fun j x => ‖f j x‖ₑ ^ (2 : ℕ)) := by
  obtain ⟨hp', hep⟩ := doubledExponent p hp hpt
  obtain ⟨hq', heq⟩ := doubledExponent q hq hqt
  obtain ⟨C, hC⟩ := AN06.Maximal.vectorFeffermanStein.2.2.1 d hd
    (2 * p.toReal) (2 * q.toReal) hp' hq'
  refine ⟨(C + 1) ^ 2, ?_⟩
  intro ι _ _ _ f hf
  have hM (j : ι) : Measurable (centeredBallMaximal (f j)) :=
    AN06.Maximal.centeredBallMaximal_measurable d hd (f j)
  have hF (j : ι) : Measurable (fun x => ‖f j x‖ₑ) := (hf j).enorm
  have hq0 : q ≠ 0 := (zero_lt_one.trans_le hq).ne'
  rw [mixedNorm_square hM p q hq0 hqt, mixedNorm_square hF p q hq0 hqt, hep, heq]
  let P := ENNReal.ofReal (2 * p.toReal)
  let Q := ENNReal.ofReal (2 * q.toReal)
  have hP0 : P ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr (zero_lt_one.trans hp')
  have hQ0 : Q ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr (zero_lt_one.trans hq')
  have hPt : P < ∞ := ENNReal.ofReal_lt_top
  have hQt : Q < ∞ := ENNReal.ofReal_lt_top
  let F := Specs.AN06.Maximal.vectorMagnitude (2 * q.toReal) (fun j x => ‖f j x‖ₑ)
  let G := Specs.AN06.Maximal.vectorMagnitude (2 * q.toReal) (fun j => centeredBallMaximal (f j))
  have he (g : ι → Euclidean d → ℝ≥0∞) (hg : ∀ j, Measurable (g j)) :
      mixedNorm P Q g =
        (∫⁻ x, (Specs.AN06.Maximal.vectorMagnitude (2 * q.toReal) g x) ^ (2 * p.toReal)) ^
          (1 / (2 * p.toReal)) := by
    rw [mixedNorm, eLpNorm_eq_lintegral_rpow_enorm_toReal hP0 hPt.ne
      (measurable_sequence_eLpNorm hg Q hQ0 hQt).aestronglyMeasurable]
    simp only [P, ENNReal.toReal_ofReal (zero_lt_one.trans hp').le, enorm_eq_self]
    simp_rw [← coefficientSequenceNorm_eq_eLpNorm_count Q _ hQ0 hQt,
      Specs.FourierAN06.Scales.coefficientSequenceNorm, Specs.AN06.Maximal.vectorMagnitude,
      Q, ENNReal.toReal_ofReal (zero_lt_one.trans hq').le, one_div]
  change mixedNorm P Q _ ^ (2 : ℕ) ≤ _ * mixedNorm P Q _ ^ (2 : ℕ)
  rw [he _ hM, he _ hF]
  by_cases hn : (∫⁻ x, F x ^ (2 * p.toReal)) < ∞
  · have h := (hC f (fun j => (hf j).aemeasurable) hn).2.2
    rw [ENNReal.coe_pow, ← mul_pow]
    apply pow_le_pow_left' (h.trans ?_) 2
    gcongr
    exact le_add_of_nonneg_right zero_le
  · change _ ≤ _ * (((∫⁻ x, F x ^ (2 * p.toReal)) ^ (1 / (2 * p.toReal))) ^ (2 : ℕ))
    rw [not_lt_top_iff.mp hn, ENNReal.top_rpow_of_pos (by positivity)]
    simp [ENNReal.mul_top]

private def scaleShift {ι : Type} (level : ι → ℤ) (n : ℤ) (v : ι → ℝ≥0∞) :
    ι → ℝ≥0∞ :=
  fun l => Function.extend level v 0 (level l - n)

private theorem scaleShift_apply {ι : Type} {level : ι → ℤ}
    (hlevel : Function.Injective level) (n : ℤ) (v : ι → ℝ≥0∞) (l j : ι)
    (h : level l - level j = n) : scaleShift level n v l = v j := by
  rw [scaleShift, show level l - n = level j by omega, hlevel.extend_apply]

private theorem eLpNorm_extend_count {ι : Type} [Countable ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] {level : ι → ℤ} (hlevel : Function.Injective level)
    (v : ι → ℝ≥0∞) (q : ℝ≥0∞) (hq : q ≠ 0) (hqt : q < ∞) :
    eLpNorm (Function.extend level v 0) q Measure.count = eLpNorm v q Measure.count := by
  classical
  simp_rw [← coefficientSequenceNorm_eq_eLpNorm_count q _ hq hqt,
    Specs.FourierAN06.Scales.coefficientSequenceNorm]
  congr 1
  let f (i : ℤ) := (Function.extend level v 0 i) ^ q.toReal
  have hf : (Set.range level).indicator f = f := by
    apply Set.indicator_eq_self.mpr
    intro i hi
    by_contra! h
    change f i ≠ 0 at hi
    exact hi (by
      unfold f
      rw [Function.extend_apply' _ _ _ h, Pi.zero_apply,
        ENNReal.zero_rpow_of_pos (ENNReal.toReal_pos hq hqt.ne)])
  change ∑' i : ℤ, f i = ∑' j : ι, v j ^ q.toReal
  calc
    _ = ∑' i : Set.range level, f i := by rw [tsum_subtype, hf]
    _ = _ := by
      rw [← (Equiv.ofInjective level hlevel).tsum_eq]
      simp [f, hlevel.extend_apply]

private theorem eLpNorm_scaleShift {ι : Type} [Countable ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] {level : ι → ℤ} (hlevel : Function.Injective level)
    (v : ι → ℝ≥0∞) (n : ℤ) (q : ℝ≥0∞) (hq : q ≠ 0) (hqt : q < ∞) :
    eLpNorm (scaleShift level n v) q Measure.count ≤ eLpNorm v q Measure.count := by
  let f := Function.extend level v 0
  let shift (l : ι) := level l - n
  have hi : Function.Injective shift := fun a b h => hlevel (by dsimp [shift] at h; omega)
  let hE : MeasurableEmbedding shift := ⟨hi, Measurable.of_discrete,
    fun s hs => Set.to_countable (shift '' s) |>.measurableSet⟩
  change eLpNorm (f ∘ shift) q Measure.count ≤ _
  rw [← hE.eLpNorm_map_measure, ← eLpNorm_extend_count hlevel v q hq hqt]
  exact eLpNorm_mono_measure f (hi.map_count_le hE.measurable)

private theorem measurable_scaleShift {ι : Type} {level : ι → ℤ}
    (hlevel : Function.Injective level) (n : ℤ) {v : ι → Euclidean d → ℝ≥0∞}
    (hv : ∀ j, Measurable (v j)) (l : ι) : Measurable (fun x =>
      scaleShift level n (fun j => v j x) l) := by
  by_cases h : ∃ j, level j = level l - n
  · obtain ⟨j, hj⟩ := h
    simpa only [scaleShift_apply hlevel n _ l j (by omega : level l - level j = n)] using hv j
  · simp only [scaleShift, Function.extend_apply' _ _ _ h, Pi.zero_apply]
    exact measurable_const

private theorem eLpNorm_scaleShift_level {ι : Type} {level : ι → ℤ}
    (hlevel : Function.Injective level) (n : ℤ) (v : ι → Euclidean d → ℝ≥0∞)
    (l : ι) (p : ℝ≥0∞) :
    eLpNorm (fun x => scaleShift level n (fun j => v j x) l) p volume =
      scaleShift level n (fun j => eLpNorm (v j) p volume) l := by
  by_cases h : ∃ j, level j = level l - n
  · obtain ⟨j, hj⟩ := h
    simp only [scaleShift_apply hlevel n _ l j (by omega : level l - level j = n)]
  · simp only [scaleShift, Function.extend_apply' _ _ _ h, Pi.zero_apply]
    exact eLpNorm_zero

private def outerSequenceNorm {ι : Type} [MeasurableSpace ι] (p q : ℝ≥0∞)
    (v : ι → Euclidean d → ℝ≥0∞) : ℝ≥0∞ :=
  eLpNorm (fun j => eLpNorm (v j) p volume) q Measure.count

/-- Finite shifts with zero extension are bounded in both orders of mixed norm. -/
private theorem scaleShift_norms {ι : Type} [Countable ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] {level : ι → ℤ} (hlevel : Function.Injective level)
    (p q : ℝ≥0∞) (hp : 1 ≤ p) (hpt : p < ∞) (hq : 1 ≤ q) (hqt : q < ∞)
    (S : Finset ℤ) (w : ℤ → ℝ≥0∞) (C : ℝ≥0∞)
    {u v : ι → Euclidean d → ℝ≥0∞} (hu : ∀ l, Measurable (u l))
    (hv : ∀ j, Measurable (v j))
    (h : ∀ l x, u l x ≤ C * ∑ n ∈ S, w n * scaleShift level n (fun j => v j x) l) :
    outerSequenceNorm p q u ≤ (C * ∑ n ∈ S, w n) * outerSequenceNorm p q v ∧
    mixedNorm p q u ≤ (C * ∑ n ∈ S, w n) * mixedNorm p q v := by
  let hshift (n : ℤ) (l : ι) := measurable_scaleShift hlevel n hv l
  let hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  let hq0 : q ≠ 0 := (zero_lt_one.trans_le hq).ne'
  constructor
  · unfold outerSequenceNorm
    let g (n : ℤ) (l : ι) :=
      w n * scaleShift level n (fun j => eLpNorm (v j) p volume) l
    have hh (l : ι) : eLpNorm (u l) p volume ≤ C * (∑ n ∈ S, g n) l := by
      let G (n : ℤ) (x : Euclidean d) :=
        w n * scaleShift level n (fun j => v j x) l
      have hG (n : ℤ) : Measurable (G n) := (hshift n l).const_mul _
      have hGs : Measurable (∑ n ∈ S, G n) := by
        rw [show (∑ n ∈ S, G n) = fun x => ∑ n ∈ S, G n x from
          funext fun x => Finset.sum_apply x S G]
        exact Finset.measurable_sum S (fun n _ => hG n)
      calc
        _ ≤ eLpNorm (fun x => C * (∑ n ∈ S, G n) x) p volume :=
          eLpNorm_mono_enorm (hu l).aestronglyMeasurable (fun x => by
            simpa only [Finset.sum_apply, enorm_eq_self, G] using h l x)
        _ = C * eLpNorm (∑ n ∈ S, G n) p volume :=
          eLpNorm_const_mul volume hGs p hp0 hpt.ne C
        _ ≤ C * ∑ n ∈ S, eLpNorm (G n) p volume :=
          mul_le_mul_right (eLpNorm_sum_le hp) _
        _ = _ := by
          rw [Finset.sum_apply]
          congr 1
          refine Finset.sum_congr rfl fun n _ => ?_
          rw [eLpNorm_const_mul volume (hshift n l) p hp0 hpt.ne,
            eLpNorm_scaleShift_level hlevel]
    calc
      _ ≤ eLpNorm (fun l => C * (∑ n ∈ S, g n) l) q Measure.count :=
        eLpNorm_mono_enorm Measurable.of_discrete.aestronglyMeasurable (fun l => by simpa using hh l)
      _ = C * eLpNorm (∑ n ∈ S, g n) q Measure.count :=
        eLpNorm_const_mul _ Measurable.of_discrete q hq0 hqt.ne _
      _ ≤ C * ∑ n ∈ S, eLpNorm (g n) q Measure.count :=
        mul_le_mul_right (eLpNorm_sum_le hq) _
      _ ≤ _ := by
        rw [mul_assoc, Finset.sum_mul]
        apply mul_le_mul_right
        refine Finset.sum_le_sum fun n _ => ?_
        rw [eLpNorm_const_mul _ Measurable.of_discrete q hq0 hqt.ne]
        exact mul_le_mul_right (eLpNorm_scaleShift hlevel _ n q hq0 hqt) _
  · unfold mixedNorm
    have hh (x : Euclidean d) :
        eLpNorm (fun l => u l x) q Measure.count ≤
          (C * ∑ n ∈ S, w n) * eLpNorm (fun j => v j x) q Measure.count := by
      let G (n : ℤ) (l : ι) := w n * scaleShift level n (fun j => v j x) l
      calc
        _ ≤ eLpNorm (fun l => C * (∑ n ∈ S, G n) l) q Measure.count :=
          eLpNorm_mono_enorm Measurable.of_discrete.aestronglyMeasurable
            (fun l => by simpa only [Finset.sum_apply, enorm_eq_self, G] using h l x)
        _ = C * eLpNorm (∑ n ∈ S, G n) q Measure.count :=
          eLpNorm_const_mul _ Measurable.of_discrete q hq0 hqt.ne _
        _ ≤ C * ∑ n ∈ S, eLpNorm (G n) q Measure.count :=
          mul_le_mul_right (eLpNorm_sum_le hq) _
        _ ≤ _ := by
          rw [mul_assoc, Finset.sum_mul]
          apply mul_le_mul_right
          refine Finset.sum_le_sum fun n _ => ?_
          rw [eLpNorm_const_mul _ Measurable.of_discrete q hq0 hqt.ne]
          exact mul_le_mul_right (eLpNorm_scaleShift hlevel _ n q hq0 hqt) _
    calc
      _ ≤ eLpNorm (fun x => (C * ∑ n ∈ S, w n) * eLpNorm (fun j => v j x) q Measure.count)
          p volume :=
        eLpNorm_mono_enorm (measurable_sequence_eLpNorm hu q hq0 hqt).aestronglyMeasurable
          (fun x => by simpa using hh x)
      _ = _ := eLpNorm_const_mul _ (measurable_sequence_eLpNorm hv q hq0 hqt) p hp0 hpt.ne _

/-! ## Weighted synthesis -/

private theorem centeredBallMaximal_const_mul (c : ℂ) {f : Euclidean d → ℂ}
    (hf : Measurable f) :
    centeredBallMaximal (fun x => c * f x) =
      fun x => ‖c‖ₑ * centeredBallMaximal f x := by
  funext x
  unfold centeredBallMaximal Specs.AN06.Maximal.ballAverage
  simp_rw [← ofReal_norm, norm_mul, ENNReal.ofReal_mul (norm_nonneg c),
    lintegral_const_mul _ hf.norm.ennreal_ofReal, div_eq_mul_inv, mul_assoc,
    ← ENNReal.mul_iSup]

private theorem dyadicWeight_add_levels (s : ℝ) (j n : ℤ) :
    dyadicWeight s (j + n) = dyadicWeight s j * dyadicWeight s n := by
  unfold dyadicWeight
  rw [← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
  congr 2
  push_cast
  ring

private def weightedRootStep {ε : Type} [Fintype ε] (s : ℝ) (j : ℤ)
    (a : ε → Translation d → ℂ) (x : Euclidean d) : ℂ :=
  (↑((2 : ℝ) ^ ((j : ℝ) * (s / 2))) : ℂ) * (rootStep j a x : ℂ)

private theorem weightSqrt_sq (s : ℝ) (j : ℤ) :
    ENNReal.ofReal ((2 : ℝ) ^ ((j : ℝ) * (s / 2))) ^ (2 : ℕ) = dyadicWeight s j := by
  rw [← ENNReal.ofReal_pow (by positivity), dyadicWeight, ← Real.rpow_natCast,
    ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
  congr 2
  norm_num
  ring

private theorem weightedRootStep_measurable {ε : Type} [Fintype ε] (s : ℝ) (j : ℤ)
    (a : ε → Translation d → ℂ) : Measurable (weightedRootStep s j a) := by
  exact ((Complex.continuous_ofReal.measurable.comp
    (Real.continuous_sqrt.measurable.comp (coefficientStep_measurable j a).ennreal_toReal))).const_mul _

private theorem weightedRootStep_sq {ε : Type} [Fintype ε] (s : ℝ) (j : ℤ)
    (a : ε → Translation d → ℂ) (x : Euclidean d) :
    ‖weightedRootStep s j a x‖ₑ ^ (2 : ℕ) = dyadicWeight s j * coefficientStep j a x := by
  rw [weightedRootStep, ← ofReal_norm, norm_mul, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg (by positivity), ENNReal.ofReal_mul (by positivity),
    mul_pow, weightSqrt_sq, ofReal_norm, rootStep_sq]

private theorem maximal_weightedRootStep_sq {ε : Type} [Fintype ε] (s : ℝ) (j : ℤ)
    (a : ε → Translation d → ℂ) (x : Euclidean d) :
    centeredBallMaximal (weightedRootStep s j a) x ^ (2 : ℕ) =
      dyadicWeight s j * centeredBallMaximal (rootStep j a) x ^ (2 : ℕ) := by
  have hf : Measurable (fun x => (rootStep j a x : ℂ)) :=
    Complex.continuous_ofReal.measurable.comp
      (Real.continuous_sqrt.measurable.comp (coefficientStep_measurable j a).ennreal_toReal)
  unfold weightedRootStep
  rw [centeredBallMaximal_const_mul _ hf, centeredBallMaximal_ofReal, mul_pow,
    ← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (by positivity), weightSqrt_sq]

private theorem weighted_finite_synthesis {ι : Type} [Countable ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] {ε : ι → Type} [∀ j, Fintype (ε j)]
    (level : ι → ℤ) (hlevel : Function.Injective level)
    (hd : 0 < d) (s : ℝ) (p q : ℝ≥0∞) (hp : 1 ≤ p) (hpt : p < ∞)
    (hq : 1 ≤ q) (hqt : q < ∞) (S : Finset ℤ) (C : ℝ≥0)
    (m : ι → CompactSymbol d) (u : (j : ι) → ε j → Schwartz d)
    (hdec : ∀ l j e k x, ‖project (m l) (Meyer.dyadicSchwartz (level j) k (u j e)) x‖ ≤
      if level l - level j ∈ S then
        C * (2 : ℝ) ^ ((level j : ℝ) * (d : ℝ) / 2) /
          (1 + ‖(2 : ℝ) ^ level j • x - translationVector k‖) ^ (2 * (d + 1))
      else 0) :
    ∃ D : ℝ≥0, ∀ (J : Finset ι) (K : ι → Finset (Translation d))
      (a : (j : ι) → ε j → Translation d → ℂ),
      (∀ j k, k ∉ K j → ∀ e, a j e k = 0) →
      let F := ∑ j ∈ J, finiteLevelSum (level j) (K j) (u j) (a j)
      let g := fun l x => dyadicWeight s (level l) * ‖project (m l) F x‖ₑ
      let v := fun j x => dyadicWeight s (level j) * coefficientStep (level j) (a j) x
      outerSequenceNorm p q g ≤ D * outerSequenceNorm p q v ∧
      mixedNorm p q g ≤ D * mixedNorm p q v := by
  classical
  obtain ⟨A, hA⟩ := project_finiteLevelSum_le hd
  obtain ⟨CB, hCB⟩ := centeredBallMaximal_square_scalar hd p hp hpt
  obtain ⟨CF, hCF⟩ := centeredBallMaximal_square_vector hd p q hp hpt hq hqt
  let E : ℝ≥0∞ := C * (A : ℝ≥0∞) ^ (2 : ℕ)
  let D₀ := E * ∑ n ∈ S, dyadicWeight s n
  have hD₀ : D₀ ≠ ∞ := ENNReal.mul_ne_top (by dsimp [E]; finiteness)
    (ENNReal.sum_ne_top.mpr (fun n _ => ENNReal.ofReal_ne_top))
  refine ⟨D₀.toNNReal * (CB + CF), ?_⟩
  intro J K a hK
  dsimp only
  let F := ∑ j ∈ J, finiteLevelSum (level j) (K j) (u j) (a j)
  let g (l : ι) (x : Euclidean d) := dyadicWeight s (level l) * ‖project (m l) F x‖ₑ
  let f (j : ι) := weightedRootStep s (level j) (a j)
  let v (j : ι) (x : Euclidean d) := ‖f j x‖ₑ ^ (2 : ℕ)
  let V (j : ι) (x : Euclidean d) := centeredBallMaximal (f j) x ^ (2 : ℕ)
  have hg (l : ι) : Measurable (g l) :=
    ((project (m l) F).continuous.measurable.enorm).const_mul _
  have hf (j : ι) : Measurable (f j) := weightedRootStep_measurable s (level j) (a j)
  have hV (j : ι) : Measurable (V j) :=
    (AN06.Maximal.centeredBallMaximal_measurable d hd (f j)).pow_const _
  have hptw (l : ι) (x : Euclidean d) :
      g l x ≤ E * ∑ n ∈ S, dyadicWeight s n * scaleShift level n (fun j => V j x) l := by
    let L (j : ι) := finiteLevelSum (level j) (K j) (u j) (a j)
    let T := J.filter (fun j => level l - level j ∈ S)
    have hz (j : ι) (hj : level l - level j ∉ S) : project (m l) (L j) = 0 := by
      ext1 y
      have hd0 (e : ε j) (k : Translation d) :
          project (m l) (Meyer.dyadicSchwartz (level j) k (u j e)) y = 0 :=
        norm_eq_zero.mp (le_antisymm ((hdec l j e k y).trans (by simp [hj])) (norm_nonneg _))
      simp [L, finiteLevelSum, hd0, sum_apply, smul_apply]
    have hsum : project (m l) F = ∑ j ∈ T, project (m l) (L j) := by
      simp only [F, map_sum, L, T, Finset.sum_filter]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hj : level l - level j ∈ S
      · simp [hj]
      · simp only [hj, ite_false]
        exact hz j hj
    have hinside (j : ι) (hj : j ∈ T) :
        dyadicWeight s (level l) * ‖project (m l) (L j) x‖ₑ ≤
          E * (dyadicWeight s (level l - level j) * V j x) := by
      have hj' := (Finset.mem_filter.mp hj).2
      have hmain := hA C (m l) (level j) (K j) (u j) (a j) (hK j)
        (fun e k y => by simpa only [ite_eq_left hj'] using hdec l j e k y) x
      have hw : dyadicWeight s (level l) =
          dyadicWeight s (level j) * dyadicWeight s (level l - level j) := by
        rw [← dyadicWeight_add_levels, add_sub_cancel]
      rw [hw, show V j x = _ from maximal_weightedRootStep_sq _ _ _ _]
      exact (mul_le_mul_right hmain _).trans_eq (by unfold E; ac_rfl)
    calc
      _ ≤ ∑ j ∈ T, dyadicWeight s (level l) * ‖project (m l) (L j) x‖ₑ := by
        change dyadicWeight s (level l) * ‖project (m l) F x‖ₑ ≤ _
        rw [hsum, sum_apply, ← Finset.mul_sum]
        exact mul_le_mul_right (enorm_sum_le _ _) _
      _ ≤ E * ∑ j ∈ T, dyadicWeight s (level l - level j) * V j x := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum hinside
      _ ≤ _ := by
        let Δ (j : ι) := level l - level j
        let G (n : ℤ) := dyadicWeight s n * scaleShift level n (fun j => V j x) l
        have hinj : Function.Injective Δ := fun j j' h => hlevel (by dsimp [Δ] at h; omega)
        apply mul_le_mul_right
        calc
          _ = ∑ n ∈ T.image Δ, G n := by
            rw [Finset.sum_image hinj.injOn]
            exact Finset.sum_congr rfl fun j _ => by
              dsimp only [G, Δ]
              rw [scaleShift_apply hlevel _ _ l j rfl]
          _ ≤ ∑ n ∈ S, G n := by
            apply Finset.sum_le_sum_of_subset_of_nonneg
            · intro n hn
              obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hn
              exact (Finset.mem_filter.mp hj).2
            · intro _ _ _
              exact zero_le
  obtain ⟨hb, hm⟩ := scaleShift_norms hlevel p q hp hpt hq hqt S (dyadicWeight s) E hg hV hptw
  have hvec : mixedNorm p q V ≤ CF * mixedNorm p q v := hCF f hf
  have hscalar : outerSequenceNorm p q V ≤ CB * outerSequenceNorm p q v := by
    unfold outerSequenceNorm
    calc
      _ ≤ eLpNorm (fun j => (CB : ℝ≥0∞) * eLpNorm (v j) p volume) q Measure.count :=
        eLpNorm_mono_enorm Measurable.of_discrete.aestronglyMeasurable (fun j => by
          simp only [enorm_eq_self]
          exact hCB (f j) (hf j))
      _ = _ := eLpNorm_const_mul _ Measurable.of_discrete q (zero_lt_one.trans_le hq).ne' hqt.ne _
  have he : v = fun j x => dyadicWeight s (level j) * coefficientStep (level j) (a j) x :=
    funext fun j => funext (weightedRootStep_sq s (level j) (a j))
  change outerSequenceNorm p q g ≤ _ ∧ mixedNorm p q g ≤ _
  rw [← he, ENNReal.coe_mul, ENNReal.coe_add, ENNReal.coe_toNNReal hD₀]
  constructor
  · refine hb.trans ((mul_le_mul_right hscalar _).trans ?_)
    rw [← mul_assoc]
    gcongr
    exact le_add_of_nonneg_right zero_le
  · refine hm.trans ((mul_le_mul_right hvec _).trans ?_)
    rw [← mul_assoc]
    gcongr
    exact le_add_of_nonneg_left zero_le

/-! ## The Meyer index sets -/

private theorem group_finite_coefficients {ι β : Type} {ε : ι → Type}
    [∀ j, Fintype (ε j)] (e : (Σ j, Translation d × ε j) ≃ β) (a : β →₀ ℂ)
    (w : β → Schwartz d) :
    ∃ (J : Finset ι) (K : Finset (Translation d)),
      (∀ j k, k ∉ K → ∀ t, a (e ⟨j, k, t⟩) = 0) ∧
      a.sum (fun i c => c • w i) =
        ∑ j ∈ J, ∑ k ∈ K, ∑ t, a (e ⟨j, k, t⟩) • w (e ⟨j, k, t⟩) := by
  classical
  let J := a.support.image (fun i => (e.symm i).1)
  let K := a.support.image (fun i => (e.symm i).2.1)
  refine ⟨J, K, ?_, ?_⟩
  · intro j k hk t
    apply Finsupp.notMem_support_iff.mp
    intro h
    exact hk (Finset.mem_image.mpr ⟨e ⟨j, k, t⟩, h, by rw [e.symm_apply_apply]⟩)
  · let S := J.sigma (fun j => K ×ˢ (Finset.univ : Finset (ε j)))
    have hs : a.support ⊆ S.image e := by
      intro i hi
      refine Finset.mem_image.mpr ⟨e.symm i, ?_, e.apply_symm_apply i⟩
      exact Finset.mem_sigma.mpr
        ⟨Finset.mem_image_of_mem _ hi,
          Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hi, Finset.mem_univ _⟩⟩
    calc
      _ = ∑ i ∈ S.image e, a i • w i := by
        unfold Finsupp.sum
        exact Finset.sum_subset hs fun i _ hi => by
          rw [Finsupp.notMem_support_iff.mp hi]
          exact zero_smul ℂ (w i)
      _ = _ := by
        rw [Finset.sum_image e.injective.injOn, Finset.sum_sigma]
        simp_rw [Finset.sum_product]

private def homogeneousIndexEquiv :
    (Σ _j : ℤ, Translation d × WaveletType d) ≃ HomogeneousIndex d where
  toFun i := (i.1, i.2.2, i.2.1)
  invFun i := ⟨i.1, i.2.2, i.2.1⟩
  left_inv _ := rfl
  right_inv _ := rfl

private def inhomogeneousIndexToLevel :
    InhomogeneousIndex d → (Σ j : ℕ, Translation d × InhomogeneousLevelType d j)
  | .inl k => ⟨0, k, ⟨fun _ => false, Or.inl rfl⟩⟩
  | .inr (j, t, k) => ⟨j, k, ⟨t.val, Or.inr t.property⟩⟩

private def inhomogeneousIndexEquiv :
    (Σ j : ℕ, Translation d × InhomogeneousLevelType d j) ≃ InhomogeneousIndex d where
  toFun i := inhomogeneousLevelIndex i.1 i.2.2 i.2.1
  invFun := inhomogeneousIndexToLevel
  left_inv := by
    rintro ⟨j, k, t⟩
    change inhomogeneousIndexToLevel (inhomogeneousLevelIndex j t k) = ⟨j, k, t⟩
    by_cases h : t.val = fun _ => false
    · have hj : j = 0 := t.property.resolve_right (fun ht => ht h)
      subst j
      simp only [inhomogeneousLevelIndex, Specs.FourierAN06.Scales.inhomogeneousLevelIndex,
        dite_eq_left h, inhomogeneousIndexToLevel]
      have ht : t = ⟨fun _ => false, Or.inl rfl⟩ := Subtype.ext h
      rw [ht]
    · simp only [inhomogeneousLevelIndex, Specs.FourierAN06.Scales.inhomogeneousLevelIndex,
        dite_eq_right h, inhomogeneousIndexToLevel]
  right_inv := by
    rintro (k | ⟨j, t, k⟩)
    · change inhomogeneousLevelIndex 0 ⟨fun _ => false, Or.inl rfl⟩ k = Sum.inl k
      simp [inhomogeneousLevelIndex, Specs.FourierAN06.Scales.inhomogeneousLevelIndex]
    · change inhomogeneousLevelIndex j ⟨t.val, Or.inr t.property⟩ k = _
      simp only [inhomogeneousLevelIndex, Specs.FourierAN06.Scales.inhomogeneousLevelIndex,
        dite_eq_right t.property]

private theorem inhomogeneousWavelet_at_level (U : BinaryType d → Schwartz d)
    (j : ℕ) (t : InhomogeneousLevelType d j) (k : Translation d) :
    inhomogeneousWavelet U (inhomogeneousLevelIndex j t k) =
      Meyer.dyadicSchwartz j k (U t) := by
  by_cases h : t.val = fun _ => false
  · have hj : j = 0 := t.property.resolve_right (fun ht => ht h)
    subst j
    simp only [inhomogeneousLevelIndex, Specs.FourierAN06.Scales.inhomogeneousLevelIndex, dite_eq_left h]
    change Meyer.dyadicSchwartz 0 k (U fun _ => false) = Meyer.dyadicSchwartz 0 k (U t)
    rw [h]
  · simp only [inhomogeneousLevelIndex, Specs.FourierAN06.Scales.inhomogeneousLevelIndex, dite_eq_right h]
    rfl

open Specs.FourierAN06.Scales
  (besovExpression triebelLizorkinExpression homogeneousBlockFun inhomogeneousBlockFun
    homogeneousBesovNorm homogeneousTriebelLizorkinNorm
    inhomogeneousBesovNorm inhomogeneousTriebelLizorkinNorm)

private theorem synthesis_norm_conversion {ι : Type} [Countable ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] {level : ι → ℤ} {s : ℝ} {p q : ℝ≥0∞}
    (hp : 1 ≤ p) (hpt : p < ∞) (hq : 1 ≤ q) (hqt : q < ∞)
    {u : ι → Euclidean d → ℂ} (hu : ∀ j, Measurable (u j))
    {v : ι → Euclidean d → ℝ≥0∞} (hv : ∀ j, Measurable (v j)) (C : ℝ≥0)
    (h : let gu := fun j x => dyadicWeight s (level j) * ‖u j x‖ₑ
         let gv := fun j x => dyadicWeight s (level j) * v j x
         outerSequenceNorm p q gu ≤ C * outerSequenceNorm p q gv ∧
         mixedNorm p q gu ≤ C * mixedNorm p q gv) :
    besovExpression level s p q u ≤ C * coefficientBesovExpression level s p q v ∧
    triebelLizorkinExpression level s p q u ≤ C * coefficientTriebelLizorkinExpression level s p q v := by
  have hp0 := (zero_lt_one.trans_le hp).ne'
  have hq0 := (zero_lt_one.trans_le hq).ne'
  have hB := h.1
  have hF := h.2
  constructor
  · change besovExpression level s p q u ≤ C *
      Specs.FourierAN06.Scales.coefficientBesovExpression level s p q v
    unfold besovExpression Specs.FourierAN06.Scales.coefficientBesovExpression
    rw [coefficientSequenceNorm_eq_eLpNorm_count q _ hq0 hqt]
    simpa only [outerSequenceNorm, eLpNorm_const_mul volume (hu _).enorm p hp0 hpt.ne,
      eLpNorm_enorm _ (hu _).aestronglyMeasurable, eLpNorm_const_mul volume (hv _) p hp0 hpt.ne]
      using hB
  · change triebelLizorkinExpression level s p q u ≤ C *
      Specs.FourierAN06.Scales.coefficientTriebelLizorkinExpression level s p q v
    unfold triebelLizorkinExpression Specs.FourierAN06.Scales.coefficientTriebelLizorkinExpression
    simp_rw [coefficientSequenceNorm_eq_eLpNorm_count q _ hq0 hqt]
    exact hF

theorem homogeneousSynthesis_bound : Specs.FourierAN06.Scales.homogeneousSynthesisBoundType := by
  classical
  intro d hd φ ψ U V hT r s p q hp hpt hq hqt
  let m (l : ℤ) := r.annular.toCompactSymbol.dyadicDilate l
  obtain ⟨B, C, hdec⟩ := homogeneous_project_decay r.annular hT (2 * (d + 1))
  obtain ⟨D, hD⟩ := weighted_finite_synthesis (ε := fun _ : ℤ => WaveletType d)
    id Function.injective_id hd s p q hp hpt hq hqt (Finset.Icc (-(B : ℤ)) B) C
    m (fun _ t => U t) hdec
  refine ⟨D, fun a => ?_⟩
  obtain ⟨J, K, hK, hsum⟩ := group_finite_coefficients homogeneousIndexEquiv a (homogeneousWavelet U)
  have hK' (j k) (hk : k ∉ K) (t : WaveletType d) : homogeneousSlice a j t k = 0 :=
    hK j k hk t
  have he : homogeneousFiniteSynthesis U a =
      ∑ j ∈ J, finiteLevelSum j K (fun t : WaveletType d => U t) (homogeneousSlice a j) := hsum
  let T : PolynomialQuotient d :=
    Submodule.Quotient.mk ((homogeneousFiniteSynthesis U a : Schwartz d) : Tempered.Distribution d)
  let f (l : ℤ) := fun x => homogeneousBlockFun r l T x
  have hf (l : ℤ) : f l = (project (m l) (homogeneousFiniteSynthesis U a) : Euclidean d → ℂ) :=
    funext (blockFun_of_schwartz (m l) _)
  have hb := hD J (fun _ => K) (homogeneousSlice a) hK'
  simp only [id_eq] at hb
  rw [← he] at hb
  have hbf : (fun l x => dyadicWeight s l * ‖project (m l) (homogeneousFiniteSynthesis U a) x‖ₑ) =
      (fun l x => dyadicWeight s l * ‖f l x‖ₑ) := by
    funext l x
    rw [hf l]
  rw [hbf] at hb
  exact synthesis_norm_conversion (level := id) (u := f)
    (v := homogeneousCoefficientStep a) hp hpt hq hqt
    (fun l => (hf l).symm ▸ (project (m l) (homogeneousFiniteSynthesis U a)).continuous.measurable)
    (fun j => coefficientStep_measurable j (homogeneousSlice a j)) D hb

theorem inhomogeneousSynthesis_bound : Specs.FourierAN06.Scales.inhomogeneousSynthesisBoundType := by
  classical
  intro d hd φ ψ U V hL hT r s p q hp hpt hq hqt
  obtain ⟨B, C, hdec⟩ := inhomogeneous_project_decay r hL hT (2 * (d + 1))
  obtain ⟨D, hD⟩ := weighted_finite_synthesis (ε := InhomogeneousLevelType d)
    (fun j : ℕ => (j : ℤ)) Int.ofNat_injective hd s p q hp hpt hq hqt
    (Finset.Icc (-(B : ℤ)) B) C r.symbol (fun _ t => U t) hdec
  refine ⟨D, fun a => ?_⟩
  obtain ⟨J, K, hK, hsum⟩ := group_finite_coefficients inhomogeneousIndexEquiv a (inhomogeneousWavelet U)
  have hK' (j k) (hk : k ∉ K) (t : InhomogeneousLevelType d j) : inhomogeneousSlice a j t k = 0 :=
    hK j k hk t
  have he : inhomogeneousFiniteSynthesis U a =
      ∑ j ∈ J, finiteLevelSum j K (fun t : InhomogeneousLevelType d j => U t)
        (inhomogeneousSlice a j) := by
    change inhomogeneousFiniteSynthesis U a = _ at hsum
    simp only [inhomogeneousIndexEquiv, Equiv.coe_fn_mk, inhomogeneousWavelet_at_level] at hsum
    exact hsum
  let f (l : ℕ) := fun x => inhomogeneousBlockFun r l (inhomogeneousFiniteSynthesis U a) x
  have hf (l : ℕ) : f l =
      (project (r.symbol l) (inhomogeneousFiniteSynthesis U a) : Euclidean d → ℂ) :=
    funext (blockFun_of_schwartz (r.symbol l) _)
  have hb := hD J (fun _ => K) (inhomogeneousSlice a) hK'
  dsimp only at hb
  rw [← he] at hb
  have hbf :
      (fun (l : ℕ) x => dyadicWeight s l * ‖project (r.symbol l) (inhomogeneousFiniteSynthesis U a) x‖ₑ) =
      (fun (l : ℕ) x => dyadicWeight s l * ‖f l x‖ₑ) := by
    funext l x
    rw [hf l]
  rw [hbf] at hb
  exact synthesis_norm_conversion (level := fun j : ℕ => (j : ℤ)) (u := f)
    (v := inhomogeneousCoefficientStep a) hp hpt hq hqt
    (fun l => (hf l).symm ▸ (project (r.symbol l) (inhomogeneousFiniteSynthesis U a)).continuous.measurable)
    (fun j => coefficientStep_measurable j (inhomogeneousSlice a j)) D hb

end FourierAN06.Scales
