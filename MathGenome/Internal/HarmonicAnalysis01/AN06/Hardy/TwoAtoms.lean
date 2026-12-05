import MathGenome.Internal.HarmonicAnalysis01.AN06.Hardy.AtomicData
import MathGenome.Internal.FunctionalAnalysis.ExpandedFA.Hardy.HardyPAtoms

/-! The complex two-atom model for Euclidean atomic Hardy space. -/

open MeasureTheory

namespace AN06.Hardy

open ExpandedFA.Hardy

/-- The ball-supported mean-zero L² class has a Hardy lift with the
homogeneous bound `C * (|B|^(1/2) * ‖f‖)`. -/
theorem ball_supported_l2_bound (d : ℕ) (_hd : 0 < d) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (f : Fourier.L2 d) (c : Fourier.Euclidean d) (r : ℝ), 0 < r →
        (∀ᵐ x ∂volume, x ∉ Metric.ball c r → f x = 0) →
        (∫ x, f x) = 0 →
        ∃ h : H1 d, (embedding d h : Fourier.Euclidean d → ℂ) =ᵐ[volume] f ∧
          ‖h‖ ≤ C * ((volume.real (Metric.ball c r)) ^ (1 / 2 : ℝ) * ‖f‖) := by
  have hraw : HardyPAtomsSpec.RawAtomBound.{0} := HardyPAtoms.pAtoms_main.2.2.1
  obtain ⟨C, hC, hlift⟩ := hraw d 2 (by norm_num)
  refine ⟨C, hC, ?_⟩
  intro f c r hr hs hmean
  by_cases hf : f = 0
  · subst f
    refine ⟨0, ?_, by simp⟩
    rw [map_zero]
    exact (Lp.coeFn_zero ℂ 1 _).trans (Lp.coeFn_zero ℂ 2 _).symm
  let V := volume.real (Metric.ball c r)
  have hV : 0 < V := ENNReal.toReal_pos (Metric.measure_ball_pos volume c hr).ne'
    measure_ball_ne_top
  have hfNorm : 0 < ‖f‖ := norm_pos_iff.mpr hf
  let K := V ^ (1 / 2 : ℝ) * ‖f‖
  have hK : 0 < K := mul_pos (Real.rpow_pos_of_pos hV _) hfNorm
  let k : ℂ := K
  have hkn : ‖k‖ = K := Complex.norm_of_nonneg hK.le
  have hk : k ≠ 0 := norm_pos_iff.mp (hkn.symm ▸ hK)
  let g : Fourier.L2 d := k⁻¹ • f
  have hscale : (g : Fourier.Euclidean d → ℂ) =ᵐ[volume]
      k⁻¹ • (f : Fourier.Euclidean d → ℂ) := Lp.coeFn_smul _ _
  have hgmean : (∫ x, g x) = 0 := by
    rw [integral_congr_ae hscale]
    change (∫ x, k⁻¹ • f x) = 0
    rw [integral_smul, hmean, smul_zero]
  have hgs : ∀ᵐ x ∂volume, x ∉ Metric.ball c r → g x = 0 := by
    filter_upwards [hscale, hs] with x hscale_x hs_x hx
    change g x = k⁻¹ • f x at hscale_x
    rw [hscale_x, hs_x hx, smul_zero]
  have hgn : ‖g‖ ≤ V ^ (1 / (2 : ℝ) - 1) := by
    rw [show (1 / (2 : ℝ) - 1) = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg hV.le]
    change ‖k⁻¹ • f‖ ≤ _
    rw [norm_smul, norm_inv, hkn]
    change (V ^ (1 / 2 : ℝ) * ‖f‖)⁻¹ * ‖f‖ ≤ _
    rw [mul_inv, mul_assoc, inv_mul_cancel₀ hfNorm.ne', mul_one]
  have hg : MemLp g (ENNReal.ofReal 2) volume := by
    rw [ENNReal.ofReal_ofNat]
    exact Lp.memLp g
  have hgsize : (eLpNorm g (ENNReal.ofReal 2) volume).toReal ≤ V ^ (1 / (2 : ℝ) - 1) := by
    rw [ENNReal.ofReal_ofNat, ← Lp.norm_def]
    exact hgn
  obtain ⟨h, hh, hn⟩ := hlift (𝕜 := ℂ) (⇑g) hg hgmean ⟨c, r, hr, hgs, hgsize⟩
  change (embedding d h : Fourier.Euclidean d → ℂ) =ᵐ[volume] g at hh
  refine ⟨k • h, ?_, ?_⟩
  · rw [map_smul]
    filter_upwards [Lp.coeFn_smul k (embedding d h), hh, hscale] with x hx hhx hgx
    change (k • embedding d h) x = k • (embedding d h) x at hx
    change g x = k⁻¹ • f x at hgx
    rw [hx, hhx, hgx, smul_inv_smul₀ hk]
  · rw [norm_smul, hkn]
    exact (mul_le_mul_of_nonneg_left hn hK.le).trans_eq (mul_comm K C)

/-- Two-atoms have uniformly bounded lifts into atomic Hardy space. -/
theorem two_atom_hardy_bound (d : ℕ) (_hd : 0 < d) :
    ∃ C : ℝ, 0 < C ∧ ∀ a : TwoAtom d, ∃ h : H1 d, embedding d h = a.val ∧ ‖h‖ ≤ C := by
  have hbound : HardyPAtomsSpec.AtomBound.{0} := HardyPAtoms.pAtoms_main.2.1
  obtain ⟨C, hC, h⟩ := hbound d 2 (by norm_num)
  exact ⟨C, hC, fun a => h a⟩

/-- Absolutely summable coefficients give an actual L¹ sum of two-atoms. -/
theorem two_atomic_synthesis (d : ℕ) (_hd : 0 < d) (a : ℕ → TwoAtom d) (coeff : ℕ → ℂ)
    (hc : Summable (fun j => ‖coeff j‖)) :
    ∃ f : L1 d, HasSum (fun j => coeff j • (a j).val) f ∧ ‖f‖ ≤ ∑' j, ‖coeff j‖ :=
  HardyPAtoms.pAtomic_synthesis d 2 (by norm_num) a coeff hc

/-- The two-atomic series have the same Hardy range with the stated
two-sided comparison for the coefficient-infimum norm. -/
theorem two_atomic_equivalence (d : ℕ) (_hd : 0 < d) :
    ∃ C : ℝ, 0 < C ∧ ∀ f : L1 d,
      ((∃ h : H1 d, embedding d h = f) ↔ HasTwoAtomicSeries f) ∧
      ∀ h : H1 d, embedding d h = f →
        twoAtomicNorm f ≤ ‖h‖ ∧ ‖h‖ ≤ C * twoAtomicNorm f := by
  have hequiv : HardyPAtomsSpec.EquivalentNorm.{0} := HardyPAtoms.pAtoms_main.2.2.2.1
  obtain ⟨C, hC, h⟩ := hequiv d 2 (by norm_num)
  exact ⟨C, hC, fun f => h f⟩

end AN06.Hardy
