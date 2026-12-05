import MathGenome.Internal.HarmonicAnalysis02.Specs.FourierAN06.Scales.DyadicNorms
import MathGenome.Internal.HarmonicAnalysis02.FourierAN06.Scales.MomentTests
import MathGenome.Internal.HarmonicAnalysis01.AN06.FunctionSpaces.SmoothPieces
import MathGenome.Internal.HarmonicAnalysis01.AN06.FunctionSpaces.Resolution
import Batteries.Tactic.OpenPrivate

/-! Dyadic decompositions and the Besov and Triebel–Lizorkin scales. -/

open MeasureTheory Set
open scoped ENNReal Topology

namespace FourierAN06.Scales

open Specs.AN06.Fourier

noncomputable section

abbrev CompactSymbol := @Specs.FourierAN06.Scales.CompactSymbol
abbrev AnnularSymbol := @Specs.FourierAN06.Scales.AnnularSymbol
abbrev CompactSymbol.dyadicDilate := @Specs.FourierAN06.Scales.CompactSymbol.dyadicDilate
abbrev HomogeneousResolution := @Specs.FourierAN06.Scales.HomogeneousResolution
abbrev InhomogeneousResolution := @Specs.FourierAN06.Scales.InhomogeneousResolution
abbrev InhomogeneousResolution.symbol := @Specs.FourierAN06.Scales.InhomogeneousResolution.symbol
abbrev frequencyTest := @Specs.FourierAN06.Scales.frequencyTest
abbrev block := @Specs.FourierAN06.Scales.block
abbrev blockFun := @Specs.FourierAN06.Scales.blockFun
abbrev annularBlock := @Specs.FourierAN06.Scales.annularBlock
abbrev annularBlockFun := @Specs.FourierAN06.Scales.annularBlockFun
abbrev canonicalLow := @Specs.FourierAN06.Scales.canonicalLow
abbrev canonicalAnnular := @Specs.FourierAN06.Scales.canonicalAnnular
abbrev canonicalInhomogeneousBlock := @Specs.FourierAN06.Scales.canonicalInhomogeneousBlock
abbrev canonicalInhomogeneousBlockFun := @Specs.FourierAN06.Scales.canonicalInhomogeneousBlockFun
abbrev canonicalHomogeneousBlock := @Specs.FourierAN06.Scales.canonicalHomogeneousBlock
abbrev canonicalHomogeneousBlockFun := @Specs.FourierAN06.Scales.canonicalHomogeneousBlockFun
abbrev inhomogeneousBlock := @Specs.FourierAN06.Scales.inhomogeneousBlock
abbrev inhomogeneousBlockFun := @Specs.FourierAN06.Scales.inhomogeneousBlockFun
abbrev homogeneousBlock := @Specs.FourierAN06.Scales.homogeneousBlock
abbrev homogeneousBlockFun := @Specs.FourierAN06.Scales.homogeneousBlockFun
abbrev dyadicWeight := @Specs.FourierAN06.Scales.dyadicWeight
abbrev besovExpression := @Specs.FourierAN06.Scales.besovExpression
abbrev triebelLizorkinExpression := @Specs.FourierAN06.Scales.triebelLizorkinExpression
abbrev inhomogeneousBesovNorm := @Specs.FourierAN06.Scales.inhomogeneousBesovNorm
abbrev homogeneousBesovNorm := @Specs.FourierAN06.Scales.homogeneousBesovNorm
abbrev inhomogeneousTriebelLizorkinNorm := @Specs.FourierAN06.Scales.inhomogeneousTriebelLizorkinNorm
abbrev homogeneousTriebelLizorkinNorm := @Specs.FourierAN06.Scales.homogeneousTriebelLizorkinNorm
abbrev InhomogeneousBesov := @Specs.FourierAN06.Scales.InhomogeneousBesov
abbrev HomogeneousBesov := @Specs.FourierAN06.Scales.HomogeneousBesov
abbrev InhomogeneousTriebelLizorkin := @Specs.FourierAN06.Scales.InhomogeneousTriebelLizorkin
abbrev HomogeneousTriebelLizorkin := @Specs.FourierAN06.Scales.HomogeneousTriebelLizorkin
abbrev DyadicCutoff := Specs.FourierAN06.Scales.DyadicCutoff

variable {d : ℕ}

@[simp] theorem frequencyTest_apply : Specs.FourierAN06.Scales.frequencyTestApplyType :=
  fun _ _ _ => rfl

@[simp] theorem annularBlock_mk : Specs.FourierAN06.Scales.annularBlockMkType :=
  fun _ _ _ => rfl

@[simp] theorem annularBlockFun_mk : Specs.FourierAN06.Scales.annularBlockFunMkType :=
  fun _ _ _ => rfl

open private sum_dyadicSymbol from MathGenome.Internal.HarmonicAnalysis01.AN06.FunctionSpaces.Resolution

private theorem cutoff_eq_one_of_norm_le_pow (χ : DyadicCutoff d) (N : ℕ) (ξ : Euclidean d)
    (h : ‖ξ‖ ≤ (2 : ℝ) ^ N) :
    χ (((2 : ℝ) ^ N)⁻¹ • ξ) = 1 := by
  have hpos : 0 < (2 : ℝ) ^ N := by positivity
  apply χ.eq_one
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), inv_mul_le_iff₀ hpos, mul_one]
  exact h

private theorem compactSymbol_supported_below (a : CompactSymbol d) :
    ∃ N : ℕ, ∀ ξ, a ξ ≠ 0 → ‖ξ‖ ≤ (2 : ℝ) ^ N := by
  obtain ⟨R, _, hR⟩ := a.compactSupport.isBounded.subset_closedBall_lt 0 (0 : Euclidean d)
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt R (one_lt_two : (1 : ℝ) < 2)
  refine ⟨N, fun ξ hξ => ?_⟩
  have h : ‖ξ‖ ≤ R := by simpa using hR (subset_closure hξ)
  exact h.trans hN.le

/-- A compactly supported multiplier is unchanged by a sufficiently large canonical cutoff.
The finite canonical decomposition of its output supplies the smooth representative. -/
private theorem finite_canonical_blocks (a : CompactSymbol d) (T : Tempered.Distribution d) :
    ∃ (χ : DyadicCutoff d) (N : ℕ),
      blockFun a T = (fun x => ∑ j ∈ Finset.range (N + 1),
        AN06.FunctionSpaces.dyadicPieceFun χ j (block a T) x) ∧
      block a T = ∑ j ∈ Finset.range (N + 1), AN06.FunctionSpaces.dyadicPiece χ j (block a T) := by
  obtain ⟨χ⟩ := AN06.FunctionSpaces.cutoff_nonempty d
  obtain ⟨N, hN⟩ := compactSymbol_supported_below a
  let c : Euclidean d → ℂ := fun ξ => (χ (((2 : ℝ) ^ N)⁻¹ • ξ) : ℂ)
  have hac (ξ : Euclidean d) : a ξ * c ξ = a ξ := by
    by_cases h : a ξ = 0
    · simp [h]
    · have hc : c ξ = 1 := by
        change (χ (((2 : ℝ) ^ N)⁻¹ • ξ) : ℂ) = 1
        rw [cutoff_eq_one_of_norm_le_pow χ N ξ (hN ξ h), Complex.ofReal_one]
      rw [hc, mul_one]
  have ha := a.compactSupport.hasTemperateGrowth a.smooth
  let b := (canonicalLow χ).dyadicDilate (N : ℤ)
  have hbc : c = (b : Euclidean d → ℂ) := by
    funext ξ
    change c ξ = (χ (((2 : ℝ) ^ (-(N : ℤ))) • ξ) : ℂ)
    rw [zpow_neg, zpow_natCast]
  have hc : c.HasTemperateGrowth := hbc ▸ b.compactSupport.hasTemperateGrowth b.smooth
  refine ⟨χ, N, ?_, ?_⟩
  · have hF : Tempered.fourier d (block a T) = Tempered.multiply a (Tempered.fourier d T) := by
      change Tempered.fourier d ((Tempered.fourier d).symm _) = _
      exact (Tempered.fourier d).apply_symm_apply _
    funext x
    have htest :
        SchwartzMap.smulLeftCLM ℂ a (∑ j ∈ Finset.range (N + 1),
          AN06.FunctionSpaces.dyadicTest χ j x) = frequencyTest a x := by
      ext ξ
      rw [SchwartzMap.smulLeftCLM_apply_apply ha, frequencyTest_apply]
      simp only [sum_apply, AN06.FunctionSpaces.dyadicTest_apply, ← Finset.mul_sum]
      rw [sum_dyadicSymbol]
      change a ξ * (_ * c ξ) = _ * a ξ
      rw [mul_left_comm, hac]
    have hEval := congrArg (fun v : Schwartz d => Tempered.fourier d T v) htest
    change Tempered.fourier d T (frequencyTest a x) =
      ∑ j ∈ Finset.range (N + 1), Tempered.fourier d (block a T)
        (AN06.FunctionSpaces.dyadicTest χ j x)
    rw [← map_sum, hF]
    exact hEval.symm
  · rw [AN06.FunctionSpaces.sum_dyadicPiece_eq_multiplier]
    change block a T = Tempered.multiplier c (block a T)
    have h := TemperedDistribution.fourierMultiplierCLM_fourierMultiplierCLM_apply ha hc T
    change Tempered.multiplier c (block a T) = Tempered.multiplier
      ((a : Euclidean d → ℂ) * c) T at h
    rw [show (a : Euclidean d → ℂ) * c = a from funext hac] at h
    exact h.symm

theorem blockFun_temperate : Specs.FourierAN06.Scales.blockFunTemperateType := by
  intro d a T
  obtain ⟨χ, N, h, _⟩ := finite_canonical_blocks a T
  change (blockFun a T).HasTemperateGrowth
  rw [h]
  exact Function.HasTemperateGrowth.sum (s := Finset.range (N + 1))
    (fun j _ => AN06.FunctionSpaces.dyadicPieceFun_temperate χ j (block a T))

theorem regularFunction_blockFun : Specs.FourierAN06.Scales.regularFunctionBlockFunType := by
  intro d a T h
  obtain ⟨χ, N, hfun, hdist⟩ := finite_canonical_blocks a T
  let U := block a T
  have hg (j : ℕ) := AN06.FunctionSpaces.dyadicPieceFun_temperate χ j U
  ext v
  change (∫ x, v x * blockFun a T x ∂volume) = block a T v
  rw [hfun]
  conv_rhs => rw [hdist]
  simp only [Finset.mul_sum, sum_apply]
  rw [integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro j _
    have hj := DFunLike.congr_fun (AN06.FunctionSpaces.regularFunction_dyadicPieceFun χ j U (hg j)) v
    exact hj
  · intro j _
    let w := SchwartzMap.smulLeftCLM ℂ (AN06.FunctionSpaces.dyadicPieceFun χ j U) v
    refine w.integrable.congr (Filter.Eventually.of_forall fun x => ?_)
    rw [SchwartzMap.smulLeftCLM_apply_apply (hg j), smul_eq_mul, mul_comm]

theorem annularBlockFun_temperate : Specs.FourierAN06.Scales.annularBlockFunTemperateType := by
  intro d a j T
  obtain ⟨T, rfl⟩ := Submodule.Quotient.mk_surjective (polynomials d) T
  exact blockFun_temperate _ T

theorem regularFunction_annularBlockFun :
    Specs.FourierAN06.Scales.regularFunctionAnnularBlockFunType := by
  intro d a j T
  obtain ⟨T, rfl⟩ := Submodule.Quotient.mk_surjective (polynomials d) T
  exact regularFunction_blockFun _ T

private theorem canonical_annular_dilate_apply (χ : DyadicCutoff d) (j : ℤ) (ξ : Euclidean d) :
    (canonicalAnnular χ).toCompactSymbol.dyadicDilate j ξ =
      (χ ((2 : ℝ) ^ (-j) • ξ) : ℂ) - (χ ((2 : ℝ) ^ (-(j - 1)) • ξ) : ℂ) := by
  change (↑(χ ((2 : ℝ) ^ (-j) • ξ) - χ ((2 : ℝ) • ((2 : ℝ) ^ (-j) • ξ))) : ℂ) = _
  rw [Complex.ofReal_sub, smul_smul, show (2 : ℝ) * 2 ^ (-j) = 2 ^ (-(j - 1)) by
    rw [show -(j - 1) = 1 + (-j) by omega, zpow_add₀ two_ne_zero, zpow_one]]

private theorem canonical_inhomogeneous_symbol (χ : DyadicCutoff d) (j : ℕ) (ξ : Euclidean d) :
    (match j with
      | 0 => canonicalLow χ ξ
      | k + 1 => (canonicalAnnular χ).toCompactSymbol.dyadicDilate ((k : ℤ) + 1) ξ) =
      (AN06.FunctionSpaces.dyadicSymbol χ j ξ : ℂ) := by
  cases j with
  | zero => rfl
  | succ k =>
    rw [AN06.FunctionSpaces.dyadicSymbol_succ, Complex.ofReal_sub]
    change (canonicalAnnular χ).toCompactSymbol.dyadicDilate ((k : ℤ) + 1) ξ = _
    rw [canonical_annular_dilate_apply, add_sub_cancel_right]
    simp only [zpow_neg, ← Int.natCast_succ, zpow_natCast]

theorem canonicalInhomogeneous_partition :
    Specs.FourierAN06.Scales.canonicalInhomogeneousPartitionType := by
  intro d χ ξ
  change HasSum (fun j : ℕ => match j with
    | 0 => canonicalLow χ ξ
    | k + 1 => (canonicalAnnular χ).toCompactSymbol.dyadicDilate ((k : ℤ) + 1) ξ) 1
  rw [funext (canonical_inhomogeneous_symbol χ · ξ)]
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt ‖ξ‖ (one_lt_two : (1 : ℝ) < 2)
  have hsum : (∑ j ∈ Finset.range (N + 1),
      (AN06.FunctionSpaces.dyadicSymbol χ j ξ : ℂ)) = 1 := by
    rw [sum_dyadicSymbol, cutoff_eq_one_of_norm_le_pow χ N ξ hN.le, Complex.ofReal_one]
  refine hsum ▸ hasSum_sum_of_ne_finset_zero ?_
  intro j hj
  cases j with
  | zero => exact False.elim (hj (by simp))
  | succ k =>
    have hk : N ≤ k := by
      have hk' : ¬ k + 1 < N + 1 := fun h => hj (Finset.mem_range.mpr h)
      omega
    have hb (n : ℕ) (hn : N ≤ n) : χ (((2 : ℝ) ^ n)⁻¹ • ξ) = 1 :=
      cutoff_eq_one_of_norm_le_pow χ n ξ (hN.le.trans (pow_le_pow_right₀ one_le_two hn))
    rw [AN06.FunctionSpaces.dyadicSymbol_succ, hb k hk, hb (k + 1) (by omega), sub_self,
      Complex.ofReal_zero]

theorem canonicalHomogeneous_partition :
    Specs.FourierAN06.Scales.canonicalHomogeneousPartitionType := by
  intro d χ ξ hξ
  obtain ⟨n, hn, hn'⟩ := exists_mem_Ico_zpow (norm_pos_iff.mpr hξ) (one_lt_two : (1 : ℝ) < 2)
  let c (j : ℤ) : ℂ := (χ ((2 : ℝ) ^ (-j) • ξ) : ℂ)
  have hnorm (j : ℤ) : ‖(2 : ℝ) ^ (-j) • ξ‖ = ((2 : ℝ) ^ j)⁻¹ * ‖ξ‖ := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), zpow_neg]
  have hzero (j : ℤ) (hj : j ≤ n - 1) : c j = 0 := by
    have hpow : (2 : ℝ) ^ j * 2 ≤ ‖ξ‖ := calc
      (2 : ℝ) ^ j * 2 = (2 : ℝ) ^ (j + 1) := by
        rw [zpow_add₀ (two_ne_zero : (2 : ℝ) ≠ 0), zpow_one]
      _ ≤ (2 : ℝ) ^ n := zpow_le_zpow_right₀ one_le_two (by omega)
      _ ≤ ‖ξ‖ := hn
    change (χ ((2 : ℝ) ^ (-j) • ξ) : ℂ) = 0
    rw [χ.eq_zero _ (by rwa [hnorm, le_inv_mul_iff₀ (by positivity)]), Complex.ofReal_zero]
  have hone (j : ℤ) (hj : n + 1 ≤ j) : c j = 1 := by
    have hpow : ‖ξ‖ ≤ (2 : ℝ) ^ j :=
      hn'.le.trans (zpow_le_zpow_right₀ one_le_two hj)
    change (χ ((2 : ℝ) ^ (-j) • ξ) : ℂ) = 1
    rw [χ.eq_one _ (by rwa [hnorm, inv_mul_le_iff₀ (by positivity), mul_one]), Complex.ofReal_one]
  simp_rw [canonical_annular_dilate_apply]
  change HasSum (fun j : ℤ => c j - c (j - 1)) 1
  have hsum : (∑ j ∈ ({n, n + 1} : Finset ℤ), (c j - c (j - 1))) = 1 := by
    rw [Finset.sum_insert (by simp), Finset.sum_singleton, add_sub_cancel_right,
      hzero (n - 1) le_rfl, hone (n + 1) le_rfl, sub_zero]
    ring
  rw [← hsum]
  apply hasSum_sum_of_ne_finset_zero
  intro j hj
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
  by_cases h : j ≤ n - 1
  · rw [hzero j h, hzero (j - 1) (by omega), sub_self]
  · rw [hone j (by omega), hone (j - 1) (by omega), sub_self]

theorem canonicalInhomogeneous_block_matches :
    Specs.FourierAN06.Scales.canonicalInhomogeneousBlockMatchesType := by
  intro d χ r hl ha j
  have hs (ξ : Euclidean d) : r.symbol j ξ = (AN06.FunctionSpaces.dyadicSymbol χ j ξ : ℂ) := by
    rw [← canonical_inhomogeneous_symbol]
    cases j with
    | zero => exact congrArg (fun a : CompactSymbol d => a ξ) hl
    | succ k => exact congrArg (fun a : AnnularSymbol d => a.toCompactSymbol.dyadicDilate
        ((k : ℤ) + 1) ξ) ha
  constructor
  · change Tempered.multiplier (r.symbol j : Euclidean d → ℂ) =
      Tempered.multiplier (fun ξ => (AN06.FunctionSpaces.dyadicSymbol χ j ξ : ℂ))
    rw [funext hs]
  · funext T x
    change Tempered.fourier d T (frequencyTest (r.symbol j) x) =
      Tempered.fourier d T (AN06.FunctionSpaces.dyadicTest χ j x)
    congr 1
    ext ξ
    rw [frequencyTest_apply, AN06.FunctionSpaces.dyadicTest_apply, hs]

theorem canonicalInhomogeneous_norm_matches :
    Specs.FourierAN06.Scales.canonicalInhomogeneousNormMatchesType := by
  intro d χ r hl ha s p q hp hq T
  change eLpNorm (fun j : ℕ => dyadicWeight s (j : ℤ) *
    eLpNorm (inhomogeneousBlockFun r j T) p volume) q Measure.count = _
  simp_rw [(canonicalInhomogeneous_block_matches χ r hl ha _).2]
  rfl

theorem sequenceNorm_top : Specs.FourierAN06.Scales.sequenceNormTopType := by
  intro ι _ _ _ v
  rw [eLpNorm_exponent_top StronglyMeasurable.of_discrete.aestronglyMeasurable,
    eLpNormEssSup_count]
  rfl

theorem canonicalInhomogeneous_squareNorm_matches :
    Specs.FourierAN06.Scales.canonicalInhomogeneousSquareNormMatchesType := by
  intro d χ r hl ha s p hp hpt T
  change eLpNorm (fun x => eLpNorm (fun j : ℕ => dyadicWeight s (j : ℤ) *
    ‖inhomogeneousBlockFun r j T x‖ₑ) 2 Measure.count) p volume = _
  simp_rw [(canonicalInhomogeneous_block_matches χ r hl ha _).2]
  congr 1
  funext x
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)
    StronglyMeasurable.of_discrete.aestronglyMeasurable, lintegral_count]
  simp only [ENNReal.toReal_ofNat, enorm_eq_self, ENNReal.rpow_two,
    Specs.FourierAN06.Scales.dyadicWeight, Int.cast_natCast]
  change (∑' j : ℕ, (ENNReal.ofReal ((2 : ℝ) ^ ((j : ℝ) * s)) *
    ‖canonicalInhomogeneousBlockFun χ j T x‖ₑ) ^ (2 : ℕ)) ^ (1 / 2 : ℝ) = _
  apply congrArg (fun z : ℝ≥0∞ => z ^ (1 / 2 : ℝ))
  apply tsum_congr
  intro j
  rw [mul_pow]
  congr 1
  have hweight : 0 ≤ (2 : ℝ) ^ ((j : ℝ) * s) := by positivity
  calc
    _ = ENNReal.ofReal (((2 : ℝ) ^ ((j : ℝ) * s)) ^ (2 : ℝ)) := by
      simpa only [ENNReal.rpow_two] using
        ENNReal.ofReal_rpow_of_nonneg hweight (show 0 ≤ (2 : ℝ) by norm_num)
    _ = _ := by
      rw [← Real.rpow_mul (by norm_num : 0 ≤ (2 : ℝ))]
      congr 2
      ring

end

end FourierAN06.Scales
