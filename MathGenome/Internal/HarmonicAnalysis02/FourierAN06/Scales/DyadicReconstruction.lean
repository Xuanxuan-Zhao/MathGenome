import MathGenome.Internal.HarmonicAnalysis02.Specs.FourierAN06.Scales.DyadicReconstruction
import MathGenome.Internal.HarmonicAnalysis02.FourierAN06.Scales.DyadicNorms
import MathGenome.Internal.HarmonicAnalysis02.FourierAN06.Scales.PolynomialQuotient
import Mathlib.Analysis.Calculus.SmoothSeries

/-! Reconstruction by admissible dyadic resolutions. -/

open Filter Set
open scoped Topology

namespace FourierAN06.Scales

open Specs.AN06.Fourier

noncomputable section

variable {d : ℕ}

abbrev FrequencySupported := @Specs.FourierAN06.Scales.FrequencySupported

private theorem symbol_temperate (a : CompactSymbol d) :
    (a : Euclidean d → ℂ).HasTemperateGrowth :=
  a.compactSupport.hasTemperateGrowth a.smooth

private theorem fourier_block (a : CompactSymbol d) (T : Tempered.Distribution d) :
    Tempered.fourier d (block a T) = Tempered.multiply a (Tempered.fourier d T) := by
  change Tempered.fourier d ((Tempered.fourier d).symm _) = _
  exact (Tempered.fourier d).apply_symm_apply _

theorem block_frequencySupported : Specs.FourierAN06.Scales.blockFrequencySupportedType := by
  intro d a T v hv
  change Tempered.fourier d (block a T) v = 0
  rw [fourier_block]
  change Tempered.fourier d T (SchwartzMap.smulLeftCLM ℂ (a : Euclidean d → ℂ) v) = 0
  have hzero : SchwartzMap.smulLeftCLM ℂ (a : Euclidean d → ℂ) v = 0 := by
    ext x
    rw [SchwartzMap.smulLeftCLM_apply_apply (symbol_temperate a)]
    change a x * v x = 0
    by_cases ha : a x = 0
    · rw [ha, zero_mul]
    · have hx : x ∉ Function.support (v : Euclidean d → ℂ) :=
        fun hx => Set.disjoint_left.mp hv (subset_closure hx) (subset_closure ha)
      rw [Function.notMem_support.mp hx, mul_zero]
  rw [hzero, map_zero]

private theorem dilate_support (a : AnnularSymbol d) (j : ℤ) :
    tsupport (a.toCompactSymbol.dyadicDilate j : Euclidean d → ℂ) ⊆
      {x | a.innerRadius * (2 : ℝ) ^ j ≤ ‖x‖ ∧ ‖x‖ ≤ a.outerRadius * (2 : ℝ) ^ j} := by
  apply closure_minimal
  · intro x hx
    have h := a.support_subset (subset_closure
      (show (2 : ℝ) ^ (-j) • x ∈ Function.support (a : Euclidean d → ℂ) from hx))
    change a.innerRadius ≤ ‖(2 : ℝ) ^ (-j) • x‖ ∧
      ‖(2 : ℝ) ^ (-j) • x‖ ≤ a.outerRadius at h
    rw [norm_smul, Real.norm_of_nonneg (by positivity), zpow_neg] at h
    exact ⟨by simpa only [mul_comm a.innerRadius] using
      (le_inv_mul_iff₀ (by positivity : 0 < (2 : ℝ) ^ j)).mp h.1,
      (inv_mul_le_iff₀ (by positivity : 0 < (2 : ℝ) ^ j)).mp h.2 |>.trans_eq (mul_comm _ _)⟩
  · exact (isClosed_le continuous_const continuous_norm).inter
      (isClosed_le continuous_norm continuous_const)

theorem annularBlock_frequencySupported :
    Specs.FourierAN06.Scales.annularBlockFrequencySupportedType := by
  intro d a j Q
  obtain ⟨T, rfl⟩ := Submodule.Quotient.mk_surjective (polynomials d) Q
  intro v hv
  rw [annularBlock_mk]
  exact block_frequencySupported _ _ v (hv.mono_right (dilate_support a j))

private def canonicalInhomogeneousResolution (χ : DyadicCutoff d) : InhomogeneousResolution d :=
  ⟨canonicalLow χ, canonicalAnnular χ, canonicalInhomogeneous_partition χ⟩

private def canonicalHomogeneousResolution (χ : DyadicCutoff d) : HomogeneousResolution d :=
  ⟨canonicalAnnular χ, canonicalHomogeneous_partition χ⟩

open private canonical_inhomogeneous_symbol from MathGenome.Internal.HarmonicAnalysis02.FourierAN06.Scales.DyadicNorms

theorem canonicalInhomogeneousBlock_frequencySupported :
    Specs.FourierAN06.Scales.canonicalInhomogeneousBlockFrequencySupportedType := by
  intro d χ j T
  let r := canonicalInhomogeneousResolution χ
  rw [← (canonicalInhomogeneous_block_matches χ r rfl rfl j).1]
  intro v hv
  apply block_frequencySupported (InhomogeneousResolution.symbol r j) T v
  apply hv.mono_right
  have heq : (InhomogeneousResolution.symbol r j : Euclidean d → ℂ) =
      fun ξ => (AN06.FunctionSpaces.dyadicSymbol χ j ξ : ℂ) :=
    funext fun ξ => by
      have h := canonical_inhomogeneous_symbol χ j ξ
      cases j <;> exact h
  have hsub : tsupport (InhomogeneousResolution.symbol r j : Euclidean d → ℂ) ⊆
      tsupport (AN06.FunctionSpaces.dyadicSymbol χ j) := by
    rw [heq]
    apply closure_mono
    intro x hx
    exact fun h => hx (by change (↑(AN06.FunctionSpaces.dyadicSymbol χ j x) : ℂ) = 0; rw [h]; simp)
  apply hsub.trans
  cases j with
  | zero =>
    apply closure_minimal _ (isClosed_le continuous_norm continuous_const)
    intro x hx
    exact le_of_not_gt fun h => hx (χ.eq_zero x h.le)
  | succ k => exact AN06.FunctionSpaces.dyadicSymbol_support_succ χ k

theorem canonicalInhomogeneousBlock_regular :
    Specs.FourierAN06.Scales.canonicalInhomogeneousBlockRegularType := by
  intro d χ j T
  exact ⟨_, AN06.FunctionSpaces.regularFunction_dyadicPieceFun χ j T
    (AN06.FunctionSpaces.dyadicPieceFun_temperate χ j T)⟩

theorem canonicalHomogeneousBlock_regular :
    Specs.FourierAN06.Scales.canonicalHomogeneousBlockRegularType := by
  intro d χ j Q
  exact ⟨_, regularFunction_annularBlockFun (canonicalAnnular χ) j Q
    (annularBlockFun_temperate (canonicalAnnular χ) j Q)⟩

theorem canonicalInhomogeneous_reconstruction :
    Specs.FourierAN06.Scales.canonicalInhomogeneousReconstructionType :=
  fun χ T => AN06.FunctionSpaces.sum_dyadicPiece_tendsto χ T

/-- A pointwise identity of Schwartz functions is a Schwartz sum as soon as
every Schwartz seminorm is summable. Uniform summability of the unweighted
derivatives identifies the derivatives of the sum. -/
private theorem schwartz_hasSum_of_seminorms {ι : Type*} (f : ι → Schwartz d) (u : Schwartz d)
    (h : ∀ k n, Summable (fun j => SchwartzMap.seminorm ℂ k n (f j)))
    (hpoint : ∀ x, HasSum (fun j => f j x) (u x)) : HasSum f u := by
  classical
  have hfun : (fun x => ∑' j, f j x) = (u : Euclidean d → ℂ) :=
    funext fun x => (hpoint x).tsum_eq
  have hderiv (n : ℕ) (x : Euclidean d) :
      iteratedFDeriv ℝ n (u : Euclidean d → ℂ) x =
        ∑' j, iteratedFDeriv ℝ n (f j : Euclidean d → ℂ) x := by
    rw [← hfun]
    exact iteratedFDeriv_tsum_apply (N := (⊤ : ℕ∞))
      (fun j => (f j).smooth _) (fun k _ => h 0 k)
      (fun k j y _ => SchwartzMap.norm_iteratedFDeriv_le_seminorm ℂ (f j) k y)
      le_top x
  change Tendsto (fun s : Finset ι => ∑ j ∈ s, f j) atTop (𝓝 u)
  rw [(schwartz_withSeminorms ℂ (Euclidean d) ℂ).tendsto_nhds]
  rintro ⟨k, n⟩ ε hε
  let q (j : ι) := SchwartzMap.seminorm ℂ k n (f j)
  filter_upwards [(tendsto_tsum_compl_atTop_zero q).eventually_lt_const hε] with s hs
  change SchwartzMap.seminorm ℂ k n ((∑ j ∈ s, f j) - u) < ε
  refine lt_of_le_of_lt (SchwartzMap.seminorm_le_bound ℂ k n _ ?_ ?_) hs
  · exact tsum_nonneg fun j => apply_nonneg (SchwartzMap.seminorm ℂ k n) (f j)
  · intro x
    let D (j : ι) := iteratedFDeriv ℝ n (f j : Euclidean d → ℂ) x
    have hD : Summable D := (h 0 n).of_norm_bounded fun j =>
      SchwartzMap.norm_iteratedFDeriv_le_seminorm ℂ (f j) n x
    have hsum : iteratedFDeriv ℝ n
        (⇑(∑ j ∈ s, f j) : Euclidean d → ℂ) x = ∑ j ∈ s, D j := by
      have heq : (⇑(∑ j ∈ s, f j) : Euclidean d → ℂ) =
          fun y => ∑ j ∈ s, f j y := funext fun y => sum_apply _ _ y
      rw [heq, iteratedFDeriv_fun_sum_apply fun j _ => ((f j).smooth _).contDiffAt]
    change ‖x‖ ^ k * ‖iteratedFDeriv ℝ n
      ((⇑(∑ j ∈ s, f j) : Euclidean d → ℂ) - (u : Euclidean d → ℂ)) x‖ ≤ _
    rw [iteratedFDeriv_sub_apply
      ((SchwartzMap.smooth _ _).contDiffAt) ((u.smooth _).contDiffAt), hsum, hderiv]
    change ‖x‖ ^ k * ‖(∑ j ∈ s, D j) - ∑' j, D j‖ ≤ _
    rw [← hD.sum_add_tsum_compl (s := s), sub_add_cancel_left, norm_neg]
    rw [← Real.norm_of_nonneg (show 0 ≤ ‖x‖ ^ k by positivity), ← norm_smul]
    calc
      _ = ‖∑' j : {j // j ∉ s}, (‖x‖ ^ k : ℝ) • D j.1‖ :=
        congrArg norm ((hD.subtype (fun j => j ∉ s)).tsum_const_smul (‖x‖ ^ k : ℝ)).symm
      _ ≤ _ := by
        refine tsum_of_norm_bounded ((h k n).subtype (fun j => j ∉ s)).hasSum ?_
        intro j
        change ‖(‖x‖ ^ k : ℝ) • D j.1‖ ≤ q j.1
        rw [norm_smul, Real.norm_of_nonneg (by positivity)]
        exact (f j.1).le_seminorm ℂ k n x

private theorem flat_derivative_bound (u : Schwartz d)
    (hflat : ∀ n, iteratedFDeriv ℝ n (u : Euclidean d → ℂ) 0 = 0)
    (m n : ℕ) {R : ℝ} (hR : 0 ≤ R) (x : Euclidean d) (hx : ‖x‖ ≤ R) :
    ‖iteratedFDeriv ℝ n (u : Euclidean d → ℂ) x‖ ≤
      SchwartzMap.seminorm ℂ 0 (n + m) u * R ^ m := by
  induction m generalizing n x with
  | zero => simpa using SchwartzMap.norm_iteratedFDeriv_le_seminorm ℂ u n x
  | succ m ih =>
    let C := SchwartzMap.seminorm ℂ 0 (n + 1 + m) u * R ^ m
    have hM := Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
      (f := iteratedFDeriv ℝ n (u : Euclidean d → ℂ)) (C := C)
      (fun y _ => (u.smooth ⊤).differentiable_iteratedFDeriv (WithTop.coe_lt_coe.mpr (by simp : (n : ℕ∞) < ⊤)) y)
      (fun y hy => by
        rw [norm_fderiv_iteratedFDeriv]
        exact ih (n + 1) y (by simpa [Metric.mem_closedBall, dist_zero_right] using hy))
      (convex_closedBall (0 : Euclidean d) R)
      (x := 0) (y := x) (by simpa [Metric.mem_closedBall] using hR)
      (by simpa [Metric.mem_closedBall, dist_zero_right] using hx)
    rw [hflat, sub_zero, sub_zero] at hM
    calc
      _ ≤ C * ‖x‖ := hM
      _ ≤ C * R := mul_le_mul_of_nonneg_left hx (by
        dsimp [C]
        exact mul_nonneg (apply_nonneg _ _) (pow_nonneg hR _))
      _ = _ := by rw [pow_succ, ← mul_assoc, show n + (m + 1) = n + 1 + m by omega]

private def symbolTest (a : CompactSymbol d) (u : Schwartz d) : Schwartz d :=
  SchwartzMap.smulLeftCLM ℂ (a : Euclidean d → ℂ) u

private theorem symbolTest_apply (a : CompactSymbol d) (u : Schwartz d) (x : Euclidean d) :
    symbolTest a u x = a x * u x :=
  SchwartzMap.smulLeftCLM_apply_apply (symbol_temperate a) u x

private theorem norm_dilate_derivative (a : CompactSymbol d) (j : ℤ) (i : ℕ)
    (x : Euclidean d) :
    ‖iteratedFDeriv ℝ i (CompactSymbol.dyadicDilate a j : Euclidean d → ℂ) x‖ ≤
      SchwartzMap.seminorm ℂ 0 i (a.compactSupport.toSchwartzMap a.smooth) *
        ((2 : ℝ) ^ j)⁻¹ ^ i := by
  let t : ℝ := ((2 : ℝ) ^ j)⁻¹
  let L := t • ContinuousLinearMap.id ℝ (Euclidean d)
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have hL : ‖L‖ ≤ t := calc
    ‖L‖ ≤ ‖t‖ * ‖ContinuousLinearMap.id ℝ (Euclidean d)‖ :=
      ContinuousLinearMap.opNorm_smul_le _ _
    _ ≤ t := by
      rw [Real.norm_of_nonneg ht]
      exact (mul_le_mul_of_nonneg_left ContinuousLinearMap.norm_id_le ht).trans_eq (mul_one t)
  have heq : (CompactSymbol.dyadicDilate a j : Euclidean d → ℂ) = a ∘ L := by
    funext x
    change a ((2 : ℝ) ^ (-j) • x) = a (t • x)
    rw [zpow_neg]
  rw [heq, L.iteratedFDeriv_comp_right a.smooth x (by simp)]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact mul_le_mul
    (SchwartzMap.norm_iteratedFDeriv_le_seminorm ℂ (a.compactSupport.toSchwartzMap a.smooth) i (L x))
    (pow_le_pow_left₀ (norm_nonneg _) hL i) (by positivity) (apply_nonneg _ _)

private theorem seminorm_symbolTest_le (a : CompactSymbol d) (u : Schwartz d) (k n : ℕ)
    (C : ℕ → ℝ) (hC : ∀ i, 0 ≤ C i)
    (h : ∀ x ∈ tsupport (a : Euclidean d → ℂ), ∀ i ∈ Finset.range (n + 1),
      ‖x‖ ^ k * ‖iteratedFDeriv ℝ i (a : Euclidean d → ℂ) x‖ *
        ‖iteratedFDeriv ℝ (n - i) (u : Euclidean d → ℂ) x‖ ≤ C i) :
    SchwartzMap.seminorm ℂ k n (symbolTest a u) ≤
      ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * C i := by
  refine SchwartzMap.seminorm_le_bound ℂ k n _ (Finset.sum_nonneg (fun i _ => mul_nonneg (Nat.cast_nonneg _) (hC i))) ?_
  intro x
  have hfun : (symbolTest a u : Euclidean d → ℂ) = fun y => a y * u y :=
    funext (symbolTest_apply a u)
  rw [hfun]
  by_cases hx : x ∈ tsupport (a : Euclidean d → ℂ)
  · refine (mul_le_mul_of_nonneg_left
      (norm_iteratedFDeriv_mul_le a.smooth (u.smooth _) x (by simp))
      (pow_nonneg (norm_nonneg _) _)).trans ?_
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i hi
    have hh := mul_le_mul_of_nonneg_left (h x hx i hi) (Nat.cast_nonneg (n.choose i))
    convert hh using 1
    ring
  · have hz : iteratedFDeriv ℝ n (fun y => a y * u y) x = 0 :=
      Function.notMem_support.mp fun hx' =>
        hx (tsupport_mul_subset_left (support_iteratedFDeriv_subset n hx'))
    simp only [hz, norm_zero, mul_zero]
    exact Finset.sum_nonneg (fun i _ => mul_nonneg (Nat.cast_nonneg _) (hC i))

/-- Outside the inner radius of a positive dilate, one extra Schwartz weight
gives geometric decay in the dyadic scale. -/
private theorem seminorm_dilate_high (a : AnnularSymbol d) (u : Schwartz d) (k n : ℕ) :
    ∃ C : ℝ, ∀ j : ℤ, 0 ≤ j →
      SchwartzMap.seminorm ℂ k n (symbolTest (a.toCompactSymbol.dyadicDilate j) u)
        ≤ C * ((2 : ℝ) ^ j)⁻¹ := by
  let A (i : ℕ) := SchwartzMap.seminorm ℂ 0 i
    (a.compactSupport.toSchwartzMap a.smooth)
  let B (i : ℕ) := SchwartzMap.seminorm ℂ (k + 1) (n - i) u
  let C (i : ℕ) := A i * B i * a.innerRadius⁻¹
  have hA (i : ℕ) : 0 ≤ A i := apply_nonneg _ _
  have hB (i : ℕ) : 0 ≤ B i := apply_nonneg _ _
  have hC (i : ℕ) : 0 ≤ C i :=
    mul_nonneg (mul_nonneg (hA i) (hB i)) (inv_nonneg.mpr a.innerRadius_pos.le)
  refine ⟨∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * C i, fun j hj => ?_⟩
  let t : ℝ := (2 : ℝ) ^ j
  have ht : 0 < t := by dsimp [t]; positivity
  have ht1 : 1 ≤ t := by
    simpa [t] using (zpow_le_zpow_right₀ (a := (2 : ℝ)) one_le_two hj)
  rw [Finset.sum_mul]
  simp_rw [mul_assoc]
  apply seminorm_symbolTest_le _ u k n (fun i => C i * t⁻¹)
    (fun i => mul_nonneg (hC i) (inv_nonneg.mpr ht.le))
  intro x hx i _
  have hax : a.innerRadius * t ≤ ‖x‖ := (dilate_support a j hx).1
  have hd := norm_dilate_derivative a.toCompactSymbol j i x
  have hd' : ‖iteratedFDeriv ℝ i (a.toCompactSymbol.dyadicDilate j : Euclidean d → ℂ) x‖ ≤ A i :=
    hd.trans (mul_le_of_le_one_right (hA i) (pow_le_one₀ (inv_nonneg.mpr ht.le) (inv_le_one₀ ht |>.2 ht1)))
  have hdecay : ‖x‖ ^ k * ‖iteratedFDeriv ℝ (n - i) (u : Euclidean d → ℂ) x‖ ≤
      B i * (a.innerRadius * t)⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ (mul_pos a.innerRadius_pos ht)]
    calc
      _ ≤ (‖x‖ ^ k * ‖iteratedFDeriv ℝ (n - i) (u : Euclidean d → ℂ) x‖) * ‖x‖ :=
        mul_le_mul_of_nonneg_left hax (by positivity)
      _ = ‖x‖ ^ (k + 1) * ‖iteratedFDeriv ℝ (n - i) (u : Euclidean d → ℂ) x‖ := by
        rw [pow_succ]; ring
      _ ≤ B i := u.le_seminorm ℂ _ _ x
  calc
    _ = ‖iteratedFDeriv ℝ i (a.toCompactSymbol.dyadicDilate j : Euclidean d → ℂ) x‖ *
        (‖x‖ ^ k * ‖iteratedFDeriv ℝ (n - i) (u : Euclidean d → ℂ) x‖) := by ring
    _ ≤ A i * (B i * (a.innerRadius * t)⁻¹) :=
      mul_le_mul hd' hdecay (by positivity) (hA i)
    _ = C i * t⁻¹ := by rw [mul_inv]; dsimp [C]; ring

/-- On a negative dilate the outer radius is small. Vanishing to order
`n + 1` compensates for the loss from at most `n` derivatives of the symbol. -/
private theorem seminorm_dilate_low (a : AnnularSymbol d) (u : Schwartz d)
    (hflat : ∀ m, iteratedFDeriv ℝ m (u : Euclidean d → ℂ) 0 = 0) (k n : ℕ) :
    ∃ C : ℝ, ∀ j : ℤ, j ≤ 0 →
      SchwartzMap.seminorm ℂ k n (symbolTest (a.toCompactSymbol.dyadicDilate j) u)
        ≤ C * (2 : ℝ) ^ j := by
  let A (i : ℕ) := SchwartzMap.seminorm ℂ 0 i
    (a.compactSupport.toSchwartzMap a.smooth)
  let B (i : ℕ) := SchwartzMap.seminorm ℂ 0 (n - i + (n + 1)) u
  let C (i : ℕ) := a.outerRadius ^ k * A i * B i * a.outerRadius ^ (n + 1)
  have hA (i : ℕ) : 0 ≤ A i := apply_nonneg _ _
  have hB (i : ℕ) : 0 ≤ B i := apply_nonneg _ _
  have ha : 0 ≤ a.outerRadius := a.innerRadius_pos.le.trans a.innerRadius_le_outerRadius
  have hC (i : ℕ) : 0 ≤ C i := by dsimp [C]; positivity
  refine ⟨∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * C i, fun j hj => ?_⟩
  let t : ℝ := (2 : ℝ) ^ j
  have ht : 0 < t := by dsimp [t]; positivity
  have ht1 : t ≤ 1 := by
    simpa [t] using (zpow_le_zpow_right₀ (a := (2 : ℝ)) one_le_two hj)
  rw [Finset.sum_mul]
  simp_rw [mul_assoc]
  apply seminorm_symbolTest_le _ u k n (fun i => C i * t)
    (fun i => mul_nonneg (hC i) ht.le)
  intro x hx i hi
  have hix : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hax : ‖x‖ ≤ a.outerRadius * t := (dilate_support a j hx).2
  have hxk : ‖x‖ ^ k ≤ a.outerRadius ^ k :=
    pow_le_pow_left₀ (norm_nonneg _) (hax.trans (mul_le_of_le_one_right ha ht1)) k
  have hd := norm_dilate_derivative a.toCompactSymbol j i x
  have hlow : ‖iteratedFDeriv ℝ (n - i) (u : Euclidean d → ℂ) x‖ ≤
      B i * (a.outerRadius * t) ^ (n + 1) :=
    flat_derivative_bound u hflat (n + 1) (n - i) (mul_nonneg ha ht.le) x hax
  have hp : t⁻¹ ^ i * t ^ (n + 1) ≤ t := by
    rw [show n + 1 = i + (n - i) + 1 by omega, pow_succ, pow_add, ← mul_assoc,
      ← mul_assoc, ← mul_pow, inv_mul_cancel₀ ht.ne', one_pow, one_mul]
    exact mul_le_of_le_one_left ht.le (pow_le_one₀ ht.le ht1)
  calc
    _ ≤ a.outerRadius ^ k * (A i * t⁻¹ ^ i) * (B i * (a.outerRadius * t) ^ (n + 1)) := by
      exact mul_le_mul (mul_le_mul hxk hd (by positivity) (pow_nonneg ha _)) hlow
        (by positivity) (by positivity)
    _ = C i * (t⁻¹ ^ i * t ^ (n + 1)) := by rw [mul_pow]; dsimp [C]; ring
    _ ≤ C i * t := mul_le_mul_of_nonneg_left hp (hC i)

private theorem summable_inv_two_pow : Summable (fun k : ℕ => ((2 : ℝ)⁻¹) ^ k) :=
  summable_geometric_of_lt_one (by norm_num) (by norm_num)

private theorem inhomogeneous_symbolTest_hasSum (r : InhomogeneousResolution d) (u : Schwartz d) :
    HasSum (fun j => symbolTest (InhomogeneousResolution.symbol r j) u) u := by
  apply schwartz_hasSum_of_seminorms
  · intro k n
    obtain ⟨C, hC⟩ := seminorm_dilate_high r.annular u k n
    apply (summable_nat_add_iff 1).mp
    have hgeo := ((summable_nat_add_iff 1).mpr summable_inv_two_pow).mul_left C
    refine Summable.of_nonneg_of_le (fun j => apply_nonneg _ _) ?_ hgeo
    intro j
    change SchwartzMap.seminorm ℂ k n
      (symbolTest (r.annular.toCompactSymbol.dyadicDilate ((j : ℤ) + 1)) u) ≤
      C * ((2 : ℝ)⁻¹) ^ (j + 1)
    rw [inv_pow, ← zpow_natCast, Int.natCast_add, Int.natCast_one]
    exact hC ((j : ℤ) + 1) (by positivity)
  · intro x
    have hp : HasSum (fun j => InhomogeneousResolution.symbol r j x) 1 := by
      convert r.partition x using 1
      funext j
      cases j <;> rfl
    simpa only [symbolTest_apply, smul_eq_mul, mul_comm (u x), one_mul] using hp.const_smul (u x)

private theorem homogeneous_symbolTest_hasSum (r : HomogeneousResolution d) (u : Schwartz d)
    (hflat : ∀ m, iteratedFDeriv ℝ m (u : Euclidean d → ℂ) 0 = 0) :
    HasSum (fun j => symbolTest (r.annular.toCompactSymbol.dyadicDilate j) u) u := by
  apply schwartz_hasSum_of_seminorms
  · intro k n
    obtain ⟨C, hC⟩ := seminorm_dilate_high r.annular u k n
    obtain ⟨D, hD⟩ := seminorm_dilate_low r.annular u hflat k n
    apply summable_int_iff_summable_nat_and_neg.mpr
    constructor
    · refine Summable.of_nonneg_of_le (fun j => apply_nonneg _ _) ?_
        (summable_inv_two_pow.mul_left C)
      intro j
      simpa only [zpow_natCast, inv_pow] using hC (j : ℤ) (Int.natCast_nonneg _)
    · refine Summable.of_nonneg_of_le (fun j => apply_nonneg _ _) ?_
        (summable_inv_two_pow.mul_left D)
      intro j
      simpa only [zpow_neg, zpow_natCast, inv_pow] using hD (-(j : ℤ)) (by omega)
  · intro x
    by_cases hx : x = 0
    · subst x
      have hu : u 0 = 0 := by
        apply norm_eq_zero.mp
        simpa only [norm_iteratedFDeriv_zero, norm_zero] using congrArg norm (hflat 0)
      simpa only [symbolTest_apply, hu, mul_zero] using
        (hasSum_zero : HasSum (fun _ : ℤ => (0 : ℂ)) 0)
    · simpa only [symbolTest_apply, smul_eq_mul, mul_comm (u x), one_mul] using
        (r.partition x hx).const_smul (u x)

open scoped FourierTransform in
private theorem inverseFourier_flat (u : momentTests d) :
    ∀ n, iteratedFDeriv ℝ n (⇑((schwartzFourier d).symm (u : Schwartz d))) 0 = 0 := by
  intro n
  have hflat := (mem_momentTests_iff_fourier_flat (u : Schwartz d)).mp u.property n
  let L := -ContinuousLinearMap.id ℝ (Euclidean d)
  have hcomp : (⇑((schwartzFourier d).symm (u : Schwartz d))) =
      (schwartzFourier d (u : Schwartz d) : Euclidean d → ℂ) ∘ L := by
    funext x
    change (𝓕⁻ (u : Schwartz d)) x = (𝓕 (u : Schwartz d)) (-x)
    rw [SchwartzMap.fourierInv_coe, SchwartzMap.fourier_coe, Real.fourierInv_eq_fourier_neg]
  rw [hcomp, L.iteratedFDeriv_comp_right ((schwartzFourier d (u : Schwartz d)).smooth _) 0
    (by simp : (n : WithTop ℕ∞) ≤ ↑(⊤ : ℕ∞)), map_zero, hflat]
  ext
  simp

private theorem block_apply (a : CompactSymbol d) (T : Tempered.Distribution d) (v : Schwartz d) :
    block a T v = Tempered.fourier d T (symbolTest a ((schwartzFourier d).symm v)) := by
  change Tempered.multiplier (a : Euclidean d → ℂ) T v = _
  rw [AN06.Fourier.Tempered.multiplier_apply, AN06.Fourier.Tempered.fourierInv_apply,
    AN06.Fourier.Tempered.multiply_apply]
  rfl

private theorem test_blocks_hasSum {ι : Type*} (a : ι → CompactSymbol d)
    (T : Tempered.Distribution d) (u : Schwartz d)
    (h : HasSum (fun j => symbolTest (a j) ((schwartzFourier d).symm u))
      ((schwartzFourier d).symm u)) :
    HasSum (fun j => block (a j) T u) (T u) := by
  let U := Tempered.fourier d T
  have htest := h.map U U.continuous
  have hu : U ((schwartzFourier d).symm u) = T u := by
    dsimp only [U]
    rw [AN06.Fourier.Tempered.fourier_apply, ContinuousLinearEquiv.apply_symm_apply]
  rw [hu] at htest
  simpa only [block_apply, Function.comp_def, U] using htest

theorem inhomogeneous_reconstruction :
    Specs.FourierAN06.Scales.inhomogeneousReconstructionType := by
  intro d r T
  change Tendsto (fun s : Finset ℕ => ∑ j ∈ s, inhomogeneousBlock r j T) atTop (𝓝 T)
  apply AN06.Fourier.Tempered.tendsto_iff.mpr
  intro v
  have h := test_blocks_hasSum (InhomogeneousResolution.symbol r) T v
    (inhomogeneous_symbolTest_hasSum r ((schwartzFourier d).symm v))
  simpa only [HasSum, SummationFilter.unconditional_filter, sum_apply,
    Specs.FourierAN06.Scales.inhomogeneousBlock] using h

theorem homogeneous_reconstruction : Specs.FourierAN06.Scales.homogeneousReconstructionType := by
  intro d r Q
  obtain ⟨T, rfl⟩ := Submodule.Quotient.mk_surjective (polynomials d) Q
  obtain ⟨e, he, hconv⟩ := polynomialQuotient_identification d
  change Tendsto
    (fun s : Finset ℤ => ∑ j ∈ s, (polynomials d).mkQ
      (homogeneousBlock r j (Submodule.Quotient.mk T))) atTop (𝓝 ((polynomials d).mkQ T))
  apply hconv.mpr
  intro v
  have h := test_blocks_hasSum (fun j => r.annular.toCompactSymbol.dyadicDilate j) T
    (v : Schwartz d) (homogeneous_symbolTest_hasSum r _ (inverseFourier_flat v))
  have hb (j : ℤ) : homogeneousBlock r j (Submodule.Quotient.mk T) =
      block (r.annular.toCompactSymbol.dyadicDilate j) T := annularBlock_mk r.annular j T
  simp only [map_sum, sum_apply, he, hb]
  exact h

theorem canonicalHomogeneous_reconstruction :
    Specs.FourierAN06.Scales.canonicalHomogeneousReconstructionType := by
  intro d χ Q
  exact homogeneous_reconstruction (canonicalHomogeneousResolution χ) Q

theorem homogeneousBlock_separates : Specs.FourierAN06.Scales.homogeneousBlockSeparationType := by
  intro d r Q R h
  let e := polynomialQuotientEquiv d
  have hR : HasSum (fun j => e ((polynomials d).mkQ (homogeneousBlock r j Q))) (e R) := by
    simp_rw [h]
    exact e.toContinuousLinearMap.hasSum (homogeneous_reconstruction r R)
  exact e.injective ((e.toContinuousLinearMap.hasSum (homogeneous_reconstruction r Q)).unique hR)

theorem canonicalHomogeneousBlock_separates :
    Specs.FourierAN06.Scales.canonicalHomogeneousBlockSeparationType := by
  intro d χ Q R h
  exact homogeneousBlock_separates (canonicalHomogeneousResolution χ) h

end

end FourierAN06.Scales
