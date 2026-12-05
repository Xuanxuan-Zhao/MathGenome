import MathGenome.Internal.HarmonicAnalysis02.FourierAN06.Hardy.RealHardyDefinitions
import MathGenome.Internal.HarmonicAnalysis02.Specs.FourierAN06.Hardy.AtomicSynthesis
import MathGenome.Internal.HarmonicAnalysis01.AN06.Maximal.HardyLittlewood
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import MathGenome.Internal.FunctionalAnalysis.ExpandedFA.PartIV.HomogeneousMeromorphic

/-! The synthesis direction of the real Hardy atomic characterization. -/

noncomputable section

open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology BigOperators

namespace FourierAN06.Hardy.AtomicSynthesis

open RealHardyDefinitions AN06.Geometry

private theorem volume_ball_scale {d : ℕ} (x : Euclidean d) {t : ℝ} (ht : 0 < t) :
    volume (Metric.ball x t) =
      ENNReal.ofReal t ^ d * volume (Metric.ball (0 : Euclidean d) 1) := by
  rw [Measure.addHaar_ball_of_pos volume x ht]
  simp [finrank_euclideanSpace, ENNReal.ofReal_pow ht.le]

private theorem grandTest_norm_le_one {d N : ℕ} (θ : GrandTest d N) (z : Euclidean d) :
    ‖θ.val z‖ ≤ 1 := by
  have h := θ.property.2.2 0 (Nat.zero_le N) Fin.elim0 z
  simpa only [ExpandedFA.PartIV.HardyMaximalSpec.coordinatePartial, iteratedFDeriv_zero_apply]
    using h

private theorem kernelTest_eq_zero_of_le_dist {d N : ℕ} (θ : GrandTest d N)
    (t : Scale) (y z : Euclidean d) (hz : t.val ≤ dist y z) :
    ExpandedFA.PartIV.HardyFixedMaximalSpec.kernelTest θ.val t y z = 0 := by
  rw [kernelTest_apply]
  suffices θ.val (t.val⁻¹ • (y - z)) = 0 by simp [this]
  by_contra h
  have hm := θ.property.2.1 (subset_tsupport _ (Function.mem_support.mpr h))
  change dist (t.val⁻¹ • (y - z)) 0 < 1 at hm
  rw [dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr t.property.le),
    ← dist_eq_norm, inv_mul_lt_iff₀ t.property, mul_one] at hm
  exact (not_lt_of_ge hz) hm

private theorem grandConvolution_le_lintegral {d N : ℕ} {a : Euclidean d → ℂ}
    (ha : Integrable a volume) (θ : GrandTest d N) (t : Scale) (x y : Euclidean d)
    (hy : dist x y < t.val) :
    ‖convolve θ.val (ofIntegrable a ha) t y‖ₑ ≤
      (ENNReal.ofReal t.val ^ d)⁻¹ * ∫⁻ z in Metric.ball x (2 * t.val), ‖a z‖ₑ := by
  let v := ExpandedFA.PartIV.HardyFixedMaximalSpec.kernelTest θ.val t y
  change ‖ofIntegrable a ha v‖ₑ ≤ _
  rw [ofIntegrable_apply]
  have hs : ∀ᵐ z ∂volume, z ∉ Metric.ball x (2 * t.val) → v z * a z = 0 := by
    refine Eventually.of_forall fun z hz => ?_
    have hle : 2 * t.val ≤ dist z x := le_of_not_gt hz
    have hty : t.val ≤ dist y z := by
      have htri := dist_triangle x y z
      rw [dist_comm z x] at hle
      linarith
    change ExpandedFA.PartIV.HardyFixedMaximalSpec.kernelTest θ.val t y z * a z = 0
    rw [kernelTest_eq_zero_of_le_dist θ t y z hty, zero_mul]
  rw [← setIntegral_eq_integral_of_ae_compl_eq_zero hs]
  refine (enorm_integral_le_lintegral_enorm _).trans ?_
  rw [← lintegral_const_mul'' _ ha.aestronglyMeasurable.restrict.enorm]
  refine lintegral_mono fun z => ?_
  change ‖(ExpandedFA.PartIV.HardyFixedMaximalSpec.kernelTest θ.val t y z) * a z‖ₑ ≤ _
  rw [kernelTest_apply, enorm_mul, enorm_smul, Real.enorm_eq_ofReal
    (inv_nonneg.mpr (pow_nonneg t.property.le d)),
    ENNReal.ofReal_inv_of_pos (pow_pos t.property d), ENNReal.ofReal_pow t.property.le]
  have hθ : ‖θ.val (t.val⁻¹ • (y - z))‖ₑ ≤ 1 := by
    simpa only [← ofReal_norm, ENNReal.ofReal_one] using
      ENNReal.ofReal_le_ofReal (grandTest_norm_le_one θ (t.val⁻¹ • (y - z)))
  calc
    _ ≤ ((ENNReal.ofReal t.val ^ d)⁻¹ * 1) * ‖a z‖ₑ := by gcongr
    _ = _ := by rw [mul_one]

/-- A cone test centered within distance `t` of `x` is supported in the ball of radius `2*t` about `x`. -/
theorem atomGrandDomination :
    Specs.FourierAN06.Hardy.AtomicSynthesis.AtomGrandDomination := by
  intro d hd
  let B := (2 : ℝ≥0∞) ^ d * volume (Metric.ball (0 : Euclidean d) 1)
  have hB : B ≠ ⊤ := ENNReal.mul_ne_top (by finiteness) measure_ball_lt_top.ne
  refine ⟨B.toNNReal, ?_⟩
  intro p N r I a _ ha x
  rw [ENNReal.coe_toNNReal hB]
  refine iSup_le fun θ => iSup_le fun t => iSup_le fun y => iSup_le fun hy => ?_
  refine (grandConvolution_le_lintegral ha θ t x y hy).trans ?_
  let A := AN06.Maximal.ballAverage a x (2 * t.val)
  have ht : 0 < 2 * t.val := mul_pos (by norm_num) t.property
  have hvol : volume (Metric.ball x (2 * t.val)) = ENNReal.ofReal t.val ^ d * B := by
    rw [volume_ball_scale x ht, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), mul_pow]
    simp only [B, ENNReal.ofReal_ofNat]
    ac_rfl
  have hA : (∫⁻ z in Metric.ball x (2 * t.val), ‖a z‖ₑ) =
      volume (Metric.ball x (2 * t.val)) * A := by
    change _ = _ * (_ / _)
    rw [ENNReal.mul_div_cancel (Metric.measure_ball_pos volume x ht).ne' measure_ball_lt_top.ne]
  rw [hA, hvol, ← mul_assoc, ← mul_assoc,
    ENNReal.inv_mul_cancel (by simp [t.property]) (by finiteness), one_mul]
  apply mul_le_mul_right
  exact le_iSup_of_le (2 * t.val)
    (le_iSup (fun _ : 0 < 2 * t.val => AN06.Maximal.ballAverage a x (2 * t.val)) ht)

private theorem cubeVolume_ne_zero {d : ℕ} (I : Cube d) :
    volume (cubeSet I) ≠ 0 := by
  rw [volume_cubeSet]
  exact pow_ne_zero _ (ENNReal.ofReal_pos.mpr I.2.property).ne'

private theorem cubeVolume_ne_top {d : ℕ} (I : Cube d) :
    volume (cubeSet I) ≠ ⊤ :=
  (isCompact_cubeSet I).measure_lt_top.ne

private theorem atom_measure_norm {d m : ℕ} {p : ℝ} {r q : ℝ≥0∞} {I : Cube d}
    {a : Euclidean d → ℂ} (h : IsAtom p r m I a) (hq : q ≤ r) :
    eLpNorm a q volume ≤ volume (cubeSet I) ^ (q.toReal⁻¹ - p⁻¹) := by
  have hmeas := measurableSet_cubeSet I
  have hae : (cubeSet I).indicator a =ᵐ[volume] a := by
    filter_upwards [h.2.1] with x hx
    by_cases hi : x ∈ cubeSet I
    · exact indicator_of_mem hi _
    · rw [indicator_of_notMem hi, hx hi]
  rw [← eLpNorm_congr_ae hae, eLpNorm_indicator_eq_eLpNorm_restrict hmeas.nullMeasurableSet]
  have hb := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (μ := volume.restrict (cubeSet I))
    hq h.2.2.1.aestronglyMeasurable.restrict
  rw [Measure.restrict_apply_univ, one_div, one_div] at hb
  refine hb.trans ?_
  calc
    _ ≤ volume (cubeSet I) ^ (r.toReal⁻¹ - p⁻¹) *
        volume (cubeSet I) ^ (q.toReal⁻¹ - r.toReal⁻¹) := by
      apply mul_le_mul_left
      exact (eLpNorm_restrict_le _ _ _ _).trans (by simpa only [ENNReal.toReal_inv] using h.2.2.2.1)
    _ = _ := by
      rw [← ENNReal.rpow_add _ _ (cubeVolume_ne_zero I) (cubeVolume_ne_top I)]
      congr 1
      ring

private theorem atom_lintegral_enorm {d m : ℕ} {p : ℝ} {r : ℝ≥0∞} {I : Cube d}
    {a : Euclidean d → ℂ} (h : IsAtom p r m I a) :
    (∫⁻ x, ‖a x‖ₑ) ≤ volume (cubeSet I) ^ (1 - p⁻¹) := by
  have hr : 1 ≤ r := h.1.elim (fun hr => hr ▸ one_le_two) (fun hr => hr ▸ le_top)
  simpa only [eLpNorm_one_eq_lintegral_enorm h.2.2.1.aestronglyMeasurable,
    ENNReal.toReal_one, inv_one] using atom_measure_norm h hr

private theorem atom_integral_norm {d m : ℕ} {p : ℝ} {r : ℝ≥0∞} {I : Cube d}
    {a : Euclidean d → ℂ} (h : IsAtom p r m I a) :
    (∫ x, ‖a x‖) ≤ (I.2 : ℝ) ^ ((d : ℝ) * (1 - p⁻¹)) := by
  rw [integral_norm_eq_lintegral_enorm h.2.2.1.aestronglyMeasurable]
  have hV : volume (cubeSet I) ^ (1 - p⁻¹) ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_ne_zero (cubeVolume_ne_zero I) (cubeVolume_ne_top I)
  refine (ENNReal.toReal_mono hV (atom_lintegral_enorm h)).trans_eq ?_
  rw [← ENNReal.toReal_rpow, volume_cubeSet, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal I.2.property.le, Real.rpow_mul I.2.property.le, Real.rpow_natCast]

private theorem atom_memLp_two {d m : ℕ} {p : ℝ} {r : ℝ≥0∞} {I : Cube d}
    {a : Euclidean d → ℂ} (h : IsAtom p r m I a) :
    MemLp a 2 volume ∧ eLpNorm a 2 volume ≤ volume (cubeSet I) ^ (1 / 2 - p⁻¹) := by
  have hr : (2 : ℝ≥0∞) ≤ r := h.1.elim (fun hr => hr ▸ le_rfl) (fun hr => hr ▸ le_top)
  have hb : eLpNorm a 2 volume ≤ volume (cubeSet I) ^ ((1 : ℝ) / 2 - p⁻¹) := by
    simpa only [ENNReal.toReal_ofNat, one_div] using atom_measure_norm h hr
  exact ⟨hb.trans_lt
    (lt_top_iff_ne_top.mpr (ENNReal.rpow_ne_top_of_ne_zero (cubeVolume_ne_zero I)
      (cubeVolume_ne_top I))), hb⟩

private theorem cancellation_exponent_pos (d : ℕ) (p : ℝ) :
    0 < (d : ℝ) * (1 - p⁻¹) + (cancellationOrder d p + 1 : ℕ) := by
  have h := Nat.lt_floor_add_one ((d : ℝ) * (1 / p - 1))
  change (d : ℝ) * (1 / p - 1) < (cancellationOrder d p : ℝ) + 1 at h
  simp only [one_div] at h
  push_cast
  linarith

private theorem norm_sub_center_le {d : ℕ} {I : Cube d} {x : Euclidean d}
    (hx : x ∈ cubeSet I) : ‖x - I.1‖ ≤ (d : ℝ) * (I.2 : ℝ) := by
  let z : Euclidean d := x - I.1
  change ‖z‖ ≤ _
  calc
    ‖z‖ = ‖∑ i, z i • ExpandedFA.Fourier.basisVector i‖ :=
      congrArg norm (ExpandedFA.PartIV.HomogeneousMeromorphic.euclidean_coordinate_expansion z).symm
    _ ≤ ∑ i, ‖z i • ExpandedFA.Fourier.basisVector i‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin d, (I.2 : ℝ) := by
      apply Finset.sum_le_sum
      intro i _
      have hi : |z i| ≤ (I.2 : ℝ) / 2 := hx i
      simp [norm_smul, ExpandedFA.Fourier.basisVector, PiLp.norm_single, Real.norm_eq_abs]
      linarith [I.2.property]
    _ = _ := by simp

private theorem atom_mul_integrable {d m : ℕ} {p : ℝ} {r : ℝ≥0∞} {I : Cube d}
    {a : Euclidean d → ℂ} (h : IsAtom p r m I a) {f : Euclidean d → ℂ}
    (hf : Continuous f) : Integrable (fun x => f x * a x) volume := by
  refine (h.integrable.integrableOn.continuousOn_mul hf.continuousOn
    (isCompact_cubeSet I)).integrable_of_ae_notMem_eq_zero ?_
  filter_upwards [h.2.1] with x hx hi
  rw [hx hi, mul_zero]

private theorem monomial_mul_coord {d : ℕ} (α : Fin d → ℕ) (i : Fin d) (x : Euclidean d) :
    monomial (Function.update α i (α i + 1)) x = monomial α x * (x i : ℂ) := by
  classical
  change (∏ j, (x j : ℂ) ^ Function.update α i (α i + 1) j) =
    (∏ j, (x j : ℂ) ^ α j) * (x i : ℂ)
  rw [← Finset.prod_erase_mul Finset.univ _ (Finset.mem_univ i),
    ← Finset.prod_erase_mul Finset.univ (fun j => (x j : ℂ) ^ α j) (Finset.mem_univ i)]
  rw [Function.update_self, pow_succ, mul_assoc]
  apply congrArg (fun v => v * ((x i : ℂ) ^ α i * (x i : ℂ)))
  apply Finset.prod_congr rfl
  intro j hj
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]

private theorem atom_shifted_coordinate_product {d m k : ℕ} {p : ℝ} {r : ℝ≥0∞}
    {I : Cube d} {a : Euclidean d → ℂ} (h : IsAtom p r m I a)
    (c : Euclidean d) (w : Fin k → Fin d) (hk : k ≤ m) :
    (∫ z, (∏ j, ((z (w j) : ℂ) - (c (w j) : ℂ))) * a z) = 0 := by
  classical
  let P (α : Fin d → ℕ) (s : Finset (Fin k)) (z : Euclidean d) : ℂ :=
    monomial α z * ∏ j ∈ s, ((z (w j) : ℂ) - (c (w j) : ℂ))
  have hi (α : Fin d → ℕ) (s : Finset (Fin k)) :
      Integrable (fun z => P α s z * a z) := by
    apply atom_mul_integrable h
    change Continuous (fun z : Euclidean d => (∏ i, (z i : ℂ) ^ α i) *
      ∏ j ∈ s, ((z (w j) : ℂ) - (c (w j) : ℂ)))
    fun_prop
  have hm (s : Finset (Fin k)) (α : Fin d → ℕ) (hs : (∑ i, α i) + s.card ≤ m) :
      (∫ z, P α s z * a z) = 0 := by
    induction s using Finset.induction_on generalizing α with
    | empty =>
      simpa [P] using h.2.2.2.2 α (by simpa using hs)
    | insert j s hj ih =>
      let β := Function.update α (w j) (α (w j) + 1)
      have hdeg : (∑ i, β i) = (∑ i, α i) + 1 := by
        rw [Finset.sum_update_of_mem (Finset.mem_univ (w j))]
        have hd := Finset.sum_erase_add Finset.univ α (Finset.mem_univ (w j))
        rw [Finset.sdiff_singleton_eq_erase]
        omega
      have hz (z : Euclidean d) : P α (insert j s) z * a z =
          P β s z * a z - (c (w j) : ℂ) * (P α s z * a z) := by
        simp only [P, β, Finset.prod_insert hj, monomial_mul_coord]
        ring
      rw [Finset.card_insert_of_notMem hj] at hs
      simp_rw [hz]
      rw [integral_sub (hi β s) ((hi α s).const_mul _), integral_const_mul,
        ih β (by omega), ih α (by omega), mul_zero, sub_zero]
  simpa [P, monomial, Specs.FourierAN06.Hardy.RealHardyDefinitions.monomial] using
    hm Finset.univ (fun _ => 0) (by simpa using hk)

open ExpandedFA.Fourier (basisVector) in
private theorem multilinear_coordinate_expansion {d k : ℕ}
    (F : ContinuousMultilinearMap ℝ (fun _ : Fin k => Euclidean d) ℂ)
    (z : Fin k → Euclidean d) :
    F z = ∑ w : Fin k → Fin d,
      (∏ j, z j (w j)) • F (fun j => basisVector (w j)) := by
  classical
  conv_lhs =>
    rw [show z = (fun j => ∑ i, z j i • basisVector i) from
      funext fun j => (ExpandedFA.PartIV.HomogeneousMeromorphic.euclidean_coordinate_expansion
        (z j)).symm]
  rw [F.map_sum]
  apply Finset.sum_congr rfl
  intro w _
  exact F.map_smul_univ _ _

private theorem atom_multilinear_moment {d m k : ℕ} {p : ℝ} {r : ℝ≥0∞}
    {I : Cube d} {a : Euclidean d → ℂ} (h : IsAtom p r m I a) (c : Euclidean d)
    (hk : k ≤ m) (F : ContinuousMultilinearMap ℝ (fun _ : Fin k => Euclidean d) ℂ) :
    (∫ z, F (fun _ => z - c) * a z) = 0 := by
  classical
  let v (w : Fin k → Fin d) := F (fun j => ExpandedFA.Fourier.basisVector (w j))
  let P (w : Fin k → Fin d) (z : Euclidean d) : ℂ :=
    ∏ j, ((z (w j) : ℂ) - (c (w j) : ℂ))
  have heq (z : Euclidean d) : F (fun _ => z - c) * a z =
      ∑ w : Fin k → Fin d, v w * (P w z * a z) := by
    rw [multilinear_coordinate_expansion F (fun _ => z - c), Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro w _
    simp only [v, P, Complex.real_smul, Complex.ofReal_prod, PiLp.sub_apply, Complex.ofReal_sub]
    ring
  simp_rw [heq]
  rw [integral_finsetSum]
  · simp_rw [integral_const_mul, show ∀ w, (∫ z, P w z * a z) = 0 from
      fun w => atom_shifted_coordinate_product h c w hk, mul_zero]
    simp
  · intro w _
    apply Integrable.const_mul
    apply atom_mul_integrable h
    dsimp [P]
    fun_prop

open ExpandedFA.PartIV.HomogeneousMeromorphic in
private theorem atom_taylor_bound {d m : ℕ} {p : ℝ} {r : ℝ≥0∞} {I : Cube d}
    {a : Euclidean d → ℂ} (h : IsAtom p r m I a) (v : Schwartz d) :
    ‖∫ z, v z * a z‖ ≤
      SchwartzMap.seminorm ℂ 0 (m + 1) v * ((d : ℝ) * (I.2 : ℝ)) ^ (m + 1) *
        ∫ z, ‖a z‖ := by
  let u : Schwartz d := SchwartzMap.compSubConstCLM ℂ (-I.1) v
  let T (z : Euclidean d) : ℂ := ∑ k ∈ Finset.range (m + 1), (k.factorial : ℝ)⁻¹ •
    iteratedFDeriv ℝ k u 0 (fun _ => z - I.1)
  have hu (z : Euclidean d) : u z = v (z - -I.1) := SchwartzMap.compSubConstCLM_apply ..
  have hcont (k : ℕ) : Continuous (fun z : Euclidean d => (k.factorial : ℝ)⁻¹ •
      iteratedFDeriv ℝ k u 0 (fun _ => z - I.1)) := by
    have hdiag : Continuous (fun z : Euclidean d => fun _ : Fin k => z - I.1) :=
      continuous_pi fun _ => continuous_id.sub continuous_const
    have hk : Continuous (fun _ : Euclidean d => (k.factorial : ℝ)⁻¹) := continuous_const
    exact hk.smul ((iteratedFDeriv ℝ k u 0).coe_continuous.comp hdiag)
  have hc : Continuous T := continuous_finsetSum _ fun k _ => hcont k
  have hcancel : (∫ z, T z * a z) = 0 := by
    simp only [T, Finset.sum_mul]
    rw [integral_finsetSum]
    · apply Finset.sum_eq_zero
      intro k hk
      have hk' : k ≤ m := by simpa using Finset.mem_range.mp hk
      simp_rw [Complex.real_smul, mul_assoc, integral_const_mul,
        atom_multilinear_moment h I.1 hk', mul_zero]
    · intro k _
      exact atom_mul_integrable h (hcont k)
  have hsub : (∫ z, (v z - T z) * a z) = ∫ z, v z * a z := by
    simp_rw [sub_mul]
    rw [integral_sub (atom_mul_integrable h v.continuous) (atom_mul_integrable h hc),
      hcancel, sub_zero]
  have hU : SchwartzMap.seminorm ℂ 0 (m + 1) u ≤
      SchwartzMap.seminorm ℂ 0 (m + 1) v := by
    apply SchwartzMap.seminorm_le_bound ℂ _ _ _ (apply_nonneg _ _)
    intro z
    simp only [pow_zero, one_mul]
    have he : (u : Euclidean d → ℂ) = fun x => v (x - -I.1) := funext hu
    rw [he, iteratedFDeriv_comp_sub]
    exact SchwartzMap.norm_iteratedFDeriv_le_seminorm ℂ v _ _
  let B := SchwartzMap.seminorm ℂ 0 (m + 1) v * ((d : ℝ) * (I.2 : ℝ)) ^ (m + 1)
  rw [← hsub]
  calc
    _ ≤ ∫ z, B * ‖a z‖ := by
      refine norm_integral_le_of_norm_le (h.integrable.norm.const_mul B) ?_
      filter_upwards [h.2.1] with z hz
      by_cases hmem : z ∈ cubeSet I
      · have hT := frechetTaylorRemainder_bound m u (z - I.1)
        rw [hu, sub_neg_eq_add, sub_add_cancel] at hT
        rw [norm_mul]
        apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
        refine hT.trans ?_
        have hf : (m.factorial : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast (Nat.factorial_pos m))
        change _ ≤ SchwartzMap.seminorm ℂ 0 (m + 1) v * ((d : ℝ) * (I.2 : ℝ)) ^ (m + 1)
        calc
          _ ≤ (1 * SchwartzMap.seminorm ℂ 0 (m + 1) v) *
              ((d : ℝ) * (I.2 : ℝ)) ^ (m + 1) := by
            gcongr
            exact norm_sub_center_le hmem
          _ = _ := by rw [one_mul]
      · simp [hz hmem]
    _ = _ := integral_const_mul B _

private theorem grandTest_iteratedFDeriv_bound {d N k : ℕ} (θ : GrandTest d N) (hk : k ≤ N)
    (x : Euclidean d) : ‖iteratedFDeriv ℝ k θ.val x‖ ≤ (d : ℝ) ^ k := by
  classical
  let F := iteratedFDeriv ℝ k θ.val x
  change ‖F‖ ≤ _
  apply ContinuousMultilinearMap.opNorm_le_bound (by positivity)
  intro z
  rw [multilinear_coordinate_expansion]
  calc
    _ ≤ ∑ w : Fin k → Fin d, ‖(∏ j, z j (w j)) •
        F (fun j => ExpandedFA.Fourier.basisVector (w j))‖ := norm_sum_le _ _
    _ ≤ ∑ _w : Fin k → Fin d, ∏ j, ‖z j‖ := by
      apply Finset.sum_le_sum
      intro w _
      rw [norm_smul, Real.norm_eq_abs, Finset.abs_prod]
      have hw : ‖F (fun j => ExpandedFA.Fourier.basisVector (w j))‖ ≤ 1 :=
        θ.property.2.2 k hk w x
      calc
        _ ≤ (∏ j, ‖z j‖) * 1 := by
          gcongr with j hj
          exact PiLp.norm_apply_le (z j) (w j)
        _ = _ := mul_one _
    _ = _ := by simp [Nat.cast_pow]

private theorem kernelTest_derivative_seminorm {d N k : ℕ} (θ : GrandTest d N) (hk : k ≤ N)
    (t : Scale) (y : Euclidean d) :
    SchwartzMap.seminorm ℂ 0 k (ExpandedFA.PartIV.HardyFixedMaximalSpec.kernelTest θ.val t y) ≤
      (d : ℝ) ^ k * (t.val ^ (d + k))⁻¹ := by
  have ht := t.property
  apply SchwartzMap.seminorm_le_bound ℂ _ _ _ (by positivity)
  intro z
  simp only [pow_zero, one_mul]
  let u : Euclidean d → ℂ := fun x => θ.val (x + t.val⁻¹ • y)
  have hu : ContDiff ℝ k u := (θ.val.smooth k).comp (contDiff_id.add contDiff_const)
  have hsu : ContDiff ℝ k (fun x : Euclidean d => u ((-t.val⁻¹) • x)) :=
    hu.comp (contDiff_id.const_smul _)
  have he : (ExpandedFA.PartIV.HardyFixedMaximalSpec.kernelTest θ.val t y :
      Euclidean d → ℂ) = fun x => (t.val ^ d)⁻¹ • u ((-t.val⁻¹) • x) := by
    ext x
    rw [kernelTest_apply]
    congr 2
    module
  rw [he, iteratedFDeriv_const_smul_apply' hsu.contDiffAt, iteratedFDeriv_comp_const_smul _ hu]
  change ‖(t.val ^ d)⁻¹ • ((-t.val⁻¹) ^ k •
    iteratedFDeriv ℝ k (fun x => θ.val (x + t.val⁻¹ • y)) ((-t.val⁻¹) • z))‖ ≤ _
  rw [iteratedFDeriv_comp_add_right, norm_smul, norm_smul, norm_pow, norm_neg,
    Real.norm_of_nonneg (inv_nonneg.mpr (pow_nonneg t.property.le d)),
    Real.norm_of_nonneg (inv_nonneg.mpr t.property.le)]
  calc
    _ ≤ (t.val ^ d)⁻¹ * ((t.val⁻¹) ^ k * (d : ℝ) ^ k) := by
      refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (grandTest_iteratedFDeriv_bound θ hk _) (by positivity)) (by positivity)
    _ = _ := by rw [pow_add, mul_inv, inv_pow]; ring

/-- Outside the enlarged cube, contributing scales see the atom only through its Taylor remainder. -/
theorem atomGrandTail : Specs.FourierAN06.Hardy.AtomicSynthesis.AtomGrandTail := by
  intro d p N had
  let k := cancellationOrder d p + 1
  let A := 2 * (d : ℝ)
  let C : ℝ≥0 := (d : ℝ≥0) ^ (2 * k) * 4 ^ (d + k)
  have hd : (1 : ℝ) ≤ d := by exact_mod_cast had.1
  have hA : 1 ≤ A := by dsimp [A]; linarith
  refine ⟨A, C, hA, ?_⟩
  intro r I a ha hai x hx
  let l : ℝ := I.2
  let R := dist x I.1
  have hl : 0 < l := I.2.property
  have hlI := I.2.property
  have hR : 0 < R := (mul_pos (zero_lt_one.trans_le hA) hl).trans_le hx
  change grandMaximal N (ofIntegrable a hai) x ≤
    (C : ℝ≥0∞) * volume (cubeSet I) ^ (-p⁻¹) * ENNReal.ofReal (l / R) ^ (d + k)
  refine iSup_le fun θ => iSup_le fun t => iSup_le fun y => iSup_le fun hxy => ?_
  let v := ExpandedFA.PartIV.HardyFixedMaximalSpec.kernelTest θ.val t y
  change ‖ofIntegrable a hai v‖ₑ ≤ _
  rw [ofIntegrable_apply]
  by_cases ht : R / 4 ≤ t.val
  · have htpos := t.property
    have hl1 := atom_integral_norm ha
    have hk := kernelTest_derivative_seminorm θ had.2.2.2 t y
    have hb := atom_taylor_bound ha v
    have hnorm : ‖∫ z, v z * a z‖ ≤ (C : ℝ) *
        l ^ ((d : ℝ) * (-p⁻¹)) * (l / R) ^ (d + k) := by
      calc
        _ ≤ ((d : ℝ) ^ k * (t.val ^ (d + k))⁻¹) *
            ((d : ℝ) * l) ^ k * l ^ ((d : ℝ) * (1 - p⁻¹)) := by
          refine hb.trans ?_
          gcongr
        _ ≤ ((d : ℝ) ^ k * ((R / 4) ^ (d + k))⁻¹) *
            ((d : ℝ) * l) ^ k * l ^ ((d : ℝ) * (1 - p⁻¹)) := by
          have hh := pow_le_pow_left₀ (show 0 ≤ R / 4 by positivity) ht (d + k)
          have hh' := inv_anti₀ (pow_pos (show 0 < R / 4 by positivity) (d + k)) hh
          gcongr
        _ = _ := by
          change _ = ((d : ℝ) ^ (2 * k) * (4 : ℝ) ^ (d + k)) * _ * _
          have he : l ^ ((d : ℝ) * (1 - p⁻¹)) = l ^ d * l ^ ((d : ℝ) * (-p⁻¹)) := by
            rw [← Real.rpow_natCast l d, ← Real.rpow_add hl]
            congr 1
            ring
          simp only [he, mul_pow, pow_mul (d : ℝ) 2 k, pow_two, pow_add l d k, div_eq_mul_inv]
          ring_nf
          norm_num
          ring
    rw [← ofReal_norm]
    refine (ENNReal.ofReal_le_ofReal hnorm).trans_eq ?_
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_coe_nnreal, volume_cubeSet]
    congr 1
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
      ENNReal.ofReal_rpow_of_pos hl]
  · have hv : (fun z => v z * a z) =ᵐ[volume] 0 := by
      filter_upwards [ha.2.1] with z hz
      by_cases hi : z ∈ cubeSet I
      · have hh := norm_sub_center_le hi
        rw [← dist_eq_norm] at hh
        have hR' : R ≤ dist x y + dist y z + dist z I.1 := by
          exact (dist_triangle x z I.1).trans (add_le_add_left (dist_triangle x y z) _)
        have hdist : t.val ≤ dist y z := by
          change 2 * (d : ℝ) * l ≤ R at hx
          linarith [lt_of_not_ge ht]
        change ExpandedFA.PartIV.HardyFixedMaximalSpec.kernelTest θ.val t y z * a z = 0
        rw [kernelTest_eq_zero_of_le_dist θ t y z hdist, zero_mul]
      · change v z * a z = 0
        rw [hz hi, mul_zero]
    simp [integral_eq_zero_of_ae hv]

/-- One Schwartz seminorm bounds the distributional evaluations for both atom types. -/
theorem atomPairingBound : Specs.FourierAN06.Hardy.AtomicSynthesis.AtomPairingBound := by
  intro d p hd hp hp₁
  let k := cancellationOrder d p + 1
  let S₀ : Seminorm ℂ (Schwartz d) := SchwartzMap.seminorm ℂ 0 0
  let S₁ : Seminorm ℂ (Schwartz d) := SchwartzMap.seminorm ℂ 0 k
  let D := (d : ℝ≥0) ^ k
  have hc (j : ℕ) : Continuous (SchwartzMap.seminorm ℂ 0 j : Schwartz d → ℝ) :=
    (schwartz_withSeminorms ℂ (Euclidean d) ℂ).continuous_seminorm (0, j)
  refine ⟨S₀ + D • S₁, ?_, ?_⟩
  · change Continuous (fun v => S₀ v + (D : ℝ) * S₁ v)
    exact (hc 0).add (continuous_const.mul (hc k))
  intro r I a h v
  let l : ℝ := I.2
  have hl : 0 < l := I.2.property
  have hpos : 0 ≤ (d : ℝ) * (1 - p⁻¹) + (k : ℝ) :=
    (cancellation_exponent_pos d p).le
  have hcast : (D : ℝ) = (d : ℝ) ^ k := by simp [D]
  have hl1 := atom_integral_norm h
  change ‖∫ x, v x * a x‖ ≤ S₀ v + (D : ℝ) * S₁ v
  by_cases hsmall : l ≤ 1
  · have hT := atom_taylor_bound h v
    have hpower : l ^ k * l ^ ((d : ℝ) * (1 - p⁻¹)) ≤ 1 := by
      rw [← Real.rpow_natCast, ← Real.rpow_add hl]
      exact Real.rpow_le_one hl.le hsmall (by linarith)
    calc
      _ ≤ S₁ v * ((d : ℝ) * l) ^ k * l ^ ((d : ℝ) * (1 - p⁻¹)) := by
        exact hT.trans (mul_le_mul_of_nonneg_left hl1 (by positivity [apply_nonneg S₁ v]))
      _ = (D : ℝ) * S₁ v * (l ^ k * l ^ ((d : ℝ) * (1 - p⁻¹))) := by
        rw [hcast, mul_pow]
        ring
      _ ≤ (D : ℝ) * S₁ v := by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hpower
          (by positivity : 0 ≤ (D : ℝ) * S₁ v)
      _ ≤ _ := le_add_of_nonneg_left (apply_nonneg S₀ v)
  · have hexp : (d : ℝ) * (1 - p⁻¹) ≤ 0 := by
      have hinv : 1 ≤ p⁻¹ := one_le_inv₀ hp |>.mpr hp₁
      exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
    have hlone : (∫ z, ‖a z‖) ≤ 1 :=
      hl1.trans (Real.rpow_le_one_of_one_le_of_nonpos (le_of_lt (lt_of_not_ge hsmall)) hexp)
    calc
      _ ≤ ∫ z, S₀ v * ‖a z‖ := by
        refine norm_integral_le_of_norm_le ((IsAtom.integrable h).norm.const_mul _) ?_
        exact Eventually.of_forall fun z => by
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_right (SchwartzMap.norm_le_seminorm ℂ v z) (norm_nonneg _)
      _ = S₀ v * ∫ z, ‖a z‖ := integral_const_mul _ _
      _ ≤ S₀ v := by simpa using mul_le_mul_of_nonneg_left hlone (apply_nonneg S₀ v)
      _ ≤ _ := le_add_of_nonneg_right (by positivity)

private theorem near_atom_moment {d N : ℕ} {p A : ℝ} {r : ℝ≥0∞}
    {I : Cube d} {a : Euclidean d → ℂ} (had : Admissible d p N)
    (hA : 0 < A) (ha : IsAtom p r (cancellationOrder d p) I a)
    (hai : Integrable a volume) {C M : ℝ≥0}
    (hC : ∀ x, grandMaximal N (ofIntegrable a hai) x ≤
      (C : ℝ≥0∞) * AN06.Maximal.centeredBallMaximal a x)
    (hM : (∫⁻ x, AN06.Maximal.centeredBallMaximal a x ^ (2 : ℝ)) ^ ((2 : ℝ)⁻¹) ≤
      (M : ℝ≥0∞) * eLpNorm a 2 volume) :
    (∫⁻ x in Metric.ball I.1 (A * (I.2 : ℝ)),
        grandMaximal N (ofIntegrable a hai) x ^ p) ≤
      ((C : ℝ≥0∞) * M * (ENNReal.ofReal A ^ d * volume (Metric.ball (0 : Euclidean d) 1)) ^
        (p⁻¹ - (2 : ℝ)⁻¹)) ^ p := by
  let S := Metric.ball I.1 (A * (I.2 : ℝ))
  let V := volume (cubeSet I)
  let B := ENNReal.ofReal A ^ d * volume (Metric.ball (0 : Euclidean d) 1)
  let β := p⁻¹ - (2 : ℝ)⁻¹
  let F := AN06.Maximal.centeredBallMaximal a
  let G := grandMaximal N (ofIntegrable a hai)
  have hp := had.2.1
  have hβ : 0 ≤ β := by
    dsimp [β]
    have h := (one_le_inv₀ hp).2 had.2.2.1
    linarith
  have hvol : volume S = B * V := by
    dsimp [S, V, B]
    rw [volume_ball_scale _ (mul_pos hA I.2.property), volume_cubeSet,
      ENNReal.ofReal_mul hA.le, mul_pow]
    ac_rfl
  have hsize : eLpNorm a 2 volume ≤ V ^ (-β) := by
    convert (atom_memLp_two ha).2 using 2
    dsimp [β]
    rw [one_div]
    ring
  have hF : Measurable F := AN06.Maximal.centeredBallMaximal_measurable d had.1 a
  have hloc : (∫⁻ x in S, F x ^ p) ^ p⁻¹ ≤
      (∫⁻ x in S, F x ^ (2 : ℝ)) ^ ((2 : ℝ)⁻¹) * volume S ^ β := by
    have he := eLpNorm'_le_eLpNorm'_mul_rpow_measure_univ (μ := volume.restrict S)
      hp (show p ≤ (2 : ℝ) by linarith [had.2.2.1]) hF.aestronglyMeasurable
    simpa only [eLpNorm'_eq_lintegral_enorm, enorm_eq_self, one_div,
      Measure.restrict_apply_univ, β] using he
  have hwhole : (∫⁻ x in S, F x ^ (2 : ℝ)) ^ ((2 : ℝ)⁻¹) ≤ (M : ℝ≥0∞) * V ^ (-β) :=
    (ENNReal.rpow_le_rpow (lintegral_mono' Measure.restrict_le_self le_rfl) (by norm_num)).trans
      (hM.trans (mul_le_mul_right hsize _))
  have hcancel : ((M : ℝ≥0∞) * V ^ (-β)) * (B * V) ^ β = (M : ℝ≥0∞) * B ^ β := by
    rw [ENNReal.mul_rpow_of_nonneg _ _ hβ]
    calc
      _ = ((M : ℝ≥0∞) * B ^ β) * (V ^ (-β) * V ^ β) := by ac_rfl
      _ = _ := by rw [← ENNReal.rpow_add _ _ (cubeVolume_ne_zero I) (cubeVolume_ne_top I),
                      neg_add_cancel, ENNReal.rpow_zero, mul_one]
  apply (ENNReal.rpow_inv_le_iff hp).mp
  change (∫⁻ x in S, G x ^ p) ^ p⁻¹ ≤ (C : ℝ≥0∞) * M * B ^ β
  calc
    _ ≤ (∫⁻ x in S, ((C : ℝ≥0∞) * F x) ^ p) ^ p⁻¹ := by
      exact ENNReal.rpow_le_rpow
        (lintegral_mono fun x => ENNReal.rpow_le_rpow (hC x) hp.le) (inv_nonneg.mpr hp.le)
    _ = (C : ℝ≥0∞) * (∫⁻ x in S, F x ^ p) ^ p⁻¹ := by
      simp_rw [ENNReal.mul_rpow_of_nonneg _ _ hp.le]
      rw [lintegral_const_mul _ (hF.pow_const p),
        ENNReal.mul_rpow_of_nonneg _ _ (inv_nonneg.mpr hp.le), ENNReal.rpow_rpow_inv hp.ne']
    _ ≤ (C : ℝ≥0∞) * ((M : ℝ≥0∞) * V ^ (-β) * (B * V) ^ β) := by
      rw [← hvol]
      exact mul_le_mul_right (hloc.trans (mul_le_mul_left hwhole _)) _
    _ = _ := by rw [hcancel, mul_assoc]

private theorem scaled_radial_lintegral {d : ℕ} (c : Euclidean d) {l : ℝ} (hl : 0 < l)
    (q : ℝ) :
    (∫⁻ x : Euclidean d, ENNReal.ofReal ((1 + dist x c / l) ^ (-q))) =
      ENNReal.ofReal l ^ d * ∫⁻ x : Euclidean d, ENNReal.ofReal ((1 + ‖x‖) ^ (-q)) := by
  let F (x : Euclidean d) := ENNReal.ofReal ((1 + ‖x‖) ^ (-q))
  have hF : Measurable F :=
    ((measurable_const.add continuous_norm.measurable).pow_const _).ennreal_ofReal
  have he (x : Euclidean d) : ENNReal.ofReal ((1 + dist x c / l) ^ (-q)) =
      F (l⁻¹ • (x - c)) := by
    simp [F, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hl.le), dist_eq_norm, div_eq_mul_inv,
      mul_comm]
  simp_rw [he]
  have hs : Measurable (fun x : Euclidean d => l⁻¹ • x) := by fun_prop
  rw [lintegral_sub_right_eq_self (fun x => F (l⁻¹ • x)) c,
    ← lintegral_map hF hs,
    Measure.map_addHaar_smul volume (inv_ne_zero hl.ne'), lintegral_smul_measure,
    smul_eq_mul]
  simp [F, finrank_euclideanSpace, inv_pow, ENNReal.ofReal_pow hl.le, abs_of_nonneg hl.le]

private theorem far_atom_moment {d N : ℕ} {p A : ℝ}
    {I : Cube d} {a : Euclidean d → ℂ} (had : Admissible d p N)
    (hA : 1 ≤ A) (hai : Integrable a volume) {C : ℝ≥0}
    (hC : ∀ x, A * (I.2 : ℝ) ≤ dist x I.1 →
      grandMaximal N (ofIntegrable a hai) x ≤
        (C : ℝ≥0∞) * volume (cubeSet I) ^ (-p⁻¹) *
        ENNReal.ofReal ((I.2 : ℝ) / dist x I.1) ^ (d + cancellationOrder d p + 1)) :
    (∫⁻ x in (Metric.ball I.1 (A * (I.2 : ℝ)))ᶜ,
        grandMaximal N (ofIntegrable a hai) x ^ p) ≤
      ((C : ℝ≥0∞) * 2 ^ (d + cancellationOrder d p + 1)) ^ p *
        ∫⁻ x : Euclidean d,
          ENNReal.ofReal ((1 + ‖x‖) ^ (-((d + cancellationOrder d p + 1 : ℕ) * p))) := by
  let k := d + cancellationOrder d p + 1
  let q : ℝ := (k : ℝ) * p
  let l : ℝ := I.2
  let V := volume (cubeSet I)
  let U := (Metric.ball I.1 (A * l))ᶜ
  let K := ((C : ℝ≥0∞) * (2 : ℝ≥0∞) ^ k) ^ p
  let F (x : Euclidean d) := ENNReal.ofReal ((1 + dist x I.1 / l) ^ (-q))
  have hp := had.2.1
  have hl : 0 < l := I.2.property
  have hpV : (V ^ (-p⁻¹)) ^ p = V⁻¹ := by
    rw [← ENNReal.rpow_mul, neg_mul, inv_mul_cancel₀ hp.ne', ENNReal.rpow_neg_one]
  have hF : Measurable F := by
    dsimp [F]
    exact (measurable_const.add ((continuous_id.dist continuous_const).measurable.div_const l)
      |>.pow_const _).ennreal_ofReal
  have hlocal (x : Euclidean d) (hx : x ∈ U) :
      grandMaximal N (ofIntegrable a hai) x ^ p ≤ (K * V⁻¹) * F x := by
    let R := dist x I.1
    have hx' : A * l ≤ R := le_of_not_gt hx
    have hlR : l ≤ R := (le_mul_of_one_le_left hl.le hA).trans hx'
    have hRq : 0 < R / l := div_pos (hl.trans_le hlR) hl
    have hratio : l / R ≤ 2 * (1 + R / l)⁻¹ := by
      rw [← div_eq_mul_inv, div_le_div_iff₀ (hl.trans_le hlR) (by positivity)]
      have hmul : l * (R / l) = R := by field_simp
      rw [mul_add, mul_one, hmul]
      linarith
    have hpoint := ENNReal.rpow_le_rpow (hC x hx') hp.le
    change grandMaximal N (ofIntegrable a hai) x ^ p ≤
      ((C : ℝ≥0∞) * V ^ (-p⁻¹) * ENNReal.ofReal (l / R) ^ k) ^ p at hpoint
    have hratio' : ENNReal.ofReal (l / R) ^ k ≤
        (2 : ℝ≥0∞) ^ k * ENNReal.ofReal ((1 + R / l)⁻¹) ^ k := by
      simpa only [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat, mul_pow]
        using pow_le_pow_left' (ENNReal.ofReal_le_ofReal hratio) k
    refine hpoint.trans ((ENNReal.rpow_le_rpow (mul_le_mul_right hratio' _) hp.le).trans_eq ?_)
    have hpow : (ENNReal.ofReal ((1 + R / l)⁻¹) ^ k) ^ p = F x := by
      rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
        ENNReal.ofReal_rpow_of_pos (by positivity : 0 < (1 + R / l)⁻¹), ← Real.rpow_neg_one,
        ← Real.rpow_mul (by positivity : 0 ≤ 1 + R / l)]
      simp [F, R, q]
    simp only [ENNReal.mul_rpow_of_nonneg _ _ hp.le, hpV, hpow, K]
    ac_rfl
  calc
    _ ≤ ∫⁻ x in U, (K * V⁻¹) * F x := by
      apply lintegral_mono_ae
      exact (ae_restrict_mem Metric.isOpen_ball.measurableSet.compl).mono hlocal
    _ ≤ ∫⁻ x, (K * V⁻¹) * F x := lintegral_mono' Measure.restrict_le_self le_rfl
    _ = _ := by
      rw [lintegral_const_mul _ hF, scaled_radial_lintegral I.1 hl q]
      have hV : ENNReal.ofReal l ^ d = V := (volume_cubeSet I).symm
      rw [hV, ← mul_assoc, mul_assoc K, ENNReal.inv_mul_cancel
        (cubeVolume_ne_zero I) (cubeVolume_ne_top I), mul_one]

/-- Local Hölder and the integrable exterior power give a uniform Hardy quasi-norm bound. -/
theorem atomHardyBound : Specs.FourierAN06.Hardy.AtomicSynthesis.AtomHardyBound := by
  intro d p N had
  obtain ⟨C, hC⟩ := atomGrandDomination d had.1
  obtain ⟨A, T, hA, hT⟩ := atomGrandTail had
  obtain ⟨M, hM⟩ := AN06.Maximal.centeredBallMaximal_strong_finite d had.1 2 (by norm_num)
  let k := d + cancellationOrder d p + 1
  let q : ℝ := (k : ℝ) * p
  let B := ENNReal.ofReal A ^ d * volume (Metric.ball (0 : Euclidean d) 1)
  let J := ∫⁻ x : Euclidean d, ENNReal.ofReal ((1 + ‖x‖) ^ (-q))
  let β := p⁻¹ - (2 : ℝ)⁻¹
  let K := ((C : ℝ≥0∞) * M * B ^ β) ^ p + ((T : ℝ≥0∞) * (2 : ℝ≥0∞) ^ k) ^ p * J
  have hp := had.2.1
  have hq : (d : ℝ) < q := by
    have h := cancellation_exponent_pos d p
    have hp' := mul_pos h hp
    have hm : (d : ℝ) * (1 - p⁻¹) * p = (d : ℝ) * p - d := by field_simp
    rw [add_mul, hm] at hp'
    dsimp [q, k]
    push_cast at hp' ⊢
    linarith
  have hJ : J < ⊤ := by
    apply Integrable.lintegral_lt_top
    apply integrable_one_add_norm
    simpa [finrank_euclideanSpace] using hq
  have hB : B < ⊤ := by
    dsimp [B]
    exact ENNReal.mul_lt_top (by finiteness) measure_ball_lt_top
  have hβ : 0 ≤ β := by
    dsimp [β]
    have h := (one_le_inv₀ hp).2 had.2.2.1
    linarith
  have hK : K < ⊤ := by
    dsimp [K]
    apply ENNReal.add_lt_top.2
    refine ⟨ENNReal.rpow_lt_top_of_nonneg hp.le ?_, ENNReal.mul_lt_top ?_ hJ⟩
    · exact ENNReal.mul_ne_top (by finiteness) (ENNReal.rpow_ne_top_of_nonneg hβ hB.ne)
    · exact ENNReal.rpow_lt_top_of_nonneg hp.le (by finiteness)
  refine ⟨(K ^ p⁻¹).toNNReal, ?_⟩
  intro r I a ha hai
  have hL₂ : MemLp a (ENNReal.ofReal 2) volume := by
    simpa only [ENNReal.ofReal_ofNat] using (atom_memLp_two ha).1
  have hM₂ := (hM a hL₂).1
  have hS := near_atom_moment had (zero_lt_one.trans_le hA) ha hai (hC ha hai)
    (by simpa only [one_div, ENNReal.ofReal_ofNat] using hM₂)
  have hU := far_atom_moment had hA hai (hT ha hai)
  have h : (∫⁻ x, grandMaximal N (ofIntegrable a hai) x ^ p) ≤ K := by
    have hs : MeasurableSet (Metric.ball I.1 (A * (I.2 : ℝ))) := Metric.isOpen_ball.measurableSet
    rw [← lintegral_add_compl _ hs]
    exact add_le_add hS hU
  rw [ENNReal.coe_toNNReal (ENNReal.rpow_lt_top_of_nonneg (inv_nonneg.mpr hp.le) hK.ne).ne]
  exact ENNReal.rpow_le_rpow h (inv_nonneg.mpr hp.le)

private theorem sum_rpow_le {p : ℝ} (hp : 0 < p) (hp₁ : p ≤ 1)
    {ι : Type*} (s : Finset ι) (u : ι → ℝ≥0∞) :
    (∑ j ∈ s, u j) ^ p ≤ ∑ j ∈ s, u j ^ p := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [ENNReal.zero_rpow_of_pos hp]
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj]
    exact (ENNReal.rpow_add_le_add_rpow _ _ hp.le hp₁).trans (add_le_add_right ih _)

private theorem coefficient_summable {p : ℝ} (hp : 0 < p) (hp₁ : p ≤ 1)
    {c : ℕ → ℂ} (hc : coefficientPSum p c < ⊤) :
    Summable (fun j => ‖c j‖) := by
  have hsum : (∑' j, ‖c j‖ₑ) ^ p ≤ coefficientPSum p c := by
    apply le_of_tendsto' ((ENNReal.summable (f := fun j => ‖c j‖ₑ)).hasSum.tendsto_sum_nat.ennrpow_const p)
    intro n
    exact (sum_rpow_le hp hp₁ (Finset.range n) _).trans
      (ENNReal.sum_le_tsum _)
  have hn : (∑' j, ‖c j‖ₑ) < ⊤ :=
    (ENNReal.rpow_lt_top_iff_of_pos hp).mp (hsum.trans_lt hc)
  simpa only [enorm_eq_nnnorm, ENNReal.tsum_coe_ne_top_iff_summable_coe, coe_nnnorm] using hn.ne

/-- Pointwise absolute convergence on Schwartz tests defines a continuous functional. -/
theorem atomicSeriesConverges :
    Specs.FourierAN06.Hardy.AtomicSynthesis.AtomicSeriesConverges := by
  intro d p hd hp hp₁ r c a hatom hc
  obtain ⟨S, hS, hbound⟩ := atomPairingBound hd hp hp₁
  choose I hI using hatom
  let u (j : ℕ) : Schwartz d →L[ℂ] ℂ := ofIntegrable (a j) (IsAtom.integrable (hI j))
  have hu (j : ℕ) (v : Schwartz d) : ‖u j v‖ ≤ S v := by
    change ‖ofIntegrable _ _ v‖ ≤ _
    rw [ofIntegrable_apply]
    exact hbound (hI j) v
  have hcoeff := coefficient_summable hp hp₁ hc
  have hterm (v : Schwartz d) (j : ℕ) : ‖c j * u j v‖ ≤ ‖c j‖ * S v := by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hu j v) (norm_nonneg _)
  have hs (v : Schwartz d) : Summable (fun j => c j * u j v) :=
    (hcoeff.mul_right (S v)).of_norm_bounded (hterm v)
  let L : Schwartz d →ₗ[ℂ] ℂ :=
    { toFun := fun v => ∑' j, c j * u j v
      map_add' := by
        intro v w
        simp only [map_add, mul_add]
        exact (hs v).tsum_add (hs w)
      map_smul' := by
        intro b v
        simp only [map_smul, RingHom.id_apply, smul_eq_mul]
        simp_rw [mul_left_comm (c _) b, tsum_mul_left] }
  have hL (v : Schwartz d) : ‖L v‖ ≤ (∑' j, ‖c j‖) * S v := by
    simpa only [tsum_mul_right] using!
      tsum_of_norm_bounded (hcoeff.mul_right (S v)).hasSum (hterm v)
  have hcont : Continuous L :=
    by
      apply continuous_of_continuousAt_zero L
      rw [ContinuousAt, map_zero, tendsto_zero_iff_norm_tendsto_zero]
      apply squeeze_zero (fun _ => norm_nonneg _) hL
      have hc' : Continuous (fun v : Schwartz d => (∑' j, ‖c j‖) * S v) :=
        continuous_const.mul hS
      convert hc'.tendsto (0 : Schwartz d) using 1
      simp
  let f : Tempered d := ({ toLinearMap := L, cont := hcont } : Schwartz d →L[ℂ] ℂ)
  refine ⟨f, fun v => ?_⟩
  change Tendsto (fun n : ℕ => ∑ j ∈ Finset.range n, c j * (∫ x, v x * a j x))
    atTop (𝓝 (∑' j, c j * u j v))
  have hu' (j : ℕ) : u j v = ∫ x, v x * a j x := ofIntegrable_apply _ _
  simpa only [hu'] using (hs v).hasSum.tendsto_sum_nat

/-- Estimate the partial sums on each cone test before passing to the distributional limit. -/
theorem atomicSeriesHardyBound :
    Specs.FourierAN06.Hardy.AtomicSynthesis.AtomicSeriesHardyBound := by
  intro d p N had
  obtain ⟨C, hC⟩ := atomHardyBound had
  refine ⟨C, ?_⟩
  intro r c a f h
  rcases h with ⟨hatoms, _, hsum⟩
  choose I hI using hatoms
  let b (j : ℕ) : Tempered d := ofIntegrable (a j) (IsAtom.integrable (hI j))
  let G (j : ℕ) := grandMaximal N (b j)
  have hmoment (j : ℕ) : (∫⁻ x, G j x ^ p) ≤ (C : ℝ≥0∞) ^ p := by
    have hj := hC (hI j) (IsAtom.integrable (hI j))
    exact (ENNReal.rpow_inv_le_iff had.2.1).mp hj
  have hpoint (x : Euclidean d) : (grandMaximal N f x) ^ p ≤
      ∑' j, ‖c j‖ₑ ^ p * (G j x) ^ p := by
    rw [← ENNReal.le_rpow_inv_iff had.2.1]
    refine iSup_le fun θ => iSup_le fun t => iSup_le fun y => iSup_le fun hy => ?_
    rw [ENNReal.le_rpow_inv_iff had.2.1]
    let v := ExpandedFA.PartIV.HardyFixedMaximalSpec.kernelTest θ.val t y
    change ‖f v‖ₑ ^ p ≤ _
    have hv : Tendsto (fun n : ℕ => ∑ j ∈ Finset.range n, c j * b j v)
        atTop (𝓝 (f v)) := by
      simpa only [b, ofIntegrable_apply] using hsum v
    apply le_of_tendsto' (hv.enorm.ennrpow_const p)
    intro n
    calc
      ‖∑ j ∈ Finset.range n, c j * b j v‖ₑ ^ p
          ≤ (∑ j ∈ Finset.range n, ‖c j‖ₑ * G j x) ^ p := by
            apply ENNReal.rpow_le_rpow _ had.2.1.le
            apply enorm_sum_le_of_le
            intro j _
            rw [enorm_mul]
            gcongr
            change ‖convolve θ.val (b j) t y‖ₑ ≤ G j x
            exact le_iSup_of_le θ (le_iSup_of_le t (le_iSup_of_le y
              (le_iSup (fun _ : dist x y < t.val => ‖convolve θ.val (b j) t y‖ₑ) hy)))
      _ ≤ ∑ j ∈ Finset.range n, (‖c j‖ₑ * G j x) ^ p :=
        sum_rpow_le had.2.1 had.2.2.1 _ _
      _ ≤ _ := by
        simp only [ENNReal.mul_rpow_of_nonneg _ _ had.2.1.le]
        exact ENNReal.sum_le_tsum _
  have hG (j : ℕ) : Measurable (fun x => ‖c j‖ₑ ^ p * (G j x) ^ p) :=
    measurable_const.mul ((grandMaximal_measurable N (b j)).pow_const p)
  have hbound : (∫⁻ x, grandMaximal N f x ^ p) ≤ (C : ℝ≥0∞) ^ p * coefficientPSum p c := by
    calc
      _ ≤ ∫⁻ x, ∑' j, ‖c j‖ₑ ^ p * (G j x) ^ p := lintegral_mono hpoint
      _ ≤ _ := by
        have heq : (∑' j, (C : ℝ≥0∞) ^ p * ‖c j‖ₑ ^ p) =
            (C : ℝ≥0∞) ^ p * coefficientPSum p c := ENNReal.tsum_mul_left
        rw [lintegral_tsum (fun j => (hG j).aemeasurable), ← heq]
        apply ENNReal.tsum_le_tsum
        intro j
        rw [lintegral_const_mul _ ((grandMaximal_measurable N (b j)).pow_const p), mul_comm]
        exact mul_le_mul_left (hmoment j) _
  change (∫⁻ x, grandMaximal N f x ^ p) ^ p⁻¹ ≤ _
  refine (ENNReal.rpow_le_rpow hbound (inv_nonneg.mpr had.2.1.le)).trans_eq ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ (inv_nonneg.mpr had.2.1.le),
    ENNReal.rpow_rpow_inv had.2.1.ne']

end FourierAN06.Hardy.AtomicSynthesis
