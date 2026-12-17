import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.CollapseExpansion
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.CollapseTransform
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.Mellin
import Mathlib.NumberTheory.EulerProduct.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence

open scoped BigOperators ContDiff
open MeasureTheory

namespace ComplexShiftLimits

open CollapseExpansionSpec

noncomputable section

private theorem livePhase_mul (s : ℝ) (z w : ℂ) :
    livePhase s (z * w) = livePhase s z * livePhase s w := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp [livePhase]
  rcases eq_or_ne w 0 with rfl | hw
  · simp [livePhase]
  rw [livePhase, ite_eq_right (mul_ne_zero hz hw), livePhase, ite_eq_right hz, livePhase, ite_eq_right hw,
    norm_mul, Real.log_mul (norm_ne_zero_iff.mpr hz) (norm_ne_zero_iff.mpr hw),
    Complex.ofReal_add, mul_add, add_mul, Complex.exp_add]

private theorem livePhase_one (s : ℝ) : livePhase s 1 = 1 := by simp [livePhase]

private theorem livePhase_pow (s : ℝ) (z : ℂ) (k : ℕ) :
    livePhase s (z ^ k) = livePhase s z ^ k := by
  induction k with
  | zero => simp [livePhase_one]
  | succ k ih => rw [pow_succ, livePhase_mul, ih, pow_succ]

private theorem norm_livePhase_le (s : ℝ) (z : ℂ) : ‖livePhase s z‖ ≤ 1 := by
  unfold livePhase
  split_ifs
  · simp
  · simp [Complex.norm_exp, Complex.mul_re, Complex.mul_im]

private theorem livePhase_eq_cpow {s : ℝ} {z : ℂ} (hz : z ≠ 0) :
    livePhase s z = (‖z‖ : ℂ) ^ ((s : ℂ) * Complex.I) := by
  have hp : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)
  rw [livePhase, ite_eq_right hz, Complex.cpow_def_of_ne_zero hp, ← Complex.ofReal_log (norm_nonneg _)]
  congr 1
  ring

private theorem coefficient_pos (f : Positive → ℂ) (s v : ℝ) (n : Positive) :
    coefficient f s v (n : ℕ) =
      livePhase s (f n) * ((n : ℕ) : ℂ) ^ (-(1 + (v : ℂ) * Complex.I)) := by
  rw [coefficient, dite_eq_left n.pos]
  rfl

private theorem coefficient_one {f : Positive → ℂ} (h₁ : f 1 = 1) (s v : ℝ) :
    coefficient f s v 1 = 1 := by
  rw [show (1 : ℕ) = ((1 : Positive) : ℕ) from rfl, coefficient_pos, h₁, livePhase_one]
  simp

private theorem coefficient_mul {f : Positive → ℂ} (hf : IsMultiplicative f)
    (s v : ℝ) {m n : ℕ} (h : Nat.Coprime m n) :
    coefficient f s v (m * n) = coefficient f s v m * coefficient f s v n := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [coefficient]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [coefficient]
  let a : Positive := ⟨m, hm⟩
  let b : Positive := ⟨n, hn⟩
  change coefficient f s v ((a * b : Positive) : ℕ) =
    coefficient f s v (a : ℕ) * coefficient f s v (b : ℕ)
  rw [coefficient_pos, coefficient_pos, coefficient_pos, hf a b h, livePhase_mul,
    PNat.mul_coe, Nat.cast_mul, Complex.natCast_mul_natCast_cpow]
  ring

private theorem norm_kernel (n : ℕ) (hn : 0 < n) (v : ℝ) :
    ‖(n : ℂ) ^ (-(1 + (v : ℂ) * Complex.I))‖ = (n : ℝ)⁻¹ := by
  rw [Complex.norm_natCast_cpow_of_pos hn]
  simp [Complex.mul_re, Real.rpow_neg_one]

private theorem coefficient_bound (f : Positive → ℂ) (s v : ℝ) (n : ℕ) :
    ‖coefficient f s v n‖ ≤ (n : ℝ)⁻¹ := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [coefficient]
  rw [coefficient, dite_eq_left hn, norm_mul, norm_kernel n hn v]
  exact mul_le_of_le_one_left (by positivity) (norm_livePhase_le ..)

private theorem summable_prime_bound {p : ℕ} (hp : Nat.Prime p) :
    Summable (fun k : ℕ => ((p ^ k : ℕ) : ℝ)⁻¹) := by
  have hp' : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
  simpa only [Nat.cast_pow, inv_pow] using
    (summable_geometric_of_lt_one (show 0 ≤ (p : ℝ)⁻¹ by positivity)
      (inv_lt_one_of_one_lt₀ hp'))

private theorem localFactor_eq (f : Positive → ℂ) (p : Positive) (s v : ℝ) :
    collapseLocalFactor f p s v = ∑' k : ℕ, coefficient f s v ((p : ℕ) ^ k) := by
  unfold collapseLocalFactor CollapseTransformSpec.collapseLocalFactor
  apply tsum_congr
  intro k
  rw [← PNat.pow_coe, coefficient_pos, PNat.pow_coe, Nat.cast_pow,
    ← Complex.natCast_cpow_natCast_mul, mul_neg]
  by_cases h : f (p ^ k) = 0
  · simp [h, livePhase]
  · rw [ite_eq_right h, livePhase_eq_cpow h]

private def positiveEmbedding : Positive ↪ ℕ := ⟨PNat.val, PNat.coe_injective⟩

private theorem map_positive_Icc (N : Positive) :
    (Finset.Icc 1 N).map positiveEmbedding = Finset.Icc 1 (N : ℕ) :=
  PNat.map_subtype_embedding_Icc _ _

private theorem product_eq_primesBelow (f : Positive → ℂ) (N : Positive) (s v : ℝ) :
    collapseEulerProduct f N s v =
      ∏ p ∈ ((N : ℕ) + 1).primesBelow, ∑' k : ℕ, coefficient f s v (p ^ k) := by
  let primes := (Finset.Icc (1 : Positive) N).filter (fun p : Positive => Nat.Prime (p : ℕ))
  have hmap : primes.map positiveEmbedding =
      ((N : ℕ) + 1).primesBelow := by
    change ((Finset.Icc (1 : Positive) N).filter (Nat.Prime ∘ positiveEmbedding)).map _ = _
    rw [← Finset.filter_map, map_positive_Icc]
    ext p
    simp [Nat.mem_primesBelow, Finset.mem_Icc]
    exact fun hp _ => hp.one_lt.le
  change (∏ p ∈ primes, collapseLocalFactor f p s v) = _
  rw [← hmap]
  rw [Finset.prod_map]
  exact Finset.prod_congr rfl (fun p _ => localFactor_eq f p s v)

theorem absoluteEulerExpansion : CollapseExpansionSpec.absoluteEulerExpansion := by
  intro f h₁ hf N s v
  change _ ∧ HasSum _ (collapseEulerProduct f N s v)
  rw [product_eq_primesBelow]
  apply EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_tsum
    (coefficient_one h₁ s v) (fun h => coefficient_mul hf s v h)
  intro p hp
  exact (summable_prime_bound hp).of_nonneg_of_le (fun _ => norm_nonneg _)
    (fun k => coefficient_bound f s v (p ^ k))

private theorem localFactor_geometric {f : Positive → ℂ} (h₁ : f 1 = 1)
    (hf : IsCompletelyMultiplicative f) (p : Positive) (hp : Nat.Prime (p : ℕ))
    (s v : ℝ) :
    collapseLocalFactor f p s v =
      (1 - livePhase s (f p) * ((p : ℕ) : ℂ) ^ (-(1 + (v : ℂ) * Complex.I)))⁻¹ := by
  have hf_pow (k : ℕ) : f (p ^ k) = f p ^ k := by
    induction k with
    | zero => simpa using h₁
    | succ k ih => rw [pow_succ, hf, ih, pow_succ]
  rw [localFactor_eq]
  have heq (k : ℕ) : coefficient f s v ((p : ℕ) ^ k) =
      (livePhase s (f p) * ((p : ℕ) : ℂ) ^ (-(1 + (v : ℂ) * Complex.I))) ^ k := by
    rw [← PNat.pow_coe, coefficient_pos, PNat.pow_coe, Nat.cast_pow,
      ← Complex.natCast_cpow_natCast_mul, Complex.cpow_nat_mul, hf_pow,
      livePhase_pow, mul_pow]
  simp_rw [heq]
  apply tsum_geometric_of_norm_lt_one
  rw [norm_mul, norm_kernel (p : ℕ) p.pos v]
  have hp' : (1 : ℝ) < (p : ℕ) := by exact_mod_cast hp.one_lt
  exact (mul_le_of_le_one_left (by positivity) (norm_livePhase_le ..)).trans_lt
    (inv_lt_one_of_one_lt₀ hp')

theorem geometricEulerProduct : CollapseExpansionSpec.geometricEulerProduct := by
  intro f h₁ hf N s v
  unfold CollapseTransformSpec.collapseEulerProduct
  rw [← Finset.filter_filter]
  let factor (p : Positive) :=
    (1 - livePhase s (f p) * ((p : ℕ) : ℂ) ^ (-(1 + (v : ℂ) * Complex.I)))⁻¹
  rw [show (∏ p ∈ (Finset.Icc 1 N).filter (fun p : Positive => Nat.Prime (p : ℕ)),
      CollapseTransformSpec.collapseLocalFactor f p s v) =
      ∏ p ∈ (Finset.Icc 1 N).filter (fun p : Positive => Nat.Prime (p : ℕ)), factor p by
    apply Finset.prod_congr rfl
    intro p hp
    exact localFactor_geometric h₁ hf p (Finset.mem_filter.mp hp).2 s v]
  symm
  apply Finset.prod_filter_of_ne
  intro p _ hp
  by_contra h
  exact hp (by simp [livePhase, h])

theorem admissibleWeight : CollapseExpansionSpec.admissibleWeight := by
  refine ⟨expNegInvGlue.contDiff.comp (contDiff_id.mul (contDiff_const.sub contDiff_id)),
    ?_, ?_, ?_⟩
  · intro x hx
    have h : 0 < x * (1 - x) := lt_of_not_ge fun h => hx (expNegInvGlue.zero_of_nonpos h)
    exact ⟨by nlinarith, by nlinarith⟩
  · intro x hx
    exact expNegInvGlue.pos_of_pos (mul_pos hx.1 (sub_pos.mpr hx.2))
  · intro x
    change expNegInvGlue (x * (1 - x)) ≤ 1
    unfold expNegInvGlue
    split_ifs with h
    · norm_num
    · apply Real.exp_le_one_iff.mpr
      exact neg_nonpos.mpr (inv_nonneg.mpr (le_of_not_ge h))

private theorem mellin_on_unit_interval {W : ℝ → ℝ} (hw : IsCollapseWeight W) :
    MellinSpec.InversionOnLine (fun x => (W x : ℂ)) 1 ∧
    ∀ v : ℝ, collapseWeightMellin W (1 + (v : ℂ) * Complex.I) =
      mellin (fun x => (W x : ℂ)) (1 + (v : ℂ) * Complex.I) := by
  have h := endpointInversion (fun x => (W x : ℂ))
    (Complex.ofRealCLM.contDiff.comp hw.1) (fun x hx => hw.2.1 (fun hz => hx (by simp [hz])))
  refine ⟨h.1, fun v => ?_⟩
  rw [h.2 v, integral_Icc_eq_integral_Ioc]
  unfold collapseWeightMellin CollapseTransformSpec.collapseWeightMellin
  simp only [mul_comm]

private theorem cutoff_cpow (n N : ℕ) (hN : 0 < N) (v : ℝ) :
    (N : ℂ) ^ ((v : ℂ) * Complex.I) * (n : ℂ) ^ (-(1 + (v : ℂ) * Complex.I)) =
      (N : ℂ)⁻¹ * (((n : ℝ) / (N : ℝ) : ℝ) : ℂ) ^ (-(1 + (v : ℂ) * Complex.I)) := by
  rw [Complex.ofReal_div, Complex.ofReal_natCast, Complex.ofReal_natCast,
    ← Complex.ofReal_natCast n, ← Complex.ofReal_natCast N,
    Complex.div_cpow_ofReal_nonneg (by positivity : 0 ≤ (n : ℝ))
      (by positivity : 0 ≤ (N : ℝ)), Complex.cpow_neg ((N : ℝ) : ℂ), div_inv_eq_mul]
  have hNz : ((N : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  rw [Complex.cpow_add _ _ hNz, Complex.cpow_one]
  field_simp

private theorem norm_cutoff_phase (N : Positive) (v : ℝ) :
    ‖((N : ℕ) : ℂ) ^ ((v : ℂ) * Complex.I)‖ = 1 := by
  rw [Complex.norm_natCast_cpow_of_pos N.pos]
  simp [Complex.mul_re]

private theorem summable_inverse_on_smooth (N : Positive) :
    Summable (fun n : ((N : ℕ) + 1).smoothNumbers => ((n : ℕ) : ℝ)⁻¹) := by
  have h := (absoluteEulerExpansion (fun _ => 1) rfl (by intro; simp) N 0 0).1
  refine h.congr (fun n => ?_)
  have hp := (Nat.mem_smoothNumbers.mp n.property).1
  rw [coefficient, dite_eq_left (Nat.pos_of_ne_zero hp), livePhase_one, one_mul, norm_kernel _ (Nat.pos_of_ne_zero hp) _]

theorem weightedSumIdentity : CollapseExpansionSpec.weightedSumIdentity := by
  intro f h₁ hf W hw N s
  classical
  let S := ((N : ℕ) + 1).smoothNumbers
  let M (v : ℝ) := collapseWeightMellin W (1 + (v : ℂ) * Complex.I)
  let K (v : ℝ) := M v * ((N : ℕ) : ℂ) ^ ((v : ℂ) * Complex.I)
  let A (n : S) (v : ℝ) := K v * coefficient f s v n
  let B (n : ℕ) := if hn : 0 < n then
    (W ((n : ℝ) / (N : ℕ)) : ℂ) * livePhase s (f ⟨n, hn⟩) else 0
  let c : ℂ := 1 / (2 * (Real.pi : ℂ))
  obtain ⟨hInv, hM⟩ := mellin_on_unit_interval hw
  have hIntM : Integrable M := by
    have h := hInv.2.1
    unfold Complex.VerticalIntegrable at h
    simpa only [M, hM, Complex.ofReal_one] using h
  have hpos (n : S) : 0 < (n : ℕ) :=
    Nat.pos_of_ne_zero (Nat.mem_smoothNumbers.mp n.property).1
  have hA (n : S) (v : ℝ) :
      A n v = (((N : ℕ) : ℂ)⁻¹ * livePhase s (f ⟨n, hpos n⟩)) *
        ((((n : ℕ) : ℝ) / (N : ℕ) : ℝ) : ℂ) ^ (-(1 + (v : ℂ) * Complex.I)) * M v := by
    dsimp only [A, K]
    rw [coefficient, dite_eq_left (hpos n)]
    calc
      _ = (((N : ℕ) : ℂ) ^ ((v : ℂ) * Complex.I) *
          ((n : ℕ) : ℂ) ^ (-(1 + (v : ℂ) * Complex.I))) *
          livePhase s (f ⟨n, hpos n⟩) * M v := by ring
      _ = _ := by rw [cutoff_cpow _ _ N.pos]; ring
  have hinv (n : S) := hInv.2.2 (((n : ℕ) : ℝ) / (N : ℕ))
    (div_pos (Nat.cast_pos.mpr (hpos n)) (Nat.cast_pos.mpr N.pos))
  have hInt (n : S) : Integrable (A n) := by
    change Integrable (fun v => A n v)
    simp_rw [hA, mul_assoc, M, hM]
    exact (by simpa only [Complex.ofReal_one] using (hinv n).1 :
      Integrable (fun v : ℝ => ((((n : ℕ) : ℝ) / (N : ℕ) : ℝ) : ℂ) ^
        (-(1 + (v : ℂ) * Complex.I)) * mellin (fun x : ℝ => (W x : ℂ))
          (1 + (v : ℂ) * Complex.I))).const_mul _ |>.const_mul _
  have hDom (n : S) (v : ℝ) : ‖A n v‖ ≤ ((n : ℕ) : ℝ)⁻¹ * ‖M v‖ := by
    dsimp only [A, K]
    rw [norm_mul, norm_mul, norm_cutoff_phase, mul_one, mul_comm]
    exact mul_le_mul_of_nonneg_right (coefficient_bound f s v n) (norm_nonneg _)
  have hSumInt : Summable (fun n : S => ∫ v, ‖A n v‖) := by
    apply ((summable_inverse_on_smooth N).mul_right (∫ v, ‖M v‖)).of_nonneg_of_le
    · exact fun _ => integral_nonneg (fun _ => norm_nonneg _)
    · intro n
      rw [← integral_const_mul]
      exact integral_mono (hInt n).norm (hIntM.norm.const_mul _) (hDom n)
  have hEval (n : S) : c * (∫ v, A n v) = ((N : ℕ) : ℂ)⁻¹ * B n := by
    have hc : ((1 / (2 * Real.pi) : ℝ) : ℂ) = c := by
      push_cast
      rfl
    have hi := (hinv n).2
    simp only [mellinInv, Complex.real_smul, hc, Complex.ofReal_one, smul_eq_mul] at hi
    dsimp only [B]
    rw [dite_eq_left (hpos n)]
    simp_rw [hA, mul_assoc, M, hM, integral_const_mul]
    calc
      _ = (((N : ℕ) : ℂ)⁻¹ * livePhase s (f ⟨n, hpos n⟩)) *
          (c * ∫ v : ℝ, ((((n : ℕ) : ℝ) / (N : ℕ) : ℝ) : ℂ) ^
            (-(1 + (v : ℂ) * Complex.I)) *
              mellin (fun x => (W x : ℂ)) (1 + (v : ℂ) * Complex.I)) := by ring
      _ = _ := by rw [hi]; ring
  change c * (∫ v, K v * collapseEulerProduct f N s v) =
    ((N : ℕ) : ℂ)⁻¹ * _
  have hSeries (v : ℝ) : K v * collapseEulerProduct f N s v = ∑' n : S, A n v :=
    ((absoluteEulerExpansion f h₁ hf N s v).2.mul_left (K v)).tsum_eq.symm
  simp_rw [hSeries]
  rw [← integral_tsum_of_summable_integral_norm hInt hSumInt, ← tsum_mul_left]
  simp_rw [hEval]
  rw [tsum_mul_left, tsum_subtype S B]
  congr 1
  have hmem (n : ℕ) (hn : n ∈ Finset.Icc 1 (N : ℕ)) : n ∈ S := by
    rcases Finset.mem_Icc.mp hn with ⟨hl, hu⟩
    exact Nat.mem_smoothNumbers_iff_forall_le.mpr ⟨by omega, fun p hp _ _ => by omega⟩
  rw [tsum_eq_sum (s := Finset.Icc 1 (N : ℕ))]
  · rw [Finset.sum_congr rfl (fun n hn => Set.indicator_of_mem (hmem n hn) B)]
    rw [← map_positive_Icc, Finset.sum_map]
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro n _
    change B (n : ℕ) = _
    dsimp only [B]
    rw [dite_eq_left n.pos]
    change (W ((n : ℕ) / (N : ℕ) : ℝ) : ℂ) * livePhase s (f n) = _
    by_cases hn : f n = 0 <;> simp [hn, livePhase]
  · intro n hn
    by_cases hS : n ∈ S
    · rw [Set.indicator_of_mem hS]
      dsimp only [B]
      rw [dite_eq_left (hpos ⟨n, hS⟩)]
      have hgt : (N : ℕ) < n := by
        have hnpos : 0 < n := hpos ⟨n, hS⟩
        simp only [Finset.mem_Icc, not_and] at hn
        omega
      have hW0 : W ((n : ℝ) / (N : ℕ)) = 0 := by
        by_contra hw0
        have hle := (hw.2.1 hw0).2
        have hN : (0 : ℝ) < (N : ℕ) := by exact_mod_cast N.pos
        have hgt' : ((N : ℕ) : ℝ) < n := by exact_mod_cast hgt
        exact (hgt'.not_ge) (by simpa using (div_le_iff₀ hN).mp hle)
      simp [hW0]
    · exact Set.indicator_of_notMem hS B


end
end ComplexShiftLimits
