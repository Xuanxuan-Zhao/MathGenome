import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CubeDistance
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CubeFactors
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Distance
import Batteries.Tactic.OpenPrivate

open scoped BigOperators
open MeasureTheory
open LocalUniformity

namespace OrdinaryV89.CubeDistance

noncomputable section

open CubeDistanceSpec (localProductMeanType smallPrimeDistanceSqType
  smallPrimeDistanceBoundStatement weightedSmallPrimeDistanceBoundStatement
  fullDistanceBoundStatement)
open private primeValue deficit collisionWeight localNorm localNorm_le_one
  product_exp_bound cubeAverage_eq collision_average conductor_sum_bound
  from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Distance

abbrev localProductMean : localProductMeanType := CubeDistanceSpec.localProductMean
abbrev smallPrimeDistanceSq : smallPrimeDistanceSqType := CubeDistanceSpec.smallPrimeDistanceSq

private theorem localCubeIntegral_atZero_eq {j q p : ℕ} [Fact p.Prime]
    (ξ : DirichletCharacter ℂ q) (f : ArithmeticSequence) (τ : ℝ) (z : ℂ)
    (c : CubeDataSpec.CubeTuple j) :
    PadicSpec.localCubeIntegral p (PadicSpec.localFactor ξ f τ p z) c =
      PadicSpec.localCubeIntegral p (PadicSpec.localFactor ξ f τ p 0) c := by
  unfold PadicSpec.localCubeIntegral
  apply integral_congr_ae
  let a (w : CubeVertex j) : ℤ_[p] := (CubeSpec.position c.1 c.2 w : ℤ)
  have h (w : CubeVertex j) : ∀ᵐ x ∂Compatible.haar p, x + a w ≠ 0 := by
    rw [ae_iff]
    have hset : {x : ℤ_[p] | ¬ x + a w ≠ 0} = {-a w} := by
      ext x
      simp [add_eq_zero_iff_eq_neg]
    rw [hset, measure_singleton]
  filter_upwards [ae_all_iff.mpr h] with x hx
  apply Finset.prod_congr rfl
  intro w _
  have hw := hx w
  dsimp only [a] at hw
  simp only [PadicSpec.localFactor, dite_eq_right hw]

private theorem localProductMean_eq {j N : ℕ} (f : ArithmeticSequence) (R : ℝ)
    (a : ModelPair) (z : ℕ → ℂ) :
    CubeDistanceSpec.localProductMean j f R a z N =
      finiteAverage (CubeDataSpec.cubes j N) (fun c =>
        ∏ p : PadicSpec.cutoffPrimes R, localNorm f a p.val c) := by
  unfold CubeDistanceSpec.localProductMean
  congr 1
  funext c
  apply Finset.prod_congr rfl
  intro p _
  dsimp only [CubeFactorsSpec.localCubeIntegral, CubeFactorsSpec.localFactor, localNorm]
  rw [@localCubeIntegral_atZero_eq j _ p.val.val ⟨p.val.property⟩]

private theorem smallPrimeDistanceSq_eq (f : ArithmeticSequence) (R : ℝ) (a : ModelPair) :
    CubeDistanceSpec.smallPrimeDistanceSq f R a = ∑ p ∈ primesUpTo R, deficit f a p := by
  classical
  unfold CubeDistanceSpec.smallPrimeDistanceSq
  rw [Finset.sum_filter]
  simp only [deficit, primeValue, conjugate, ite_not]

theorem small_prime_distance_bound : smallPrimeDistanceBoundStatement := by
  classical
  intro j hj δ hδ
  obtain ⟨I, hI, hi⟩ := CubeData.integer_collision_bound j
  obtain ⟨C, hC, hcol⟩ := collision_average j
  let m := (2 : ℝ)^j
  let K := 2 * m + (2 * m)^2
  let S := ∑' p : ℕ, ((p : ℝ)^2)⁻¹
  let T := 4 * C / δ
  let D := (K * S + 2 * m * T - Real.log (δ / 2)) / m
  let N₀ := ⌈4 * I / δ⌉₊ + 1
  have hT : 0 < T := by dsimp [T]; positivity
  have hm : 0 < m := by dsimp [m]; positivity
  refine ⟨max 1 D, zero_lt_one.trans_le (le_max_left ..), N₀,
    Nat.succ_pos _, ?_⟩
  intro N f R a z hN hf hmul hmean
  have hNpos : 0 < N := (Nat.succ_pos _ : 0 < N₀).trans_le hN
  have hNreal : (0 : ℝ) < N := by exact_mod_cast hNpos
  have hNlarge : 4 * I / δ ≤ (N : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (Nat.le_succ _).trans hN)
  let s := CubeDataSpec.cubes j N
  let P := primesUpTo R
  let E := collisionWeight (j := j) N P
  let V := ∑ p ∈ P, deficit f a p
  let b := Real.exp (K * S - m * V + 2 * m * T)
  let w (c : CubeDataSpec.CubeTuple j) :=
    ∏ p : PadicSpec.cutoffPrimes R, localNorm f a p.val c
  let i (c : CubeDataSpec.CubeTuple j) : ℝ :=
    if c ∈ CubeDataSpec.integerCollisions j N then 1 else 0
  let g (c : CubeDataSpec.CubeTuple j) : ℝ :=
    if c ∉ CubeDataSpec.integerCollisions j N then E c else 0
  rw [localProductMean_eq] at hmean
  change δ ≤ finiteAverage s w at hmean
  have hs : s.Nonempty := by
    by_contra hs
    rw [show s = ∅ from Finset.not_nonempty_iff_eq_empty.mp hs,
      finiteAverage, Finset.expect_empty] at hmean
    linarith
  have hE (c : CubeDataSpec.CubeTuple j) : 0 ≤ E c :=
    Finset.sum_nonneg fun _ _ => by split <;> positivity
  have hb : 0 < b := Real.exp_pos _
  have hne : ∃ n : ℕ, 0 < n ∧ f n ≠ 0 := ⟨1, Nat.one_pos, hmul.1.symm ▸ one_ne_zero⟩
  -- Repeated vertices cost their proportion. Among the remaining cubes,
  -- collision weight above T costs at most the mean collision weight divided by T.
  have hpoint (c : CubeDataSpec.CubeTuple j) (hc : c ∈ s) : w c ≤ b + i c + g c / T := by
    have hw : w c ≤ 1 :=
      Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun p _ => localNorm_le_one hf a p.val c
    by_cases hc' : c ∈ CubeDataSpec.integerCollisions j N
    · simpa [i, g, hc'] using hw.trans (show 1 ≤ b + 1 by linarith)
    simp only [i, g, ite_eq_right hc', ite_eq_left hc', add_zero]
    by_cases he : E c ≤ T
    · have hExp := product_exp_bound hj hf hmul.2 hne a R hc
      have hbt : w c ≤ b := hExp.trans (Real.exp_le_exp.mpr (by
        change K * S - m * V + 2 * m * E c ≤ K * S - m * V + 2 * m * T
        gcongr))
      exact hbt.trans (le_add_of_nonneg_right (div_nonneg (hE c) hT.le))
    · have ht : 1 ≤ E c / T := (le_div_iff₀ hT).mpr (by linarith [lt_of_not_ge he])
      exact hw.trans (by linarith)
  have hiMean : finiteAverage s i ≤ δ / 4 := by
    rw [cubeAverage_eq]
    have hsi : s.filter (fun c => c ∈ CubeDataSpec.integerCollisions j N) =
        CubeDataSpec.integerCollisions j N := by
      ext c
      exact ⟨fun h => (Finset.mem_filter.mp h).2,
        fun h => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp h).1, h⟩⟩
    unfold i
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one, hsi]
    refine (hi N hNpos).trans ((div_le_iff₀ hNreal).mpr ?_)
    have hIN := (div_le_iff₀ hδ).mp hNlarge
    linarith
  have hgMean : finiteAverage s g / T ≤ δ / 4 := by
    have hcol' : finiteAverage s g ≤ C :=
      hcol N P hNpos fun p hp => ((mem_primesUpTo _ _).mp hp).1
    apply (div_le_iff₀ hT).mpr
    have htC : δ / 4 * T = C := by
      dsimp [T]
      field_simp
    rwa [htC]
  have havg : finiteAverage s w ≤ b + finiteAverage s i + finiteAverage s g / T := by
    have hh := Finset.expect_le_expect hpoint
    simpa only [finiteAverage, Finset.expect_add_distrib, ← Finset.expect_div,
      Finset.expect_const hs] using hh
  have hδb : δ / 2 ≤ b := by linarith
  have hlog := Real.log_le_log (by positivity : 0 < δ / 2) hδb
  rw [show Real.log b = K * S - m * V + 2 * m * T from Real.log_exp _] at hlog
  rw [smallPrimeDistanceSq_eq]
  refine le_trans ((le_div_iff₀ hm).mpr ?_) (le_max_right 1 D)
  change V * m ≤ K * S + 2 * m * T - Real.log (δ / 2)
  linarith

theorem weighted_small_prime_distance_bound : weightedSmallPrimeDistanceBoundStatement := by
  intro j hj δ hδ
  obtain ⟨D, hD, N₀, hN₀, hsmall⟩ := small_prime_distance_bound j hj δ hδ
  refine ⟨D, hD, N₀, hN₀, fun N f X a z hN hX hf hm hmean => ?_⟩
  apply hsmall N f (modelCutoff X) a z hN hf hm (hmean.trans ?_)
  apply Finset.expect_le_expect
  intro c hc
  exact mul_le_of_le_one_left (Finset.prod_nonneg fun _ _ => norm_nonneg _)
    (CubeFactors.real_factor_bound hX hc a.tau)

theorem full_distance_bound : fullDistanceBoundStatement := by
  classical
  intro f X R a Q D K hRX hQ hD hK
  rw [a.xi.primitive] at hQ
  have htwist (p : ℕ) :
      f p * conjugate (characterTwist a.xi.character a.tau p) =
        primeValue a.xi.character f a.tau p := by
    have h : conjugate (archimedeanTwist a.tau p) = archimedeanTwist (-a.tau) p := by
      simp only [archimedeanTwist, conjugate, RCLike.star_def, ← Complex.exp_conj,
        map_mul, Complex.conj_I, Complex.conj_ofReal, Complex.ofReal_neg]
      congr 1
      ring
    simp only [LocalUniformity.characterTwist, primeValue, conjugate, star_mul', ← mul_assoc]
    rw [show star (archimedeanTwist a.tau p) = archimedeanTwist (-a.tau) p from h]
  simp only [OrdinaryV89.pretentiousDistanceSq, LocalUniformity.pretentiousDistanceSq, htwist]
  let d (p : ℕ) := (1 - (primeValue a.xi.character f a.tau p).re) / (p : ℝ)
  change (∑ p ∈ primesUpTo X, d p) ≤ D + (Q + 1) + K
  have hset : (primesUpTo X).filter (fun p : ℕ => ¬ R < (p : ℝ)) = primesUpTo R := by
    ext p
    simp only [Finset.mem_filter, mem_primesUpTo X p, mem_primesUpTo R p, not_lt]
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2.trans hRX⟩, h.2⟩⟩
  have hcond : (∑ p ∈ (primesUpTo R).filter (fun p => p ∣ (a.xi.level : ℕ)), d p) ≤
      (Q : ℝ) + 1 := by
    have hsub : (primesUpTo R).filter (fun p => p ∣ (a.xi.level : ℕ)) ⊆
        (a.xi.level : ℕ).primeFactors := by
      intro p hp
      obtain ⟨hp, hq⟩ := Finset.mem_filter.mp hp
      exact Nat.mem_primeFactors.mpr ⟨((mem_primesUpTo _ _).mp hp).1, hq, NeZero.ne _⟩
    calc
      _ = ∑ p ∈ (primesUpTo R).filter (fun p => p ∣ (a.xi.level : ℕ)), (p : ℝ)⁻¹ := by
        apply Finset.sum_congr rfl
        intro p hp
        obtain ⟨hpp, hpd, _⟩ := Nat.mem_primeFactors.mp (hsub hp)
        have hz := LocalUniformity.characterSequence_eq_zero a.xi.character p
          ((ZMod.isUnit_iff_coprime _ _).not.mpr
            (hpp.coprime_iff_not_dvd.not.mpr (not_not.mpr hpd)))
        simp [d, primeValue, hz, conjugate, one_div]
      _ ≤ ∑ p ∈ (a.xi.level : ℕ).primeFactors, (p : ℝ)⁻¹ :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
      _ ≤ _ := conductor_sum_bound _ _ hQ
  rw [← Finset.sum_filter_add_sum_filter_not (primesUpTo X) (fun p : ℕ => R < (p : ℝ)) d,
    hset, ← Finset.sum_filter_add_sum_filter_not (primesUpTo R) (fun p => p ∣ (a.xi.level : ℕ)) d]
  exact (add_le_add hK (add_le_add hcond hD)).trans_eq (by ring)

end
end OrdinaryV89.CubeDistance
