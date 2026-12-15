import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.BiasMoment
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.ArithDefs
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.NilDefs
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Cubes
import Batteries.Tactic.OpenPrivate

open Filter MeasureTheory Set
open scoped BigOperators Topology

namespace OrdinaryV89.BiasMoment

open BiasMomentSpec
open LocalUniformity (AdaptedIntegralBasis FilteredNilmanifold NilpotentLieGroup
  ShortInterval basisTail)
open LocalUniformity.AtomSpec (IsFixedObservable localCorrelation localUniformity nilsequence)
open LocalUniformity.CubeSpec (intervalGowers)
open LocalUniformity.CubesSpec (meanMoment)
open LocalUniformity.SimultaneousModelSpec (meanLocalGowers)

open private fixed_bounds positive_moment_of_test_bounds cubeMoment_at
  translatedCube_abs_le integrableOn_bounded window_count_le
  from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Cubes

universe u v

theorem measurableIntervalGowers : measurableIntervalGowersStatement := by
  intro j H b
  let G (p : ℤ × ℤ) := intervalGowers j ⟨(p.1 : ℝ), (p.2 : ℝ) - p.1⟩ b
  have hG (x : ℝ) : intervalGowers j ⟨x, H⟩ b = G (⌊x⌋, ⌊x + H⌋) := by
    simp [G, intervalGowers, LocalUniformity.CubeSpec.intervalCubeMean,
      LocalUniformity.CubeSpec.intervalCubes, ShortInterval.integers,
      add_sub_cancel]
  simp_rw [hG]
  exact (measurable_of_countable G).comp
    (Int.measurable_floor.prodMk (measurable_id.add_const H).floor)

theorem measurableIntervalMoment : measurableIntervalMomentStatement := by
  intro j H b
  exact (measurableIntervalGowers j H b).pow_const _

private theorem intervalGowers_nonneg (j : ℕ) (hj : 0 < j) (I : ShortInterval)
    (b : IntegerSequence) : 0 ≤ intervalGowers j I b :=
  Real.rpow_nonneg (LocalUniformity.Box.intervalCube_nonneg I b hj).2 _

private theorem intervalGowers_le_one (j : ℕ) (hj : 0 < j) (g : ArithmeticSequence)
    (hg : OneBounded g) (x H : ℝ) : intervalGowers j ⟨x, H⟩ (zeroExtend g) ≤ 1 := by
  have hbound : LocalUniformity.OneBoundedOnIntegers (zeroExtend g) :=
    fun n => zeroExtend_mem_K g hg n
  have hmoment : intervalGowers j ⟨x, H⟩ (zeroExtend g) ^ (2 ^ j : ℕ) ≤ 1 := by
    rw [cubeMoment_at j hj]
    exact (le_abs_self _).trans (translatedCube_abs_le j _ hbound _)
  exact le_of_not_gt fun ht => (not_lt_of_ge hmoment) (one_lt_pow₀ ht (by positivity))

private theorem integrableOn_intervalGowers (j : ℕ) (hj : 0 < j)
    (g : ArithmeticSequence) (hg : OneBounded g) (X H : ℝ) :
    IntegrableOn (fun x : ℝ => intervalGowers j ⟨x, H⟩ (zeroExtend g)) (Icc X (2 * X)) :=
  integrableOn_bounded (by simp) (measurableIntervalGowers j H _) fun x => by
    rw [abs_of_nonneg (intervalGowers_nonneg j hj _ _)]
    exact intervalGowers_le_one j hj g hg x H

private theorem localCorrelation_nonneg
    {N : NilpotentLieGroup.{u, v}} {k : ℕ} {M : FilteredNilmanifold N k}
    (F : M.Quotient → ℂ) (g : ArithmeticSequence) (x H : ℝ) :
    0 ≤ localCorrelation F g x H :=
  Real.iSup_nonneg (fun _ => norm_nonneg _)

theorem nilTestLeMeanGowers : nilTestLeMeanGowersStatement.{u, v} := by
  intro N k d M B F hF j hj hkj ζ hζ hζ'
  obtain ⟨R, hR, hRat, hLip⟩ := fixed_bounds B (F := F)
  obtain ⟨_, _, hQuant⟩ := LocalUniformity.Dual.quantitative.{u, v} (j - 1)
  obtain ⟨Q, hQ, _, hDual⟩ := hQuant d R ζ (Nat.cast_nonneg d) hR hζ hζ'
  have hOrder : max 2 (j - 1 + 1) = j := by omega
  have hPoly : Nonempty M.AdaptedPolynomial := by
    refine ⟨⟨fun _ => 0, fun i => ?_⟩⟩
    obtain ⟨l, _, hl⟩ := B.adapted_tail i
    change (0 : N.Algebra) ∈ M.lieLayer i
    rw [hl]
    exact (basisTail (fun l => B.basis l) l).zero_mem
  refine ⟨Q, hQ, ?_⟩
  intro g X H hg hH hHX
  have hHp : 0 < H := by linarith
  have hXp : 0 < X := hHp.trans_le hHX
  let t (x : ℝ) := intervalGowers j ⟨x, H⟩ (zeroExtend g)
  have htInt : IntegrableOn t (Icc X (2 * X)) :=
    integrableOn_intervalGowers j (by omega) g hg X H
  have pointwise (x : ℝ) : localCorrelation F g x H ≤ H * (2 * ζ + Q * t x) := by
    unfold localCorrelation
    apply ciSup_le
    intro pol
    have hTest : LocalUniformity.ControlledSpec.HasTestBounds.{u, v}
        (j - 1) d R R (nilsequence F pol) :=
      ⟨N, k, hkj, M, d, B, F, le_rfl, hRat, hLip, hF.2.1, hF.2.2, pol, rfl⟩
    let I : ShortInterval := ⟨x, H⟩
    have hDual' := (hDual _ hTest).1 I (zeroExtend g) hH
    rw [hOrder] at hDual'
    have hNorm :
        ‖I.average (fun n => zeroExtend g n * nilsequence F pol n)‖ =
        ‖∑ n ∈ I.integers, zeroExtend g n * nilsequence F pol n‖ / H := by
      simp [I, ShortInterval.average, abs_of_pos hHp]
    have hSum : (∑ n ∈ I.integers, ‖zeroExtend g n‖) ≤ 2 * H := by
      calc
        _ ≤ ∑ _n ∈ I.integers, (1 : ℝ) :=
          Finset.sum_le_sum fun n _ => zeroExtend_mem_K g hg n
        _ = (I.integers.card : ℝ) := by simp
        _ ≤ H + 1 := window_count_le x H hHp.le
        _ ≤ 2 * H := by linarith
    have hSum' : (∑ n ∈ I.integers, ‖zeroExtend g n‖) / H ≤ 2 :=
      (div_le_iff₀ hHp).2 hSum
    rw [hNorm] at hDual'
    rw [mul_comm H]
    apply (div_le_iff₀ hHp).mp
    exact hDual'.trans (add_le_add_left (by
      simpa [mul_comm ζ] using mul_le_mul_of_nonneg_left hSum' hζ.le) _)
  have hCorrInt : IntegrableOn (fun x => localCorrelation F g x H) (Icc X (2 * X)) := by
    apply integrableOn_bounded (C := H * (2 * ζ + Q)) (by simp)
      (NilDefs.measurable_localCorrelation F g H)
    intro x
    rw [abs_of_nonneg (localCorrelation_nonneg F g x H)]
    exact (pointwise x).trans (mul_le_mul_of_nonneg_left
      (add_le_add_right (by
        simpa using mul_le_mul_of_nonneg_left (intervalGowers_le_one j (by omega) g hg x H)
          hQ.le) _) hHp.le)
  have hRightInt : IntegrableOn (fun x => H * (2 * ζ + Q * t x)) (Icc X (2 * X)) :=
    ((integrable_const _).add (htInt.const_mul Q)).const_mul H
  have hInt := integral_mono hCorrInt hRightInt pointwise
  change localUniformity F g X H ≤ ∫ x in Icc X (2 * X), H * (2 * ζ + Q * t x) at hInt
  rw [integral_const_mul, integral_add (integrable_const _) (htInt.const_mul Q),
    integral_const_mul, setIntegral_const, Real.volume_real_Icc_of_le (by linarith),
    smul_eq_mul] at hInt
  apply (div_le_iff₀ (mul_pos hXp hHp)).2
  refine hInt.trans_eq ?_
  rw [integral_const_mul]
  unfold meanLocalGowers
  dsimp only [t]
  field_simp
  ring

theorem positiveBiasMoment : positiveBiasMomentStatement.{u, v} := by
  intro N k d M B F hF η hη
  obtain ⟨R, hR, hRat, hLip⟩ := fixed_bounds B (F := F)
  obtain ⟨δ, hδ, hm⟩ :=
    positive_moment_of_test_bounds B F hF d R le_rfl hR hRat hLip η hη
  refine ⟨δ, hδ, ?_⟩
  intro g X H hg hH hHX hBias
  have hXp : 0 < X := by linarith
  have hMoment : δ ≤ meanMoment (k + 1) g X H := hm g X H hg hH hHX (by
    have h := mul_nonneg (mul_nonneg hη.le hXp.le) (show 0 ≤ H by linarith)
    linarith)
  refine ⟨hMoment.trans ?_, hMoment⟩
  let t (x : ℝ) := intervalGowers (k + 1) ⟨x, H⟩ (zeroExtend g)
  have htInt : IntegrableOn t (Icc X (2 * X)) :=
    integrableOn_intervalGowers _ (by omega) g hg X H
  have hpInt : IntegrableOn (fun x => t x ^ (2 ^ (k + 1) : ℕ)) (Icc X (2 * X)) := by
    apply integrableOn_bounded (C := 1) (by simp) (measurableIntervalMoment _ _ _)
    intro x
    have ht := intervalGowers_nonneg (k + 1) (by omega) ⟨x, H⟩ (zeroExtend g)
    rw [abs_of_nonneg (pow_nonneg ht _)]
    exact pow_le_one₀ ht (intervalGowers_le_one _ (by omega) g hg x H)
  apply div_le_div_of_nonneg_right _ hXp.le
  apply integral_mono hpInt htInt
  intro x
  exact pow_le_of_le_one (intervalGowers_nonneg (k + 1) (by omega) ⟨x, H⟩ _)
    (intervalGowers_le_one _ (by omega) g hg x H) (by positivity)

theorem nilTestVanishesOfMeanGowers : nilTestVanishesOfMeanGowersStatement.{u, v} := by
  intro j hj g X H hg _hX hH hHX hMean N k d M B F hF hkj
  have hGood : ∀ᶠ m in atTop, 2 ≤ H m ∧ H m ≤ X m :=
    (hH.eventually (eventually_ge_atTop 2)).and hHX
  apply tendsto_order.2
  constructor
  · intro r hr
    filter_upwards [hGood] with m hm
    apply hr.trans_le
    apply div_nonneg _ (mul_nonneg (by linarith [hm.1, hm.2]) (by linarith [hm.1]))
    exact integral_nonneg (fun x => localCorrelation_nonneg F (g m) x (H m))
  · intro r hr
    let ζ := min (r / 8) (1 / 2 : ℝ)
    have hζ : 0 < ζ := lt_min (by positivity) (by norm_num)
    have hζ' : ζ < 1 := (min_le_right _ _).trans_lt (by norm_num)
    obtain ⟨Q, hQ, hBound⟩ := nilTestLeMeanGowers B F hF j hj hkj ζ hζ hζ'
    have hSmall := (tendsto_order.1 hMean).2 (r / (2 * Q)) (by positivity)
    filter_upwards [hGood, hSmall] with m hm hm'
    refine (hBound (g m) (X m) (H m) (hg m) hm.1 hm.2).trans_lt ?_
    have hmul := (lt_div_iff₀ (show 0 < 2 * Q by positivity)).1 hm'
    have hζr : ζ ≤ r / 8 := min_le_left _ _
    nlinarith

end OrdinaryV89.BiasMoment
