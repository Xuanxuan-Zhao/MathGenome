import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.ProgressionIntervals
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.HFixedAP
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

open Filter Finset Asymptotics
open scoped Topology

namespace ArithmeticShiftLaws.ProgressionIntervals

noncomputable def intervalPrimes {q : ℕ} (b : ZMod q) (δ x : ℝ) : Finset ℕ :=
  Spec.intervalPrimes b δ x

open HProgression.Spec (progressionPsi higherPrimePowers)

private noncomputable def primesUpTo {q : ℕ} (b : ZMod q) (x : ℝ) : Finset ℕ :=
  (Ioc 0 ⌊x⌋₊).filter fun p : ℕ ↦ p.Prime ∧ (p : ZMod q) = b

private theorem progression_difference_limit {q : ℕ} [NeZero q]
    (b : ZMod q) (hb : IsUnit b) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun x : ℝ ↦ (progressionPsi b ((1 + δ) * x) - progressionPsi b x) / x)
      atTop (𝓝 (δ / (q.totient : ℝ))) := by
  let φ : ℝ := q.totient
  let a := 1 + δ
  have hφ : 0 < φ := Nat.cast_pos.mpr (Nat.totient_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q)))
  have ha : 0 < a := by dsimp [a]; linarith
  have hne : ∀ᶠ x : ℝ in atTop, x / φ ≠ 0 :=
    (eventually_gt_atTop 0).mono fun _ hx ↦ (div_pos hx hφ).ne'
  have h := (isEquivalent_iff_tendsto_one hne).mp (HFixedAP.fixed_progression b hb)
  have hbase : Tendsto (fun x : ℝ ↦ progressionPsi b x / x) atTop (𝓝 (1 / φ)) := by
    refine (h.div_const φ).congr' ?_
    exact (eventually_gt_atTop (0 : ℝ)).mono fun x hx ↦ by
      change progressionPsi b x / (x / φ) / φ = _
      field_simp
  have hscaled : Tendsto (fun x : ℝ ↦ progressionPsi b (a * x) / x)
      atTop (𝓝 (a * (1 / φ))) := by
    refine ((hbase.comp ((tendsto_const_mul_atTop_of_pos ha).mpr tendsto_id)).const_mul a).congr' ?_
    exact (eventually_gt_atTop (0 : ℝ)).mono fun x hx ↦ by
      change a * (progressionPsi b (a * x) / (a * x)) = _
      field_simp
  convert hscaled.sub hbase using 1
  · ext x
    exact sub_div _ _ _
  · congr 1
    dsimp [a]
    ring

private theorem prime_power_bound_isLittleO :
    (fun x : ℝ ↦ 2 * Real.sqrt x * (1 + Real.log x) ^ 2) =o[atTop] (fun x : ℝ ↦ x) := by
  have hlog : (fun x : ℝ ↦ Real.log x ^ 2) =o[atTop] Real.sqrt := by
    rw [show Real.sqrt = (fun x : ℝ ↦ x ^ (1 / 2 : ℝ)) from funext Real.sqrt_eq_rpow]
    simpa only [Real.rpow_two] using
      isLittleO_log_rpow_rpow_atTop 2 (show 0 < (1 / 2 : ℝ) by norm_num)
  have h := ((isBigO_refl Real.sqrt atTop).mul_isLittleO hlog).const_mul_left (8 : ℝ)
  have h' : (fun x : ℝ ↦ 8 * (Real.sqrt x * Real.log x ^ 2)) =o[atTop] (fun x : ℝ ↦ x) :=
    h.congr' EventuallyEq.rfl ((eventually_ge_atTop (0 : ℝ)).mono fun x hx ↦ by
      dsimp
      rw [← pow_two, Real.sq_sqrt hx])
  refine IsBigO.trans_isLittleO (IsBigO.of_norm_eventuallyLE ?_) h'
  filter_upwards [Real.tendsto_log_atTop.eventually_ge_atTop 1] with x hx
  rw [Real.norm_of_nonneg (by positivity)]
  calc
    2 * Real.sqrt x * (1 + Real.log x) ^ 2 ≤
        2 * Real.sqrt x * (2 * Real.log x) ^ 2 := by
      gcongr
      linarith
    _ = _ := by ring

private theorem sum_log_interval_ge {q : ℕ} (b : ZMod q) {δ x : ℝ}
    (hx : 0 ≤ x) (hxy : x ≤ (1 + δ) * x) :
    (∑ p ∈ primesUpTo b ((1 + δ) * x), Real.log p) -
        (∑ p ∈ primesUpTo b x, Real.log p) ≤
      ∑ p ∈ intervalPrimes b δ x, Real.log p := by
  have hsub : primesUpTo b x ⊆ primesUpTo b ((1 + δ) * x) := by
    intro p hp
    obtain ⟨hpI, hpb⟩ := mem_filter.mp hp
    obtain ⟨hp0, hpx⟩ := mem_Ioc.mp hpI
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨hp0, hpx.trans (Nat.floor_mono hxy)⟩, hpb⟩
  have hdiff := sum_sdiff (f := fun p : ℕ ↦ Real.log p) hsub
  rw [sub_le_iff_le_add, ← hdiff]
  apply add_le_add_left
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun p hp _ ↦ ?_)
  · intro p hp
    obtain ⟨hpY, hpX⟩ := mem_sdiff.mp hp
    obtain ⟨hpI, hpb⟩ := mem_filter.mp hpY
    refine mem_filter.mpr ⟨hpI, ?_, hpb⟩
    apply le_of_not_ge
    intro hpx
    exact hpX (mem_filter.mpr
      ⟨mem_Ioc.mpr ⟨(mem_Ioc.mp hpI).1, (Nat.le_floor_iff hx).mpr hpx⟩, hpb⟩)
  · exact Real.log_nonneg (by exact_mod_cast (mem_filter.mp hp).2.2.1.one_le)

theorem prime_count_lower_bound : Spec.PrimeCountLowerBound := by
  intro q hq δ hδ
  let d := δ / (q.totient : ℝ)
  have hd : 0 < d := div_pos hδ
    (Nat.cast_pos.mpr (Nat.totient_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q))))
  refine ⟨d / 8, by positivity, eventually_all.mpr fun b ↦ ?_⟩
  by_cases hb : IsUnit b
  swap
  · exact Eventually.of_forall fun _ hb' ↦ (hb hb').elim
  have hψ := (progression_difference_limit b hb hδ).eventually
    (lt_mem_nhds (show d / 2 < d by linarith))
  have hscale : Tendsto (fun x : ℝ ↦ (1 + δ) * x) atTop atTop :=
    (tendsto_const_mul_atTop_of_pos (show 0 < 1 + δ by linarith)).mpr tendsto_id
  have hpow := hscale.eventually (prime_power_bound_isLittleO.bound (show 0 < d / (4 * (1 + δ)) by
    have : 0 < 1 + δ := by linarith
    positivity))
  filter_upwards [hψ, hpow, eventually_ge_atTop (2 : ℝ), eventually_ge_atTop (1 + δ)]
    with x hψ hpow hx hxa _
  have hxpos : 0 < x := by linarith
  have hxy : x ≤ (1 + δ) * x := by nlinarith
  have hy : 1 ≤ (1 + δ) * x := by linarith
  have hlog : 0 < Real.log x := Real.log_pos (by linarith)
  have hlogY : Real.log ((1 + δ) * x) ≤ 2 * Real.log x := by
    rw [Real.log_mul (by linarith) hxpos.ne']
    have := Real.log_le_log (by linarith : 0 < 1 + δ) hxa
    linarith
  have hmain : d / 2 * x ≤ progressionPsi b ((1 + δ) * x) - progressionPsi b x :=
    ((lt_div_iff₀ hxpos).mp hψ).le
  have hpows := HProgression.higherPrimePowers_bounds b hy
  have hpowsX := (HProgression.higherPrimePowers_bounds b (show 1 ≤ x by linarith)).1
  have herror : higherPrimePowers b ((1 + δ) * x) ≤ d / 4 * x := by
    refine hpows.2.trans ?_
    have := (le_abs_self _).trans hpow
    rw [Real.norm_of_nonneg (by linarith : 0 ≤ (1 + δ) * x)] at this
    convert this using 1
    field_simp
  change d / 2 * x ≤ HProgression.progressionPsi b ((1 + δ) * x) -
    HProgression.progressionPsi b x at hmain
  rw [HProgression.progressionPsi_split, HProgression.progressionPsi_split] at hmain
  have hsum := sum_log_interval_ge b hxpos.le hxy
  unfold primesUpTo at hsum
  have hlogLower : d / 4 * x ≤ ∑ p ∈ intervalPrimes b δ x, Real.log p := by
    change 0 ≤ HProgression.higherPrimePowers b x at hpowsX
    change HProgression.higherPrimePowers b ((1 + δ) * x) ≤ _ at herror
    linarith [hmain]
  have hlogUpper : (∑ p ∈ intervalPrimes b δ x, Real.log p) ≤
      ((intervalPrimes b δ x).card : ℝ) * (2 * Real.log x) := by
    rw [← nsmul_eq_mul, ← sum_const]
    refine sum_le_sum fun p hp ↦ ?_
    obtain ⟨hpI, _, hprime, _⟩ := mem_filter.mp hp
    have hpY := (Nat.le_floor_iff (show 0 ≤ (1 + δ) * x by linarith)).mp (mem_Ioc.mp hpI).2
    exact (Real.log_le_log (Nat.cast_pos.mpr hprime.pos) hpY).trans hlogY
  change d / 8 * (x / Real.log x) ≤ ((intervalPrimes b δ x).card : ℝ)
  rw [← mul_div_assoc, div_le_iff₀ hlog]
  linarith [hlogLower.trans hlogUpper]

theorem reciprocal_mass_lower_bound : Spec.ReciprocalMassLowerBound := by
  intro q hq δ hδ
  obtain ⟨c, hc, hcount⟩ := prime_count_lower_bound (q := q) hδ
  have ha : 0 < 1 + δ := by linarith
  refine ⟨c / (1 + δ), div_pos hc ha, ?_⟩
  filter_upwards [hcount, eventually_gt_atTop (1 : ℝ)] with x hcount hx b hb
  have hxpos : 0 < x := zero_lt_one.trans hx
  have hy : 0 < (1 + δ) * x := mul_pos ha hxpos
  change c / (1 + δ) / Real.log x ≤ ∑ p ∈ intervalPrimes b δ x, (p : ℝ)⁻¹
  calc
    _ = (c * (x / Real.log x)) * ((1 + δ) * x)⁻¹ := by field_simp
    _ ≤ ((intervalPrimes b δ x).card : ℝ) * ((1 + δ) * x)⁻¹ :=
      mul_le_mul_of_nonneg_right (hcount b hb) (inv_nonneg.mpr hy.le)
    _ = ∑ _p ∈ intervalPrimes b δ x, ((1 + δ) * x)⁻¹ := by simp
    _ ≤ _ := by
      refine sum_le_sum fun p hp ↦ ?_
      obtain ⟨hpI, _, hprime, _⟩ := mem_filter.mp hp
      exact inv_anti₀ (Nat.cast_pos.mpr hprime.pos)
        ((Nat.le_floor_iff hy.le).mp (mem_Ioc.mp hpI).2)

end ArithmeticShiftLaws.ProgressionIntervals
