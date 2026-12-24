import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Returns.Carry
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Returns.RtTwo
import Mathlib.Data.Int.GCD

open Filter Set
open scoped Topology ContDiff

namespace YeChenII

open CarrySpec
open DiskSpec (S finiteChart sphereFinite)

private theorem denominator_mul_gcd (h k : ℕ) :
    returnDenominator h k * returnGCD h k = h :=
  Nat.div_mul_cancel (Nat.gcd_dvd_left h k)

private theorem numerator_mul_gcd (h k : ℕ) :
    returnNumerator h k * returnGCD h k = k :=
  Nat.div_mul_cancel (Nat.gcd_dvd_right h k)

private theorem cross_mul_returnTimes (h k : ℕ) :
    k * returnDenominator h k = h * returnNumerator h k := by
  calc
    k * returnDenominator h k =
        (returnNumerator h k * returnGCD h k) * returnDenominator h k :=
      congrArg (· * returnDenominator h k) (numerator_mul_gcd h k).symm
    _ = (returnDenominator h k * returnGCD h k) * returnNumerator h k := by ac_rfl
    _ = h * returnNumerator h k :=
      congrArg (· * returnNumerator h k) (denominator_mul_gcd h k)

theorem returnNumerator_lt : returnNumerator_lt_type := by
  intro h k ht
  apply lt_of_not_ge
  intro hge
  have hm := Nat.mul_le_mul_right (returnGCD h k) hge
  rw [denominator_mul_gcd, numerator_mul_gcd] at hm
  exact (not_le_of_gt ht.2) hm

theorem returnIterateRelation : returnIterateRelation_type := by
  intro f h k _
  rw [← Function.iterate_mul, ← Function.iterate_mul, cross_mul_returnTimes]

private theorem carryRemainder_eq_emod (h k : ℕ) (j : ℤ) :
    RtTwoSpec.carryRemainder h k j = j * (k : ℤ) % (h : ℤ) := by
  unfold RtTwoSpec.carryRemainder RtTwoSpec.carryQuotient
  rw [Int.emod_def, mul_comm (h : ℤ)]

theorem carryRemainder_bounds : carryRemainder_bounds_type := by
  intro h k ht j
  have hh : 0 < (h : ℤ) := by exact_mod_cast ht.1.trans ht.2
  rw [carryRemainder_eq_emod]
  exact ⟨Int.emod_nonneg _ hh.ne', Int.emod_lt_of_pos _ hh⟩

theorem carryRemainder_eq_zero_iff : carryRemainder_eq_zero_iff_type := by
  intro h k ht j
  let q : ℤ := returnDenominator h k
  let m : ℤ := returnNumerator h k
  let r : ℤ := returnGCD h k
  have hr : r ≠ 0 := by
    change (↑(returnGCD h k) : ℤ) ≠ 0
    exact_mod_cast (Nat.gcd_pos_of_pos_right h ht.1).ne'
  have hq : q * r = h := by
    dsimp only [q, r]
    exact_mod_cast denominator_mul_gcd h k
  have hm : m * r = k := by
    dsimp only [m, r]
    exact_mod_cast numerator_mul_gcd h k
  have hcop : Int.gcd q m = 1 := by
    change Nat.gcd (returnDenominator h k) (returnNumerator h k) = 1
    exact Nat.gcd_div_gcd_div_gcd_of_pos_right ht.1
  rw [carryRemainder_eq_emod, ← Int.dvd_iff_emod_eq_zero]
  change (h : ℤ) ∣ j * (k : ℤ) ↔ q ∣ j
  rw [← hq, ← hm, ← mul_assoc, Int.mul_dvd_mul_iff_right hr]
  exact ⟨fun hd => Int.dvd_of_dvd_mul_left_of_gcd_one hd hcop,
    fun hd => dvd_mul_of_dvd_left hd m⟩

theorem carry_step : carry_step_type := by
  intro h k _ j
  simp only [RtTwoSpec.carryRemainder, RtTwoSpec.carryIncrement]
  ring

theorem carryIncrement_cases : carryIncrement_cases_type := by
  intro h k ht j
  have hh : 0 < (h : ℤ) := by exact_mod_cast ht.1.trans ht.2
  have hk : (k : ℤ) < (h : ℤ) := by exact_mod_cast ht.2
  have h₀ := carryRemainder_bounds h k ht j
  have h₁ := carryRemainder_bounds h k ht (j + 1)
  have he := carry_step h k ht j
  rcases lt_trichotomy (RtTwoSpec.carryIncrement h k j) 0 with hb | hb | hb
  · have hmul : RtTwoSpec.carryIncrement h k j * (h : ℤ) ≤ - (h : ℤ) := by
      simpa using mul_le_mul_of_nonneg_right
        (show RtTwoSpec.carryIncrement h k j ≤ -1 by omega) hh.le
    omega
  · exact Or.inl hb
  · right
    by_contra hne
    have hmul := mul_le_mul_of_nonneg_right
      (show (2 : ℤ) ≤ RtTwoSpec.carryIncrement h k j by omega) hh.le
    omega

private theorem cast_cross_mul_returnTimes (h k : ℕ) :
    (returnDenominator h k : ℤ) * (k : ℤ) =
      (returnNumerator h k : ℤ) * (h : ℤ) := by
  exact_mod_cast (by simpa only [mul_comm] using cross_mul_returnTimes h k :
    returnDenominator h k * k = returnNumerator h k * h)

private theorem carryQuotient_add_period (h k : ℕ) (ht : ReturnTimes h k) (j : ℤ) :
    RtTwoSpec.carryQuotient h k (j + (returnDenominator h k : ℤ)) =
      RtTwoSpec.carryQuotient h k j + (returnNumerator h k : ℤ) := by
  have hh : (h : ℤ) ≠ 0 := by exact_mod_cast (ht.1.trans ht.2).ne'
  unfold RtTwoSpec.carryQuotient
  rw [add_mul, cast_cross_mul_returnTimes, Int.add_mul_ediv_right _ _ hh]

theorem carry_periodic : carry_periodic_type := by
  intro h k ht
  constructor
  · intro j
    simp only [RtTwoSpec.carryRemainder, carryQuotient_add_period h k ht]
    rw [add_mul, cast_cross_mul_returnTimes]
    ring
  · intro j
    simp only [RtTwoSpec.carryIncrement]
    rw [show j + (returnDenominator h k : ℤ) + 1 =
      j + 1 + (returnDenominator h k : ℤ) by ring]
    simp only [carryQuotient_add_period h k ht]
    omega

noncomputable abbrev returnCutoff : returnCutoff_type := CarrySpec.returnCutoff

theorem returnCutoff_properties : returnCutoff_properties_type := by
  refine ⟨?_, fun x => ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩,
    fun x hx => Real.smoothTransition.zero_of_nonpos (by linarith),
    fun x hx => Real.smoothTransition.one_of_one_le (by linarith)⟩
  unfold CarrySpec.returnCutoff
  exact Real.smoothTransition.contDiff.comp (by fun_prop)

section Limits

open LimitSpec (TendstoLocallyUniformlyOn)

private theorem returnChart_normalizedReturn {f : S → S} {a : ℕ} {p s u : ℂ}
    (hu : u ∈ normalizedReturnDomain f a p s) :
    returnChart p s (normalizedReturn f a p s u) = (f^[a]) (returnChart p s u) := by
  obtain ⟨hs, hx⟩ := hu
  change s ≠ 0 at hs
  change (f^[a]) (returnChart p s u) ∈ finiteChart.source at hx
  change sphereFinite (p + s * ((finiteChart ((f^[a]) (returnChart p s u)) - p) / s)) =
    (f^[a]) (returnChart p s u)
  rw [← mul_div_assoc, mul_div_cancel_left₀ _ hs, add_comm p, sub_add_cancel]
  exact finiteChart.left_inv hx

/-- Each fixed power converges at the origin. During the induction the next
application only needs convergence on a closed ball about the current limit. -/
private theorem fixedReturnPowers {ι : Type*} (l : Filter ι) (f : ι → S → S)
    (a : ι → ℕ) (p s : ι → ℂ) (t : ℂ)
    (hc : TendstoLocallyUniformlyOn l dist
      (fun i => normalizedReturnDomain (f i) (a i) (p i) (s i))
      (fun i => normalizedReturn (f i) (a i) (p i) (s i)) univ (fun u => u + t))
    (n : ℕ) :
    (∀ᶠ i in l, 0 ∈ normalizedReturnDomain (f i) (n * a i) (p i) (s i)) ∧
    Tendsto (fun i => normalizedReturn (f i) (n * a i) (p i) (s i) 0) l
      (𝓝 ((n : ℂ) * t)) := by
  induction n with
  | zero =>
    have hs := hc.1 {0} isCompact_singleton (subset_univ _)
    have hmem : ∀ᶠ i in l, 0 ∈ normalizedReturnDomain (f i) (0 * a i) (p i) (s i) := by
      filter_upwards [hs] with i hi
      have hnz := (hi (mem_singleton (0 : ℂ))).1
      refine ⟨hnz, ?_⟩
      rw [Nat.zero_mul, Function.iterate_zero]
      exact finiteChart.map_target (mem_univ (p i + s i * 0))
    refine ⟨hmem, tendsto_nhds_of_eventually_eq ?_⟩
    filter_upwards with i
    change (finiteChart ((f i)^[0 * a i] (sphereFinite (p i + s i * 0))) - p i) / s i =
      ((0 : ℕ) : ℂ) * t
    rw [Nat.zero_mul, Function.iterate_zero, id_eq, mul_zero, add_zero]
    change (p i - p i) / s i = ((0 : ℕ) : ℂ) * t
    simp
  | succ n ih =>
    let u i := normalizedReturn (f i) (n * a i) (p i) (s i) 0
    let v : ℂ := (n : ℂ) * t
    let K := Metric.closedBall v 1
    have hK : IsCompact K := isCompact_closedBall _ _
    have hu : ∀ᶠ i in l, u i ∈ K :=
      (Metric.tendsto_nhds.1 ih.2 1 zero_lt_one).mono fun _ hi => hi.le
    have hcomp : ∀ᶠ i in l,
        0 ∈ normalizedReturnDomain (f i) ((n + 1) * a i) (p i) (s i) ∧
        normalizedReturn (f i) ((n + 1) * a i) (p i) (s i) 0 =
          normalizedReturn (f i) (a i) (p i) (s i) (u i) := by
      filter_upwards [ih.1, hu, hc.1 K hK (subset_univ K)] with i hin hi hdom
      have hlast := hdom hi
      have horbit :
          (f i)^[(n + 1) * a i] (returnChart (p i) (s i) 0) =
            (f i)^[a i] (returnChart (p i) (s i) (u i)) := by
        rw [Nat.succ_mul, Nat.add_comm, Function.iterate_add_apply,
          returnChart_normalizedReturn hin]
      exact ⟨⟨hlast.1, horbit.symm ▸ hlast.2⟩,
        congrArg (fun z => (finiteChart z - p i) / s i) horbit⟩
    refine ⟨hcomp.mono fun _ hi => hi.1, Metric.tendsto_nhds.2 fun ε hε => ?_⟩
    have he := hc.2 K hK (subset_univ K) (ε / 2) (by positivity)
    filter_upwards [hcomp, hu, he, Metric.tendsto_nhds.1 ih.2 (ε / 2) (by positivity)]
      with i hci hui hei hclose
    rw [hci.2, Nat.cast_succ, add_mul, one_mul]
    calc
      dist (normalizedReturn (f i) (a i) (p i) (s i) (u i)) (v + t) ≤
          dist (normalizedReturn (f i) (a i) (p i) (s i) (u i)) (u i + t) +
            dist (u i + t) (v + t) := dist_triangle _ _ _
      _ < ε := by
        rw [dist_add_right]
        exact (add_lt_add (hei _ hui) hclose).trans_le (by ring_nf; rfl)

theorem returnDenominator_tendsto_atTop : returnDenominator_tendsto_atTop_type := by
  intro ι l f h k p htimes hc
  let d i := returnStep (f i) (k i) (p i)
  let long n i := normalizedReturn (f i) (n * h i) (p i) (d i) 0
  let short n i := normalizedReturn (f i) (n * k i) (p i) (d i) 0
  have hId : (fun u : ℂ => u + 0) = id := funext add_zero
  have hlong (n : ℕ) : Tendsto (fun i => (long n i).re) l (𝓝 0) := by
    simpa [long, Function.comp_def] using Complex.continuous_re.continuousAt.tendsto.comp
      (fixedReturnPowers l f h p d 0
        (by rw [hId]; exact hc.1) n).2
  have hshort (n : ℕ) : Tendsto (fun i => (short n i).re) l (𝓝 (n : ℝ)) := by
    simpa [short, Function.comp_def] using Complex.continuous_re.continuousAt.tendsto.comp
      (fixedReturnPowers l f k p d 1 hc.2 n).2
  apply tendsto_atTop.2
  intro B
  have hlongB : ∀ᶠ i in l, ∀ n ∈ Finset.range B, (long n i).re < 1 / 2 :=
    (Finset.eventually_all _).2 fun n _ =>
      (tendsto_order.1 (hlong n)).2 _ (by norm_num)
  have hshortB : ∀ᶠ i in l, ∀ n ∈ Finset.range B, 0 < n → 1 / 2 < (short n i).re :=
    (Finset.eventually_all _).2 fun n _ => by
      by_cases hn : 0 < n
      · have hle : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        exact ((tendsto_order.1 (hshort n)).1 _ (by linarith)).mono fun _ hi _ => hi
      · exact Eventually.of_forall fun _ hp => (hn hp).elim
  filter_upwards [htimes, hlongB, hshortB] with i ht hl hs
  by_contra hn
  let q := returnDenominator (h i) (k i)
  let m := returnNumerator (h i) (k i)
  have hq : q < B := Nat.lt_of_not_ge hn
  have hm : m < q := returnNumerator_lt (h i) (k i) ht
  have he : short q i = long m i := by
    dsimp only [short, long]
    rw [mul_comm q, cross_mul_returnTimes, mul_comm (h i)]
  have h₀ := hl m (Finset.mem_range.2 (hm.trans hq))
  have h₁ := hs q (Finset.mem_range.2 hq) (Nat.zero_le m |>.trans_lt hm)
  rw [he] at h₁
  exact (not_lt_of_ge h₀.le) h₁

theorem returnScale_ratio : returnScale_ratio_type := by
  intro ι l f k p s hc
  have hz : ∀ᶠ i in l, 0 ∈ normalizedReturnDomain (f i) (k i) (p i) (s i) :=
    (hc.1 {0} isCompact_singleton (subset_univ _)).mono fun _ hi => hi (mem_singleton _)
  have hl : Tendsto (fun i => normalizedReturn (f i) (k i) (p i) (s i) 0) l
      (𝓝 (1 : ℂ)) := Metric.tendsto_nhds.2 fun ε hε =>
    (hc.2 {0} isCompact_singleton (subset_univ _) ε hε).mono fun _ hi => by
      simpa only [zero_add] using hi 0 (mem_singleton _)
  have he : ∀ᶠ i in l, normalizedReturn (f i) (k i) (p i) (s i) 0 =
      returnStep (f i) (k i) (p i) / s i := by
    filter_upwards [hz] with i hi
    have hx : (f i)^[k i] (sphereFinite (p i)) ∈ finiteChart.source := by
      simpa only [returnChart, RtTwoSpec.returnChart, mul_zero, add_zero] using hi.2
    change (finiteChart ((f i)^[k i] (sphereFinite (p i + s i * 0))) - p i) / s i =
      OnePoint.elim ((f i)^[k i] (sphereFinite (p i))) 0 (fun z => z - p i) / s i
    rw [mul_zero, add_zero]
    have hfin : sphereFinite (finiteChart ((f i)^[k i] (sphereFinite (p i)))) =
        (f i)^[k i] (sphereFinite (p i)) := finiteChart.left_inv hx
    conv_rhs => rw [← hfin]
    rfl
  have ht := hl.congr' he
  refine ⟨?_, ht⟩
  simpa only [Function.comp_def, inv_div, inv_one] using
    (tendsto_inv₀ (one_ne_zero : (1 : ℂ) ≠ 0)).comp ht

end Limits

end YeChenII
