import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Coding.LogTriple
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.BalancedLog
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.AffineLogRegroup
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.AffineThreePoint
import Batteries.Tactic.OpenPrivate

open Filter Finset
open scoped BigOperators Topology

namespace ShiftLimits.LogTriple

open OrdinaryV89
open OrdinaryV89.AffineCubeCounts (integerCollisions)
open LocalUniformity.CubeSpec (position cornerProduct conjugateAt)
open LogTripleSpec (vertexProduct cancellation)

open private liouville_oneBounded from
  MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.AffineThreePoint
open private cubeTerm cubeTerm_shift norm_cubeCorrelation_le logAverage_norm_le_mass
  mass_bounds windowMean windowMean_A windowMean_power_bound power_mean_window
  local_bounds windowWeight_nonneg eventually_Q_bounds from
  MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.BalancedLog

private theorem star_zeroExtend_liouville (z : ℤ) :
    star (zeroExtend liouville z) = zeroExtend liouville z := by
  unfold OrdinaryV89.zeroExtend LocalUniformity.zeroExtend
  split <;> simp [LocalUniformity.liouville]

private theorem correlation_eq_product (r : Fin 3 → ℤ) :
    cubeCorrelation liouville r = vertexProduct r := by
  funext n
  simp only [cubeCorrelation, vertexProduct, cornerProduct, position]
  apply prod_congr rfl
  intro ω _
  simp [conjugateAt, LocalUniformity.conjugate, star_zeroExtend_liouville]

private theorem log_average_shift_error (a : ArithmeticSequence) (ha : OneBounded a)
    (j : ℕ) {R : ℝ} (hR : 2 ≤ R) :
    Tendsto (fun x : ℝ =>
      logAverage (R * x) R (fun n => a (n + j)) - logAverage (R * x) R a)
        atTop (𝓝 0) := by
  have h := (affine_log_regroup a ha 1 1 j Nat.one_pos Nat.one_pos R hR).div_const
    (log R : ℂ)
  have hne : R ≠ 0 := by linarith
  simpa [logAverage, logWindow, hne, sub_div] using h

private theorem eventual_shifted_products (h : cancellation) (r : Fin 3 → ℤ)
    (hr : DistinctCubeShifts r) (j : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ R : ℝ in atTop, ∀ᶠ x : ℝ in atTop,
      ‖logAverage (R * x) R (fun n => vertexProduct r (n + j))‖ ≤ δ := by
  have ha (n : ℕ) : ‖vertexProduct r n‖ ≤ 1 := by
    rw [← correlation_eq_product]
    exact norm_cubeCorrelation_le liouville_oneBounded r n
  have hbound {R : ℝ} (hR : 2 ≤ R) (hl : 2 ≤ log R) :
      ∀ᶠ x : ℝ in atTop, ‖logAverage (R * x) R (vertexProduct r)‖ ≤ 2 := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    have hRx : R ≤ R * x := le_mul_of_one_le_right (by linarith) hx
    exact (logAverage_norm_le_mass hR _ ha).trans (mass_bounds hR hRx hl).2
  have hlarge : ∀ᶠ R : ℝ in atTop, 2 ≤ R ∧ 2 ≤ log R := by
    filter_upwards [eventually_ge_atTop (2 : ℝ), eventually_ge_atTop (Real.exp 2)] with R hR he
    exact ⟨hR, (Real.le_log_iff_exp_le (by linarith)).mpr he⟩
  have houter : IsBoundedUnder (· ≤ ·) atTop
      (fun R : ℝ => limsup (fun x : ℝ => ‖logAverage (R * x) R (vertexProduct r)‖) atTop) :=
    ⟨2, hlarge.mono fun R ⟨hR, hl⟩ => limsup_le_of_le
      (isCoboundedUnder_le_of_eventually_le atTop (Eventually.of_forall fun _ => norm_nonneg _))
      (hbound hR hl)⟩
  have hsmall := eventually_lt_of_limsup_lt
    ((h r hr).trans_lt (show 0 < δ / 2 by positivity)) houter
  filter_upwards [hlarge, hsmall] with R hR hs
  have hbase := eventually_lt_of_limsup_lt hs ⟨2, hbound hR.1 hR.2⟩
  have herr := (log_average_shift_error _ (fun n _ => ha n) j hR.1).norm
  have herr' := herr.eventually_lt_const (show ‖(0 : ℂ)‖ < δ / 2 by simpa using half_pos hδ)
  filter_upwards [hbase, herr'] with x hx he
  calc
    _ ≤ ‖logAverage (R * x) R (fun n => vertexProduct r (n + j)) -
            logAverage (R * x) R (vertexProduct r)‖ +
          ‖logAverage (R * x) R (vertexProduct r)‖ := norm_le_norm_sub_add _ _
    _ ≤ δ := by linarith

private theorem eventual_cube_products (h : cancellation) (m : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ R : ℝ in atTop, ∀ᶠ x : ℝ in atTop,
      ∀ c ∈ cubes 3 m, c ∉ integerCollisions 3 m →
        ‖logAverage (R * x) R (cubeTerm liouville c)‖ ≤ δ := by
  have hcube (c : CubeTuple 3) (hc : c ∈ cubes 3 m) :
      ∀ᶠ R : ℝ in atTop, ∀ᶠ x : ℝ in atTop,
        c ∉ integerCollisions 3 m → ‖logAverage (R * x) R (cubeTerm liouville c)‖ ≤ δ := by
    by_cases hd : c ∈ integerCollisions 3 m
    · exact Eventually.of_forall fun _ => Eventually.of_forall fun _ hne => (hne hd).elim
    have hinj : Function.Injective (position c.1 c.2) := by
      classical
      by_contra hni
      exact hd (mem_filter.mpr ⟨hc, hni⟩)
    have hr : DistinctCubeShifts c.2 := by
      intro v w hvw
      apply hinj
      simpa [position, add_assoc] using congrArg (fun z : ℤ => c.1 + z) hvw
    rw [cubeTerm_shift hc, correlation_eq_product]
    exact (eventual_shifted_products h c.2 hr c.1.toNat hδ).mono fun _ hR =>
      hR.mono fun _ hx _ => hx
  have hall := (eventually_all_finset (cubes 3 m)).mpr hcube
  exact hall.mono fun _ hR => (eventually_all_finset (cubes 3 m)).mpr hR

theorem limsup_bound : LogTripleSpec.limsupBoundStatement := by
  intro h
  obtain ⟨D, hD, hcount⟩ := AffineCubeCounts.integer_collision_bound 3
  refine ⟨2 * (2 * (1 + 2 * D)) ^ (1 / 8 : ℝ), by positivity, ?_⟩
  intro m hm
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hs : 0 < (3 : ℕ) := by decide
  have hgood := eventual_cube_products h m (δ := 1 / (m : ℝ)) (by positivity)
  apply limsup_le_of_le (isCoboundedUnder_le_of_eventually_le atTop
    ((eventually_Q_bounds (m := m) liouville_oneBounded hs).mono fun _ => And.left))
  filter_upwards [hgood, eventually_ge_atTop (2 : ℝ), eventually_ge_atTop (Real.exp 2)]
    with R hR hR₂ he
  have hlog := (Real.le_log_iff_exp_le (show 0 < R by linarith)).mpr he
  have hlower : ∀ᶠ x : ℝ in atTop, 0 ≤ logCubeAverage 3 m liouville x R := by
    exact Eventually.of_forall fun x => by
      rw [← windowMean_A 3 m liouville x R (by linarith)]
      exact sum_nonneg fun n _ => mul_nonneg (windowWeight_nonneg hR₂ n)
        (local_bounds liouville_oneBounded hs n).1
  apply limsup_le_of_le (isCoboundedUnder_le_of_eventually_le atTop hlower)
  filter_upwards [hR, eventually_ge_atTop (1 : ℝ)] with x hgood' hx
  have hRx : R ≤ R * x := le_mul_of_one_le_right (by linarith) hx
  have hpower := windowMean_power_bound liouville_oneBounded hs hm hR₂ hRx hlog
    (by positivity : 0 ≤ 1 / (m : ℝ)) hgood'
  have hpower' : windowMean (R * x) R (fun n => A 3 m liouville n ^ (2 ^ 3 : ℕ)) ≤
      (1 + 2 * D) / (m : ℝ) := by
    refine hpower.trans ?_
    rw [add_div, mul_div_assoc 2, mul_div_assoc 2]
    exact add_le_add (le_refl _) (mul_le_mul_of_nonneg_left (hcount m hm) (by norm_num))
  rw [← windowMean_A 3 m liouville x R (by linarith)]
  refine (power_mean_window hR₂ hRx hlog (A 3 m liouville)
    (fun n => (local_bounds liouville_oneBounded hs n).1)
    (show 1 ≤ (2 ^ 3 : ℕ) by decide) hpower').trans_eq ?_
  have hexp : (((2 ^ 3 : ℕ) : ℝ)⁻¹) = (1 / 8 : ℝ) := by norm_num
  rw [hexp, ← mul_div_assoc, Real.div_rpow (by positivity) hm'.le, Real.rpow_neg hm'.le]
  ring

theorem window_test : LogTripleSpec.windowTestStatement := by
  intro h
  obtain ⟨K, _, hK⟩ := limsup_bound h
  have hu (m : ℕ) : 0 ≤ u 3 m liouville ∧ u 3 m liouville ≤ limsup (Q 3 m liouville) atTop := by
    have ht := eventually_Q_bounds (m := m) liouville_oneBounded (by decide : 0 < (3 : ℕ))
    have hbot : IsBoundedUnder (· ≥ ·) atTop (Q 3 m liouville) :=
      ⟨0, ht.mono fun _ => And.left⟩
    have htop : IsBoundedUnder (· ≤ ·) atTop (Q 3 m liouville) :=
      ⟨2, ht.mono fun _ => And.right⟩
    exact ⟨le_liminf_of_le htop.isCoboundedUnder_ge (ht.mono fun _ => And.left),
      liminf_le_limsup htop hbot⟩
  have hlim : Tendsto (fun m : ℕ => K * (m : ℝ) ^ (-(1 / 8 : ℝ))) atTop (𝓝 0) := by
    have hpow := (tendsto_rpow_neg_atTop (show 0 < (1 / 8 : ℝ) by positivity)).comp
      tendsto_natCast_atTop_atTop
    simpa [Function.comp_def] using hpow.const_mul K
  have hzero : Tendsto (fun m : ℕ => u 3 m liouville) atTop (𝓝 0) := by
    apply squeeze_zero' (Eventually.of_forall fun m => (hu m).1) _ hlim
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with m hm
    exact (hu m).2.trans (hK m hm)
  exact hzero.liminf_eq

theorem mixed_three_point : LogTripleSpec.mixedThreePointStatement := by
  intro h h₁ h₂ hh₁ hh₂ f g hf hg hmf hmg
  exact AffineThreePoint.mixedThreePoint h₁ h₂ hh₁ hh₂ f g hf hg hmf hmg (window_test h)

theorem three_point : LogTripleSpec.threePointStatement := by
  intro h h₁ h₂ hh₁ hh₂
  exact AffineThreePoint.threePoint h₁ h₂ hh₁ hh₂ (window_test h)

end ShiftLimits.LogTriple
