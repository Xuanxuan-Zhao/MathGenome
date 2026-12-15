import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.LongStability
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.LongIntegral
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Gstable
import Batteries.Tactic.OpenPrivate

namespace OrdinaryV89.LongStability

open Set Filter LocalUniformity
open GstableSpec GhalSpec CommonIntegralSpec LongConvolutionSpec MaxKernelSpec
open PerronSpec (positivePower)

open private multiplier continuous_multiplier ratio_bound integrate_maximum contour_difference
  phase norm_positivePower norm_normalization
  from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Gstable
open private large_scales summable_rough
  from MathGenome.Internal.LocalUniformity.LocalUniformity2026.CommonIntegral
open private abscissa_gt vertical_im vertical_re norm_difference_le
  from MathGenome.Internal.LocalUniformity.LocalUniformity2026.MaxKernel

set_option maxHeartbeats 600000 in
/-- The two endpoints use the same frequency. The shared contour
bound is supplied by the ordinary prime estimates at the width of Part VI. -/
theorem stability : LongStabilitySpec.stabilityStatement := by
  have hΔ : 0 < delta0 := by norm_num [delta0, OrdinaryV89.rho0]
  have hΔ' : delta0 ≤ WidthSpec.delta := by
    norm_num [delta0, OrdinaryV89.rho0, WidthSpec.delta]
  obtain ⟨Cs, Xs, hCs, _, Hs⟩ := LongIntegral.sharedUpper
  obtain ⟨Cc, Xc, hCc, _, Hc⟩ :=
    LocalUniformity.CommonIntegral.common_integral delta0 hΔ hΔ'
  obtain ⟨_, Y, _, _, HS⟩ := LocalUniformity.LongConvolution.smoothAbsolute
  obtain ⟨Xb, Hb⟩ := eventually_atTop.mp (large_scales (Y := Y) hΔ (show (0 : ℝ) < 1 by norm_num))
  obtain ⟨Xi, Hi⟩ := eventually_atTop.mp
    (Real.tendsto_log_atTop.eventually_ge_atTop (max 2 (Real.exp 1)))
  obtain ⟨Ci, hCi, interior⟩ := LocalUniformity.MaxKernel.interior
  obtain ⟨Cb, hCb, boundary⟩ := LocalUniformity.MaxKernel.boundary
  let cutoffExponent := 6 / WidthSpec.rho0 delta0
  have exponentGeOne : 1 ≤ cutoffExponent := by
    norm_num [cutoffExponent, WidthSpec.rho0, delta0, OrdinaryV89.rho0, min_def]
  have exponentNonneg : 0 ≤ cutoffExponent := zero_le_one.trans exponentGeOne
  let D := Ci + Cb
  let M := 1 + Real.exp 1 + Real.exp 2 + Real.exp 3
  let K := 2 * D + 8 + 16 * M
  have hD : 0 < D := by dsimp [D]; positivity
  have hM : 0 < M := by dsimp [M]; positivity
  let X₀ := max 2 (max Xs (max Xc (max Xb Xi)))
  refine ⟨2 * Cs * K + 8 * cutoffExponent * Cc, X₀, by dsimp [K]; positivity, le_max_left _ _, ?_⟩
  intro X hX f hf hm h1 β hβ w hw hw'
  let L := Real.log X
  let y := splitPoint delta0 X w
  let η := shiftLimit y
  let T := truncationHeight X
  let ρ := scale L w
  let r := ρ ^ (1 / 4 : ℝ)
  let V := multiplier L w β
  let z := X / w
  have hX₂ : 2 ≤ X := (le_max_left _ _).trans hX
  have hX₀ : 0 < X := by linarith
  have hXX := hX
  simp only [X₀, max_le_iff] at hXX
  rcases hXX with ⟨_, hXXs, hXXc, hXXb, hXXi⟩
  have hL : 2 ≤ L := (le_max_left _ _).trans (Hi X hXXi)
  have hL₀ : 0 < L := by linarith
  have hlogL : 1 ≤ Real.log L := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1)
      ((le_max_right _ _).trans (Hi X hXXi))
  have hlog3L : Real.log L ≤ Real.log (3 * L) :=
    Real.log_le_log hL₀ (by linarith)
  have hw₀ : 0 < w := zero_lt_one.trans_le hw
  have hz₀ : 0 < z := by dsimp [z]; positivity
  have hwA : Admissible L w := ⟨hw, by simpa only [Real.rpow_def_of_pos hX₀, L, div_eq_mul_inv, one_mul] using hw'⟩
  obtain ⟨_, hscales⟩ := Hb X hXXb
  obtain ⟨hyY, hylog, _, _, _, _, _, hT, _, _, _, hη, hη', _⟩ :=
    hscales w X hw hw' (Or.inl rfl)
  have hwlog₀ : 0 ≤ Real.log w := Real.log_nonneg hw
  have hwlog : Real.log w ≤ L / 3 := by
    simpa only [Real.log_exp] using Real.log_le_log hw₀ hwA.2
  have hηw : η * Real.log w ≤ 1 := by
    dsimp [η, shiftLimit]
    rw [one_div_mul_eq_div, div_le_one (by linarith : 0 < Real.log y)]
    exact Real.log_le_log hw₀ (le_max_left _ _)
  have hρ₀ : 0 < ρ := by
    dsimp [ρ, scale]
    exact div_pos (by linarith) hL₀
  have hρ₁ : 1 ≤ L * ρ := by
    dsimp [ρ, scale]
    rw [mul_div_cancel₀ _ hL₀.ne']
    linarith
  have hρ₄ : ρ ≤ 4 := by
    dsimp [ρ, scale]
    rw [div_le_iff₀ hL₀]
    linarith [Real.log_le_sub_one_of_pos (show 0 < 3 * L by positivity)]
  have hr₀ : 0 < r := Real.rpow_pos_of_pos hρ₀ _
  have ⟨hr, hρr⟩ : 1 ≤ L * r ∧ ρ ≤ 4 * r := by
    by_cases hρ : ρ ≤ 1
    · have hh : ρ ≤ r := by
        conv_lhs => rw [← Real.rpow_one ρ]
        exact Real.rpow_le_rpow_of_exponent_ge hρ₀ hρ (by norm_num)
      exact ⟨hρ₁.trans (mul_le_mul_of_nonneg_left hh hL₀.le), by linarith⟩
    · have hh : 1 ≤ r := Real.one_le_rpow (le_of_not_ge hρ) (by norm_num)
      exact ⟨(by linarith : (1 : ℝ) ≤ L).trans (by simpa using mul_le_mul_of_nonneg_left hh hL₀.le),
        by linarith⟩
  have hlogwr : Real.log w ≤ 4 * (L * r) := by
    have hh := mul_le_mul_of_nonneg_left hρr hL₀.le
    have hh' : L * ρ = Real.log w + Real.log (3 * L) := by
      dsimp [ρ, scale]; field_simp
    rw [hh'] at hh
    linarith
  -- Both choices of the maximum defining y give a small normalized Perron error.
  have hyr : Real.log y / L ≤ (4 * cutoffExponent) * r := by
    have hρL : ρ * L = Real.log w + Real.log (3 * L) := by
      dsimp [ρ, scale]; field_simp
    have hy' : Real.log y ≤ cutoffExponent * (ρ * L) := by
      dsimp [y, splitPoint]
      rw [hρL]
      rcases le_total w (L ^ cutoffExponent) with hh | hh
      · rw [max_eq_right hh, Real.log_rpow hL₀]
        gcongr
        linarith
      · rw [max_eq_left hh]
        calc
          Real.log w ≤ cutoffExponent * Real.log w :=
            le_mul_of_one_le_left hwlog₀ exponentGeOne
          _ ≤ cutoffExponent * (Real.log w + Real.log (3 * L)) := by gcongr; linarith
    apply (div_le_iff₀ hL₀).mpr
    calc
      Real.log y ≤ cutoffExponent * (ρ * L) := hy'
      _ = cutoffExponent * ρ * L := by ring
      _ ≤ cutoffExponent * (4 * r) * L :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hρr exponentNonneg) hL₀.le
      _ = 4 * cutoffExponent * r * L := by ring
  have hCD : Cb ≤ D := by change Cb ≤ Ci + Cb; linarith
  have hID : Ci ≤ D := by change Ci ≤ Ci + Cb; linarith
  have hC : 1 < integrationLine X := abscissa_gt hL₀
  have hpos : 0 < integrationLine X - 2 * η := by linarith
  have hS : LSeriesSummable (smoothPart f y) ((integrationLine X - 2 * η : ℝ) : ℂ) :=
    (HS y hyY f hf _ (by rw [Complex.ofReal_re]; linarith)).1.of_norm
  have hR : LSeriesSummable (roughPart f y) (integrationLine X : ℂ) :=
    summable_rough f hf y _ (by simpa)
  have hT₀ : 0 ≤ T := zero_le_one.trans hT
  -- Use the Euler estimate at u = 0 and its Poisson extension for u > 0.
  have Hpoint (α u : ℝ) (ha : α ∈ Icc 0 η) (hu : u ∈ Icc 0 η) (t : ℝ) :
      let s := vertical (abscissa L + u) t
      Real.exp (-L * α) * ‖EulerSpec.dirichletSeries f s * V ((α, u), t) / s‖ ≤
        K * (L * r) * Real.exp (-(L / 2) * α) := by
    let s := vertical (abscissa L + u) t
    have HI (ht : |t| ≤ L / 2) : ‖difference f L w β u t‖ ≤ D * (L * r + u) := by
      rcases hu.1.eq_or_lt with h | h
      · rw [← h, add_zero]
        calc
          _ ≤ Cb * L * r := boundary f L w β t hf hm h1 hL hwA hβ (by linarith)
          _ = Cb * (L * r) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right hCD (zero_le_one.trans hr)
      · exact (interior f L w β u t hf hm h1 hL hwA hβ h ht).trans
          (mul_le_mul_of_nonneg_right hID (by linarith [hu.1]))
    have HE (ht : L / 2 < |t|) : ‖difference f L w β u t / s‖ ≤ 8 := by
      have hs : |t| ≤ ‖s‖ := by simpa [s, vertical_im] using Complex.abs_im_le_norm s
      rw [norm_div, div_le_iff₀ (by linarith : 0 < ‖s‖)]
      exact (norm_difference_le hf hL hw hu.1).trans (by linarith)
    have hb := ratio_bound hL hwA hη' ha hu hηw hr hf hD (by norm_num : (0 : ℝ) < 8) HI HE
    have hB : (1 / L + u)⁻¹ ≤ L := by
      have hh := inv_anti₀ (show 0 < 1 / L by positivity)
        (le_add_of_nonneg_right hu.1)
      simpa only [one_div, inv_inv] using hh
    -- Half the exponential damping absorbs the factor linear in α.
    let a := L / 2 * α
    have ha₀ : 0 ≤ a := mul_nonneg (by positivity) ha.1
    have he₀ : 1 ≤ Real.exp a := Real.one_le_exp_iff.mpr ha₀
    have he₁ : α * (1 / L + u)⁻¹ + 2 ≤ 2 * Real.exp a := by
      have hh := mul_le_mul_of_nonneg_left hB ha.1
      have h := Real.add_one_le_exp a
      dsimp [a] at h
      linarith
    have herr : (2 * M) * (α * (1 / L + u)⁻¹ + 2) * Real.log w ≤
        (16 * M) * (L * r) * Real.exp a := by
      calc
        _ ≤ (2 * M) * (2 * Real.exp a) * (4 * (L * r)) := by gcongr
        _ = _ := by ring
    have hbase : (2 * D + 8) * (L * r) ≤ (2 * D + 8) * (L * r) * Real.exp a :=
      le_mul_of_one_le_right (by positivity) he₀
    have hsum : ‖EulerSpec.dirichletSeries f s * V ((α, u), t) / s‖ ≤ K * (L * r) * Real.exp a := by
      exact hb.trans (by dsimp [K]; linarith only [hbase, herr])
    calc
      _ ≤ Real.exp (-L * α) * (K * (L * r) * Real.exp a) :=
        mul_le_mul_of_nonneg_left hsum (Real.exp_pos _).le
      _ = _ := by
        rw [mul_left_comm, ← Real.exp_add]
        congr 2
        dsimp [a]
        ring
  have huv := Hs X w hXXs hw hw' f hf hm h1 V (continuous_multiplier _ _ _).continuousOn
  have hint := integrate_maximum hf hX₀ (rfl : L = Real.log X) hL
    hη.le hη' hT₀ (by dsimp [K]; positivity) hr₀.le (fun α u ha hu t _ => Hpoint α u ha hu t)
  have hbound : ‖multiplierIntegral f X y V‖ ≤ Cs * (2 * K * r * Real.log L) :=
    huv.trans (mul_le_mul_of_nonneg_left hint hCs.le)
  -- Normalization at β turns subtraction of the two contours into the multiplier V.
  have hdif := contour_difference hX₀ hw₀ hη.le hT₀ hS hR hpos (β := β)
  have hctr : ‖positivePower X (vertical (-1) (-β)) * verticalIntegral f X y X -
      positivePower z (vertical (-1) (-β)) * verticalIntegral f X y z‖ ≤
      Cs * (2 * K * r * Real.log L) := by
    have hphase : ‖phase X β‖ = 1 := by
      unfold phase
      rw [norm_positivePower, vertical_re, mul_zero, Real.exp_zero]
    calc
      _ = ‖phase X β * multiplierIntegral f X y V‖ := congrArg norm hdif
      _ = ‖multiplierIntegral f X y V‖ := by rw [norm_mul, hphase, one_mul]
      _ ≤ _ := hbound
  have herror (v : ℝ) (hv : 0 < v) (hv' : v = X ∨ v = X / w) :
      ‖normalizedSum f v β - positivePower v (vertical (-1) (-β)) * verticalIntegral f X y v‖
        ≤ Cc * (Real.log y / L) := by
    unfold normalizedSum
    rw [← mul_sub, norm_mul, norm_normalization hv]
    calc
      _ ≤ v⁻¹ * (Cc * (v * Real.log y / L)) :=
        mul_le_mul_of_nonneg_left (Hc X w hXXc hw hw' f hf hm h1 v hv').1 (inv_nonneg.mpr hv.le)
      _ = _ := by
        calc
          _ = (v⁻¹ * v) * (Cc * (Real.log y / L)) := by ring
          _ = _ := by rw [inv_mul_cancel₀ hv.ne', one_mul]
  let A := positivePower X (vertical (-1) (-β)) * verticalIntegral f X y X
  let B := positivePower z (vertical (-1) (-β)) * verticalIntegral f X y z
  change ‖normalizedSum f X β - normalizedSum f z β‖ ≤ _
  rw [show normalizedSum f X β - normalizedSum f z β =
    (normalizedSum f X β - A) + (A - B) - (normalizedSum f z β - B) by ring]
  have hb := ((norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans
    (add_le_add (add_le_add (herror X hX₀ (Or.inl rfl)) hctr) (herror z hz₀ (Or.inr rfl)))
  refine hb.trans ?_
  change _ ≤ (2 * Cs * K + 8 * cutoffExponent * Cc) * r * Real.log L
  have hh := mul_le_mul_of_nonneg_left hyr hCc.le
  have hh' := mul_le_mul_of_nonneg_left hlogL (show 0 ≤ 4 * cutoffExponent * Cc * r by positivity)
  linarith only [hh, hh']

end OrdinaryV89.LongStability
