import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.ComponentsExample
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.ExactLimits
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.CentreRotation
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.Quotient
import Batteries.Tactic.OpenPrivate
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Measure.DiracProba

open Filter Finset MeasureTheory ProbabilityTheory
open scoped Topology

namespace ComplexShiftLimits.ComponentsExample

open ShiftSpec ResidueSpec ComponentsExampleSpec

noncomputable section

open private primeTerm sum_primesThrough centreAngle centreAngle_step cluster_of_angle_atTop
  primeMass primeMass_ge_one primeMass_succ mean_bounds inv_prime_le_mean
  exampleAngles exampleAngles_squareSummable exampleAngle_atTop example_principalAngle
  from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.CentreRotation

private def reciprocalSum (N : ℕ) : ℝ :=
  ∑ n ∈ range (N + 1), primeTerm (fun p => 1 / (p.val : ℝ)) n

private theorem reciprocalSum_eq (N : ℕ) :
    reciprocalSum N = ∑ p ∈ LocalUniformity.primesUpTo (N : ℝ), 1 / (p : ℝ) := by
  rw [reciprocalSum, LocalUniformity.primesUpTo, Nat.floor_natCast, sum_filter]
  symm
  refine sum_subset ?_ ?_
  · intro n hn
    simp only [mem_Icc, mem_range] at hn ⊢
    omega
  · intro n hn hnot
    have hz : n = 0 := by
      simp only [mem_Icc, mem_range] at hn hnot
      omega
    simp [hz]

private theorem reciprocalSum_le_mass (N : ℕ) : reciprocalSum N ≤ primeMass N := by
  rw [reciprocalSum, sum_range_succ, primeMass]
  have hb : primeTerm (fun p => 1 / (p.val : ℝ)) N ≤ 1 := by
    by_cases h : N.Prime
    · exact (by simpa [primeTerm, h] using
        (inv_prime_le_mean ⟨N, h⟩).trans (mean_bounds ⟨N, h⟩).2)
    · simp [primeTerm, h]
  refine (add_le_add (sum_le_sum fun n _ => ?_) hb).trans_eq (add_comm _ _)
  by_cases h : n.Prime
  · simpa [primeTerm, h] using inv_prime_le_mean ⟨n, h⟩
  · simp [primeTerm, h]

private theorem mass_le_reciprocalSum (N : ℕ) : primeMass N ≤ reciprocalSum N + 2 := by
  have hstep (n : ℕ) :
      primeTerm ResidueSpec.valuationMean n - primeTerm (fun p => 1 / (p.val : ℝ)) n ≤
        ((n - 1 : ℕ) : ℝ)⁻¹ - (n : ℝ)⁻¹ + (if n = 1 then 1 else 0) := by
    by_cases h : n.Prime
    · have hn1 : 1 ≤ n := h.two_le.trans' (by decide)
      have hn : n ≠ 1 := by have := h.two_le; omega
      simp [primeTerm, h, ResidueSpec.valuationMean, Nat.cast_sub hn1, one_div, hn]
    · simp only [primeTerm, dite_eq_right h, sub_self]
      rcases n with _ | (_ | n)
      · simp
      · simp
      · have hn : n.succ.succ ≠ 1 := by omega
        simp only [Nat.add_one_sub_one, ite_eq_right hn, add_zero]
        apply sub_nonneg.mpr
        exact inv_anti₀ (by positivity : (0 : ℝ) < (n.succ : ℝ))
          (by exact_mod_cast Nat.le_succ n.succ)
  have hs := sum_le_sum (s := range (N + 1)) fun n _ => hstep n
  rw [sum_sub_distrib, sum_add_distrib, sum_sub_distrib] at hs
  have hshift : ∑ n ∈ range (N + 1), ((n - 1 : ℕ) : ℝ)⁻¹ =
      ∑ n ∈ range N, (n : ℝ)⁻¹ := by
    rw [sum_range_succ']
    simp
  rw [hshift, sum_range_succ (f := fun n => (n : ℝ)⁻¹)] at hs
  simp only [sum_ite_eq', mem_range] at hs
  have hi : (if 1 < N + 1 then (1 : ℝ) else 0) ≤ 1 := by split <;> norm_num
  have hm : primeMass (N + 1) = 1 + ∑ n ∈ range (N + 1), primeTerm ResidueSpec.valuationMean n := rfl
  rw [primeMass_succ] at hm
  have ht : 0 ≤ primeTerm ResidueSpec.valuationMean N := by
    by_cases h : N.Prime
    · simpa [primeTerm, h] using (mean_bounds ⟨N, h⟩).1
    · simp [primeTerm, h]
  unfold reciprocalSum
  linarith [inv_nonneg.mpr (Nat.cast_nonneg N : (0 : ℝ) ≤ N)]

private theorem loglog_ge_one {n : ℕ} (hn : 17 ≤ n) :
    1 ≤ Real.log (Real.log (n : ℝ)) := by
  have hlog16 : Real.log 16 = 4 * Real.log 2 := by
    rw [show (16 : ℝ) = 2 ^ (4 : ℕ) by norm_num, Real.log_pow]
    norm_num
  have hh : Real.exp 1 ≤ Real.log (n : ℝ) := by
    have h : Real.log 16 ≤ Real.log (n : ℝ) :=
      Real.log_le_log (by norm_num : (0 : ℝ) < 16)
      (by exact_mod_cast (show 16 ≤ n by omega))
    linarith [Real.exp_one_lt_d9, Real.log_two_gt_d9]
  exact Real.le_log_iff_exp_le (Real.exp_pos 1 |>.trans_le hh) |>.2 hh

private theorem angles_bounds (p : Nat.Primes) : 0 ≤ angles p ∧ angles p ≤ 1 := by
  unfold angles
  split
  · have h := loglog_ge_one ‹_›
    exact ⟨by positivity, inv_le_one_of_one_le₀ h⟩
  · norm_num

private theorem background_atPrime (p : Nat.Primes) :
    background p.val = Circle.exp (angles p) := by
  unfold background ResidueSpec.phaseOfAngles
  rw [ShiftLimits.Phase.ofPrimeValues_apply_prime _ _ p.property, dite_eq_left p.property]
  rfl

private theorem background_angle (p : Nat.Primes) :
    ResidueSpec.principalAngle background p = angles p := by
  unfold ResidueSpec.principalAngle
  rw [background_atPrime]
  exact Circle.arg_exp (by linarith [(angles_bounds p).1, Real.pi_pos])
    ((angles_bounds p).2.trans (by linarith [Real.pi_gt_three]))

private theorem compare_angles :
    ∃ K : ℝ, 1 ≤ K ∧ (∀ p : Nat.Primes, angles p ≤ K * exampleAngles p) ∧
      ∀ p : Nat.Primes, 17 ≤ p.val → exampleAngles p ≤ K * angles p := by
  obtain ⟨c, C, hC, he⟩ := reciprocalMertens
  let D := |c| + C + 2
  let K := 1 + D
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hK : 1 ≤ K := by dsimp [K]; linarith
  have hcompare (p : Nat.Primes) (hp : 17 ≤ p.val) :
      angles p ≤ K * exampleAngles p ∧ exampleAngles p ≤ K * angles p := by
    let L := Real.log (Real.log (p.val : ℝ))
    have hL : 1 ≤ L := loglog_ge_one hp
    have hlog : 1 ≤ Real.log (p.val : ℝ) := by
      have h : Real.log 4 ≤ Real.log (p.val : ℝ) :=
        Real.log_le_log (by norm_num : (0 : ℝ) < 4)
        (by exact_mod_cast (show 4 ≤ p.val by omega))
      rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow] at h
      norm_num at h
      linarith [Real.log_two_gt_d9]
    have hh := he (p.val : ℝ) (by exact_mod_cast (show 3 ≤ p.val by omega))
    rw [← reciprocalSum_eq] at hh
    have herror : C / Real.log (p.val : ℝ) ≤ C := div_le_self hC hlog
    have hupper : primeMass p.val ≤ L + D := by
      have := (abs_le.mp hh).2
      dsimp [L, D]
      linarith [mass_le_reciprocalSum p.val, le_abs_self c]
    have hlower : L ≤ primeMass p.val + D := by
      have := (abs_le.mp hh).1
      dsimp [L, D]
      linarith [reciprocalSum_le_mass p.val, neg_le_abs c]
    have hmass := primeMass_ge_one p.val
    have hmpos : 0 < primeMass p.val := by linarith
    have hLpos : 0 < L := by linarith
    simp only [angles, ite_eq_left hp, exampleAngles]
    change L⁻¹ ≤ K * (primeMass p.val)⁻¹ ∧ (primeMass p.val)⁻¹ ≤ K * L⁻¹
    simp only [← one_div, ← mul_div_assoc, mul_one]
    constructor
    · apply (div_le_div_iff₀ hLpos hmpos).2
      dsimp [K]
      nlinarith [mul_nonneg hD (sub_nonneg.mpr hL)]
    · apply (div_le_div_iff₀ hmpos hLpos).2
      dsimp [K]
      nlinarith [mul_nonneg hD (sub_nonneg.mpr hmass)]
  refine ⟨K, hK, fun p => ?_, fun p hp => (hcompare p hp).2⟩
  by_cases hp : 17 ≤ p.val
  · exact (hcompare p hp).1
  · simp only [angles, ite_eq_right hp]
    exact mul_nonneg (by linarith) (inv_nonneg.mpr ((by norm_num : (0 : ℝ) ≤ 1).trans (primeMass_ge_one _)))

theorem squareSummability : squareSummabilityStatement := by
  obtain ⟨K, hK, h, _⟩ := compare_angles
  have hs : Summable (fun p : Nat.Primes => K ^ 2 * (exampleAngles p ^ 2 / (p.val : ℝ))) :=
    (show Summable (fun p : Nat.Primes => exampleAngles p ^ 2 / (p.val : ℝ)) from
      exampleAngles_squareSummable).mul_left _
  exact hs.of_nonneg_of_le (fun p => by positivity) (fun p => by
    rw [← mul_div_assoc, ← mul_pow]
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (angles_bounds p).1 (h p) 2) (by positivity))

theorem divergence : divergenceStatement := by
  obtain ⟨K, hK, _, h⟩ := compare_angles
  let E := ∑ p ∈ ResidueSpec.primesThrough 16, exampleAngles p * ResidueSpec.valuationMean p
  have hbound (N : ℕ) :
      centreAngle (ResidueSpec.phaseOfAngles exampleAngles) N ≤ K * angleSum N + E := by
    simp only [centreAngle, example_principalAngle, angleSum, mul_sum]
    have hnon (p : Nat.Primes) : 0 ≤ exampleAngles p * ResidueSpec.valuationMean p :=
      mul_nonneg (inv_nonneg.mpr ((by norm_num : (0 : ℝ) ≤ 1).trans (primeMass_ge_one _)))
        (mean_bounds p).1
    calc
      _ ≤ ∑ p ∈ ResidueSpec.primesThrough N,
          (K * (angles p * ResidueSpec.valuationMean p) +
            if p ∈ ResidueSpec.primesThrough 16 then exampleAngles p * ResidueSpec.valuationMean p else 0) := by
        apply sum_le_sum
        intro p _
        have hm : p ∈ ResidueSpec.primesThrough 16 ↔ p.val < 17 := by
          change (show {n : ℕ // Nat.Prime n} from p) ∈ (range 17).subtype Nat.Prime ↔ p.val < 17
          exact Finset.mem_subtype.trans mem_range
        by_cases hp : 17 ≤ p.val
        · rw [ite_eq_right (fun hh => (not_lt_of_ge hp) (hm.mp hh)), add_zero, ← mul_assoc]
          exact mul_le_mul_of_nonneg_right (h p hp) (mean_bounds p).1
        · rw [ite_eq_left (hm.mpr (Nat.lt_of_not_ge hp))]
          exact le_add_of_nonneg_left (mul_nonneg (by linarith)
            (mul_nonneg (angles_bounds p).1 (mean_bounds p).1))
      _ ≤ _ := by
        rw [sum_add_distrib, ← sum_filter]
        apply add_le_add_right
        exact sum_le_sum_of_subset_of_nonneg
          (fun p hp => (mem_filter.mp hp).2) (fun p _ _ => hnon p)
  have hpos : 0 < K := by linarith
  have hlow := (tendsto_atTop_add_const_right atTop (-E) exampleAngle_atTop).const_mul_atTop
    (inv_pos.mpr hpos)
  unfold divergenceStatement
  refine tendsto_atTop_mono (fun n => ?_) hlow
  change K⁻¹ * (centreAngle (ResidueSpec.phaseOfAngles exampleAngles) n + -E) ≤ angleSum n
  rw [← div_eq_inv_mul, div_le_iff₀ hpos]
  linarith [hbound n]

theorem centreCluster : centreClusterStatement := by
  have he (N : ℕ) : centreAngle background N = angleSum N := by
    simp only [centreAngle, angleSum, background_angle]
  have ht : Tendsto (centreAngle background) atTop atTop := by
    have h : Tendsto angleSum atTop atTop := divergence
    rw [show centreAngle background = angleSum from funext he]
    exact h
  apply Set.eq_univ_of_forall
  intro z
  change z ∈ cutoffClusterSet (fun N : Positive => Circle.exp (centreAngle background N))
  exact cluster_of_angle_atTop _ ht (centreAngle_step background) z


open ApproximationSpec PhaseModelSpec

open private twist_zero from MathGenome.Internal.ShiftLimits.ShiftLimits.Arithmetic.PowerSubgroup

private theorem admissible_background : AdmissiblePhase background := by
  have h : ResidueSpec.SquareSummablePrimeWeights angles := squareSummability
  change Summable (fun p : Nat.Primes => ResidueSpec.principalAngle background p ^ 2 / (p.val : ℝ))
  simpa only [background_angle] using
    (show Summable (fun p : Nat.Primes => angles p ^ 2 / (p.val : ℝ)) from h)

private theorem character_star : characterStar trivialCharacter = 1 :=
  ShiftLimits.Phase.characterStar_of_conductor_one _ trivialCharacter.primitive

private theorem exact_twisted :
    IsExactPretence (exampleFunction ^ ((1 : Positive) : ℕ)) trivialCharacter background 1 := by
  refine ⟨admissible_background, ?_⟩
  simp [exampleFunction, character_star]

private theorem exact_background :
    IsExactPretence (background ^ ((1 : Positive) : ℕ)) trivialCharacter background 0 := by
  refine ⟨admissible_background, ?_⟩
  simp [character_star, twist_zero]

private theorem exact_powers_of_one {f : Phase} {t : ℝ}
    (hf : IsExactPretence (f ^ ((1 : Positive) : ℕ)) trivialCharacter background t) :
    ApproximationSpec.exactPowers f = (AddSubgroup.zmultiples (((1 : Positive) : ℕ) : ℤ) : Set ℤ) := by
  obtain ⟨H, hH⟩ := ApproximationAlgebra.exactPowersSubgroup f
  have h₁ : (1 : ℤ) ∈ H := by
    change (1 : ℤ) ∈ (H : Set ℤ)
    rw [hH]
    exact ⟨trivialCharacter, background, t, by simpa using hf⟩
  rw [← hH]
  have e : AddSubgroup.zmultiples (1 : ℤ) ≤ H :=
    AddSubgroup.zmultiples_le.mpr h₁
  rw [Int.zmultiples_one] at e
  change (H : Set ℤ) = (AddSubgroup.zmultiples (1 : ℤ) : Set ℤ)
  rw [Int.zmultiples_one, top_le_iff.mp e]

private theorem fixed_centre_zero (N : Positive) :
    PhaseModelSpec.fixedPhaseCentre background 0 N = ResidueSpec.centreRotation background N := by
  simp [PhaseModelSpec.fixedPhaseCentre, twist_zero]

private theorem twisted_centre_one :
    (1 : Circle) ∈ cutoffClusterSet (PhaseModelSpec.fixedPhaseCentre background 1) := by
  have h := twistedCentreCluster background admissible_background 1 one_ne_zero
  change cutoffClusterSet (PhaseModelSpec.fixedPhaseCentre background 1) = Set.univ at h
  rw [h]
  exact Set.mem_univ _

open ShiftLimits.ProcessSpec (iid)
open ShiftLimits.LiftingSpec (rootSection rootOfUnity uniformRoots)
open private liftMarkedPhase_as_sample selectMarkedRoots selectRoots
  measurable_selectMarkedRoots from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.ComplexAsMask

private theorem roots_one : uniformRoots (1 : Positive) = diracProba (1 : Circle) := by
  apply ProbabilityMeasure.toMeasure_injective
  change Measure.map (rootOfUnity (1 : Positive)) _ = Measure.dirac 1
  have hroot : rootOfUnity (1 : Positive) = fun _ => 1 := by
    funext j
    have hj : j.val = 0 := Nat.lt_one_iff.mp j.isLt
    simp [rootOfUnity, hj]
  change Measure.map (rootOfUnity (1 : Positive)) (uniformOn (Set.univ : Set (Fin ((1 : Positive) : ℕ)))) = _
  have hmass : (uniformOn (Set.univ : Set (Fin ((1 : Positive) : ℕ)))) Set.univ = 1 :=
    (isProbabilityMeasure_uniformOn (Set.toFinite (Set.univ : Set (Fin ((1 : Positive) : ℕ))))
      Set.univ_nonempty).measure_univ
  rw [hroot, Measure.map_const, hmass, one_smul]

private theorem root_one (z : Circle) : rootSection (1 : Positive) z = z := by
  simpa using ShiftLimits.rootSection_pow (1 : Positive) z

private theorem iid_one : (iid (diracProba (1 : Circle)) : Measure (Path Circle)) =
    Measure.dirac (fun _ : ℤ => (1 : Circle)) :=
  Measure.infinitePi_dirac _

private theorem lift_one (μ : MarkedLaw Circle) : PhaseModelSpec.liftMarkedPhase (1 : Positive) μ = μ := by
  apply ProbabilityMeasure.toMeasure_injective
  rw [liftMarkedPhase_as_sample, roots_one, iid_one, Measure.prod_dirac]
  let tag := fun p : MarkedPhaseSample => (p, fun _ : ℤ => (1 : Circle))
  have htag : Measurable tag := measurable_id.prodMk measurable_const
  have h : selectMarkedRoots (1 : Positive) ∘ tag = id := by
    funext p
    rcases p with ⟨z, u, w⟩
    change (z, u, fun h => rootSection 1 (w h) * 1) = (z, u, w)
    simp only [root_one, mul_one]
  change ((μ : Measure MarkedPhaseSample).map tag).map (selectMarkedRoots 1) = _
  rw [Measure.map_map (measurable_selectMarkedRoots 1) htag, h, Measure.map_id]

private theorem measurable_frozenPath (τ : Circle) : Measurable (frozenPath τ) :=
  Measurable.of_eval fun h =>
    ((measurable_pi_apply h).comp (measurableLocalFactorPath _ _)).mul measurable_const

private def fixedSample (t : ℝ) (η : Circle) (x : ProfiniteInt × ℝ) : MarkedPhaseSample :=
  (x.1, x.2, frozenPath (η * Circle.exp (t * Real.log x.2)) x.1)

private theorem measurable_fixedSample (t : ℝ) (η : Circle) : Measurable (fixedSample t η) := by
  refine measurable_fst.prodMk (measurable_snd.prodMk (Measurable.of_eval fun h => ?_))
  exact
    (((measurable_pi_apply h).comp (measurableLocalFactorPath _ _)).comp measurable_fst).mul
      (measurable_const.mul (Circle.exp.continuous.measurable.comp
        (measurable_const.mul (Real.measurable_log.comp measurable_snd))))

private theorem fixed_marked_eq (t : ℝ) (η : Circle) :
    PhaseModelSpec.phaseModelMarkedLaw (.fixed 1 trivialCharacter background t η) =
      samplingLaw.map (fixedSample t η) := by
  apply ProbabilityMeasure.toMeasure_injective
  rw [PhaseModelSpec.phaseModelMarkedLaw, lift_one]
  let F := fun u : ℝ => (u, PolynomialSpec.fixedPhasePath t η u)
  have hF : Measurable F := measurable_id.prodMk <|
    Measurable.of_eval fun _ =>
      measurable_const.mul (Circle.exp.continuous.measurable.comp
        (measurable_const.mul Real.measurable_log))
  let power := fun x : ProfiniteInt × ((ℝ × Path Circle) × Path Circle) =>
    (x.1, x.2.1.1, PhaseModelSpec.poweredPhaseWord trivialCharacter background x.1 x.2.1.2 x.2.2)
  have hpower : Measurable power := measurablePoweredPhaseSample _ _
  let embed := fun u : ℝ => (F u, fun _ : ℤ => (1 : Circle))
  have hembed : Measurable embed := hF.prodMk measurable_const
  change (residueHaar.prod
    ((PolynomialSpec.fixedPhasePositionLaw t η : Measure (ℝ × Path Circle)).prod
      (iid (diracProba (1 : Circle)) : Measure (Path Circle)))).map power =
    (samplingLaw.map (fixedSample t η) : Measure _)
  rw [iid_one, Measure.prod_dirac, ProbabilityMeasure.toMeasure_map _]
  have hpos : (PolynomialSpec.fixedPhasePositionLaw t η : Measure (ℝ × Path Circle)) =
      (PolynomialSpec.unitIntervalUniform : Measure ℝ).map F :=
    ProbabilityMeasure.toMeasure_map _
  let addNoise := fun y : ℝ × Path Circle => (y, fun _ : ℤ => (1 : Circle))
  have hNoise : Measurable addNoise := measurable_id.prodMk measurable_const
  rw [hpos, Measure.map_map hNoise hF]
  change (residueHaar.prod ((PolynomialSpec.unitIntervalUniform : Measure ℝ).map embed)).map power = _
  have hp := Measure.map_prod_map residueHaar (PolynomialSpec.unitIntervalUniform : Measure ℝ)
    (measurable_id : Measurable (id : ProfiniteInt → ProfiniteInt)) hembed
  rw [Measure.map_id] at hp
  rw [hp, Measure.map_map hpower (measurable_id.prodMap hembed)]
  congr 1
  funext x
  change (x.1, x.2, fun h => ResidueSpec.localFactorPath trivialCharacter background x.1 h *
    (η * Circle.exp (t * Real.log x.2)) * (1 : Circle)) =
    (x.1, x.2, fun h => ResidueSpec.localFactorPath trivialCharacter background x.1 h *
      (η * Circle.exp (t * Real.log x.2)))
  simp only [mul_one]

private theorem fixedSample_one : fixedSample 1 1 = twistedSample := by
  funext x
  unfold fixedSample twistedSample
  rw [one_mul, one_mul]

theorem centreOneLimit : centreOneLimitStatement := by
  obtain ⟨N, hN, hη⟩ := twisted_centre_one
  refine ⟨N, hη, ?_⟩
  have h := ExactLimits.markedLimit exampleFunction 1 trivialCharacter background 1
    (exact_powers_of_one exact_twisted) exact_twisted N 1 hN hη
  rw [fixed_marked_eq, fixedSample_one] at h
  exact h

private theorem frozen_eq (τ : Circle) :
    PhaseModelSpec.phaseModelLaw (.fixed 1 trivialCharacter background 0 τ) = frozenLaw τ := by
  apply ProbabilityMeasure.toMeasure_injective
  rw [PhaseModelSpec.phaseModelLaw, fixed_marked_eq,
    ProbabilityMeasure.toMeasure_map _,
    ProbabilityMeasure.toMeasure_map _,
    Measure.map_map measurable_snd.snd (measurable_fixedSample _ _)]
  change _ = Measure.map (frozenPath τ) residueHaar
  have hh : (fun x : MarkedPhaseSample => x.2.2) ∘ fixedSample 0 τ = frozenPath τ ∘ Prod.fst := by
    funext x
    simp [fixedSample, Circle.exp_zero]
  rw [hh, ← Measure.map_map (measurable_frozenPath _) measurable_fst]
  change ((residueHaar.prod (PolynomialSpec.unitIntervalUniform : Measure ℝ)).map Prod.fst).map _ = _
  rw [Measure.map_fst_prod, measure_univ, one_smul]

private theorem frozen_shift (τ : Circle) :
    Function.Semiconj (frozenPath τ) (ResidueSpec.translate 1) shift := by
  intro z
  funext h
  change ResidueSpec.localFactor trivialCharacter background (ResidueSpec.translate h (ResidueSpec.translate 1 z)) * τ =
    ResidueSpec.localFactor trivialCharacter background (ResidueSpec.translate (h + 1) z) * τ
  have he : ResidueSpec.translate h (ResidueSpec.translate 1 z) = ResidueSpec.translate (h + 1) z := by
    simp [ResidueSpec.translate, ResidueSpec.diagonal, add_comm, add_left_comm]
  rw [he]

private theorem residue_ergodic : Ergodic (ResidueSpec.translate 1) residueHaar :=
  ResidueHaar.translationOneErgodic

private theorem frozen_ergodic (τ : Circle) : Ergodic shift (frozenLaw τ : Measure (Path Circle)) := by
  have h : MeasurePreserving (frozenPath τ) residueHaar (frozenLaw τ : Measure (Path Circle)) :=
    ⟨measurable_frozenPath _, rfl⟩
  exact h.ergodic_of_ergodic_semiconj residue_ergodic ShiftLimits.measurable_shift (frozen_shift τ)

open private translatePreserving from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.LocalSeries

private theorem centred_zero : ResidueSpec.centredSeries 0 =ᵐ[residueHaar] fun _ => 0 := by
  have hlim : TendstoInMeasure residueHaar (ResidueSpec.centredPrimeSum 0) atTop (fun _ => 0) := by
    intro ε hε
    simp [ResidueSpec.centredPrimeSum, hε.not_ge]
  exact tendstoInMeasure_ae_unique
    (centredSeriesLimit 0 ⟨_, measurable_const, hlim⟩) hlim

set_option backward.isDefEq.respectTransparency false in
private theorem localCharacter_trivial (z : ProfiniteInt) : ResidueSpec.localCharacter trivialCharacter z = 1 := by
  have he : ResidueSpec.residue (trivialCharacter.level : ℕ) (ResidueSpec.stripConductor trivialCharacter z) = 1 := by
    change (ResidueSpec.residue 1 (ResidueSpec.stripConductor trivialCharacter z) : ZMod 1) = 1
    exact Subsingleton.elim _ _
  have hu := he ▸ (show IsUnit (1 : ZMod (trivialCharacter.level : ℕ)) from isUnit_one)
  unfold ResidueSpec.localCharacter
  dsimp only
  rw [dite_eq_left hu]
  apply Subtype.ext
  change trivialCharacter.character _ = 1
  rw [he, map_one]

private theorem localPath_one : ∀ᵐ z ∂residueHaar, ∀ h, ResidueSpec.localFactorPath trivialCharacter 1 z h = 1 := by
  have hang : ResidueSpec.principalAngle (1 : Phase) = 0 := by
    funext p
    simp [ResidueSpec.principalAngle]
  have hlim (h : ℤ) : ∀ᵐ z ∂residueHaar, ResidueSpec.centredSeries 0 (ResidueSpec.translate h z) = 0 :=
    (translatePreserving h).quasiMeasurePreserving.ae centred_zero
  filter_upwards [ae_all_iff.mpr hlim] with z hz h
  simp [ResidueSpec.localFactorPath, ResidueSpec.localFactor, hang, hz, localCharacter_trivial]

private theorem constant_poly (z : Circle) : TopCoordinatesSpec.IsPhasePolynomial 0 (fun _ => z) := by
  funext h
  change z / z = 1
  exact div_self' z

private theorem not_constant (τ : Circle) :
    ∀ᵐ z ∂residueHaar, ¬ ∃ v : Circle, frozenPath τ z = fun _ => v := by
  let A : Set ProfiniteInt := {z | ∀ h : ℤ, frozenPath τ z h = frozenPath τ z 0}
  have hA : MeasurableSet A := by
    have hAeq : A = ⋂ h : ℤ, {z | frozenPath τ z h = frozenPath τ z 0} := by
      ext z
      simp [A]
    rw [hAeq]
    exact MeasurableSet.iInter fun h => measurableSet_eq_fun
      ((measurable_pi_apply h).comp (measurable_frozenPath τ))
      ((measurable_pi_apply 0).comp (measurable_frozenPath τ))
  have hinv : ResidueSpec.translate 1 ⁻¹' A = A := by
    ext z
    change (∀ h : ℤ, frozenPath τ (ResidueSpec.translate 1 z) h = frozenPath τ (ResidueSpec.translate 1 z) 0) ↔
      ∀ h : ℤ, frozenPath τ z h = frozenPath τ z 0
    rw [frozen_shift τ z]
    change (∀ h : ℤ, frozenPath τ z (h + 1) = frozenPath τ z (0 + 1)) ↔ _
    constructor
    · intro hh h
      simpa using (hh (h - 1)).trans (hh (-1)).symm
    · intro hh h
      exact (hh _).trans (hh _).symm
  rcases residue_ergodic.toPreErgodic.ae_mem_or_ae_notMem hA.nullMeasurableSet
    (Filter.EventuallyEq.of_eq hinv) with hall | hnone
  · exfalso
    have hP : ∀ᵐ z ∂residueHaar,
        TopCoordinatesSpec.IsPhasePolynomial 0 (fun _ => τ) ∧
        TopCoordinatesSpec.IsPhasePolynomial 0 (fun _ => frozenPath τ z 0) :=
      ae_of_all _ fun z => ⟨constant_poly _, constant_poly _⟩
    have hsignal : ∀ᵐ z ∂residueHaar, ∀ h : ℤ,
        ResidueSpec.translate h z ∈ RadialSpec.radialLiveSet ∅ →
          ResidueSpec.localFactorPath trivialCharacter background z h * τ =
            ResidueSpec.localFactorPath trivialCharacter 1 z h * frozenPath τ z 0 := by
      filter_upwards [hall, localPath_one] with z hz h1 h _
      change frozenPath τ z h = _
      rw [h1 h, one_mul]
      exact hz h
    have hgood : AdmissiblePhase (1 : Phase) := by
      simp [ResidueSpec.AdmissiblePhase, ResidueSpec.SquareSummablePrimeWeights, ResidueSpec.principalAngle]
    have hc := ComplexShiftLimits.localComparison residueHaar (ResidueSpec.translate 1) id id ∅
      trivialCharacter trivialCharacter background 1 0 (fun _ _ => τ)
      (fun z _ => frozenPath τ z 0) residue_ergodic.toMeasurePreserving
      measurable_id.aemeasurable measurable_id.aemeasurable (ae_of_all _ fun _ => rfl)
      (ae_of_all _ fun _ => rfl) (hasSum_fintype _).summable admissible_background hgood
      hP (ae_of_all _ fun _ _ => rfl) hsignal
    obtain ⟨z, _, he, _⟩ := hc.exists
    let p : Nat.Primes := ⟨17, by decide⟩
    have hp := congrArg Prod.snd (he p (by simp))
    change LocalPairsSpec.localPhaseMultiplier trivialCharacter background p =
      LocalPairsSpec.localPhaseMultiplier trivialCharacter 1 p at hp
    have hlevel : (trivialCharacter.level : ℕ) = 1 := rfl
    simp [LocalPairsSpec.localPhaseMultiplier, hlevel] at hp
    have hzero : angles p = 0 := by
      rw [← background_angle, ResidueSpec.principalAngle, hp]
      simp
    have hpos : 0 < angles p := by
      rw [angles, ite_eq_left (show 17 ≤ p.val by decide)]
      exact inv_pos.mpr (zero_lt_one.trans_le (loglog_ge_one (n := p.val) (by decide)))
    exact hpos.ne' hzero
  · filter_upwards [hnone] with z hz
    rintro ⟨v, hv⟩
    exact hz (fun h => by rw [hv])

theorem frozenComponents : frozenComponentsStatement := by
  intro τ
  refine ⟨?_, frozen_ergodic τ, not_constant τ⟩
  rw [(ExactLimits.limitSet background 1 trivialCharacter background 0 (exact_powers_of_one exact_background)
    exact_background).1]
  refine ⟨τ, ?_, frozen_eq τ⟩
  have he : PhaseModelSpec.fixedPhaseCentre background 0 =
      (fun N : Positive => ResidueSpec.centreRotation background N) := funext fixed_centre_zero
  rw [he, centreCluster]
  exact Set.mem_univ _

open private forgetMarks from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.ExactLimits
open private probabilityMapComp from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.PoweredWord

private theorem continuous_complexPath : Continuous complexPath :=
  continuous_pi fun h => continuous_subtype_val.comp (continuous_apply h)

private theorem complexShiftLimit (a : Path Circle) (N : ℕ → Positive)
    (μ : ProcessLaw Circle) (h : IsShiftLimitAlong (fun _ => a) N μ) :
    IsShiftLimitAlong (fun _ => complexPath a) N (μ.map complexPath) := by
  have hm (n : Positive) :
      (empiricalLaw a n).map complexPath = empiricalLaw (complexPath a) n := by
    change ((uniformPrefix n).map (ShiftLimits.ProcessSpec.shiftedRow a)).map complexPath = _
    rw [probabilityMapComp _ (measurable_of_countable _) continuous_complexPath.measurable]
    rfl
  exact ⟨h.1, by
    simpa only [ShiftLimits.ProcessSpec.WeakConverges, hm] using
      ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ h.2 continuous_complexPath⟩

theorem complexRealizations : complexRealizationsStatement := by
  constructor
  · obtain ⟨N, hcentre, hmarked⟩ := centreOneLimit
    refine ⟨N, hcentre, ?_⟩
    have h := complexShiftLimit _ N _ (forgetMarks exampleFunction N _ hmarked)
    have hs : Measurable twistedSample := fixedSample_one ▸ measurable_fixedSample 1 1
    rw [probabilityMapComp _ measurable_snd.snd continuous_complexPath.measurable,
      probabilityMapComp _ hs (continuous_complexPath.measurable.comp measurable_snd.snd)] at h
    exact h
  · intro τ
    obtain ⟨N, hN, h⟩ := (frozenComponents τ).1
    exact ⟨N, complexShiftLimit _ N _ ⟨hN, h⟩⟩

open ComplexAsMaskSpec (radialLiftJoint)
open AbstractMaskSpec (MaskBackground)
open CosetTestSpec
open private comparison_one from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.FiniteCoset
open private sampleKernel from MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.AbstractMask
open private sampleKernel_apply from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.AbstractMask
open private measurable_radialLiftWord from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.ComplexAsMask

set_option maxHeartbeats 600000 in
private theorem ambiguity_one : CosetTestSpec.ambiguityOrder ∅ 0 trivialCharacter background = 1 := by
  classical
  let χ := trivialCharacter
  have hL : CosetTestSpec.comparisonModulus ∅ 0 χ χ = 1 := liveModulusEmpty ..
  have hR (a x) : CosetTestSpec.comparisonRatio ∅ 0 χ χ background background a x = 1 := by
    have he : LiveModulusSpec.liveModulusPrimes ∅ 0 (χ.level.lcm χ.level) = ∅ := by
      unfold LiveModulusSpec.liveModulusPrimes
      exact @Finset.filter_false_of_mem Nat.Primes (fun p => p ∈ (∅ : Set Nat.Primes))
        (fun p => Classical.propDecidable (p ∈ (∅ : Set Nat.Primes))) _ (fun {_} _ h => h)
    simp [CosetTestSpec.comparisonRatio, CosetTestSpec.comparisonCentre, he]
  have hsubset :
      CosetTestSpec.comparisonPhases ∅ 0 χ χ background background ⊆ ({1} : Set Circle) := by
    rintro z ⟨⟨a, P⟩, ⟨_, _, hP⟩, rfl⟩
    have hu : IsUnit (0 : ZMod (CosetTestSpec.comparisonModulus ∅ 0 χ χ : ℕ)) := by
      rw [hL]
      exact (isUnit_of_subsingleton _ : IsUnit (0 : ZMod 1))
    have hh := hP 0 (by simpa using hu)
    rw [Int.cast_zero] at hh
    exact Set.mem_singleton_iff.mpr (show P 0 = 1 from hh.trans (hR a 0))
  have hset : CosetTestSpec.comparisonPhases ∅ 0 χ χ background background = {1} :=
    hsubset.antisymm (Set.singleton_subset_iff.mpr (comparison_one ∅ 0 χ background))
  unfold CosetTestSpec.ambiguityOrder
  change (CosetTestSpec.comparisonPhases ∅ 0 χ χ background background).ncard = 1
  rw [hset, Set.ncard_singleton]

private def radialInput (x : ProfiniteInt × ℝ) : Circle × MaskBackground :=
  let τ := Circle.exp (Real.log x.2)
  (τ, x.1, fun _ => τ)

private theorem measurable_radialInput : Measurable radialInput := by
  have hh := Circle.exp.continuous.measurable.comp (Real.measurable_log.comp
    (measurable_snd : Measurable (Prod.snd : ProfiniteInt × ℝ → ℝ)))
  exact hh.prodMk (measurable_fst.prodMk (Measurable.of_eval fun _ => hh))

private theorem sourceBackground_eq :
    (ComplexAsMaskSpec.sourceBackground (.fixed 1 1) : Measure (Circle × MaskBackground)) =
      (samplingLaw : Measure (ProfiniteInt × ℝ)).map radialInput := by
  let m : TopLawSpec.PhaseModel := .fixed 1 1
  let F := fun x : ℝ × ProfiniteInt => radialInput x.swap
  have hF : Measurable F := measurable_radialInput.comp measurable_swap
  let U : Measure ℝ := PolynomialSpec.unitIntervalUniform
  let θ : Fin m.angleCount → ℝ := fun _ => 0
  have hθ : m.angleMeasure = Measure.dirac θ := by
    change Measure.pi (fun _ : Fin 0 => (PolynomialSpec.uniformAngle : Measure ℝ)) = _
    exact Measure.pi_of_empty _ _
  let s := fun x : (ℝ × (Fin m.angleCount → ℝ)) × ProfiniteInt =>
    ((m.coordinates x.1.1 x.1.2).1, x.2, m.path x.1.1 x.1.2)
  have hs : s = F ∘ Prod.map Prod.fst id := by
    funext x
    simp [s, F, radialInput, m, TopLawSpec.PhaseModel.coordinates, TopLawSpec.PhaseModel.degree,
      TopLawSpec.PhaseModel.path, TopCoordinatesSpec.leadingDifference,
      TopCoordinatesSpec.iteratedPhaseDifference, PolynomialSpec.fixedPhasePath]
    funext h
    simp [PolynomialSpec.fixedPhasePath]
  change ((U.prod m.angleMeasure).prod residueHaar).map s =
    (residueHaar.prod U).map radialInput
  rw [hs, ← Measure.map_map hF (measurable_fst.prodMap measurable_id),
    ← Measure.map_prod_map _ _ measurable_fst (measurable_id : Measurable (id : ProfiniteInt → _)),
    hθ, Measure.map_fst_prod, measure_univ, one_smul, Measure.map_id]
  change (U.prod residueHaar).map (radialInput ∘ Prod.swap) = _
  rw [← Measure.map_map measurable_radialInput measurable_swap, Measure.prod_swap]

private def observedRadialPath (b : MaskBackground) : Path ℂ :=
  ComplexModelSpec.complexWord ∅ (fun _ => 0) 0 b.1
    (fun h => ResidueSpec.localFactorPath trivialCharacter background b.1 h * b.2 h)

private theorem measurable_observedRadialPath : Measurable observedRadialPath := by
  let j := fun b : MaskBackground => (b, fun _ : ℤ => ((1, 1) : Circle × Circle))
  have h : observedRadialPath =
      (fun x : MaskBackground × Path (Circle × Circle) =>
        ComplexAsMaskSpec.radialLiftWord ∅ (fun _ => 0) 0 trivialCharacter background 1 x.1 x.2) ∘ j := by
    funext b
    simp [observedRadialPath, j, ComplexAsMaskSpec.radialLiftWord, root_one]
  rw [h]
  exact (measurable_radialLiftWord _ _ _ _ _ _).comp (measurable_id.prodMk measurable_const)

private theorem radialKernel_eq :
    ComplexAsMaskSpec.radialLiftKernel ∅ (fun _ => 0) 0 trivialCharacter background 1
      ComplexAsMaskSpec.fixedNoise = Kernel.deterministic observedRadialPath measurable_observedRadialPath := by
  let ν : ProbabilityMeasure (Circle × Circle) :=
    ⟨(ComplexAsMaskSpec.fixedNoise : Measure Circle).prod (uniformRoots 1 : Measure Circle), inferInstance⟩
  let f := fun p : MaskBackground × Path (Circle × Circle) =>
    ComplexAsMaskSpec.radialLiftWord ∅ (fun _ => 0) 0 trivialCharacter background 1 p.1 p.2
  have hf : Measurable f := measurable_radialLiftWord _ _ _ _ _ _
  have hi : (iid ν : Measure (Path (Circle × Circle))) =
      Measure.dirac (fun _ : ℤ => ((1, 1) : Circle × Circle)) := by
    have hν : (ν : Measure (Circle × Circle)) = Measure.dirac (1, 1) := by
      change (Measure.dirac 1 : Measure Circle).prod (uniformRoots 1 : Measure Circle) = _
      rw [roots_one]
      exact Measure.dirac_prod_dirac
    change Measure.infinitePi (fun _ : ℤ => (ν : Measure (Circle × Circle))) = _
    simp only [hν]
    exact Measure.infinitePi_dirac _
  ext b s hs
  change sampleKernel (iid ν) f b s = _
  have hfb : Measurable (fun v => f (b, v)) := hf.comp measurable_prodMk_left
  rw [sampleKernel_apply _ hf, hi, Measure.map_dirac' hfb, Kernel.deterministic_apply]
  simp [f, observedRadialPath, ComplexAsMaskSpec.radialLiftWord, root_one]

private theorem joint_eq :
    radialLiftJoint ∅ (fun _ => 0) 0 trivialCharacter background 1
      ComplexAsMaskSpec.fixedNoise (.fixed 1 1) =
    (samplingLaw : Measure (ProfiniteInt × ℝ)).map
      (fun x => (radialInput x |>.1, radialInput x |>.2, complexSamplePath x)) := by
  let j := fun q : Circle × MaskBackground => (q.1, q.2, observedRadialPath q.2)
  have hj : Measurable j := measurable_fst.prodMk
    (measurable_snd.prodMk (measurable_observedRadialPath.comp measurable_snd))
  rw [radialLiftJoint, radialKernel_eq, ← Kernel.comp_deterministic_eq_comap,
    Kernel.deterministic_comp_deterministic, Measure.compProd_deterministic]
  let k := fun a : Circle × MaskBackground => (a, observedRadialPath a.2)
  have hk : Measurable k := measurable_id.prodMk (measurable_observedRadialPath.comp measurable_snd)
  let e : ((Circle × MaskBackground) × Path ℂ) ≃ᵐ (Circle × MaskBackground × Path ℂ) :=
    MeasurableEquiv.prodAssoc
  change ((ComplexAsMaskSpec.sourceBackground (.fixed 1 1) : Measure _).map k).map e = _
  rw [Measure.map_map e.measurable hk, sourceBackground_eq]
  change ((samplingLaw : Measure (ProfiniteInt × ℝ)).map radialInput).map j = _
  rw [Measure.map_map hj measurable_radialInput]
  apply Measure.map_congr
  obtain ⟨a, _, ha, _, _, hword, _⟩ := phaseMask
  have ha0 : a = (fun _ => 0) := funext ha
  subst a
  have hh : ∀ᵐ x ∂(samplingLaw : Measure (ProfiniteInt × ℝ)), ∀ y : Path Circle,
      ComplexModelSpec.complexWord ∅ (fun _ => 0) 0 x.1 y = fun h => (y h : ℂ) := by
    let P := fun z : ProfiniteInt => ∀ y : Path Circle,
      ComplexModelSpec.complexWord ∅ (fun _ => 0) 0 z y = fun h => (y h : ℂ)
    have hm : (samplingLaw : Measure (ProfiniteInt × ℝ)).map Prod.fst = residueHaar := by
      change (residueHaar.prod (PolynomialSpec.unitIntervalUniform : Measure ℝ)).map Prod.fst = _
      rw [Measure.map_fst_prod, measure_univ, one_smul]
    exact ae_of_ae_map (p := P) measurable_fst.aemeasurable (by rw [hm]; exact hword)
  filter_upwards [hh] with x hx
  change (radialInput x |>.1, radialInput x |>.2,
    ComplexModelSpec.complexWord ∅ (fun _ => 0) 0 x.1
      (frozenPath (Circle.exp (Real.log x.2)) x.1)) = _
  rw [hx]
  rfl

private theorem admissible_complex :
    ComplexModelSpec.IsAdmissibleComplexModel
      (.nonzero ∅ (fun _ => 0) 0 (.fixed 1 trivialCharacter background 1 1)) := by
  refine ⟨⟨(hasSum_fintype _).summable, by simp⟩, admissible_background, ?_, by simp⟩
  obtain ⟨N, hN, hη⟩ := twisted_centre_one
  refine ⟨N, hN, ?_⟩
  have h0 : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0) := tendsto_const_nhds
  simpa [ComplexModelSpec.complexCentrePair, RadialSpec.radialCentre, RadialSpec.smallRadialWeight]
    using h0.prodMk_nhds hη

theorem invariantParameter : invariantParameterStatement := by
  let p : PhaseModelData := .fixed 1 trivialCharacter background 1 1
  let s : TopLawSpec.PhaseModel := .fixed 1 1
  obtain ⟨G, hG, he, hg⟩ := Quotient.invariantFactor ∅ (fun _ => 0) 0 p admissible_complex
    trivialCharacter background s ComplexAsMaskSpec.fixedNoise rfl 1 rfl
  have hs : s.degree = 0 := rfl
  rw [hs] at he
  rw [ambiguity_one] at he
  simp only [pow_one] at he
  dsimp only [s] at he
  rw [joint_eq] at he
  let j := fun x : ProfiniteInt × ℝ => (radialInput x |>.1, radialInput x |>.2, complexSamplePath x)
  have hy : Measurable complexSamplePath := Measurable.of_eval fun h =>
    continuous_subtype_val.measurable.comp
      (((measurable_pi_apply h).comp measurable_snd.snd).comp (by
        rw [← fixedSample_one]
        exact measurable_fixedSample 1 1))
  have hj : Measurable j := measurable_radialInput.fst.prodMk
    (measurable_radialInput.snd.prodMk hy)
  have hEqMeas : MeasurableSet {x : Circle × MaskBackground × Path ℂ | x.1 = G x.2.2} :=
    measurableSet_eq_fun measurable_fst (hG.comp measurable_snd.snd)
  refine ⟨G, hG, ?_, ?_⟩
  · filter_upwards [(ae_map_iff hj.aemeasurable hEqMeas).mp he] with x hx
    exact Eq.symm hx
  · have hobs := (complexMaskObservation ∅ (fun _ => 0) 0 trivialCharacter background 1).1 1 1
    rw [joint_eq, Measure.map_map measurable_snd.snd hj] at hobs
    exact hobs ▸ hg


open private map_compProd_sample from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.ComplexAsMask

theorem frozenDisintegration : frozenDisintegrationStatement := by
  let ν : ProbabilityMeasure ProfiniteInt := ⟨residueHaar, inferInstance⟩
  let F := fun x : Circle × ProfiniteInt => frozenPath x.1 x.2
  let φ := fun u : ℝ => Circle.exp (Real.log u)
  let U : Measure ℝ := PolynomialSpec.unitIntervalUniform
  have hφ : Measurable φ := Circle.exp.continuous.measurable.comp Real.measurable_log
  have hF : Measurable F := Measurable.of_eval fun h =>
    (((measurable_pi_apply h).comp (measurableLocalFactorPath _ _)).comp measurable_snd).mul measurable_fst
  refine ⟨sampleKernel ν F, ?_, ?_⟩
  · unfold OrdinaryV89.ApDisintegration.Specs.Disintegrates
    have hlabel :
        (samplingLaw : Measure (ProfiniteInt × ℝ)).map (fun x => φ x.2) = U.map φ := by
      change (residueHaar.prod U).map (φ ∘ Prod.snd) = _
      rw [← Measure.map_map hφ measurable_snd, Measure.map_snd_prod, measure_univ, one_smul]
    change (samplingLaw : Measure (ProfiniteInt × ℝ)).map (fun x => φ x.2) ⊗ₘ
      sampleKernel ν F = _
    rw [hlabel, map_compProd_sample _ _ _ hF]
    let A := fun x : Circle × ProfiniteInt => (x.1, F x)
    have hA : Measurable A := measurable_fst.prodMk hF
    have hp := Measure.map_prod_map U residueHaar hφ
      (measurable_id : Measurable (id : ProfiniteInt → ProfiniteInt))
    rw [Measure.map_id] at hp
    change ((U.map φ).prod residueHaar).map A = _
    rw [hp, Measure.map_map hA (hφ.prodMap measurable_id)]
    let B := A ∘ Prod.map φ (id : ProfiniteInt → ProfiniteInt)
    have hB : Measurable B := hA.comp (hφ.prodMap measurable_id)
    change (U.prod residueHaar).map B = _
    have hswap : (residueHaar.prod U).map Prod.swap = U.prod residueHaar := Measure.prod_swap
    rw [← hswap, Measure.map_map hB measurable_swap]
    rfl
  · intro τ
    rw [sampleKernel_apply ν hF]
    rfl

end
end ComplexShiftLimits.ComponentsExample
