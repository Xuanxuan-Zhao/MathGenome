import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.CentreRotation
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.Mertens
import MathGenome.Internal.ShiftLimits.ShiftLimits.Phases.PhaseExtension
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.NumberTheory.SumPrimeReciprocals

open Filter Finset
open scoped Topology

namespace ComplexShiftLimits

noncomputable section

private def primeTerm (f : Nat.Primes → ℝ) (n : ℕ) : ℝ :=
  if h : n.Prime then f ⟨n, h⟩ else 0

private theorem sum_primesThrough (f : Nat.Primes → ℝ) (N : ℕ) :
    ∑ p ∈ ResidueSpec.primesThrough N, f p =
      ∑ n ∈ range (N + 1), primeTerm f n := by
  classical
  rw [ResidueSpec.primesThrough]
  calc
    _ = ∑ n ∈ (range (N + 1)).filter Nat.Prime, primeTerm f n := by
      rw [← Finset.subtype_map]
      exact (Finset.sum_subtype_map_embedding (fun p _ => by simp [primeTerm, p.property])).symm
    _ = _ := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro n _
      by_cases hp : n.Prime <;> simp [primeTerm, hp]

private def centreAngle (w : ShiftSpec.Phase) (N : ℕ) : ℝ :=
  ∑ p ∈ ResidueSpec.primesThrough N, ResidueSpec.principalAngle w p * ResidueSpec.valuationMean p

private def logPrimeWeight (n : ℕ) : ℝ :=
  if n.Prime then Real.log (n : ℝ) / (n : ℝ) else 0

private def weightedPrefix (N : ℕ) : ℝ :=
  ∑ n ∈ range (N + 1), logPrimeWeight n

private theorem weightedPrefix_estimate :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 3 ≤ N → |weightedPrefix N - Real.log (N : ℝ)| ≤ C := by
  obtain ⟨C, hC, h⟩ := weightedMertens
  refine ⟨C, hC, fun N hN => ?_⟩
  have hsum : weightedPrefix N =
      ∑ p ∈ LocalUniformity.primesUpTo (N : ℝ), Real.log (p : ℝ) / (p : ℝ) := by
    rw [weightedPrefix, LocalUniformity.primesUpTo, Nat.floor_natCast, sum_filter]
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
  rw [hsum]
  exact h N (by exact_mod_cast hN)

private theorem prime_real_ge_two (p : Nat.Primes) : (2 : ℝ) ≤ p.val := by
  exact_mod_cast p.property.two_le

-- Each summand in a multiplicative window is bounded by a logarithmically
-- weighted prime summand, with a factor at most 2π / log N.
private theorem centreAngle_window (w : ShiftSpec.Phase) {N M : ℕ} (hNM : N ≤ M)
    {B : ℝ} (hB : 0 < B) (hlog : B ≤ Real.log (N : ℝ)) :
    |centreAngle w M - centreAngle w N| ≤
      (2 * Real.pi / B) * (weightedPrefix M - weightedPrefix N) := by
  have hN : 0 < N := by
    by_contra! hn
    have : N = 0 := by omega
    simp [this] at hlog
    linarith
  rw [centreAngle, centreAngle, sum_primesThrough, sum_primesThrough, weightedPrefix, weightedPrefix,
    ← Finset.sum_Ico_eq_sub _ (Nat.succ_le_succ hNM),
    ← Finset.sum_Ico_eq_sub _ (Nat.succ_le_succ hNM), Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun n hn => ?_)
  have hnN : N ≤ n := by have := (Finset.mem_Ico.mp hn).1; omega
  by_cases hp : n.Prime
  · simp only [primeTerm, dite_eq_left hp, logPrimeWeight, ite_eq_left hp, ResidueSpec.valuationMean]
    let p : Nat.Primes := ⟨n, hp⟩
    have hn2 : (2 : ℝ) ≤ n := prime_real_ge_two p
    have hp0 : (0 : ℝ) < n := by linarith
    have hp1 : (0 : ℝ) < (n : ℝ) - 1 := by linarith
    have harg : |ResidueSpec.principalAngle w p| ≤ Real.pi :=
      abs_le.mpr ⟨(Complex.neg_pi_lt_arg _).le, Complex.arg_le_pi _⟩
    have hnlog : B ≤ Real.log (n : ℝ) :=
      hlog.trans (Real.log_le_log (by exact_mod_cast hN) (by exact_mod_cast hnN))
    change |ResidueSpec.principalAngle w p * (1 / ((n : ℝ) - 1))| ≤ _
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 1 / ((n : ℝ) - 1)), ← div_eq_mul_one_div]
    calc
      _ ≤ Real.pi / ((n : ℝ) - 1) := div_le_div_of_nonneg_right harg hp1.le
      _ ≤ 2 * Real.pi / (n : ℝ) := by
        apply (div_le_div_iff₀ hp1 hp0).2
        nlinarith [mul_nonneg Real.pi_pos.le (show 0 ≤ (n : ℝ) - 2 by linarith)]
      _ ≤ _ := by
        rw [← mul_div_assoc]
        apply div_le_div_of_nonneg_right _ hp0.le
        calc
          2 * Real.pi = (2 * Real.pi / B) * B := by field_simp
          _ ≤ _ := mul_le_mul_of_nonneg_left hnlog (by positivity)
  · simp [primeTerm, logPrimeWeight, hp]

private theorem centreAngle_uniform (w : ShiftSpec.Phase) {A : ℝ} (hA : 1 < A)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ M : ℕ, N ≤ M → (M : ℝ) ≤ A * (N : ℝ) →
      |centreAngle w M - centreAngle w N| < ε := by
  obtain ⟨C, hC, hbound⟩ := weightedPrefix_estimate
  have hlogA : 0 ≤ Real.log A := Real.log_nonneg hA.le
  let B := 1 + (2 * Real.pi * (Real.log A + 2 * C)) / ε
  have hB : 0 < B := by dsimp [B]; positivity
  have hlogs := (Real.tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop)).eventually_ge_atTop B
  filter_upwards [eventually_ge_atTop (3 : ℕ), hlogs] with N hN hlog M hNM hM
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hMpos : (0 : ℝ) < M := by exact_mod_cast (show 0 < M by omega)
  have hdiff : Real.log (M : ℝ) - Real.log (N : ℝ) ≤ Real.log A := by
    have hh := Real.log_le_log hMpos hM
    rw [Real.log_mul (by linarith : A ≠ 0) hNpos.ne'] at hh
    linarith
  have hW : weightedPrefix M - weightedPrefix N ≤ Real.log A + 2 * C := by
    have h₁ := (abs_le.mp (hbound N hN)).1
    have h₂ := (abs_le.mp (hbound M (hN.trans hNM))).2
    linarith
  calc
    _ ≤ (2 * Real.pi / B) * (weightedPrefix M - weightedPrefix N) :=
      centreAngle_window w hNM hB hlog
    _ ≤ (2 * Real.pi / B) * (Real.log A + 2 * C) :=
      mul_le_mul_of_nonneg_left hW (by positivity)
    _ < ε := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ hB]
      change 2 * Real.pi * (Real.log A + 2 * C) <
        ε * (1 + (2 * Real.pi * (Real.log A + 2 * C)) / ε)
      conv_rhs => rw [mul_add, mul_one, mul_comm ε (_ / ε), div_mul_cancel₀ _ hε.ne']
      linarith

theorem centreRotationUniform : CentreRotationSpec.centreRotationUniformStatement := by
  intro w _ A hA ε hε
  have ht : Tendsto Circle.exp (𝓝 0) (𝓝 1) := by
    simpa only [Circle.exp_zero] using
      (Circle.exp.continuous.continuousAt (x := (0 : ℝ))).tendsto
  obtain ⟨δ, hδ, h⟩ := Metric.tendsto_nhds_nhds.mp ht ε hε
  filter_upwards [centreAngle_uniform w hA hδ] with N hN M hNM hM
  change dist (Circle.exp (centreAngle w M) / Circle.exp (centreAngle w N)) 1 < ε
  rw [← Circle.exp_sub]
  exact h (by simpa [Real.dist_eq] using hN M hNM hM)

private theorem realLog_nat_atTop :
    Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

private theorem centreAngle_small (w : ShiftSpec.Phase) {a : ℝ} (ha : 0 < a) :
    ∃ D : ℝ, ∀ᶠ n : ℕ in atTop, |centreAngle w n| ≤ a * Real.log (n : ℝ) + D := by
  obtain ⟨C, hC, hbound⟩ := weightedPrefix_estimate
  have hB : 0 < 2 * Real.pi / a := by positivity
  obtain ⟨N, hN, hlog⟩ := ((eventually_ge_atTop (3 : ℕ)).and
    (realLog_nat_atTop.eventually_ge_atTop (2 * Real.pi / a))).exists
  have heq : 2 * Real.pi / (2 * Real.pi / a) = a := by
    field_simp [ha.ne', Real.pi_ne_zero]
  refine ⟨|centreAngle w N| + a * (C - weightedPrefix N), ?_⟩
  filter_upwards [eventually_ge_atTop N] with n hn
  have hv := centreAngle_window w hn hB hlog
  rw [heq] at hv
  have hw := (abs_le.mp (hbound n (hN.trans hn))).2
  have htriangle : |centreAngle w n| ≤ |centreAngle w n - centreAngle w N| +
      |centreAngle w N| := by
    convert abs_add_le (centreAngle w n - centreAngle w N) (centreAngle w N) using 2
    ring
  calc
    _ ≤ _ := htriangle.trans (add_le_add_left hv _)
    _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left hw ha.le]

private theorem centreAngle_step (w : ShiftSpec.Phase) :
    Tendsto (fun n => centreAngle w (n + 1) - centreAngle w n) atTop (𝓝 0) := by
  refine Metric.tendsto_atTop.2 fun ε hε => ?_
  have h := centreAngle_uniform w (A := 2) (by norm_num) hε
  obtain ⟨N, hN⟩ := eventually_atTop.1 (h.and (eventually_ge_atTop (1 : ℕ)))
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨h₁, h₂⟩ := hN n hn
  have h₂' : (1 : ℝ) ≤ n := by exact_mod_cast h₂
  have hM : ((n + 1 : ℕ) : ℝ) ≤ 2 * (n : ℝ) := by push_cast; linarith
  simpa [Real.dist_eq] using h₁ (n + 1) (by omega) hM

private theorem realLog_nat_step :
    Tendsto (fun n : ℕ => Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ)) atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ => 1 + (n : ℝ)⁻¹) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.add (tendsto_inv_atTop_zero.comp
      (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop))
  have h' : Tendsto (fun n : ℕ => Real.log (1 + (n : ℝ)⁻¹)) atTop (𝓝 0) := by
    simpa only [Real.log_one, Function.comp_def] using (Real.continuousAt_log one_ne_zero).tendsto.comp h
  apply h'.congr'
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  rw [← Real.log_div (by positivity) hn'.ne']
  congr 1
  push_cast
  field_simp

/-- A real lift which goes to infinity in vanishing steps crosses every
periodic sequence of angle levels with overshoot going to zero. -/
private theorem cluster_of_angle_atTop (f : ℕ → ℝ) (hf : Tendsto f atTop atTop)
    (hstep : Tendsto (fun n => f (n + 1) - f n) atTop (𝓝 0)) (z : Circle) :
    z ∈ ShiftSpec.cutoffClusterSet (fun N => Circle.exp (f (N : ℕ))) := by
  classical
  obtain ⟨a, ha⟩ := Circle.exp_surjective z
  have hlevels : Tendsto (fun k : ℕ => (k : ℝ) * (2 * Real.pi) + a) atTop atTop :=
    tendsto_atTop_add_const_right atTop a
      ((tendsto_natCast_atTop_atTop : Tendsto (fun k : ℕ => (k : ℝ)) atTop atTop).atTop_mul_const
        (by positivity))
  have hk (j : ℕ) : ∃ k : ℕ, f j < (k : ℝ) * (2 * Real.pi) + a :=
    (hlevels.eventually_gt_atTop (f j)).exists
  let level (j : ℕ) := ((hk j).choose : ℝ) * (2 * Real.pi) + a
  have hj (j : ℕ) : f j < level j := (hk j).choose_spec
  have hit (j : ℕ) : ∃ k : ℕ, level j ≤ f (j + k + 1) := by
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hf.eventually_ge_atTop (level j))
    exact ⟨N, hN _ (by omega)⟩
  let m (j : ℕ) := j + Nat.find (hit j)
  have hm (j : ℕ) : level j ≤ f (m j + 1) := Nat.find_spec (hit j)
  have hm' (j : ℕ) : f (m j) < level j := by
    dsimp [m]
    cases e : Nat.find (hit j) with
    | zero => simpa using hj j
    | succ k =>
      have hn := Nat.find_min (hit j) (m := k) (by omega : k < Nat.find (hit j))
      exact lt_of_not_ge (by simpa [Nat.add_assoc] using hn)
  let N (j : ℕ) : ShiftSpec.Positive := ⟨m j + 1, Nat.succ_pos _⟩
  have hmT : Tendsto m atTop atTop :=
    tendsto_atTop_mono (fun j => Nat.le_add_right j _) tendsto_id
  have hNT : Tendsto (fun j => (N j : ℕ)) atTop atTop :=
    tendsto_atTop_mono (fun j => Nat.le_succ (m j)) hmT
  have herror : Tendsto (fun j => f (m j + 1) - level j) atTop (𝓝 0) :=
    tendsto_const_nhds.squeeze (hstep.comp hmT)
      (fun j => sub_nonneg.mpr (hm j)) (fun j => by dsimp [Function.comp]; linarith [hm' j])
  refine ⟨N, hNT, ?_⟩
  have hphase : ∀ j, Circle.exp (level j) = z := by
    intro j
    change Circle.exp (((hk j).choose : ℝ) * (2 * Real.pi) + a) = z
    rw [Circle.exp_add, Circle.exp_natCast_mul, Circle.exp_two_pi, one_pow, one_mul, ha]
  have hexp := (Circle.exp.continuous.continuousAt (x := (0 : ℝ))).tendsto.comp herror
  have hmul := hexp.mul (tendsto_const_nhds (x := z) (f := atTop))
  rw [Circle.exp_zero, one_mul] at hmul
  apply hmul.congr
  intro j
  change Circle.exp (f (m j + 1) - level j) * z = Circle.exp (f (m j + 1))
  rw [← hphase j, ← Circle.exp_add, sub_add_cancel]

private theorem signed_twisted_angle_cluster (w : ShiftSpec.Phase) {u s : ℝ}
    (hu : 0 < u) (hs : |s| ≤ 1) (z : Circle) :
    z ∈ ShiftSpec.cutoffClusterSet
      (fun N => Circle.exp (s * centreAngle w (N : ℕ) + u * Real.log (N : ℝ))) := by
  let f (n : ℕ) := s * centreAngle w n + u * Real.log (n : ℝ)
  obtain ⟨D, hD⟩ := centreAngle_small w (a := u / 2) (by positivity)
  have hf : Tendsto f atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ (tendsto_atTop_add_const_right atTop (-D)
      (realLog_nat_atTop.const_mul_atTop (by positivity : 0 < u / 2)))
    filter_upwards [hD] with n hn
    have hb : -(s * centreAngle w n) ≤ |centreAngle w n| := by
      refine (neg_le_abs _).trans ?_
      rw [abs_mul]
      simpa using mul_le_mul_of_nonneg_right hs (abs_nonneg (centreAngle w n))
    dsimp [f]
    linarith
  have hstep : Tendsto (fun n => f (n + 1) - f n) atTop (𝓝 0) := by
    have h := ((centreAngle_step w).const_mul s).add (realLog_nat_step.const_mul u)
    simp only [mul_zero, add_zero] at h
    apply h.congr
    intro n
    dsimp [f]
    ring
  exact cluster_of_angle_atTop f hf hstep z

theorem twistedCentreCluster : CentreRotationSpec.twistedCentreClusterStatement := by
  intro w _ t ht
  apply Set.eq_univ_of_forall
  intro z
  have he (N : ShiftSpec.Positive) :
      ResidueSpec.centreRotation w (N : ℕ) * ShiftSpec.twist t (N : ℕ) =
        Circle.exp (centreAngle w (N : ℕ) + t * Real.log (N : ℝ)) := by
    rw [Circle.exp_add]
    rfl
  rcases lt_or_gt_of_ne ht with hneg | hpos
  · obtain ⟨N, hN, hlim⟩ := signed_twisted_angle_cluster w (u := -t) (s := -1)
      (by linarith) (by norm_num) z⁻¹
    refine ⟨N, hN, ?_⟩
    have hh := hlim.inv
    rw [inv_inv] at hh
    apply hh.congr
    intro j
    dsimp only
    rw [he, ← Circle.exp_neg]
    congr 1
    ring
  · obtain ⟨N, hN, hlim⟩ := signed_twisted_angle_cluster w (u := t) (s := 1)
      hpos (by norm_num) z
    refine ⟨N, hN, hlim.congr ?_⟩
    intro j
    dsimp only
    rw [he, one_mul]

/-- Reciprocal mass strictly below a cutoff, shifted by one so its
reciprocal is defined even before the first prime. -/
private def primeMass (n : ℕ) : ℝ :=
  1 + ∑ k ∈ range n, primeTerm ResidueSpec.valuationMean k

private theorem mean_bounds (p : Nat.Primes) :
    0 ≤ ResidueSpec.valuationMean p ∧ ResidueSpec.valuationMean p ≤ 1 := by
  have hp := prime_real_ge_two p
  unfold ResidueSpec.valuationMean
  constructor
  · exact one_div_nonneg.mpr (by linarith)
  · exact (div_le_one (by linarith)).2 (by linarith)

private theorem primeTerm_nonneg {f : Nat.Primes → ℝ} (hf : ∀ p, 0 ≤ f p) (n : ℕ) :
    0 ≤ primeTerm f n := by
  unfold primeTerm
  split
  · exact hf _
  · rfl

private theorem primeMass_ge_one (n : ℕ) : 1 ≤ primeMass n :=
  le_add_of_nonneg_right (sum_nonneg fun k _ => primeTerm_nonneg (fun p => (mean_bounds p).1) k)

private theorem primeMass_succ (n : ℕ) :
    primeMass (n + 1) = primeMass n + primeTerm ResidueSpec.valuationMean n := by
  simp only [primeMass, sum_range_succ, add_assoc]

private theorem inv_prime_le_mean (p : Nat.Primes) :
    1 / (p.val : ℝ) ≤ ResidueSpec.valuationMean p := by
  have hp := prime_real_ge_two p
  unfold ResidueSpec.valuationMean
  exact one_div_le_one_div_of_le (by linarith) (by linarith)

private theorem primeMass_atTop : Tendsto primeMass atTop atTop := by
  apply tendsto_atTop_add_const_left atTop 1
  apply (not_summable_iff_tendsto_nat_atTop_of_nonneg
    (primeTerm_nonneg (fun p => (mean_bounds p).1))).mp
  intro h
  apply not_summable_one_div_on_primes
  refine h.of_nonneg_of_le (fun n => ?_) (fun n => ?_)
  · by_cases hp : n.Prime <;> simp [Set.indicator, hp]
  · by_cases hp : n.Prime
    · simpa [Set.indicator, primeTerm, hp] using inv_prime_le_mean ⟨n, hp⟩
    · simp [Set.indicator, primeTerm, hp]

-- Let the prime angle decay as the reciprocal of the mass already counted.
-- The first moment dominates the increment of log mass, while the second
-- moment is bounded by twice the drop in reciprocal mass.
private def exampleAngles (p : Nat.Primes) : ℝ := (primeMass p.val)⁻¹

private theorem exampleAngles_squareSummable :
    ResidueSpec.SquareSummablePrimeWeights exampleAngles := by
  let f (p : Nat.Primes) := exampleAngles p ^ 2 / (p.val : ℝ)
  have hf (p : Nat.Primes) : 0 ≤ f p := by positivity
  change Summable f
  have h : Summable (primeTerm f) := by
    refine summable_of_sum_range_le (c := (2 : ℝ)) (primeTerm_nonneg hf) (fun N => ?_)
    have hterm (n : ℕ) : primeTerm f n ≤
        2 * ((primeMass n)⁻¹ - (primeMass (n + 1))⁻¹) := by
      rw [primeMass_succ]
      by_cases hp : n.Prime
      · let p : Nat.Primes := ⟨n, hp⟩
        let x := primeMass n
        let b := ResidueSpec.valuationMean p
        have hx : 1 ≤ x := primeMass_ge_one n
        have hb : 0 ≤ b := (mean_bounds p).1
        have hb' : b ≤ 1 := (mean_bounds p).2
        have hx0 : 0 < x := by linarith
        have hxb : 0 < x + b := by positivity
        simp only [primeTerm, dite_eq_left hp]
        change x⁻¹ ^ 2 / (p.val : ℝ) ≤ 2 * (x⁻¹ - (x + b)⁻¹)
        calc
          _ = x⁻¹ ^ 2 * (1 / (p.val : ℝ)) := by ring
          _ ≤ x⁻¹ ^ 2 * b :=
            mul_le_mul_of_nonneg_left (inv_prime_le_mean p) (sq_nonneg _)
          _ ≤ _ := by
            have hprod : 0 ≤ b * x * (x - b) := by positivity [show 0 ≤ x - b by linarith]
            field_simp
            nlinarith
      · simp [primeTerm, hp]
    calc
      _ ≤ ∑ n ∈ range N, 2 * ((primeMass n)⁻¹ - (primeMass (n + 1))⁻¹) :=
        sum_le_sum (fun n _ => hterm n)
      _ = 2 * ((primeMass 0)⁻¹ - (primeMass N)⁻¹) := by rw [← mul_sum, sum_range_sub']
      _ ≤ 2 := by
        have hn : 0 ≤ (primeMass N)⁻¹ := by
          exact inv_nonneg.mpr ((by norm_num : (0 : ℝ) ≤ 1).trans (primeMass_ge_one N))
        simp [primeMass] at *
        linarith
  let g (n : ℕ) := (primeMass n)⁻¹ ^ 2 / (n : ℝ)
  have hg : Summable (Set.indicator {n : ℕ | n.Prime} g) := by
    apply h.congr
    intro n
    by_cases hp : n.Prime <;> simp [primeTerm, Set.indicator, hp, f, g, exampleAngles]
  exact summable_subtype_iff_indicator.mpr hg

private theorem example_principalAngle (p : Nat.Primes) :
    ResidueSpec.principalAngle (ResidueSpec.phaseOfAngles exampleAngles) p = exampleAngles p := by
  have hmass := primeMass_ge_one p.val
  have hpos : 0 < primeMass p.val := by linarith
  have hsmall : exampleAngles p ≤ 1 :=
    inv_le_one_of_one_le₀ hmass
  have hnonneg : 0 ≤ exampleAngles p := (inv_pos.mpr hpos).le
  have hphase : ResidueSpec.phaseOfAngles exampleAngles p.val = Circle.exp (exampleAngles p) := by
    unfold ResidueSpec.phaseOfAngles
    rw [ShiftLimits.Phase.ofPrimeValues_apply_prime _ _ p.property, dite_eq_left p.property]
    rfl
  unfold ResidueSpec.principalAngle
  rw [hphase]
  exact Circle.arg_exp (by linarith [Real.pi_pos]) (hsmall.trans (by linarith [Real.pi_gt_three]))

private theorem exampleAngle_atTop :
    Tendsto (centreAngle (ResidueSpec.phaseOfAngles exampleAngles)) atTop atTop := by
  let r (n : ℕ) := Real.log (primeMass (n + 1))
  have hr : Tendsto r atTop atTop := Real.tendsto_log_atTop.comp
    (primeMass_atTop.comp (tendsto_atTop_mono (fun n => Nat.le_succ n) tendsto_id))
  refine tendsto_atTop_mono (fun N => ?_) hr
  simp only [centreAngle, example_principalAngle]
  rw [sum_primesThrough]
  have hterm (n : ℕ) : Real.log (primeMass (n + 1)) - Real.log (primeMass n) ≤
      primeTerm (fun p => exampleAngles p * ResidueSpec.valuationMean p) n := by
    rw [primeMass_succ]
    by_cases hp : n.Prime
    · let x := primeMass n
      let b := ResidueSpec.valuationMean ⟨n, hp⟩
      have hx : 0 < x := lt_of_lt_of_le zero_lt_one (primeMass_ge_one n)
      have hb : 0 ≤ b := (mean_bounds ⟨n, hp⟩).1
      have hxb : 0 < x + b := by positivity
      simp only [primeTerm, dite_eq_left hp]
      change Real.log (x + b) - Real.log x ≤ x⁻¹ * b
      rw [← Real.log_div hxb.ne' hx.ne']
      convert Real.log_le_sub_one_of_pos (div_pos hxb hx) using 1
      field_simp
      ring
    · simp [primeTerm, hp]
  calc
    r N = ∑ n ∈ range (N + 1), (Real.log (primeMass (n + 1)) - Real.log (primeMass n)) := by
      simpa [r, primeMass] using
        (sum_range_sub (fun n => Real.log (primeMass n)) (N + 1)).symm
    _ ≤ _ := sum_le_sum (fun n _ => hterm n)

theorem existsNonconvergentCentre : CentreRotationSpec.existsNonconvergentCentreStatement := by
  let w := ResidueSpec.phaseOfAngles exampleAngles
  refine ⟨w, ?_, ?_⟩
  · simpa only [ResidueSpec.AdmissiblePhase, ResidueSpec.SquareSummablePrimeWeights, w,
      example_principalAngle] using exampleAngles_squareSummable
  · rintro ⟨z, hz⟩
    have huniq (y : Circle) : y = z := by
      obtain ⟨N, hN, hy⟩ := cluster_of_angle_atTop (centreAngle w) exampleAngle_atTop
        (centreAngle_step w) y
      exact tendsto_nhds_unique hy (hz.comp hN)
    exact Circle.exp_pi_ne_one ((huniq (Circle.exp Real.pi)).trans (huniq 1).symm)

end
end ComplexShiftLimits
