import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.AffineOscillation
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.AffineFactors
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.CombinationSums
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Batteries.Tactic.OpenPrivate

open Filter Set
open scoped BigOperators Topology

namespace ComplexShiftLimits

open AffineOscillationSpec

private theorem log_one_add_error (K : ℕ) {u : ℝ} (hu : |u| ≤ 1 / 2) :
    |Real.log (1 + u) -
        ∑ l : Fin K, (-1 : ℝ) ^ l.val * u ^ (l.val + 1) / (l.val + 1 : ℕ)|
      ≤ 2 * |u| ^ (K + 1) := by
  have h := Real.abs_log_sub_add_sum_range_le (x := -u) (by rw [abs_neg]; linarith) K
  rw [abs_neg, sub_neg_eq_add, ← Fin.sum_univ_eq_sum_range] at h
  have heq : (∑ l : Fin K, (-u) ^ (l.val + 1) / ((l.val : ℝ) + 1)) =
      -(∑ l : Fin K, (-1 : ℝ) ^ l.val * u ^ (l.val + 1) / (l.val + 1 : ℕ)) := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro l _
    rw [Nat.cast_add, Nat.cast_one, ← neg_one_mul u, mul_pow, pow_succ (-1 : ℝ)]
    ring
  rw [heq] at h
  calc
    _ = |-(∑ l : Fin K, (-1 : ℝ) ^ l.val * u ^ (l.val + 1) / (l.val + 1 : ℕ)) +
        Real.log (1 + u)| := by rw [sub_eq_add_neg, add_comm]
    _ ≤ |u| ^ (K + 1) / (1 - |u|) := h
    _ ≤ 2 * |u| ^ (K + 1) := by
      apply (div_le_iff₀ (by linarith)).mpr
      have hh : 0 ≤ 2 * (1 - |u|) - 1 := by linarith
      nlinarith [mul_nonneg (pow_nonneg (abs_nonneg u) (K + 1)) hh]

private theorem combinationPhase_affineCoefficients {k : ℕ} (forms : AffineForms k)
    (N : ShiftSpec.Positive) (K : ℕ) (t : Fin k → ℝ) {x : ℝ} (hx : 0 < x) :
    Specs.combinationPhaseValue K (affineCoefficients forms N K t) (x / (N.val : ℝ)) =
      ∑ j, t j * (Real.log (x / (N.val : ℝ)) +
        ∑ l : Fin K, (-1 : ℝ) ^ l.val * (affineRatio forms j / x) ^ (l.val + 1) /
          (l.val + 1 : ℕ)) := by
  have hn : (N.val : ℝ) ≠ 0 := by positivity
  unfold Specs.combinationPhaseValue affineCoefficients AffineFactorsSpec.affineCoefficients
  simp only [Fin.val_zero, pow_zero, mul_one, div_one, Fin.val_succ,
    mul_add, Finset.mul_sum, Finset.sum_add_distrib]
  rw [Finset.sum_mul, Finset.sum_comm (s := (Finset.univ : Finset (Fin k)))]
  congr 1
  apply Finset.sum_congr rfl
  intro l _
  rw [Finset.sum_div, Finset.mul_sum, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro j _
  rw [div_pow, div_pow]
  have hpow : x ^ (l.val + 1) ≠ 0 := pow_ne_zero _ hx.ne'
  have hnPow : (N.val : ℝ) ^ (l.val + 1) ≠ 0 := pow_ne_zero _ hn
  have hl : ((l.val + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  field_simp

/-- Uniform Taylor estimate for the normalized affine phase away from zero. -/
theorem affinePhaseTaylor : affinePhaseTaylorStatement := by
  intro k forms K C ε hC hε
  let A : Fin k → ℝ := fun j => |affineRatio forms j| / ε
  have hA (j : Fin k) : 0 ≤ A j := div_nonneg (abs_nonneg _) hε.le
  let D := ∑ j, 2 * C * (A j) ^ (K + 1)
  have hD : 0 ≤ D := Finset.sum_nonneg fun j _ => by positivity
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (∑ j, 2 * A j)
  refine ⟨D, hD, N₀, ?_⟩
  intro N hN t ht x hx _
  have hn : 0 < (N.val : ℝ) := by exact_mod_cast N.pos
  have hxpos : 0 < x := (mul_pos hε hn).trans_le hx
  rw [combinationPhase_affineCoefficients forms N K t hxpos]
  unfold normalizedAffinePhase
  rw [← Finset.sum_sub_distrib]
  calc
    |∑ j, _| ≤ ∑ j, |t j * Real.log ((x + affineRatio forms j) / (N.val : ℝ)) -
        t j * (Real.log (x / (N.val : ℝ)) +
          ∑ l : Fin K, (-1 : ℝ) ^ l.val * (affineRatio forms j / x) ^ (l.val + 1) /
            (l.val + 1 : ℕ))| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ D / (N.val : ℝ) := by
      dsimp only [D]
      rw [Finset.sum_div]
      apply Finset.sum_le_sum
      intro j _
      have hj : 2 * A j ≤ (N.val : ℝ) :=
        (Finset.single_le_sum (fun i _ => mul_nonneg (by norm_num) (hA i))
          (Finset.mem_univ j)).trans (hN₀.le.trans (by exact_mod_cast hN))
      let u := affineRatio forms j / x
      have hu : |u| ≤ A j / (N.val : ℝ) := by
        rw [show |u| = |affineRatio forms j| / x by simp [u, abs_div, abs_of_pos hxpos],
          show A j = |affineRatio forms j| / ε from rfl, div_div]
        exact div_le_div_of_nonneg_left (abs_nonneg _) (mul_pos hε hn) hx
      have hu' : |u| ≤ 1 / 2 := hu.trans ((div_le_iff₀ hn).mpr (by linarith))
      have hpos : 0 < 1 + u := by linarith [(abs_le.mp hu').1]
      have hex : (x + affineRatio forms j) / (N.val : ℝ) =
          (x / (N.val : ℝ)) * (1 + u) := by dsimp [u]; field_simp
      rw [hex, Real.log_mul (div_pos hxpos hn).ne' hpos.ne', ← mul_sub, abs_mul]
      rw [show Real.log (x / (N.val : ℝ)) + Real.log (1 + u) -
          (Real.log (x / (N.val : ℝ)) +
            ∑ l : Fin K, (-1 : ℝ) ^ l.val * u ^ (l.val + 1) / (l.val + 1 : ℕ)) =
          Real.log (1 + u) -
            ∑ l : Fin K, (-1 : ℝ) ^ l.val * u ^ (l.val + 1) / (l.val + 1 : ℕ) by ring]
      calc
        _ ≤ |t j| * (2 * |u| ^ (K + 1)) :=
          mul_le_mul_of_nonneg_left (log_one_add_error K hu') (abs_nonneg _)
        _ ≤ (C * (N.val : ℝ) ^ K) * (2 * (A j / (N.val : ℝ)) ^ (K + 1)) := by gcongr; exact ht j
        _ = _ := by rw [div_pow, pow_succ (N.val : ℝ) K]; field_simp

open OscillationSpec
open scoped Interval

private theorem mem_residueIndices {q : ShiftSpec.Positive} {r m : ℤ} {a b : ℝ} :
    m ∈ residueIndices q r a b ↔ progression q.val r m ∈ Ioc a b := by
  have hq : (0 : ℝ) < q.val := by exact_mod_cast q.pos
  simp only [residueIndices, Finset.mem_Ioc, Set.mem_Ioc, Int.floor_lt, Int.le_floor,
    div_lt_iff₀ hq, le_div_iff₀ hq, progression]
  constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith

/-- Summing over progression indices is equivalent to filtering the integer interval
by the indicated congruence. -/
theorem sum_residueIndices {E : Type*} [AddCommMonoid E] (q : ShiftSpec.Positive)
    (r a b : ℤ) (f : ℤ → E) :
    (∑ m ∈ residueIndices q r (a : ℝ) (b : ℝ), f ((q.val : ℤ) * m + r)) =
      ∑ n ∈ (Finset.Ioc a b).filter (fun n => r ≡ n [ZMOD (q.val : ℤ)]), f n := by
  let z (m : ℤ) := (q.val : ℤ) * m + r
  have hq : (q.val : ℤ) ≠ 0 := by exact_mod_cast q.ne_zero
  have hz (m : ℤ) : m ∈ residueIndices q r (a : ℝ) (b : ℝ) ↔ z m ∈ Finset.Ioc a b := by
    rw [mem_residueIndices, Set.mem_Ioc, Finset.mem_Ioc]
    have hcast : progression q.val r m = (z m : ℝ) := by simp [z, progression]
    rw [hcast]
    exact_mod_cast Iff.rfl
  refine Finset.sum_nbij z ?_ ?_ ?_ (fun _ _ => rfl)
  · intro m hm
    refine Finset.mem_filter.mpr ⟨(hz m).mp hm, Int.modEq_iff_dvd.mpr ?_⟩
    exact ⟨m, by simp [z]⟩
  · intro m _ n _ h
    dsimp [z] at h
    exact mul_left_cancel₀ hq (add_right_cancel h)
  · intro n hn
    have hn' := Finset.mem_filter.mp hn
    obtain ⟨m, hm⟩ := Int.modEq_iff_dvd.mp hn'.2
    have heq : z m = n := by dsimp [z]; linarith
    exact ⟨m, (hz m).mpr (heq ▸ hn'.1), heq⟩

private theorem progression_floor_bounds (q : ShiftSpec.Positive) (r : ℤ) (x : ℝ) :
    progression q.val r ⌊(x - (r : ℝ)) / q.val⌋ ≤ x ∧
      x - q.val < progression q.val r ⌊(x - (r : ℝ)) / q.val⌋ := by
  have hq : (0 : ℝ) < q.val := by exact_mod_cast q.pos
  have h₁ := (le_div_iff₀ hq).mp (Int.floor_le ((x - (r : ℝ)) / q.val))
  have h₂ := (div_lt_iff₀ hq).mp (Int.lt_floor_add_one ((x - (r : ℝ)) / q.val))
  constructor <;> unfold progression <;> linarith

private theorem residueIndices_card_le (q : ShiftSpec.Positive) (r : ℤ) {a b : ℝ}
    (hab : a ≤ b) : ((residueIndices q r a b).card : ℝ) * q.val ≤ b - a + q.val := by
  have hq : (0 : ℝ) < q.val := by exact_mod_cast q.pos
  have hab' : ⌊(a - (r : ℝ)) / q.val⌋ ≤ ⌊(b - (r : ℝ)) / q.val⌋ :=
    Int.floor_mono (div_le_div_of_nonneg_right (sub_le_sub_right hab _) hq.le)
  have hcard := congrArg (fun z : ℤ => (z : ℝ)) (Int.card_Ioc_of_le _ _ hab')
  push_cast at hcard
  unfold residueIndices
  rw [hcard, sub_mul]
  have h₁ := (progression_floor_bounds q r a).2
  have h₂ := (progression_floor_bounds q r b).1
  unfold progression at h₁ h₂
  linarith

private theorem sum_residueIndices_split {E : Type*} [AddCommMonoid E]
    (q : ShiftSpec.Positive) (r : ℤ) {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c)
    (f : ℤ → E) :
    (∑ m ∈ residueIndices q r a c, f m) =
      (∑ m ∈ residueIndices q r a b, f m) + ∑ m ∈ residueIndices q r b c, f m := by
  have hq : (0 : ℝ) ≤ q.val := by positivity
  have hmono : Monotone (fun x : ℝ => ⌊(x - (r : ℝ)) / q.val⌋) :=
    fun _ _ h => Int.floor_mono (div_le_div_of_nonneg_right (sub_le_sub_right h _) hq)
  unfold residueIndices
  rw [← Finset.Ioc_union_Ioc_eq_Ioc (hmono hab) (hmono hbc), Finset.sum_union]
  exact Finset.Ioc_disjoint_Ioc_of_le le_rfl

private noncomputable def phaseValue {K : ℕ} (L : Fin (K + 1) → ℝ) (x : ℝ) : ℂ :=
  Complex.exp (Complex.I * (Specs.combinationPhaseValue K L x : ℂ))

private theorem norm_phaseValue {K : ℕ} (L : Fin (K + 1) → ℝ) (x : ℝ) :
    ‖phaseValue L x‖ = 1 := by simp [phaseValue]

private noncomputable def phaseMean {K : ℕ} (L : Fin (K + 1) → ℝ)
    (q : ShiftSpec.Positive) (r : ℤ) (a N : ℝ) : ℂ :=
  (∑ m ∈ residueIndices q r (a * N) N, phaseValue L (progression q.val r m / N)) / (N : ℂ)

-- Failure of a single uniform threshold gives a sequence to which both decay theorems apply.
private theorem large_phase_bound (K : ℕ) (q : ShiftSpec.Positive) (r : ℤ)
    {ε B η : ℝ} (hε : 0 < ε) (hB : 0 < B) (hη : 0 < η) :
    ∃ M : ℝ, ∃ N₀ : ℕ, ∀ (N : ShiftSpec.Positive) (L : Fin (K + 1) → ℝ),
      N₀ ≤ N.val → M ≤ ‖L‖ → ‖L‖ ≤ B * (N.val : ℝ) ^ K →
        ‖phaseMean L q r ε N.val‖ < η ∧ ‖combinationIntegral K L‖ < η := by
  by_contra! h
  have seq (i : ℕ) := h (i : ℝ) i
  choose N L hN hL hpoly hbad using seq
  have hNtop : Tendsto (fun i => ((N i).val : ℝ)) atTop atTop :=
    tendsto_atTop_mono (fun i => by exact_mod_cast hN i) tendsto_natCast_atTop_atTop
  have hLtop : Tendsto (fun i => ‖L i‖) atTop atTop :=
    tendsto_atTop_mono hL tendsto_natCast_atTop_atTop
  have hcancel := combinationSumCancellation K q.val r ε B (K : ℝ)
    (fun i => ((N i).val : ℝ)) L q.pos hε hB hNtop hLtop
    (Eventually.of_forall fun i => by simpa [Real.rpow_natCast] using hpoly i) η hη
  have hs : ∀ᶠ i in atTop, ‖phaseMean (L i) q r ε (N i).val‖ < η := by
    filter_upwards [hcancel] with i hi
    have ha : Admissible q.val r (Icc (ε * (N i).val) ((N i).val : ℝ))
        (residueIndices q r (ε * (N i).val) (N i).val) := by
      constructor
      · simpa [residueIndices] using (ordConnected_Ioc :
          OrdConnected (Ioc ⌊(ε * (N i).val - (r : ℝ)) / q.val⌋
            ⌊((N i).val - (r : ℝ)) / q.val⌋))
      · exact fun m hm => Ioc_subset_Icc_self (mem_residueIndices.mp hm)
    have hsum := hi _ ha
    simpa [phaseMean, normalizedSum, phaseValue, mul_comm Complex.I, norm_div,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _)] using hsum
  have hl : Tendsto L atTop (Bornology.cobounded _) := by
    rw [← tendsto_norm_atTop_iff_cobounded]
    exact hLtop
  have hi := (Metric.tendsto_nhds.mp ((combinationIntegral_decay K).comp hl)) η hη
  obtain ⟨i, his, hii⟩ := (hs.and hi).exists
  exact (not_le_of_gt (by simpa [dist_zero_right] using hii)) (hbad i his)

open MeasureTheory

open private phaseDerivative hasDerivAt_combinationPhase hasDerivAt_phaseExp
  intervalIntegrable_phaseExp from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.IntegralDecay

private theorem phaseValue_lipschitz (K : ℕ) {a M : ℝ} (ha : 0 < a) (hM : 0 ≤ M) :
    ∃ D ≥ (0 : ℝ), ∀ (L : Fin (K + 1) → ℝ), ‖L‖ ≤ M →
      ∀ x ∈ Icc a (1 : ℝ), ∀ y ∈ Icc a (1 : ℝ),
        ‖phaseValue L y - phaseValue L x‖ ≤ D * |y - x| := by
  let D := ∑ j : Fin (K + 1), M * (a⁻¹) ^ (j.val + 1)
  have hD : 0 ≤ D := Finset.sum_nonneg fun _ _ => by positivity
  refine ⟨D, hD, fun L hL x hx y hy => ?_⟩
  rw [← Real.norm_eq_abs]
  refine Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun z hz => (hasDerivAt_phaseExp L (ne_of_gt (ha.trans_le hz.1))).hasDerivWithinAt)
    ?_ (convex_Icc _ _) hx hy
  intro z hz
  have hzpos : 0 < z := ha.trans_le hz.1
  simp only [norm_mul, Complex.norm_I, one_mul, Complex.norm_real]
  change ‖phaseDerivative L z‖ * ‖phaseValue L z‖ ≤ D
  rw [norm_phaseValue, mul_one]
  unfold phaseDerivative
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  have hj : |L j| ≤ M := (norm_le_pi_norm L j).trans hL
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    abs_of_pos (pow_pos (inv_pos.mpr hzpos) _)]
  gcongr
  exact hz.1

private theorem riemann_cell {f : ℝ → ℂ} {a b D : ℝ} (hab : a ≤ b)
    (hf : IntervalIntegrable f volume a b)
    (h : ∀ x ∈ Icc a b, ‖f b - f x‖ ≤ D * (b - a)) :
    ‖(b - a) • f b - ∫ x in a..b, f x‖ ≤ D * (b - a) * (b - a) := by
  rw [← intervalIntegral.integral_const, ← intervalIntegral.integral_sub
    intervalIntegrable_const hf]
  simpa [abs_of_nonneg (sub_nonneg.mpr hab)] using
    (intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := b)
      (f := fun x => f b - f x) (C := D * (b - a))
      (fun x hx => h x (by
        rw [uIoc_of_le hab] at hx
        exact Ioc_subset_Icc_self hx)))

private theorem riemann_grid {f : ℝ → ℂ} {u d D : ℝ} (hd : 0 < d)
    (hf : ∀ a b, IntervalIntegrable f volume a b)
    (n : ℕ)
    (h : ∀ x ∈ Icc u (u + n * d), ∀ y ∈ Icc u (u + n * d),
      ‖f y - f x‖ ≤ D * |y - x|)
    (hD : 0 ≤ D) :
    ‖(∑ i ∈ Finset.range n, d • f (u + (i + 1 : ℕ) * d)) -
      ∫ x in u..(u + n * d), f x‖ ≤ D * d * (n * d) := by
  induction n with
  | zero => simp
  | succ n ih =>
    let b := u + (n : ℝ) * d
    let c := u + (n + 1 : ℕ) * d
    have hcb : c = b + d := by simp [b, c, Nat.cast_add, add_mul]; ring
    have hub : u ≤ b := by dsimp [b]; exact le_add_of_nonneg_right (by positivity)
    have hbc : b ≤ c := by linarith
    have hsmall := ih (fun x hx y hy =>
      h x ⟨hx.1, hx.2.trans hbc⟩ y ⟨hy.1, hy.2.trans hbc⟩)
    have hlast := riemann_cell hbc (hf b c) fun x hx => by
      have hpoint := h x ⟨hub.trans hx.1, hx.2⟩ c ⟨hub.trans hbc, le_rfl⟩
      rw [abs_of_nonneg (sub_nonneg.mpr hx.2)] at hpoint
      exact hpoint.trans (mul_le_mul_of_nonneg_left (sub_le_sub_left hx.1 _) hD)
    have heq : c - b = d := by linarith
    rw [heq] at hlast
    rw [Finset.sum_range_succ]
    change ‖(_ + d • f c) - ∫ x in u..c, f x‖ ≤ _
    rw [← intervalIntegral.integral_add_adjacent_intervals (hf u b) (hf b c)]
    rw [show ∀ (s t v w : ℂ), s + t - (v + w) = (s - v) + (t - w) by intros; ring]
    refine (norm_add_le _ _).trans ((add_le_add hsmall hlast).trans_eq ?_)
    push_cast
    ring

-- Integrate over full mesh cells and bound the two endpoint integrals by their lengths.
private theorem bounded_phase_comparison (K : ℕ) (q : ShiftSpec.Positive) (r : ℤ)
    {ε M : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1) (hM : 0 ≤ M) :
    ∃ D ≥ (0 : ℝ), ∀ (N : ShiftSpec.Positive) (L : Fin (K + 1) → ℝ),
      ‖L‖ ≤ M → (q.val : ℝ) / N.val ≤ ε / 2 →
      ‖phaseMean L q r ε N.val - (1 / (q.val : ℂ)) * combinationIntegral K L‖
        ≤ ε + D / N.val := by
  obtain ⟨A, hA, hLip⟩ := phaseValue_lipschitz K (half_pos hε) hM
  refine ⟨A + 1, by positivity, fun N L hL hstep => ?_⟩
  let X : ℝ := N.val
  let Q : ℝ := q.val
  have hX : 0 < X := by dsimp [X]; exact_mod_cast N.pos
  have hQ : 0 < Q := by dsimp [Q]; exact_mod_cast q.pos
  have hQ₁ : 1 ≤ Q := by dsimp [Q]; exact_mod_cast Nat.succ_le_of_lt q.pos
  let d := Q / X
  have hd : 0 < d := div_pos hQ hX
  let a : ℤ := ⌊(ε * X - (r : ℝ)) / Q⌋
  let b : ℤ := ⌊(X - (r : ℝ)) / Q⌋
  have hab : a ≤ b := Int.floor_mono (by gcongr; exact mul_le_of_le_one_left hX.le hε')
  let u : ℝ := progression q.val r a / X
  let v : ℝ := progression q.val r b / X
  have hu : ε - d < u ∧ u ≤ ε := by
    obtain ⟨h₁, h₂⟩ := progression_floor_bounds q r (ε * X)
    refine ⟨(lt_div_iff₀ hX).mpr ?_, (div_le_iff₀ hX).mpr h₁⟩
    calc
      (ε - d) * X = ε * X - Q := by rw [sub_mul]; dsimp [d]; field_simp
      _ < progression q.val r a := h₂
  have hv : 1 - d < v ∧ v ≤ 1 := by
    obtain ⟨h₁, h₂⟩ := progression_floor_bounds q r X
    refine ⟨(lt_div_iff₀ hX).mpr ?_, (div_le_iff₀ hX).mpr (by simpa using h₁)⟩
    calc
      (1 - d) * X = X - Q := by rw [sub_mul, one_mul]; dsimp [d]; field_simp
      _ < progression q.val r b := h₂
  have hu₀ : ε / 2 ≤ u := by change d ≤ ε / 2 at hstep; linarith [hu.1]
  let n := (b - a).toNat
  have hcast : (n : ℤ) = b - a := Int.toNat_of_nonneg (sub_nonneg.mpr hab)
  have hv_eq : v = u + n * d := by
    have hreal := congrArg (fun z : ℤ => (z : ℝ)) hcast
    push_cast at hreal
    dsimp [u, v, d, progression, Q]
    rw [hreal]
    ring
  let f := phaseValue L
  have hf : ∀ x y, IntervalIntegrable f volume x y := intervalIntegrable_phaseExp L
  have hquad := riemann_grid hd hf n (fun x hx y hy =>
    hLip L hL x ⟨hu₀.trans hx.1, by rw [← hv_eq] at hx; exact hx.2.trans hv.2⟩
      y ⟨hu₀.trans hy.1, by rw [← hv_eq] at hy; exact hy.2.trans hv.2⟩) hA
  rw [← hv_eq] at hquad
  have hsum :
      (q.val : ℂ) * phaseMean L q r ε N.val =
        ∑ i ∈ Finset.range n, d • f (u + (i + 1 : ℕ) * d) := by
    unfold phaseMean residueIndices
    change (Q : ℂ) * ((∑ m ∈ Finset.Ioc a b,
      f (progression q.val r m / X)) / (X : ℂ)) = _
    rw [Int.Ioc_eq_finset_map, Finset.sum_map, ← mul_div_assoc, ← div_mul_eq_mul_div,
      Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Complex.real_smul]
    congr 1
    · dsimp [d]; push_cast; rfl
    · simp [Function.Embedding.trans_apply, u, d, progression, Q, Nat.cast_add]
      ring
  have hu' : 0 ≤ u := (half_pos hε).le.trans hu₀
  have huv : u ≤ v := by rw [hv_eq]; exact le_add_of_nonneg_right (by positivity)
  have hpiece (x y : ℝ) (hxy : x ≤ y) : ‖∫ z in x..y, f z‖ ≤ y - x := by
    simpa [abs_of_nonneg (sub_nonneg.mpr hxy)] using
      (intervalIntegral.norm_integral_le_of_norm_le_const (C := 1) (a := x) (b := y)
        (f := f) (fun z _ => (norm_phaseValue L z).le))
  have hwhole : combinationIntegral K L =
      (∫ z in (0 : ℝ)..u, f z) + (∫ z in u..v, f z) + ∫ z in v..1, f z := by
    rw [intervalIntegral.integral_add_adjacent_intervals (hf 0 u) (hf u v),
      intervalIntegral.integral_add_adjacent_intervals (hf 0 v) (hf v 1)]
    rfl
  have hnd : (n : ℝ) * d ≤ 1 := by linarith [hv.2, hu']
  have htotal : ‖(Q : ℂ) * phaseMean L q r ε N.val - combinationIntegral K L‖
      ≤ ε + (A + 1) * d := by
    rw [show (Q : ℂ) * phaseMean L q r ε N.val = _ from hsum, hwhole]
    rw [show ∀ (s a b c : ℂ), s - (a + b + c) = (s - b) - a - c by intros; ring]
    refine (norm_sub_le _ _).trans ((add_le_add ((norm_sub_le _ _).trans
      (add_le_add (hquad.trans (mul_le_of_le_one_right (mul_nonneg hA hd.le) hnd))
        (hpiece 0 u hu'))) (hpiece v 1 hv.2)).trans ?_)
    linarith [hu.2, hv.1]
  have heq : (Q : ℂ) * (phaseMean L q r ε N.val -
      (1 / (Q : ℂ)) * combinationIntegral K L) =
      (Q : ℂ) * phaseMean L q r ε N.val - combinationIntegral K L := by
    have hQc : (Q : ℂ) ≠ 0 := by exact_mod_cast hQ.ne'
    rw [mul_sub, ← mul_assoc, one_div, mul_inv_cancel₀ hQc, one_mul]
  rw [← heq, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hQ] at htotal
  change ‖phaseMean L q r ε N.val - (1 / (Q : ℂ)) * combinationIntegral K L‖
    ≤ ε + (A + 1) / X
  rw [mul_comm Q] at htotal
  have htotal := (le_div_iff₀ hQ).2 htotal
  refine htotal.trans ?_
  rw [add_div, mul_div_assoc, show d / Q = 1 / X by dsimp [d]; field_simp]
  rw [mul_one_div]
  exact add_le_add ((div_le_iff₀ hQ).mpr (le_mul_of_one_le_right hε.le hQ₁)) le_rfl


private theorem norm_exp_phase_sub_le (x y : ℝ) :
    ‖Complex.exp (Complex.I * (x : ℂ)) - Complex.exp (Complex.I * (y : ℂ))‖ ≤ |x - y| := by
  have h : Complex.exp (Complex.I * (x : ℂ)) - Complex.exp (Complex.I * (y : ℂ)) =
      Complex.exp (Complex.I * (y : ℂ)) *
        (Complex.exp (Complex.I * ((x - y : ℝ) : ℂ)) - 1) := by
    rw [mul_sub, mul_one, ← Complex.exp_add, Complex.ofReal_sub]
    congr 2
    ring
  rw [h, norm_mul, Complex.norm_exp_I_mul_ofReal, one_mul, ← Real.norm_eq_abs]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le

private noncomputable def normalizedTwistTerm {k : ℕ} (forms : AffineForms k)
    (N : ShiftSpec.Positive) (t : Fin k → ℝ) (n : ℤ) : ℂ :=
  if ∀ j, 0 < affineArgument forms j n then
    (∏ j, (ShiftSpec.twist (t j) (affineArgument forms j n).toNat : ℂ)) /
      ∏ j, (ShiftSpec.twist (t j) ((forms.slope j).val * N.val) : ℂ)
  else 0

private theorem norm_normalizedTwistTerm_le {k : ℕ} (forms : AffineForms k)
    (N : ShiftSpec.Positive) (t : Fin k → ℝ) (n : ℤ) :
    ‖normalizedTwistTerm forms N t n‖ ≤ 1 := by
  unfold normalizedTwistTerm
  split
  · simp
  · simp

private theorem normalizedTwistTerm_eq {k : ℕ} (forms : AffineForms k)
    (N : ShiftSpec.Positive) (t : Fin k → ℝ) (n : ℤ)
    (h : ∀ j, 0 < affineArgument forms j n) :
    normalizedTwistTerm forms N t n =
      Complex.exp (Complex.I * (normalizedAffinePhase forms N t n : ℂ)) := by
  rw [normalizedTwistTerm, ite_eq_left h, ← Finset.prod_div_distrib]
  simp only [normalizedAffinePhase, Complex.ofReal_sum, Finset.mul_sum, Complex.exp_sum]
  apply Finset.prod_congr rfl
  intro j _
  have hs : 0 < ((forms.slope j).val : ℝ) := by exact_mod_cast (forms.slope j).pos
  have hN : 0 < (N.val : ℝ) := by exact_mod_cast N.pos
  have hn : 0 < ((affineArgument forms j n : ℤ) : ℝ) := by exact_mod_cast h j
  have ha : (((affineArgument forms j n).toNat : ℕ) : ℝ) =
      ((forms.slope j).val : ℝ) * (n + affineRatio forms j) := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg (h j).le]
    unfold affineArgument AffineDataSpec.affineArgument affineRatio AffineDataSpec.affineRatio
    push_cast
    field_simp
  change (Circle.exp (t j * Real.log (↑(affineArgument forms j n).toNat)) : ℂ) /
      (Circle.exp (t j * Real.log (↑((forms.slope j).val * N.val)))) =
        Complex.exp (Complex.I * (↑(t j * Real.log ((↑n + affineRatio forms j) / ↑N.val))))
  rw [Circle.coe_exp, Circle.coe_exp, ← Complex.exp_sub]
  have heq : ((affineArgument forms j n).toNat : ℝ) / (((forms.slope j).val * N.val : ℕ) : ℝ)
      = ((n : ℝ) + affineRatio forms j) / N.val := by
    rw [Nat.cast_mul, ha]
    field_simp
  rw [← heq, Real.log_div (by exact_mod_cast (Int.pos_iff_toNat_pos.mp (h j)).ne') (by positivity)]
  push_cast
  congr 1
  ring

private theorem affineArgument_pos_of_ratio {k : ℕ} (forms : AffineForms k) (n : ℤ)
    (j : Fin k) (h : 0 < (n : ℝ) + affineRatio forms j) :
    0 < affineArgument forms j n := by
  have hs : 0 < ((forms.slope j).val : ℝ) := by exact_mod_cast (forms.slope j).pos
  have heq : ((affineArgument forms j n : ℤ) : ℝ) =
      ((forms.slope j).val : ℝ) * ((n : ℝ) + affineRatio forms j) := by
    unfold affineArgument AffineDataSpec.affineArgument affineRatio AffineDataSpec.affineRatio
    push_cast
    field_simp
  exact_mod_cast (heq ▸ mul_pos hs h : 0 < ((affineArgument forms j n : ℤ) : ℝ))

private theorem affineTwistMean_comparison {k : ℕ} (forms : AffineForms k)
    (K : ℕ) (q : ShiftSpec.Positive) (r : ℤ) {C ε : ℝ}
    (hC : 0 ≤ C) (hε : 0 < ε) (hε' : ε ≤ 1) :
    ∃ D ≥ (0 : ℝ), ∃ N₀ : ℕ, ∀ (N : ShiftSpec.Positive) (t : Fin k → ℝ),
      N₀ ≤ N.val → (∀ j, |t j| ≤ C * (N.val : ℝ) ^ K) →
        ‖affineTwistMean forms q r N t -
          phaseMean (affineCoefficients forms N K t) q r ε N.val‖ ≤ ε + D / N.val := by
  obtain ⟨A, hA, N₁, hTaylor⟩ := affinePhaseTaylor forms K C ε hC hε
  obtain ⟨N₂, hN₂⟩ := exists_nat_gt ((∑ j, |affineRatio forms j|) / ε)
  refine ⟨1 + 2 * A, by positivity, max N₁ N₂, fun N t hN ht => ?_⟩
  let X : ℝ := N.val
  let Q : ℝ := q.val
  have hX : 0 < X := by dsimp [X]; exact_mod_cast N.pos
  have hX₁ : 1 ≤ X := by dsimp [X]; exact_mod_cast Nat.succ_le_of_lt N.pos
  have hQ₁ : 1 ≤ Q := by dsimp [Q]; exact_mod_cast Nat.succ_le_of_lt q.pos
  have hεX := mul_pos hε hX
  have hεN : ε * X ≤ X := mul_le_of_le_one_left hX.le hε'
  have hratios : (∑ j, |affineRatio forms j|) < ε * X := by
    have h := (div_lt_iff₀ hε).1 (hN₂.trans_le
      (show (N₂ : ℝ) ≤ X by dsimp [X]; exact_mod_cast (le_max_right N₁ N₂).trans hN))
    linarith
  have hmean :
      affineTwistMean forms q r N t =
        (∑ m ∈ residueIndices q r 0 X,
          normalizedTwistTerm forms N t ((q.val : ℤ) * m + r)) / (X : ℂ) := by
    unfold affineTwistMean
    rw [mul_comm (N.val : ℂ), ← div_div, Finset.sum_div]
    congr 1
    apply Finset.sum_congr rfl
    intro m _
    unfold normalizedTwistTerm
    unfold affineArgument
    split <;> simp_all
  let F : ℤ → ℂ := fun m => normalizedTwistTerm forms N t ((q.val : ℤ) * m + r)
  let G : ℤ → ℂ := fun m =>
    phaseValue (affineCoefficients forms N K t) (progression q.val r m / X)
  rw [hmean, sum_residueIndices_split q r hεX.le hεN]
  unfold phaseMean
  change ‖((∑ m ∈ residueIndices q r 0 (ε * X), F m) +
      ∑ m ∈ residueIndices q r (ε * X) X, F m) / (X : ℂ) -
      (∑ m ∈ residueIndices q r (ε * X) X, G m) / (X : ℂ)‖ ≤ _
  rw [← sub_div, add_sub_assoc, ← Finset.sum_sub_distrib, norm_div, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos hX]
  have hhead : ‖∑ m ∈ residueIndices q r 0 (ε * X), F m‖ ≤ ε * X + 1 := by
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (fun m _ => norm_normalizedTwistTerm_le
      forms N t ((q.val : ℤ) * m + r))).trans ?_)
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
    have h := residueIndices_card_le q r hεX.le
    rw [sub_zero] at h
    have hcard : 0 ≤ ((residueIndices q r 0 (ε * X)).card : ℝ) := by positivity
    have := mul_nonneg (sub_nonneg.mpr hQ₁) hεX.le
    apply (le_of_mul_le_mul_right _ (show 0 < Q from zero_lt_one.trans_le hQ₁))
    nlinarith
  have hcard : ((residueIndices q r (ε * X) X).card : ℝ) ≤ 2 * X := by
    have h' := residueIndices_card_le q r hεN
    have := mul_nonneg (sub_nonneg.mpr hQ₁) hX.le
    have := mul_nonneg (sub_nonneg.mpr hQ₁) (sub_nonneg.mpr hX₁)
    apply (le_of_mul_le_mul_right _ (show 0 < Q from zero_lt_one.trans_le hQ₁))
    nlinarith
  have htail : ‖∑ m ∈ residueIndices q r (ε * X) X, (F m - G m)‖ ≤ 2 * A := by
    refine (norm_sum_le _ _).trans
      ((Finset.sum_le_sum (g := fun _ => A / X) (fun m hm => ?_)).trans ?_)
    · let n : ℤ := (q.val : ℤ) * m + r
      have heq : (n : ℝ) = progression q.val r m := by simp [n, progression]
      have hm' := mem_residueIndices.mp hm
      rw [← heq] at hm'
      have hp (j : Fin k) : 0 < affineArgument forms j n := by
        apply affineArgument_pos_of_ratio
        have hj : |affineRatio forms j| ≤ ∑ i, |affineRatio forms i| :=
          Finset.single_le_sum (f := fun i => |affineRatio forms i|) (fun i _ => abs_nonneg _) (Finset.mem_univ j)
        linarith [hm'.1, (abs_le.mp hj).1, hratios]
      change ‖normalizedTwistTerm forms N t n - G m‖ ≤ A / X
      rw [normalizedTwistTerm_eq forms N t n hp]
      dsimp [G, phaseValue]
      rw [← heq]
      exact (norm_exp_phase_sub_le _ _).trans
        (hTaylor N ((le_max_left N₁ N₂).trans hN) t ht n hm'.1.le hm'.2)
    · rw [Finset.sum_const, nsmul_eq_mul]
      calc
        _ ≤ (2 * X) * (A / X) := mul_le_mul_of_nonneg_right hcard (div_nonneg hA hX.le)
        _ = _ := by field_simp
  refine (div_le_div_of_nonneg_right ((norm_add_le _ _).trans (add_le_add hhead htail))
    hX.le).trans_eq ?_
  change (ε * X + 1 + 2 * A) / X = ε + (1 + 2 * A) / X
  field_simp
  ring

private theorem affineCoefficients_growth_bound {k : ℕ} (forms : AffineForms k) (K : ℕ)
    {C : ℝ} (hC : 0 ≤ C) :
    ∃ B > (0 : ℝ), ∀ (N : ShiftSpec.Positive) (t : Fin k → ℝ),
      (∀ j, |t j| ≤ C * (N.val : ℝ) ^ K) →
        ‖affineCoefficients forms N K t‖ ≤ B * (N.val : ℝ) ^ K := by
  let B₀ (l : Fin (K + 1)) : ℝ := ∑ j, C * |affineRatio forms j| ^ l.val
  have hb (l : Fin (K + 1)) : 0 ≤ B₀ l := Finset.sum_nonneg fun j _ => by positivity
  let B := 1 + ∑ l, B₀ l
  have hB : 0 < B := add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun l _ => hb l)
  refine ⟨B, hB, fun N t ht => (pi_norm_le_iff_of_nonneg (by positivity)).mpr (fun l => ?_)⟩
  have hN : 0 < (N.val : ℝ) := by exact_mod_cast N.pos
  have hN₁ : 1 ≤ (N.val : ℝ) := by exact_mod_cast Nat.succ_le_of_lt N.pos
  have hden : 1 ≤ (N.val : ℝ) ^ l.val := one_le_pow₀ hN₁
  simp only [affineCoefficients, AffineFactorsSpec.affineCoefficients, Real.norm_eq_abs,
    abs_div, abs_of_pos (pow_pos hN _)]
  calc
    _ ≤ |∑ j, t j * affineRatio forms j ^ l.val| :=
      (div_le_iff₀ (pow_pos hN _)).mpr (le_mul_of_one_le_right (abs_nonneg _) hden)
    _ ≤ ∑ j, |t j * affineRatio forms j ^ l.val| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ B₀ l * (N.val : ℝ) ^ K := by
      dsimp [B₀]
      rw [Finset.sum_mul]
      apply Finset.sum_le_sum
      intro j _
      rw [abs_mul, abs_pow, mul_right_comm]
      gcongr
      exact ht j
    _ ≤ B * (N.val : ℝ) ^ K := by
      gcongr
      exact (Finset.single_le_sum (fun i _ => hb i) (Finset.mem_univ l)).trans
        (le_add_of_nonneg_left zero_le_one)

/-- The normalized twist average on a fixed residue class has the expected density factor. -/
theorem affineTwistAsymptotic : affineTwistAsymptoticStatement := by
  intro k forms K C q r _ hC η hη
  let ε := min (η / 8) (1 / 2)
  have hε : 0 < ε := lt_min (by positivity) (by norm_num)
  have hε' : ε ≤ 1 := (min_le_right _ _).trans (by norm_num)
  have hηε : ε ≤ η / 8 := min_le_left _ _
  obtain ⟨B, hB, hgrowth⟩ := affineCoefficients_growth_bound forms K hC
  obtain ⟨M, N₁, hlarge⟩ := large_phase_bound K q r hε hB hε
  obtain ⟨D, hD, hsmall⟩ := bounded_phase_comparison K q r hε hε' (le_max_right M 0)
  obtain ⟨A, hA, N₂, hTaylor⟩ := affineTwistMean_comparison forms K q r hC hε hε'
  obtain ⟨N₃, hN₃⟩ := exists_nat_gt ((2 * (q.val : ℝ) + D + A) / ε)
  refine ⟨max (max N₁ N₂) N₃, fun N hN t ht => ?_⟩
  let X : ℝ := N.val
  have hX : 0 < X := by dsimp [X]; exact_mod_cast N.pos
  have hX₃ : (N₃ : ℝ) ≤ X := by
    dsimp [X]
    exact_mod_cast (le_max_right (max N₁ N₂) N₃).trans hN
  have hx := (div_lt_iff₀ hε).1 (hN₃.trans_le hX₃)
  have hstep : (q.val : ℝ) / X ≤ ε / 2 := (div_le_iff₀ hX).2 (by linarith)
  have hD' : D / X ≤ ε := (div_le_iff₀ hX).2 (by linarith [show 0 ≤ (q.val : ℝ) by positivity])
  have hA' : A / X ≤ ε := (div_le_iff₀ hX).2 (by linarith [show 0 ≤ (q.val : ℝ) by positivity])
  let L := affineCoefficients forms N K t
  have hcompare : ‖affineTwistMean forms q r N t - phaseMean L q r ε X‖ ≤ 2 * ε :=
    (hTaylor N t ((le_max_right N₁ N₂).trans ((le_max_left _ _).trans hN)) ht).trans
      (by linarith)
  have hmodel : ‖phaseMean L q r ε X - (1 / (q.val : ℂ)) * combinationIntegral K L‖
      ≤ 2 * ε := by
    by_cases hl : M ≤ ‖L‖
    · obtain ⟨hs, hi⟩ := hlarge N L ((le_max_left N₁ N₂).trans
        ((le_max_left _ _).trans hN)) hl (hgrowth N t ht)
      have hq : 1 ≤ (q.val : ℝ) := by exact_mod_cast Nat.succ_le_of_lt q.pos
      have hscale : ‖(1 / (q.val : ℂ)) * combinationIntegral K L‖ ≤ ε := by
        rw [norm_mul, norm_div, norm_one, Complex.norm_natCast]
        exact (mul_le_of_le_one_left (norm_nonneg _) ((div_le_one (zero_lt_one.trans_le hq)).2 hq)).trans hi.le
      exact (norm_sub_le _ _).trans (by linarith)
    · have hb : ‖L‖ ≤ max M 0 := (le_of_lt (lt_of_not_ge hl)).trans (le_max_left _ _)
      exact (hsmall N L hb hstep).trans (by linarith)
  change ‖affineTwistMean forms q r N t -
    (1 / (q.val : ℂ)) * combinationIntegral K L‖ < η
  rw [← sub_add_sub_cancel (affineTwistMean forms q r N t) (phaseMean L q r ε X)]
  exact (norm_add_le _ _).trans_lt ((add_le_add hcompare hmodel).trans_lt (by linarith))

end ComplexShiftLimits
