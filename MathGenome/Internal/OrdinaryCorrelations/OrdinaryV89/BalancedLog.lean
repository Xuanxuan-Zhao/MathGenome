import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.BalancedLog
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.AffineCubeCounts
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.AffineCubeCs
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.PartialLog
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

open Filter Finset
open scoped BigOperators Topology

namespace OrdinaryV89

namespace BalancedLog
abbrev BalancedLogCancellation := OrdinaryV89.BalancedLogCancellation
end BalancedLog

noncomputable section

open LocalUniformity (CubeVertex finiteAverage)
open LocalUniformity.CubeSpec
open AffineCubeCounts (integerCollisions)
open AffineCubeCs (intervalGowers_bounds intervalCube_power)

private theorem logAverage_sub (X W : ℝ) (a d : ArithmeticSequence) :
    logAverage X W (fun n => a n - d n) = logAverage X W a - logAverage X W d := by
  simp only [logAverage, sub_div, sum_sub_distrib]

private theorem uniformLog_shift_one (a : ArithmeticSequence)
    (ha : ∀ n, 0 < n → ‖a n‖ ≤ 1) (h : UniformLogConvergence a 0) :
    UniformLogConvergence (fun n => a (n + 1)) 0 := by
  rw [uniformLogConvergence_iff] at h ⊢
  intro ε hε
  obtain ⟨W₀, hW₀, hW⟩ := h (ε / 2) (by positivity)
  let d : ArithmeticSequence := fun n => a (n + 1) - a n
  have hp (t : ℝ) (_ : 1 ≤ t) : ‖∑ n ∈ prefixIndices t, d n‖ ≤ 0 * t + 2 := by
    have heq : (∑ n ∈ prefixIndices t, d n) = a (⌊t⌋₊ + 1) - a 1 := by
      change (∑ n ∈ Icc 1 ⌊t⌋₊, d n) = _
      rw [← Ico_add_one_right_eq_Icc, sum_Ico_eq_sum_range, Nat.add_sub_cancel]
      simpa [d, add_comm 1, add_assoc] using
        (sum_range_sub (fun n => a (n + 1)) ⌊t⌋₊)
    rw [heq, zero_mul, zero_add]
    exact (norm_sub_le _ _).trans (by linarith [ha (⌊t⌋₊ + 1) (by omega), ha 1 (by omega)])
  refine ⟨max W₀ (Real.exp (12 / ε + 1)), hW₀.trans (le_max_left ..), ?_⟩
  intro X W h₀ hX
  have h₁ := (le_max_left W₀ (Real.exp (12 / ε + 1))).trans h₀
  have h₂ : 2 ≤ W := hW₀.trans h₁
  have hlog : 0 < log W := Real.log_pos (by linarith)
  have hbig : 12 / ε + 1 ≤ log W :=
    (Real.le_log_iff_exp_le (by linarith)).mpr ((le_max_right ..).trans h₀)
  have hd : ‖logAverage X W d‖ < ε / 2 := by
    have hh := logWindow_weighted_sum_bound d 0 2 (by norm_num) (by norm_num) hp X W h₂ hX
    simp only [zero_mul, zero_add] at hh
    rw [logAverage, norm_div, Complex.norm_real, Real.norm_of_nonneg hlog.le]
    apply (div_lt_iff₀ hlog).mpr
    have hlt : 12 / ε < log W := by linarith
    have := (div_lt_iff₀ hε).mp hlt
    linarith
  have heq := logAverage_sub X W (fun n => a (n + 1)) a
  change logAverage X W d = _ at heq
  rw [sub_zero]
  calc
    ‖logAverage X W (fun n => a (n + 1))‖ =
        ‖logAverage X W d + logAverage X W a‖ := by rw [heq, sub_add_cancel]
    _ ≤ ‖logAverage X W d‖ + ‖logAverage X W a‖ := norm_add_le _ _
    _ < ε := by
      have ha' : ‖logAverage X W a‖ < ε / 2 := by simpa using hW X W h₁ hX
      linarith


private theorem uniformLog_shift (a : ArithmeticSequence)
    (ha : ∀ n, 0 < n → ‖a n‖ ≤ 1) (h : UniformLogConvergence a 0) (k : ℕ) :
    UniformLogConvergence (fun n => a (n + k)) 0 := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    simpa [Nat.succ_eq_add_one, add_assoc, add_comm 1] using
      uniformLog_shift_one (fun n => a (n + k)) (fun n hn => ha _ (by omega)) ih

private theorem norm_cubeCorrelation_le {s : ℕ} {b : ArithmeticSequence}
    (hb : OneBounded b) (h : Fin s → ℤ) (n : ℕ) : ‖cubeCorrelation b h n‖ ≤ 1 := by
  simp only [cubeCorrelation, cornerProduct, norm_prod]
  apply prod_le_one₀ (fun _ _ => norm_nonneg _) fun ω _ => ?_
  unfold conjugateAt
  split <;> simpa [LocalUniformity.conjugate, K] using zeroExtend_mem_K b hb (position (n : ℤ) h ω)

private def cubeTerm {s : ℕ} (b : ArithmeticSequence) (c : CubeTuple s) :
    ArithmeticSequence := fun n =>
  cornerProduct (fun _ i => zeroExtend b ((n : ℤ) + i)) c.1 c.2

private theorem cubeTerm_shift {s m : ℕ} {b : ArithmeticSequence} {c : CubeTuple s}
    (hc : c ∈ cubes s m) :
    cubeTerm b c = fun n => cubeCorrelation b c.2 (n + c.1.toNat) := by
  have h0 := ((mem_cubes.mp hc) (∅ : CubeVertex s)).1
  simp only [sum_empty, add_zero] at h0
  funext n
  simp only [cubeTerm, cubeCorrelation, cornerProduct, position,
    Nat.cast_add, Int.toNat_of_nonneg h0, add_assoc]

private theorem cubeTerm_uniform {s m : ℕ} {b : ArithmeticSequence}
    (hb : OneBounded b) (hs : 2 ≤ s) (h : BalancedLogCancellation b)
    {c : CubeTuple s} (hc : c ∈ cubes s m) (hd : c ∉ integerCollisions s m) :
    UniformLogConvergence (cubeTerm b c) 0 := by
  have hinj : DistinctCubeShifts c.2 := by
    have h' : Function.Injective (position c.1 c.2) := by
      by_contra! hh
      apply hd
      classical
      exact mem_filter.mpr ⟨hc, hh⟩
    intro v w hw
    apply h'
    simpa [position] using congrArg (fun z : ℤ => c.1 + z) hw
  rw [cubeTerm_shift hc]
  exact uniformLog_shift _ (fun n _ => norm_cubeCorrelation_le hb _ n) (h s hs c.2 hinj) _

private theorem cubeTerm_bound {s m : ℕ} {b : ArithmeticSequence}
    (hb : OneBounded b) {c : CubeTuple s} (hc : c ∈ cubes s m) (n : ℕ) :
    ‖cubeTerm b c n‖ ≤ 1 := by
  rw [cubeTerm_shift hc]
  exact norm_cubeCorrelation_le hb _ _

private theorem local_bounds {s m : ℕ} {b : ArithmeticSequence}
    (hb : OneBounded b) (hs : 0 < s) (n : ℕ) :
    0 ≤ A s m b n ∧ A s m b n ≤ 1 :=
  intervalGowers_bounds (blockInterval m) _ hs (fun _ _ => zeroExtend_mem_K b hb _)

private theorem local_power (s m : ℕ) (b : ArithmeticSequence) (hs : 0 < s) (n : ℕ) :
    A s m b n ^ (2 ^ s : ℕ) =
      (∑ c ∈ cubes s m, (cubeTerm b c n).re) / ((cubes s m).card : ℝ) := by
  have h := (intervalCube_power (blockInterval m)
    (fun i => zeroExtend b ((n : ℤ) + i)) hs).2.2
  have hr := congrArg Complex.re h
  simpa [intervalCubeMean, finiteAverage, cubeTerm, cubes, A, blockGowers,
    expect_eq_sum_div_card, Complex.div_natCast_re, Complex.re_sum,
    ← Complex.ofReal_pow, Complex.ofReal_re] using hr.symm

private def windowWeight (W : ℝ) (n : ℕ) : ℝ := (1 / (n : ℝ)) / log W

private def windowMean (X W : ℝ) (f : ℕ → ℝ) : ℝ :=
  ∑ n ∈ logWindow X W, windowWeight W n * f n

private theorem windowWeight_nonneg {W : ℝ} (hW : 2 ≤ W) (n : ℕ) :
    0 ≤ windowWeight W n :=
  div_nonneg (by positivity) (Real.log_nonneg (by linarith))

private theorem windowMean_eq (X W : ℝ) (f : ℕ → ℝ) :
    windowMean X W f = (∑ n ∈ logWindow X W, f n / (n : ℝ)) / log W := by
  simp only [div_eq_mul_inv, sum_mul]
  apply sum_congr rfl
  intro n _
  unfold windowWeight
  ring

private theorem windowMean_re (X W : ℝ) (f : ArithmeticSequence) :
    windowMean X W (fun n => (f n).re) = (logAverage X W f).re := by
  rw [windowMean_eq, logAverage, Complex.div_ofReal_re, Complex.re_sum]
  congr 1
  exact sum_congr rfl fun n _ => by simp [Complex.div_natCast_re]

private theorem windowMean_A (s m : ℕ) (b : ArithmeticSequence) (x R : ℝ) (hR : R ≠ 0) :
    windowMean (R * x) R (A s m b) = logCubeAverage s m b x R := by
  rw [windowMean_eq]
  simp [logWindow, logCubeAverage, hR]

private theorem mass_bounds {X W : ℝ} (hW : 2 ≤ W) (hX : W ≤ X) (hl : 2 ≤ log W) :
    1 / 2 ≤ windowMean X W (fun _ => 1) ∧ windowMean X W (fun _ => 1) ≤ 2 := by
  have h := abs_le.mp (harmonic_mass_logWindow X W hW hX)
  rw [windowMean_eq]
  constructor
  · apply (le_div_iff₀ (by linarith : 0 < log W)).mpr
    linarith [h.1]
  · apply (div_le_iff₀ (by linarith : 0 < log W)).mpr
    linarith [h.2]

private theorem logAverage_norm_le_mass {X W : ℝ} (hW : 2 ≤ W)
    (f : ArithmeticSequence) (hf : ∀ n, ‖f n‖ ≤ 1) :
    ‖logAverage X W f‖ ≤ windowMean X W (fun _ => 1) := by
  have hlog : 0 < log W := Real.log_pos (by linarith)
  rw [logAverage, norm_div, Complex.norm_real, Real.norm_of_nonneg hlog.le, windowMean_eq]
  apply div_le_div_of_nonneg_right _ hlog.le
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro n _
  rw [norm_div]
  simp only [Complex.norm_natCast]
  exact div_le_div_of_nonneg_right (hf n) (by positivity)

private theorem windowMean_power (s m : ℕ) (b : ArithmeticSequence) (hs : 0 < s) (X W : ℝ) :
    windowMean X W (fun n => A s m b n ^ (2 ^ s : ℕ)) =
      (∑ c ∈ cubes s m, (logAverage X W (cubeTerm b c)).re) / ((cubes s m).card : ℝ) := by
  simp only [← windowMean_re, windowMean, local_power s m b hs]
  simp only [div_eq_mul_inv, sum_mul, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro c _
  apply sum_congr rfl
  intro n _
  rw [mul_assoc]

private theorem power_mean_window {X W : ℝ} (hW : 2 ≤ W) (hX : W ≤ X) (hl : 2 ≤ log W)
    (f : ℕ → ℝ) (hf : ∀ n, 0 ≤ f n) {p : ℕ} (hp : 1 ≤ p)
    {D : ℝ} (hD : windowMean X W (fun n => f n ^ p) ≤ D) :
    windowMean X W f ≤ 2 * (2 * D) ^ ((p : ℝ)⁻¹) := by
  let M := windowMean X W (fun _ => 1)
  have hM := mass_bounds hW hX hl
  change 1 / 2 ≤ M ∧ M ≤ 2 at hM
  have hMp : 0 < M := by linarith [hM.1]
  have hsum (g : ℕ → ℝ) :
      (∑ n ∈ logWindow X W, (windowWeight W n / M) * g n) = windowMean X W g / M := by
    simp only [windowMean, div_eq_mul_inv, sum_mul]
    exact sum_congr rfl fun n _ => by ring
  have hj := Real.arith_mean_le_rpow_mean (logWindow X W) (fun n => windowWeight W n / M)
    f (fun n _ => div_nonneg (windowWeight_nonneg hW n) hMp.le)
    (by simpa only [mul_one] using (hsum (fun _ => 1)).trans (div_self hMp.ne'))
    (fun n _ => hf n) (by exact_mod_cast hp : (1 : ℝ) ≤ (p : ℝ))
  simp only [Real.rpow_natCast, hsum, one_div] at hj
  have hnon : 0 ≤ windowMean X W (fun n => f n ^ p) :=
    sum_nonneg fun n _ => mul_nonneg (windowWeight_nonneg hW n) (pow_nonneg (hf n) _)
  have hD' : windowMean X W (fun n => f n ^ p) / M ≤ 2 * D := by
    apply (div_le_iff₀ hMp).mpr
    have := mul_le_mul_of_nonneg_left hM.1 (show 0 ≤ 2 * D by linarith)
    linarith only [this, hD]
  have hr := Real.rpow_le_rpow (div_nonneg hnon hMp.le) hD'
    (inv_nonneg.mpr (Nat.cast_nonneg p))
  calc
    windowMean X W f ≤ (2 * D) ^ ((p : ℝ)⁻¹) * M :=
      (div_le_iff₀ hMp).mp (hj.trans hr)
    _ ≤ 2 * (2 * D) ^ ((p : ℝ)⁻¹) := by
      exact (mul_le_mul_of_nonneg_left hM.2
        (Real.rpow_nonneg (show 0 ≤ 2 * D by linarith) ((p : ℝ)⁻¹))).trans_eq (mul_comm _ _)

private theorem eventual_cube_terms {s m : ℕ} {b : ArithmeticSequence}
    (hb : OneBounded b) (hs : 2 ≤ s) (h : BalancedLogCancellation b) {δ : ℝ} (hδ : 0 < δ) :
    ∃ W₀ : ℝ, 2 ≤ W₀ ∧ ∀ X W : ℝ, W₀ ≤ W → W ≤ X →
      ∀ c ∈ cubes s m, c ∉ integerCollisions s m →
        ‖logAverage X W (cubeTerm b c)‖ ≤ δ := by
  apply (eventually_logWindows _).mp
  apply (eventually_all_finset (cubes s m)).mpr
  intro c hc
  by_cases hd : c ∈ integerCollisions s m
  · exact Eventually.of_forall fun _ hne => (hne hd).elim
  · have hlim := (uniformLogConvergence_iff _ _).mp (cubeTerm_uniform hb hs h hc hd) δ hδ
    obtain ⟨T, hT, h⟩ := hlim
    apply (eventually_logWindows (fun X W => c ∉ integerCollisions s m →
      ‖logAverage X W (cubeTerm b c)‖ ≤ δ)).mpr
    exact ⟨T, hT, fun X W hW hX _ => by simpa using (h X W hW hX).le⟩

private theorem cube_card_pos (s m : ℕ) (hm : 0 < m) : 0 < (cubes s m).card := by
  have hc := (AffineCubeCounts.cube_count s m hm).1
  by_contra! h
  have hzero : (cubes s m).card = 0 := Nat.eq_zero_of_le_zero h
  rw [hzero, mul_zero] at hc
  exact (not_le_of_gt (pow_pos hm (s + 1))) hc

private theorem windowMean_power_bound {s m : ℕ} {b : ArithmeticSequence}
    (hb : OneBounded b) (hs : 0 < s) (hm : 0 < m) {X W δ : ℝ}
    (hW : 2 ≤ W) (hX : W ≤ X) (hl : 2 ≤ log W) (hδ : 0 ≤ δ)
    (hgood : ∀ c ∈ cubes s m, c ∉ integerCollisions s m →
        ‖logAverage X W (cubeTerm b c)‖ ≤ δ) :
    windowMean X W (fun n => A s m b n ^ (2 ^ s : ℕ)) ≤
      δ + 2 * ((integerCollisions s m).card : ℝ) / ((cubes s m).card : ℝ) := by
  classical
  have hpos : (0 : ℝ) < (cubes s m).card := by exact_mod_cast cube_card_pos s m hm
  have hbad (c : CubeTuple s) (hc : c ∈ cubes s m) :
      ‖logAverage X W (cubeTerm b c)‖ ≤ 2 :=
    (logAverage_norm_le_mass hW _ (cubeTerm_bound hb hc)).trans (mass_bounds hW hX hl).2
  let P : CubeTuple s → Prop := fun c => ¬Function.Injective (position c.1 c.2)
  have hfilter : integerCollisions s m = (cubes s m).filter P := rfl
  have hsum : (∑ c ∈ cubes s m, (logAverage X W (cubeTerm b c)).re) ≤
      (cubes s m).card * δ + 2 * (integerCollisions s m).card := by
    calc
      _ ≤ ∑ c ∈ cubes s m, (δ + if P c then (2 : ℝ) else 0) := by
        apply sum_le_sum
        intro c hc
        apply (Complex.re_le_norm _).trans
        by_cases hp : P c
        · rw [ite_eq_left hp]
          linarith [hbad c hc]
        · rw [ite_eq_right hp, add_zero]
          exact hgood c hc (by rw [hfilter, mem_filter]; exact fun h => hp h.2)
      _ = _ := by
        rw [sum_add_distrib, ← sum_filter, hfilter, sum_const, sum_const, nsmul_eq_mul,
          nsmul_eq_mul]
        ring
  rw [windowMean_power s m b hs]
  apply (div_le_iff₀ hpos).mpr
  convert hsum using 1
  field_simp

private theorem Q_bounds {s m : ℕ} {b : ArithmeticSequence}
    (hb : OneBounded b) (hs : 0 < s) {R : ℝ} (hR : 2 ≤ R) (hl : 2 ≤ log R) :
    0 ≤ Q s m b R ∧ Q s m b R ≤ 2 := by
  have h : ∀ᶠ x : ℝ in atTop, 0 ≤ logCubeAverage s m b x R ∧ logCubeAverage s m b x R ≤ 2 := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    have hRx : R ≤ R * x := le_mul_of_one_le_right (by linarith) hx
    rw [← windowMean_A s m b x R (by linarith)]
    refine ⟨sum_nonneg (fun n _ => mul_nonneg (windowWeight_nonneg hR n)
      (local_bounds hb hs n).1), ?_⟩
    exact (sum_le_sum (fun n _ => mul_le_mul_of_nonneg_left
      (local_bounds hb hs n).2 (windowWeight_nonneg hR n))).trans (mass_bounds hR hRx hl).2
  refine ⟨?_, limsup_le_of_le (isCoboundedUnder_le_of_eventually_le atTop (h.mono fun _ => And.left))
    (h.mono fun _ => And.right)⟩
  apply le_limsup_of_le (u := fun x => logCubeAverage s m b x R)
    ⟨2, h.mono fun _ => And.right⟩
  intro a ha
  obtain ⟨x, hx, hxa⟩ := (h.and ha).exists
  exact hx.1.trans hxa

private theorem eventually_Q_bounds {s m : ℕ} {b : ArithmeticSequence}
    (hb : OneBounded b) (hs : 0 < s) :
    ∀ᶠ R : ℝ in atTop, 0 ≤ Q s m b R ∧ Q s m b R ≤ 2 := by
  filter_upwards [eventually_ge_atTop (2 : ℝ), eventually_ge_atTop (Real.exp 2)] with R hR he
  exact Q_bounds hb hs hR ((Real.le_log_iff_exp_le (by linarith)).mpr he)

theorem balancedLog_limsup_bound : BalancedLogSpec.limsupBoundStatement := by
  intro s hs
  obtain ⟨D, hD, hcount⟩ := AffineCubeCounts.integer_collision_bound s
  let r : ℝ := (2 ^ s : ℝ)⁻¹
  refine ⟨2 * (2 * (1 + 2 * D)) ^ r, by positivity, ?_⟩
  intro b hb hc m hm
  have hs' : 0 < s := by omega
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  obtain ⟨W₀, hW₀, hgood⟩ := eventual_cube_terms hb hs hc (m := m)
    (δ := 1 / (m : ℝ)) (by positivity)
  apply limsup_le_of_le (isCoboundedUnder_le_of_eventually_le atTop
    ((eventually_Q_bounds (m := m) hb hs').mono fun _ => And.left))
  filter_upwards [eventually_ge_atTop W₀, eventually_ge_atTop (Real.exp 2)] with R hR he
  have hR₂ := hW₀.trans hR
  have hlog := (Real.le_log_iff_exp_le (show 0 < R by linarith)).mpr he
  have hlower : ∀ᶠ x : ℝ in atTop, 0 ≤ logCubeAverage s m b x R := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with x _
    rw [← windowMean_A s m b x R (by linarith)]
    exact sum_nonneg fun n _ => mul_nonneg (windowWeight_nonneg hR₂ n) (local_bounds hb hs' n).1
  apply limsup_le_of_le (isCoboundedUnder_le_of_eventually_le atTop hlower)
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
  have hRx : R ≤ R * x := le_mul_of_one_le_right (by linarith) hx
  have hpower := windowMean_power_bound hb hs' hm hR₂ hRx hlog (by positivity)
    (hgood (R * x) R hR hRx)
  have hpower' : windowMean (R * x) R (fun n => A s m b n ^ (2 ^ s : ℕ)) ≤
      (1 + 2 * D) / (m : ℝ) := by
    refine hpower.trans ?_
    rw [add_div, mul_div_assoc 2, mul_div_assoc 2]
    exact add_le_add (le_refl _) (mul_le_mul_of_nonneg_left (hcount m hm) (by norm_num))
  rw [← windowMean_A s m b x R (by linarith)]
  refine (power_mean_window hR₂ hRx hlog (A s m b) (fun n => (local_bounds hb hs' n).1)
      (Nat.succ_le_iff.mpr (pow_pos (by decide : 0 < (2 : ℕ)) s)) hpower').trans_eq ?_
  push_cast
  rw [← mul_div_assoc, Real.div_rpow (by positivity) hm'.le, Real.rpow_neg hm'.le]
  change 2 * (_ / (m : ℝ) ^ r) = 2 * _ * ((m : ℝ) ^ r)⁻¹
  ring

theorem balancedLog_implies_C : BalancedLogSpec.logTestStatement := by
  intro b hb hc s hs
  have hs' : 0 < s := by omega
  obtain ⟨K, _, hK⟩ := balancedLog_limsup_bound s hs
  have hu (m : ℕ) : 0 ≤ u s m b ∧ u s m b ≤ limsup (Q s m b) atTop := by
    have ht := eventually_Q_bounds (m := m) hb hs'
    have hbot : IsBoundedUnder (· ≥ ·) atTop (Q s m b) :=
      ⟨0, ht.mono fun _ => And.left⟩
    have htop : IsBoundedUnder (· ≤ ·) atTop (Q s m b) :=
      ⟨2, ht.mono fun _ => And.right⟩
    exact ⟨le_liminf_of_le htop.isCoboundedUnder_ge (ht.mono fun _ => And.left),
      liminf_le_limsup htop hbot⟩
  have hlim : Tendsto (fun m : ℕ => K * (m : ℝ) ^ (-(2 ^ s : ℝ)⁻¹)) atTop (𝓝 0) := by
    have h := (tendsto_rpow_neg_atTop (show 0 < (2 ^ s : ℝ)⁻¹ by positivity)).comp
      tendsto_natCast_atTop_atTop
    simpa [Function.comp_def] using h.const_mul K
  have hzero : Tendsto (fun m : ℕ => u s m b) atTop (𝓝 0) := by
    apply squeeze_zero' (Eventually.of_forall fun m => (hu m).1) _ hlim
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with m hm
    exact (hu m).2.trans (hK b hb hc m hm)
  exact hzero.liminf_eq

end
end OrdinaryV89
