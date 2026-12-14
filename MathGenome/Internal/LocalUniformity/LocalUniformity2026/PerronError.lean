import MathGenome.Internal.LocalUniformity.LocalUniformity2026.SpWeight
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.OrdinarySquare
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.PerronError
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Mass
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Cofactor
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Gshort
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Perron
import Batteries.Tactic.OpenPrivate

open Filter MeasureTheory Set
open scoped BigOperators

namespace LocalUniformity.PerronError

open TerminalDataSpec CofactorSpec PerronSpec GshortSpec
open private kernel_endpoint phase norm_phase from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Gshort

noncomputable section

def pieceSum := @PerronErrorSpec.pieceSum
def retainedIntegral := @PerronErrorSpec.retainedIntegral

theorem cofactor_bound : cofactorBoundStatement := Cofactor.cofactor_bound

theorem recombination : recombinationStatement := Cofactor.recombination

private theorem kernel_eq_endpoint {z l : ℝ} (hz : 0 < z) (hl : 0 ≤ l) (v : ℝ) :
    shortKernel z l v =
      positivePower (z + l) (linePoint 1 v) / linePoint 1 v -
        positivePower z (linePoint 1 v) / linePoint 1 v := by
  have hpower (s : ℝ) (hs : 0 < s) : positivePower s (linePoint 1 v) = s • phase v s := by
    rw [positivePower, linePoint, mul_add, Complex.exp_add, Complex.real_smul, phase,
      Complex.ofReal_one, mul_one, ← Complex.ofReal_exp]
    rw [Real.exp_log hs]
    congr 2
    ring
  have hd : linePoint 1 v ≠ 0 := by
    intro he
    have hre := congrArg Complex.re he
    simp [linePoint, Complex.mul_re] at hre
  rw [← sub_div, hpower _ (by positivity), hpower _ hz]
  change Gshort.shortKernel z l v = _
  rw [← kernel_endpoint hz hl]
  exact (eq_div_iff hd).2 (mul_comm ..)

private theorem norm_shortKernel_le {z l v : ℝ} (hz : 0 < z) (hl : 0 ≤ l)
    (hv : 0 < |v|) : ‖shortKernel z l v‖ ≤ (2 * z + l) / |v| := by
  have hden : |v| ≤ ‖linePoint 1 v‖ := by
    simpa [linePoint, Complex.mul_im] using Complex.abs_im_le_norm (linePoint 1 v)
  apply (le_div_iff₀ hv).2
  calc
    ‖shortKernel z l v‖ * |v| ≤ ‖shortKernel z l v‖ * ‖linePoint 1 v‖ :=
      mul_le_mul_of_nonneg_left hden (norm_nonneg _)
    _ = ‖linePoint 1 v * shortKernel z l v‖ := by rw [norm_mul, mul_comm]
    _ ≤ 2 * z + l := by
      change ‖(1 + (v : ℂ) * Complex.I) * Gshort.shortKernel z l v‖ ≤ _
      rw [kernel_endpoint hz hl]
      refine (norm_sub_le ..).trans ?_
      rw [norm_smul, norm_smul, norm_phase, norm_phase, mul_one, mul_one,
        Real.norm_of_nonneg (by positivity : 0 ≤ z + l), Real.norm_of_nonneg hz.le]
      ring_nf
      exact le_rfl

private theorem continuous_cofactorPolynomial (t : TerminalParameters) (P : ℝ) (ν : ℕ → ℝ)
    (Z : ℝ) (d : ℕ) (r : ArithmeticSequence) {Q : ℕ} [NeZero Q]
    (χ : DirichletCharacter ℂ Q) : Continuous (cofactorPolynomial t P ν Z d r χ) := by
  unfold cofactorPolynomial
  simp only [characterTwist, archimedeanTwist]
  fun_prop

/-- The part of an exceptional-set integral beyond Perron's height is
controlled by the exceptional-set (L^1) mass of the two prime factors. -/
private theorem block_tail_bound {F : Set ℝ} (hF : MeasurableSet F)
    {A B : ℝ → ℂ} {C T τ z l : ℝ} (hC : 0 ≤ C) (hT : 0 < T)
    (hz : 0 < z) (hl : 0 ≤ l) (hzl : 2 * z + l ≤ 6 * T)
    (hA : IntegrableOn (fun v => ‖A v‖) F) (hB : ∀ v ∈ F, ‖B v‖ ≤ C) :
    ‖∫ v in F ∩ {v | T < |v + τ|}, A v * B v * shortKernel z l (v + τ)‖ ≤
      (6 * C) * ∫ v in F, ‖A v‖ := by
  let S := F ∩ {v : ℝ | T < |v + τ|}
  have hs : MeasurableSet S :=
    hF.inter (measurableSet_lt measurable_const (continuous_abs.comp
      (continuous_id.add continuous_const)).measurable)
  have hsub : S ⊆ F := Set.inter_subset_left
  have hAi : IntegrableOn (fun v => (6 * C) * ‖A v‖) F := hA.const_mul _
  calc
    _ ≤ ∫ v in S, (6 * C) * ‖A v‖ := by
      apply norm_integral_le_of_norm_le (hAi.mono_set hsub)
      filter_upwards [ae_restrict_mem hs] with v hv
      have hv' : T < |v + τ| := hv.2
      have hK := norm_shortKernel_le hz hl (hT.trans hv')
      have hK' : ‖shortKernel z l (v + τ)‖ ≤ 6 := by
        refine hK.trans ((div_le_iff₀ (hT.trans hv')).2 ?_)
        linarith
      rw [norm_mul, norm_mul]
      calc
        _ ≤ (‖A v‖ * C) * 6 :=
          mul_le_mul (mul_le_mul_of_nonneg_left (hB v hv.1) (norm_nonneg _))
            hK' (norm_nonneg _) (mul_nonneg (norm_nonneg _) hC)
        _ = _ := by ring
    _ ≤ ∫ v in F, (6 * C) * ‖A v‖ :=
      integral_mono_measure (Measure.restrict_mono hsub le_rfl)
        (Filter.Eventually.of_forall fun _ => mul_nonneg (by positivity) (norm_nonneg _)) hAi
    _ = _ := integral_const_mul _ _

/-- On the complement of the exceptional set, the first prime block is
uniformly small throughout the initially truncated frequency interval. -/
private theorem first_block_small (t : TerminalParameters) (X Y : ℝ) (a : ArithmeticSequence)
    {Q : ℕ} [NeZero Q] (χ : DirichletCharacter ℂ Q) {v : ℝ} {k : ℕ}
    (hk : k ∈ dyadicBlocks t X 0) (hv : |v| ≤ Y ^ (t.C₁ + 3))
    (he : v ∉ exceptionalFrequencies t X Y a χ) :
    ‖primePolynomial t X 0 ((2 : ℝ) ^ k) a χ v‖ ≤ primeMin t X ^ (-ν₀) := by
  exact le_of_lt (lt_of_not_ge (fun h => he ⟨hv, k, hk, h⟩))

private theorem tsum_positive_eq_sum {α : Type*} [AddCommMonoid α] [TopologicalSpace α]
    (N : ℕ) (f : ℕ → α) (hf : ∀ n, N < n → f n = 0) :
    (∑' n : ℕ, f (n + 1)) = ∑ n ∈ initialSegment N, f n := by
  rw [tsum_eq_sum (s := Finset.range N)]
  · unfold initialSegment
    rw [show Finset.Icc 1 N = Finset.Ico 1 (N + 1) by ext n; simp,
      Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel]
    simp only [add_comm 1]
  · intro n hn
    have hn' : ¬ n < N := fun h => hn (Finset.mem_range.mpr h)
    exact hf (n + 1) (by omega)

private theorem positivePower_line_neg (v : ℝ) {n : ℕ} (hn : 0 < n) :
    positivePower (n : ℝ) (-linePoint 1 v) = archimedeanTwist (-v) n / (n : ℂ) := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  rw [positivePower, linePoint, archimedeanTwist]
  rw [Complex.ofReal_one]
  rw [show (Real.log (n : ℝ) : ℂ) * -(1 + (v : ℂ) * Complex.I) =
      -(Real.log (n : ℝ) : ℂ) + ((-v : ℝ) : ℂ) * Complex.I * (Real.log (n : ℝ) : ℂ)
      by rw [Complex.ofReal_neg]; ring]
  rw [Complex.exp_add, Complex.exp_neg, ← Complex.ofReal_exp, Real.exp_log hn',
    Complex.ofReal_natCast, div_eq_mul_inv, mul_comm]

private theorem archimedeanTwist_add (v w : ℝ) (n : ℕ) :
    archimedeanTwist (v + w) n = archimedeanTwist v n * archimedeanTwist w n := by
  unfold archimedeanTwist
  push_cast
  rw [add_mul, add_mul, Complex.exp_add]

private theorem norm_archimedeanTwist (v : ℝ) (n : ℕ) : ‖archimedeanTwist v n‖ = 1 := by
  simp only [archimedeanTwist, Complex.norm_exp, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, zero_mul,
    mul_one, sub_self, Real.exp_zero]

private theorem linePoint_one_ne_zero (v : ℝ) : linePoint 1 v ≠ 0 := by
  intro h
  have hr := congrArg Complex.re h
  simp [linePoint, Complex.mul_re] at hr

private def finitePolynomial (N : ℕ) (b : ArithmeticSequence) (v : ℝ) : ℂ :=
  ∑ n ∈ initialSegment N, b n * archimedeanTwist (-v) n / (n : ℂ)

private theorem continuous_finitePolynomial (N : ℕ) (b : ArithmeticSequence) :
    Continuous (finitePolynomial N b) := by
  unfold finitePolynomial archimedeanTwist
  fun_prop

private theorem dirichletSeries_twisted (N : ℕ) (b : ArithmeticSequence)
    (hb : ∀ n, N < n → b n = 0) (v τ : ℝ) :
    dirichletSeries (fun n => b n * archimedeanTwist τ n) (linePoint 1 v) =
      finitePolynomial N b (v - τ) := by
  unfold dirichletSeries finitePolynomial
  simp only [← Nat.cast_succ]
  rw [tsum_positive_eq_sum N (fun n => b n * archimedeanTwist τ n *
    positivePower (n : ℝ) (-linePoint 1 v)) (fun n hn => by simp [hb n hn])]
  apply Finset.sum_congr rfl
  intro n hn
  rw [positivePower_line_neg v (by
    have := (Finset.mem_Icc.mp hn).1
    omega), ← mul_div_assoc, mul_assoc, ← archimedeanTwist_add]
  congr 4
  ring

private theorem errorSum_twisted (N : ℕ) (b : ArithmeticSequence)
    (hb : ∀ n, N < n → b n = 0) (T z τ : ℝ) :
    errorSum (fun n => b n * archimedeanTwist τ n) 1 T z =
      ∑ n ∈ initialSegment N, ‖b n‖ * (z / (n : ℝ)) * PerronSpec.weight T (z / (n : ℝ)) := by
  unfold errorSum
  simp only [← Nat.cast_succ]
  rw [tsum_positive_eq_sum N (fun n => ‖b n * archimedeanTwist τ n‖ *
    (z / (n : ℝ)) ^ (1 : ℝ) * PerronSpec.weight T (z / (n : ℝ)))
    (fun n hn => by simp [hb n hn])]
  simp only [norm_mul, norm_archimedeanTwist, mul_one, Real.rpow_one]

private theorem vertical_sub (N : ℕ) (b : ArithmeticSequence)
    (hb : ∀ n, N < n → b n = 0) {z l : ℝ} (hz : 0 < z) (hl : 0 ≤ l) (T τ : ℝ) :
    verticalTerm (fun n => b n * archimedeanTwist τ n) 1 T (z + l) -
        verticalTerm (fun n => b n * archimedeanTwist τ n) 1 T z =
      (∫ v in -T..T, finitePolynomial N b (v - τ) * shortKernel z l v) /
        (↑(2 * Real.pi) : ℂ) := by
  let F := fun (s v : ℝ) =>
    finitePolynomial N b (v - τ) * positivePower s (linePoint 1 v) / linePoint 1 v
  have hF (s : ℝ) : Continuous (F s) := by
    apply Continuous.div
    · refine ((continuous_finitePolynomial N b).comp
        (continuous_id.sub continuous_const)).mul ?_
      unfold positivePower linePoint
      fun_prop
    · unfold linePoint
      fun_prop
    · exact linePoint_one_ne_zero
  unfold verticalTerm
  simp_rw [dirichletSeries_twisted N b hb]
  rw [← sub_div]
  change ((∫ v in -T..T, F (z + l) v) - (∫ v in -T..T, F z v)) / _ = _
  rw [← intervalIntegral.integral_sub ((hF _).intervalIntegrable _ _) ((hF _).intervalIntegrable _ _)]
  congr 1
  apply intervalIntegral.integral_congr
  intro v _
  dsimp only
  rw [kernel_eq_endpoint hz hl]
  dsimp [F]
  rw [mul_sub, mul_div_assoc, mul_div_assoc]

/-- Truncated Perron applied to the two inclusive initial sums, with
the short kernel obtained by subtracting the endpoint integrals. -/
private theorem finite_perron (C : ℝ)
    (hC : ∀ (b : ArithmeticSequence) (c T x : ℝ), 0 < c → 1 ≤ T → 0 < x →
      absolutelyConvergent b c →
      ‖(∑ n ∈ initialSegment ⌊x⌋₊, b n) - verticalTerm b c T x‖ ≤
        C * errorSum b c T x)
    (N : ℕ) (b : ArithmeticSequence) (hb : ∀ n, N < n → b n = 0)
    {z l T : ℝ} (hz : 0 < z) (hl : 0 ≤ l) (hT : 1 ≤ T) (τ : ℝ) :
    ‖(∑ n ∈ (initialSegment ⌊z + l⌋₊).filter (fun n : ℕ => z < (n : ℝ)),
        b n * archimedeanTwist τ n) -
      (∫ v in -T..T, finitePolynomial N b (v - τ) * shortKernel z l v) /
        (↑(2 * Real.pi) : ℂ)‖ ≤
      C * (∑ n ∈ initialSegment N, ‖b n‖ * ((z + l) / (n : ℝ)) *
        PerronSpec.weight T ((z + l) / (n : ℝ))) +
      C * (∑ n ∈ initialSegment N, ‖b n‖ * (z / (n : ℝ)) *
        PerronSpec.weight T (z / (n : ℝ))) := by
  let f : ArithmeticSequence := fun n => b n * archimedeanTwist τ n
  have hsum : absolutelyConvergent f 1 := by
    apply summable_of_ne_finset_zero (s := Finset.range N)
    intro n hn
    have hn' : N < n + 1 := by
      have : ¬ n < N := fun h => hn (Finset.mem_range.mpr h)
      omega
    simp [f, hb _ hn']
  have h₁ := hC f 1 T (z + l) zero_lt_one hT (by positivity) hsum
  have h₂ := hC f 1 T z zero_lt_one hT hz hsum
  have he₁ := errorSum_twisted N b hb T (z + l) τ
  have he₂ := errorSum_twisted N b hb T z τ
  change errorSum f 1 T (z + l) = _ at he₁
  change errorSum f 1 T z = _ at he₂
  rw [he₁] at h₁
  rw [he₂] at h₂
  have hfilter : (initialSegment ⌊z + l⌋₊).filter (fun n : ℕ => z < (n : ℝ)) =
      initialSegment ⌊z + l⌋₊ \ initialSegment ⌊z⌋₊ := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_sdiff, initialSegment, Finset.mem_Icc]
    rw [Nat.le_floor_iff hz.le]
    grind
  rw [hfilter, ← vertical_sub N b hb hz hl T τ]
  change ‖(∑ n ∈ initialSegment ⌊z + l⌋₊ \ initialSegment ⌊z⌋₊, f n) -
      (verticalTerm f 1 T (z + l) - verticalTerm f 1 T z)‖ ≤ _
  have hsub : initialSegment ⌊z⌋₊ ⊆ initialSegment ⌊z + l⌋₊ :=
    Finset.Icc_subset_Icc le_rfl (Nat.floor_mono (by linarith))
  have hs := Finset.sum_sdiff (f := f) hsub
  rw [eq_sub_of_add_eq hs]
  convert (norm_sub_le
    ((∑ n ∈ initialSegment ⌊z + l⌋₊, f n) - verticalTerm f 1 T (z + l))
    ((∑ n ∈ initialSegment ⌊z⌋₊, f n) - verticalTerm f 1 T z)).trans (add_le_add h₁ h₂) using 2
  abel

open private distance_le_log weight_le_one weight_nonneg reciprocal_sum_le from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Perron

private def harmonicDistance (x y : ℝ) : ℝ := (1 + |x - y|)⁻¹

private theorem harmonicDistance_nonneg (x y : ℝ) : 0 ≤ harmonicDistance x y := by
  unfold harmonicDistance
  positivity

private theorem endpoint_weight {T z n : ℝ} (hT : 1 ≤ T)
    (hz : z ∈ Icc T (3 * T)) (hn : n ∈ Icc (T / 8) (16 * T)) :
    (z / n) * PerronSpec.weight T (z / n) ≤ 1536 * harmonicDistance z n := by
  have hTp : 0 < T := by linarith
  have hzp : 0 < z := hTp.trans_le hz.1
  have hnp : 0 < n := (by positivity : 0 < T / 8).trans_le hn.1
  have hd : |z - n| ≤ 32 * T * |Real.log (z / n)| := by
    rcases le_total z n with h | h
    · have h₀ := distance_le_log hnp hzp (show z ≤ 2 * n by linarith)
      rw [abs_sub_comm, show Real.log (n / z) = -Real.log (z / n) by
        rw [Real.log_div hnp.ne' hzp.ne', Real.log_div hzp.ne' hnp.ne']; ring,
        abs_neg] at h₀
      exact h₀.trans (mul_le_mul_of_nonneg_right (by linarith [hn.2]) (abs_nonneg _))
    · exact (distance_le_log hzp hnp (by linarith)).trans
        (mul_le_mul_of_nonneg_right (by linarith [hz.2]) (abs_nonneg _))
  have hw : PerronSpec.weight T (z / n) ≤ 64 * harmonicDistance z n := by
    rw [harmonicDistance, ← div_eq_mul_inv]
    have hr := abs_nonneg (z - n)
    by_cases hr' : |z - n| ≤ 32
    · exact (weight_le_one _ _).trans ((le_div_iff₀ (by positivity)).2 (by linarith))
    · have hp : 0 < |z - n| := by linarith
      have hl : 0 < |Real.log (z / n)| := by
        by_contra! he
        have he' := le_antisymm he (abs_nonneg _)
        rw [he', mul_zero] at hd
        linarith
      have hne : z / n ≠ 1 := fun h => by simp [h] at hl
      rw [PerronSpec.weight, ite_eq_right hne]
      refine (min_le_right _ _).trans ?_
      rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
      linarith
  have hratio : z / n ≤ 24 := by
    rw [div_le_iff₀ hnp]
    linarith [hn.1, hz.2]
  calc
    _ ≤ 24 * (64 * harmonicDistance z n) :=
      mul_le_mul hratio hw (weight_nonneg hTp.le _) (by norm_num)
    _ = _ := by ring

private theorem harmonic_row {N : ℕ} {x : ℝ} (hx : 0 ≤ x) (hxN : x ≤ N) :
    (∑ n ∈ initialSegment N, harmonicDistance x (n : ℝ)) ≤
      2 * (1 + Real.log (1 + (N : ℝ))) := by
  let a := ⌊x⌋₊
  let f := fun n : ℕ => harmonicDistance x (n : ℝ)
  let g := fun k : ℕ => (1 + (k : ℝ))⁻¹
  have ha' : a ≤ N := Nat.floor_mono hxN |>.trans_eq (Nat.floor_natCast N)
  have hf (n k : ℕ) (hk : (k : ℝ) ≤ |x - (n : ℝ)|) : f n ≤ g k :=
    inv_anti₀ (by positivity) (add_le_add_right hk 1)
  have hleft :
      ∑ n ∈ (initialSegment N).filter (· ≤ a), f n ≤ ∑ k ∈ Finset.range (N + 1), g k := by
    apply Finset.sum_le_sum_of_injOn (fun n => a - n)
    · intro i hi j hj hij
      have hi' := (Finset.mem_filter.mp hi).2
      have hj' := (Finset.mem_filter.mp hj).2
      dsimp at hij
      omega
    · intro k hk
      obtain ⟨n, _, rfl⟩ := Finset.mem_image.mp hk
      exact Finset.mem_range.mpr (by omega)
    · intro n hn
      obtain ⟨_, hna⟩ := Finset.mem_filter.mp hn
      apply hf
      rw [Nat.cast_sub hna]
      exact (sub_le_sub_right (Nat.floor_le hx) _).trans (le_abs_self _)
    · intros
      dsimp [g]
      positivity
  have hright :
      ∑ n ∈ (initialSegment N).filter (fun n => ¬ n ≤ a), f n ≤
        ∑ k ∈ Finset.range (N + 1), g k := by
    apply Finset.sum_le_sum_of_injOn (fun n => n - (a + 1))
    · intro i hi j hj hij
      have hi' := (Finset.mem_filter.mp hi).2
      have hj' := (Finset.mem_filter.mp hj).2
      dsimp at hij
      omega
    · intro k hk
      obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hk
      have hn' := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).2
      exact Finset.mem_range.mpr (by omega)
    · intro n hn
      have hna : a + 1 ≤ n := Nat.succ_le_of_lt (lt_of_not_ge (Finset.mem_filter.mp hn).2)
      apply hf
      rw [Nat.cast_sub hna]
      have hax := Nat.lt_floor_add_one x
      push_cast
      exact (sub_le_sub_left hax.le _).trans (neg_sub x (n : ℝ) ▸ neg_le_abs _)
    · intros
      dsimp [g]
      positivity
  have hrec := reciprocal_sum_le 1 N zero_lt_one
  simp only [inv_one, div_one] at hrec
  have hsum := Finset.sum_filter_add_sum_filter_not (initialSegment N) (· ≤ a) f
  change (∑ n ∈ initialSegment N, f n) ≤ _
  rw [← hsum]
  dsimp [g] at hleft hright
  linarith

private theorem continuous_harmonicDistance (y : ℝ) :
    Continuous (fun x => harmonicDistance x y) := by
  unfold harmonicDistance
  apply Continuous.inv₀
  · fun_prop
  · intro x
    positivity

private theorem harmonic_column {T y : ℝ} (hT : 0 ≤ T) (hy : y ∈ Icc 0 (16 * T)) :
    (∫ x in Icc T (3 * T), harmonicDistance x y) ≤ 2 * Real.log (1 + 16 * T) := by
  let f := fun u : ℝ => (1 + u)⁻¹
  have hH := continuous_harmonicDistance y
  have hsub : Icc T (3 * T) ⊆ Icc (y - 16 * T) (y + 16 * T) := by
    intro x hx
    exact ⟨by linarith [hy.2, hx.1], by linarith [hy.1, hx.2]⟩
  calc
    _ ≤ ∫ x in Icc (y - 16 * T) (y + 16 * T), harmonicDistance x y :=
      integral_mono_measure (Measure.restrict_mono hsub le_rfl)
        (.of_forall fun _ => harmonicDistance_nonneg ..) hH.integrableOn_Icc
    _ = (∫ x in (y - 16 * T)..y, harmonicDistance x y) +
        (∫ x in y..(y + 16 * T), harmonicDistance x y) := by
      rw [intervalIntegral.integral_add_adjacent_intervals (hH.intervalIntegrable _ _)
        (hH.intervalIntegrable _ _), intervalIntegral.integral_of_le (by linarith),
        integral_Icc_eq_integral_Ioc]
    _ = (∫ u in (0 : ℝ)..(16 * T), f u) + (∫ u in (0 : ℝ)..(16 * T), f u) := by
      congr 1
      · calc
          _ = ∫ x in (y - 16 * T)..y, f (y - x) := by
            apply intervalIntegral.integral_congr
            intro x hx
            rw [uIcc_of_le (by linarith)] at hx
            simp [harmonicDistance, f, abs_of_nonpos (sub_nonpos.mpr hx.2)]
          _ = _ := by rw [intervalIntegral.integral_comp_sub_left]; ring_nf
      · calc
          _ = ∫ x in y..(y + 16 * T), f (x - y) := by
            apply intervalIntegral.integral_congr
            intro x hx
            rw [uIcc_of_le (by linarith)] at hx
            simp [harmonicDistance, f, abs_of_nonneg (sub_nonneg.mpr hx.1)]
          _ = _ := by rw [intervalIntegral.integral_comp_sub_right]; ring_nf
    _ = _ := by
      have hf : (∫ u in (0 : ℝ)..(16 * T), f u) = Real.log (1 + 16 * T) := by
        simp_rw [f, add_comm (1 : ℝ)]
        rw [intervalIntegral.integral_comp_add_right, zero_add,
          integral_inv_of_pos zero_lt_one (by positivity), div_one, add_comm (16 * T) 1]
      rw [hf]
      ring

/-- The two harmonic sums in the Perron endpoint estimate, combined by
weighted Cauchy–Schwarz before integrating in the endpoint. -/
private theorem endpoint_square {T : ℝ} (hT : 1 ≤ T) (b : ArithmeticSequence) :
    (∫ z in Icc T (3 * T),
        (∑ n ∈ initialSegment ⌊16 * T⌋₊, ‖b n‖ * harmonicDistance z (n : ℝ)) ^ 2) ≤
      4 * (1 + Real.log (1 + 16 * T)) ^ 2 *
        ∑ n ∈ initialSegment ⌊16 * T⌋₊, ‖b n‖ ^ 2 := by
  let S := initialSegment ⌊16 * T⌋₊
  let A := 1 + Real.log (1 + 16 * T)
  let w := fun (n : ℕ) (z : ℝ) => harmonicDistance z (n : ℝ)
  have hTp : 0 ≤ T := by linarith
  have hA : 0 ≤ A := by dsimp [A]; linarith [Real.log_nonneg (show 1 ≤ 1 + 16 * T by linarith)]
  have hw (n : ℕ) (z : ℝ) : 0 ≤ w n z := harmonicDistance_nonneg ..
  have hCont (n : ℕ) : Continuous (w n) := continuous_harmonicDistance _
  have hrow (z : ℝ) (hz : z ∈ Icc T (3 * T)) : ∑ n ∈ S, w n z ≤ 2 * A := by
    have hf := Nat.lt_floor_add_one (16 * T)
    have hzN : z ≤ (⌊16 * T⌋₊ : ℝ) := by linarith [hz.2]
    refine (harmonic_row (hTp.trans hz.1) hzN).trans ?_
    have hc := Nat.floor_le (show 0 ≤ 16 * T by positivity)
    dsimp [A]
    gcongr
  have hcol (n : ℕ) (hn : n ∈ S) :
      (∫ z in Icc T (3 * T), w n z) ≤ 2 * A := by
    have hn' : (n : ℝ) ≤ 16 * T :=
      (show (n : ℝ) ≤ (⌊16 * T⌋₊ : ℝ) by exact_mod_cast (Finset.mem_Icc.mp hn).2).trans
        (Nat.floor_le (by positivity))
    exact (harmonic_column hTp ⟨by positivity, hn'⟩).trans (by dsimp [A]; linarith)
  have hpoint (z : ℝ) (hz : z ∈ Icc T (3 * T)) :
      (∑ n ∈ S, ‖b n‖ * w n z) ^ 2 ≤ 2 * A * ∑ n ∈ S, ‖b n‖ ^ 2 * w n z := by
    refine (Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul S (fun n _ => hw n z)
      (fun n _ => mul_nonneg (sq_nonneg _) (hw n z)) (fun n _ => by ring_nf; exact le_rfl)).trans ?_
    exact mul_le_mul_of_nonneg_right (hrow z hz)
      (Finset.sum_nonneg (fun n _ => mul_nonneg (sq_nonneg _) (hw n z)))
  have hleft : Continuous (fun z => (∑ n ∈ S, ‖b n‖ * w n z) ^ 2) := by fun_prop
  have hright : Continuous (fun z => 2 * A * ∑ n ∈ S, ‖b n‖ ^ 2 * w n z) := by fun_prop
  calc
    _ ≤ ∫ z in Icc T (3 * T), 2 * A * ∑ n ∈ S, ‖b n‖ ^ 2 * w n z :=
      setIntegral_mono_on hleft.integrableOn_Icc hright.integrableOn_Icc measurableSet_Icc hpoint
    _ = 2 * A * ∑ n ∈ S, ‖b n‖ ^ 2 * ∫ z in Icc T (3 * T), w n z := by
      rw [integral_const_mul, integral_finsetSum]
      · simp only [integral_const_mul]
      · intro n _
        exact ((hCont n).const_mul _).integrableOn_Icc
    _ ≤ 2 * A * ∑ n ∈ S, ‖b n‖ ^ 2 * (2 * A) :=
      mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun n hn => mul_le_mul_of_nonneg_left (hcol n hn) (sq_nonneg _))
        (by positivity)
    _ = _ := by rw [← Finset.sum_mul]; ring

private theorem finitePolynomial_shift (N : ℕ) (b : ArithmeticSequence) (v τ : ℝ) :
    finitePolynomial N b (v - τ) =
      ∑ n ∈ initialSegment N, (b n * archimedeanTwist τ n / (n : ℂ)) *
        archimedeanTwist (-v) n := by
  unfold finitePolynomial
  apply Finset.sum_congr rfl
  intro n _
  rw [show -(v - τ) = τ + -v by ring, archimedeanTwist_add]
  ring

private theorem integral_masked_square
    {S : Set ℝ} (hS : MeasurableSet S) {A G : ℝ → ℂ}
    (hA : Continuous A) (hG : Continuous G) {c : ℝ} (_hc : 0 ≤ c)
    (hsmall : ∀ v ∈ S, ‖A v‖ ≤ c) {T : ℝ} :
    (∫ v in Icc (-T) T, ‖S.indicator (fun v => A v * G v) v‖ ^ 2) ≤
      c ^ 2 * ∫ v in Icc (-T) T, ‖G v‖ ^ 2 := by
  rw [← integral_const_mul]
  have hi : IntegrableOn (fun v => ‖A v * G v‖ ^ 2) (Icc (-T) T) :=
    ((hA.mul hG).norm.pow 2).integrableOn_Icc
  have hs : (fun v => ‖S.indicator (fun v => A v * G v) v‖ ^ 2) =
      S.indicator (fun v => ‖A v * G v‖ ^ 2) := by
    ext v
    by_cases hv : v ∈ S <;> simp [hv]
  apply setIntegral_mono_on
  · rw [hs]
    exact hi.indicator hS
  · exact (hG.norm.pow 2 |>.const_mul _).integrableOn_Icc
  · exact measurableSet_Icc
  · intro v _
    by_cases hv : v ∈ S
    · simp only [indicator_of_mem hv, norm_mul]
      rw [mul_pow]
      gcongr
      exact hsmall v hv
    · simp [hv, mul_nonneg (sq_nonneg c) (sq_nonneg ‖G v‖)]

private theorem memLp_masked_two {S : Set ℝ} {T : ℝ} (hS : MeasurableSet S)
    (hsub : S ⊆ Icc (-T) T) {F : ℝ → ℂ} (hF : Continuous F) :
    HasCompactSupport (S.indicator F) ∧ MemLp (S.indicator F) 2 := by
  refine ⟨HasCompactSupport.intro' isCompact_Icc isClosed_Icc (fun x hx =>
    indicator_of_notMem (fun h => hx (hsub h)) _), ?_⟩
  apply (memLp_two_iff_integrable_sq_norm (hF.aestronglyMeasurable.indicator hS)).2
  have hs : (fun v => ‖S.indicator F v‖ ^ 2) = S.indicator (fun v => ‖F v‖ ^ 2) := by
    ext v
    by_cases hv : v ∈ S <;> simp [hv]
  rw [hs, integrable_indicator_iff hS]
  exact (hF.norm.pow 2).integrableOn_Icc.mono_set hsub

/-- For the nonexceptional part of a single block pair, the ordinary
Dirichlet polynomial square controls the short interval kernel energy. -/
private theorem block_complement_energy (C D : ℝ)
    (hSquare : ∀ (a : ArithmeticSequence) (u T M : ℝ), 0 < T → 0 < M →
      (∫ t in Icc (u - T) (u + T),
        ‖∑ n ∈ initialSegment ⌊M⌋₊, a n * archimedeanTwist (-t) n‖ ^ 2)
      ≤ C * (T + M) * ∑ n ∈ initialSegment ⌊M⌋₊, ‖a n‖ ^ 2)
    (hEnergy : ∀ (X h U V : ℝ) (b : ℝ → ℂ),
      1 ≤ h → h ≤ X → 0 ≤ U → 0 ≤ V → HasCompactSupport b → MemLp b 2 →
      (∀ T : ℝ, X / h ≤ T → (∫ t in Icc (-T) T, ‖b t‖ ^ 2) ≤ U + T * V) →
      X⁻¹ * (∫ z in X..((5 / 2) * X), ‖∫ t : ℝ, b t * shortKernel z h t‖ ^ 2)
        ≤ D * (h ^ 2 * U + X * h * V))
    {Q' X h M τ c : ℝ} (hh : 1 ≤ h) (hhX : h ≤ X) (hM : 0 < M)
    (hC : 0 ≤ C) (hc : 0 ≤ c) (b : ArithmeticSequence)
    {S : Set ℝ} (hS : MeasurableSet S) (hsub : S ⊆ Icc (-Q') Q')
    {A : ℝ → ℂ} (hA : Continuous A) (hsmall : ∀ v ∈ S, ‖A v‖ ≤ c) :
    X⁻¹ * (∫ z in X..((5 / 2) * X),
        ‖∫ v in S, A v * finitePolynomial ⌊M⌋₊ b (v - τ) * shortKernel z h v‖ ^ 2) ≤
      D * (c ^ 2 * C * (∑ n ∈ initialSegment ⌊M⌋₊, ‖b n / (n : ℂ)‖ ^ 2)) *
        (h ^ 2 * M + X * h) := by
  let G := fun v => finitePolynomial ⌊M⌋₊ b (v - τ)
  let f := fun n => b n * archimedeanTwist τ n / (n : ℂ)
  let E := ∑ n ∈ initialSegment ⌊M⌋₊, ‖b n / (n : ℂ)‖ ^ 2
  have hG : Continuous G := (continuous_finitePolynomial _ _).comp
    (continuous_id.sub continuous_const)
  have hE : 0 ≤ E := Finset.sum_nonneg fun _ _ => sq_nonneg _
  obtain ⟨hcompact, hLp⟩ := memLp_masked_two hS hsub (hA.mul hG)
  have hcoeff (n : ℕ) : ‖f n‖ = ‖b n / (n : ℂ)‖ := by
    dsimp [f]
    rw [norm_div, norm_div, norm_mul, norm_archimedeanTwist, mul_one]
  have hX : 0 < X := zero_lt_one.trans_le (hh.trans hhX)
  have hhp : 0 < h := zero_lt_one.trans_le hh
  have hreq (T : ℝ) (hT : X / h ≤ T) :
      (∫ v in Icc (-T) T, ‖S.indicator (fun v => A v * G v) v‖ ^ 2) ≤
        c ^ 2 * C * E * M + T * (c ^ 2 * C * E) := by
    have hTp := (div_pos hX hhp).trans_le hT
    refine (integral_masked_square hS hA hG hc hsmall).trans ?_
    have hmean := hSquare f 0 T M hTp hM
    simp only [zero_sub, zero_add, hcoeff] at hmean
    have hG' (v : ℝ) : G v = ∑ n ∈ initialSegment ⌊M⌋₊, f n * archimedeanTwist (-v) n :=
      finitePolynomial_shift _ _ _ _
    have hbnd := mul_le_mul_of_nonneg_left (by simpa only [hG', E] using hmean :
      (∫ v in Icc (-T) T, ‖G v‖ ^ 2) ≤ C * (T + M) * E) (sq_nonneg c)
    calc
      _ ≤ c ^ 2 * (C * (T + M) * E) := hbnd
      _ = _ := by ring
  have hout := hEnergy X h (c ^ 2 * C * E * M) (c ^ 2 * C * E)
    (S.indicator fun v => A v * G v) hh hhX (by positivity) (by positivity)
    hcompact hLp hreq
  have he (z v : ℝ) : (S.indicator fun v => A v * G v) v * shortKernel z h v =
      S.indicator (fun v => A v * G v * shortKernel z h v) v := by
    by_cases hv : v ∈ S <;> simp [hv]
  simp only [he, integral_indicator hS] at hout
  refine hout.trans_eq ?_
  ring

open private angular_short continuous_angular continuous_short_integral integrable_phase_prod
  from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Gshort

private theorem continuousOn_kernelIntegral {b : ℝ → ℂ} (hb : Integrable b)
    {l A : ℝ} (hl : 0 ≤ l) (hA : 0 < A) :
    ContinuousOn (fun z => ∫ t, b t * shortKernel z l t) (Ici A) := by
  let F := fun s => GinvSpec.angularFourier b (Real.log (max A s))
  have hF : Continuous F := (continuous_angular hb).comp
    (Continuous.log (continuous_const.max continuous_id) fun x =>
      ne_of_gt (hA.trans_le (le_max_left A x)))
  apply (continuous_short_integral hF l).continuousOn.congr
  intro z hz
  change (∫ t, b t * Gshort.shortKernel z l t) = _
  rw [angular_short hb hl]
  apply intervalIntegral.integral_congr
  intro s hs
  rw [uIcc_of_le (by linarith)] at hs
  simp [F, max_eq_right (hz.trans hs.1)]

private theorem integrable_indicator_compact {F : ℝ → ℂ} (hF : Continuous F)
    {S : Set ℝ} (hS : MeasurableSet S) {a b : ℝ} (hsub : S ⊆ Icc a b) :
    Integrable (S.indicator F) :=
  (integrable_indicator_iff hS).2 (hF.integrableOn_Icc.mono_set hsub)

private theorem integral_kernel_from_indicator {F : ℝ → ℂ} {S : Set ℝ}
    (hS : MeasurableSet S) (z h : ℝ) :
    (∫ v, S.indicator F v * shortKernel z h v) = ∫ v in S, F v * shortKernel z h v := by
  rw [← integral_indicator hS]
  congr 1
  ext v
  by_cases hv : v ∈ S <;> simp [hv]

private theorem continuousOn_setKernel {F : ℝ → ℂ} (hF : Continuous F)
    {S : Set ℝ} (hS : MeasurableSet S) {a b h A : ℝ} (hsub : S ⊆ Icc a b)
    (hh : 0 ≤ h) (hA : 0 < A) :
    ContinuousOn (fun z => ∫ v in S, F v * shortKernel z h v) (Ici A) := by
  simpa only [integral_kernel_from_indicator hS] using
    continuousOn_kernelIntegral (integrable_indicator_compact hF hS hsub) hh hA

private theorem integrableOn_setKernel {F : ℝ → ℂ} (hF : Continuous F)
    {S : Set ℝ} (hS : MeasurableSet S) {a b h : ℝ} (hsub : S ⊆ Icc a b)
    (hh : 0 ≤ h) (z : ℝ) :
    IntegrableOn (fun v => F v * shortKernel z h v) S := by
  have hi := integrable_phase_prod (integrable_indicator_compact hF hS hsub) z h
  have he : (fun v => S.indicator F v * shortKernel z h v) =
      S.indicator (fun v => F v * shortKernel z h v) := by
    ext v
    by_cases hv : v ∈ S <;> simp [hv]
  have hi' := hi.integral_prod_left
  simp_rw [integral_const_mul] at hi'
  change Integrable (fun v => S.indicator F v *
    ∫ s in Ioc z (z + h), phase v s) at hi'
  simp only [← intervalIntegral.integral_of_le (show z ≤ z + h by linarith)] at hi'
  change Integrable (fun v => S.indicator F v * shortKernel z h v) at hi'
  rw [he] at hi'
  exact (integrable_indicator_iff hS).1 hi'

private theorem translate_setIntegral (F : ℝ → ℂ) (S : Set ℝ) (τ : ℝ) :
    (∫ v in (fun v : ℝ => v + τ) ⁻¹' S, F (v + τ)) = ∫ w in S, F w :=
  (measurePreserving_add_right volume τ).setIntegral_preimage_emb
    ((Homeomorph.addRight τ).isClosedEmbedding.measurableEmbedding) F S

private theorem split_frequency_integral {F : ℝ → ℂ} (hF : Continuous F)
    {S : Set ℝ} (hS : MeasurableSet S) {a b h T : ℝ} (hsub : S ⊆ Icc a b)
    (hh : 0 ≤ h) (hT : 0 ≤ T) (z : ℝ) :
    (∫ v in -T..T, F v * shortKernel z h v) -
      (∫ v in S, F v * shortKernel z h v) =
        (∫ v in Icc (-T) T \ S, F v * shortKernel z h v) -
          (∫ v in S \ Icc (-T) T, F v * shortKernel z h v) := by
  let f := fun v => F v * shortKernel z h v
  let I := Icc (-T) T
  have hI : MeasurableSet I := measurableSet_Icc
  have hfi : IntegrableOn f I := integrableOn_setKernel hF hI Subset.rfl hh z
  have hfs : IntegrableOn f S := integrableOn_setKernel hF hS hsub hh z
  have h₁ : (∫ v in I, f v) =
      (∫ v in I \ S, f v) + ∫ v in I ∩ S, f v := by
    rw [← setIntegral_union disjoint_sdiff_inter (hI.inter hS)
      (hfi.mono_set sdiff_subset) (hfi.mono_set inter_subset_left), sdiff_union_inter]
  have h₂ : (∫ v in S, f v) =
      (∫ v in S \ I, f v) + ∫ v in I ∩ S, f v := by
    rw [inter_comm I S, ← setIntegral_union disjoint_sdiff_inter (hS.inter hI)
      (hfs.mono_set sdiff_subset) (hfs.mono_set inter_subset_left), sdiff_union_inter]
  rw [intervalIntegral.integral_of_le (by linarith), ← integral_Icc_eq_integral_Ioc]
  change (∫ v in I, f v) - (∫ v in S, f v) = _
  rw [h₁, h₂]
  abel

private theorem pieceSum_from_coefficients
    (t : TerminalParameters) (X Y P : ℝ) (ν : ℕ → ℝ)
    (r a : ArithmeticSequence) {Q : ℕ} [NeZero Q] (χ : DirichletCharacter ℂ Q)
    (d : ℕ) (τ x l : ℝ) (hx : Y / (d : ℝ) ≤ x / (d : ℝ))
    (hxl : (x + l) / (d : ℝ) ≤ 3 * (Y / (d : ℝ)))
    (hcoeff : ∀ n : ℕ, (n : ℝ) ∈ Icc (Y / (d : ℝ)) (3 * (Y / (d : ℝ))) →
      recombinedCoeff t X Y P ν d Q r a n * characterSequence χ n =
        r n * characterSequence χ n * (coprimeW t X P ν Q n : ℂ)) :
    pieceSum t X P ν r χ d τ x l =
      ∑ n ∈ (initialSegment ⌊(x + l) / (d : ℝ)⌋₊).filter (fun n : ℕ => x / (d : ℝ) < (n : ℝ)),
        recombinedCoeff t X Y P ν d Q r a n * characterSequence χ n * archimedeanTwist τ n := by
  unfold pieceSum PerronErrorSpec.pieceSum
  apply Finset.sum_congr rfl
  intro n hn
  obtain ⟨hn₁, hn₂⟩ := Finset.mem_filter.mp hn
  have hnN := (Finset.mem_Icc.mp hn₁).2
  have hnpos : 0 < (n : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hn₁).1
  have hz : 0 ≤ (x + l) / (d : ℝ) := by
    by_contra! hh
    have hfl := Nat.floor_of_nonpos hh.le
    rw [hfl] at hnN
    exact (not_lt_of_ge (Nat.cast_nonpos.mpr (by omega))) hnpos
  rw [hcoeff n ⟨hx.trans hn₂.le, ((Nat.le_floor_iff hz).mp hnN).trans hxl⟩, characterTwist]
  ring

private theorem endpoint_sq_on_window
    {T h : ℝ} (hT : 1 ≤ T) (hh : 0 ≤ h) (hhT : h ≤ T / 2) (b : ArithmeticSequence) :
    let H := fun z => ∑ n ∈ initialSegment ⌊16 * T⌋₊, ‖b n‖ * harmonicDistance z (n : ℝ)
    ((∫ z in Icc T ((5 / 2) * T), H z ^ 2) +
      (∫ z in Icc T ((5 / 2) * T), H (z + h) ^ 2)) ≤
      8 * (1 + Real.log (1 + 16 * T)) ^ 2 *
        ∑ n ∈ initialSegment ⌊16 * T⌋₊, ‖b n‖ ^ 2 := by
  dsimp only
  let H := fun z => ∑ n ∈ initialSegment ⌊16 * T⌋₊, ‖b n‖ * harmonicDistance z (n : ℝ)
  have hHc : Continuous H := continuous_finsetSum _ fun n _ =>
    (continuous_harmonicDistance n).const_mul _
  let B := 4 * (1 + Real.log (1 + 16 * T)) ^ 2 * ∑ n ∈ initialSegment ⌊16 * T⌋₊, ‖b n‖ ^ 2
  have hu (u : ℝ) (hu₀ : 0 ≤ u) (hu₁ : u ≤ T / 2) :
      (∫ z in Icc (T + u) ((5 / 2) * T + u), H z ^ 2) ≤ B := by
    have hsub : Icc (T + u) ((5 / 2) * T + u) ⊆ Icc T (3 * T) :=
      Icc_subset_Icc (by linarith) (by linarith)
    refine (integral_mono_measure (Measure.restrict_mono hsub le_rfl)
      (.of_forall fun _ => sq_nonneg _) (hHc.pow 2).integrableOn_Icc).trans ?_
    exact endpoint_square hT b
  have h₁ := hu 0 le_rfl (by linarith)
  simp only [add_zero] at h₁
  have h₂ := hu h hh hhT
  have he : (∫ z in Icc T ((5 / 2) * T), H (z + h) ^ 2) =
      ∫ z in Icc (T + h) ((5 / 2) * T + h), H z ^ 2 := by
    simp_rw [integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (show T ≤ (5 / 2) * T by linarith),
      ← intervalIntegral.integral_of_le (show T + h ≤ (5 / 2) * T + h by linarith)]
    exact intervalIntegral.integral_comp_add_right (fun z => H z ^ 2) h
  change (∫ z in Icc T ((5 / 2) * T), H z ^ 2) +
    (∫ z in Icc T ((5 / 2) * T), H (z + h) ^ 2) ≤ _
  rw [he]
  calc
    _ ≤ B + B := add_le_add h₁ h₂
    _ = _ := by dsimp [B]; ring

private def finitePiece (N : ℕ) (f : ArithmeticSequence) (h z : ℝ) : ℂ :=
  ∑ n ∈ initialSegment N, (Ico ((n : ℝ) - h) (n : ℝ)).indicator (fun _ => f n) z

private theorem finitePiece_eq (N : ℕ) (f : ArithmeticSequence)
    (hf : ∀ n, N < n → f n = 0) {z h : ℝ} (hz : 0 ≤ z) (hh : 0 ≤ h) :
    finitePiece N f h z =
      ∑ n ∈ (initialSegment ⌊z + h⌋₊).filter (fun n : ℕ => z < (n : ℝ)), f n := by
  classical
  unfold finitePiece
  simp only [Set.indicator, Set.mem_Ico]
  let s := (initialSegment N).filter (fun n : ℕ => (n : ℝ) - h ≤ z ∧ z < (n : ℝ))
  rw [← Finset.sum_filter]
  change ∑ n ∈ s, f n = _
  refine Finset.sum_subset ?_ ?_
  · intro n hn
    obtain ⟨hn₁, hl, hu⟩ := Finset.mem_filter.mp hn
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hn₁).1, ?_⟩, hu⟩
    exact (Nat.le_floor_iff (by positivity)).mpr (by linarith)
  · intro n hn hn'
    apply hf
    by_contra! he
    obtain ⟨hn₁, hn₂⟩ := Finset.mem_filter.mp hn
    obtain ⟨hnL, hnH⟩ := Finset.mem_Icc.mp hn₁
    have hnZ := (Nat.le_floor_iff (show 0 ≤ z + h by positivity)).mp hnH
    exact hn' (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hnL, he⟩, by linarith, hn₂⟩)

private theorem measurable_finitePiece (N : ℕ) (f : ArithmeticSequence) (h : ℝ) :
    Measurable (finitePiece N f h) := by
  unfold finitePiece
  exact Finset.measurable_sum _ fun n _ => measurable_const.indicator measurableSet_Ico

private def truncatedIntegral (N : ℕ) (b : ArithmeticSequence) (T τ h z : ℝ) : ℂ :=
  (∫ v in -T..T, finitePolynomial N b (v - τ) * shortKernel z h v) / (↑(2 * Real.pi) : ℂ)

private theorem continuousOn_truncatedIntegral (N : ℕ) (b : ArithmeticSequence)
    {T h : ℝ} (τ : ℝ) (hT : 0 < T) (hh : 0 ≤ h) :
    ContinuousOn (truncatedIntegral N b T τ h) (Ici T) := by
  unfold truncatedIntegral
  simp_rw [intervalIntegral.integral_of_le (show -T ≤ T by linarith),
    ← integral_Icc_eq_integral_Ioc]
  exact (continuousOn_setKernel ((continuous_finitePolynomial N b).comp
    (continuous_id.sub continuous_const)) measurableSet_Icc Subset.rfl hh hT).div_const _

private theorem endpoint_error_energy
    (C : ℝ) (hC₀ : 0 ≤ C)
    (hC : ∀ (b : ArithmeticSequence) (c T x : ℝ), 0 < c → 1 ≤ T → 0 < x →
      absolutelyConvergent b c →
      ‖(∑ n ∈ initialSegment ⌊x⌋₊, b n) - verticalTerm b c T x‖ ≤
        C * errorSum b c T x)
    {T h : ℝ} (hT : 1 ≤ T) (hh : 0 ≤ h) (hhT : h ≤ T / 2)
    (b : ArithmeticSequence) (τ : ℝ)
    (hb : ∀ n : ℕ, b n ≠ 0 → (n : ℝ) ∈ Icc (T / 8) (16 * T)) :
    let N := ⌊16 * T⌋₊
    let f := fun n => b n * archimedeanTwist τ n
    let e := fun z => finitePiece N f h z - truncatedIntegral N b T τ h z
    IntegrableOn (fun z => ‖e z‖ ^ 2) (Icc T ((5 / 2) * T)) ∧
      (∫ z in Icc T ((5 / 2) * T), ‖e z‖ ^ 2) ≤
        16 * (1536 * C) ^ 2 * (1 + Real.log (1 + 16 * T)) ^ 2 *
          ∑ n ∈ initialSegment N, ‖b n‖ ^ 2 := by
  dsimp only
  let f := fun n => b n * archimedeanTwist τ n
  let N := ⌊16 * T⌋₊
  let S := Icc T ((5 / 2) * T)
  let H := fun z => ∑ n ∈ initialSegment N, ‖b n‖ * harmonicDistance z (n : ℝ)
  let e := fun z => finitePiece N f h z - truncatedIntegral N b T τ h z
  let G := fun z => 2 * (1536 * C) ^ 2 * (H z ^ 2 + H (z + h) ^ 2)
  have hT' : 0 < T := zero_lt_one.trans_le hT
  have hb' (n : ℕ) (hn : N < n) : b n = 0 := by
    by_contra h
    exact (Nat.not_le_of_gt hn) ((Nat.le_floor_iff (by positivity)).mpr (hb n h).2)
  have hf' (n : ℕ) (hn : N < n) : f n = 0 := by simp [f, hb' n hn]
  have hsum (z : ℝ) (hz : z ∈ Icc T (3 * T)) :
      (∑ n ∈ initialSegment N, ‖b n‖ * (z / (n : ℝ)) *
        PerronSpec.weight T (z / (n : ℝ))) ≤ 1536 * H z := by
    dsimp [H]
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro n _
    by_cases hn : b n = 0
    · simp [hn]
    · calc
        _ = ‖b n‖ * ((z / (n : ℝ)) * PerronSpec.weight T (z / (n : ℝ))) := by ring
        _ ≤ _ := (mul_le_mul_of_nonneg_left (endpoint_weight hT hz (hb n hn))
          (norm_nonneg _)).trans_eq (by ring)
  have hHc : Continuous H := continuous_finsetSum _ fun n _ =>
    (continuous_harmonicDistance n).const_mul _
  have hG : Continuous G := by
    dsimp only [G]
    fun_prop
  have hpoint (z : ℝ) (hz : z ∈ S) : ‖e z‖ ^ 2 ≤ G z := by
    have hzp : 0 < z := hT'.trans_le hz.1
    have hp := finite_perron C hC N b hb' hzp hh hT τ
    rw [← finitePiece_eq N f hf' hzp.le hh] at hp
    have hz₁ : z ∈ Icc T (3 * T) := ⟨hz.1, by linarith [hz.2]⟩
    have hz₂ : z + h ∈ Icc T (3 * T) := ⟨by linarith [hz.1], by linarith [hz.2]⟩
    have hle : ‖e z‖ ≤ 1536 * C * (H z + H (z + h)) :=
      hp.trans ((add_le_add (mul_le_mul_of_nonneg_left (hsum _ hz₂) hC₀)
        (mul_le_mul_of_nonneg_left (hsum _ hz₁) hC₀)).trans_eq (by ring))
    refine (pow_le_pow_left₀ (norm_nonneg _) hle 2).trans ?_
    dsimp [G]
    rw [mul_pow, mul_comm 2 ((1536 * C) ^ 2), mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (by nlinarith [sq_nonneg (H z - H (z + h))]) (sq_nonneg _)
  have heMeas : AEStronglyMeasurable (fun z => ‖e z‖ ^ 2) (volume.restrict S) := by
    apply AEStronglyMeasurable.pow
    apply AEStronglyMeasurable.norm
    exact (measurable_finitePiece N f h).aestronglyMeasurable.sub
      (((continuousOn_truncatedIntegral N b τ hT' hh).mono
        (show S ⊆ Ici T from fun _ hz => hz.1)).aestronglyMeasurable measurableSet_Icc)
  have heI : IntegrableOn (fun z => ‖e z‖ ^ 2) S :=
    hG.integrableOn_Icc.mono' heMeas (by
      filter_upwards [ae_restrict_mem (show MeasurableSet S from measurableSet_Icc)] with z hz
      simpa only [Real.norm_of_nonneg (sq_nonneg _)] using hpoint z hz)
  refine ⟨heI, ?_⟩
  calc
    _ ≤ ∫ z in S, G z :=
      setIntegral_mono_on heI hG.integrableOn_Icc measurableSet_Icc hpoint
    _ = 2 * (1536 * C) ^ 2 *
        ((∫ z in S, H z ^ 2) + ∫ z in S, H (z + h) ^ 2) := by
      unfold G
      rw [integral_const_mul]
      congr 1
      have hi₁ : IntegrableOn (fun z => H z ^ 2) S := (hHc.pow 2).integrableOn_Icc
      have hi₂ : IntegrableOn (fun z => H (z + h) ^ 2) S :=
        ((hHc.comp (continuous_id.add continuous_const)).pow 2).integrableOn_Icc
      exact integral_add hi₁ hi₂
    _ ≤ _ := (mul_le_mul_of_nonneg_left (endpoint_sq_on_window hT hh hhT b)
      (by positivity : 0 ≤ 2 * (1536 * C) ^ 2)).trans_eq (by ring)

open scoped Asymptotics

private theorem terminal_exponents {t : TerminalParameters} (ht : IsAdmissible t) :
    0 ≤ t.C ∧ 0 < t.B ∧ 0 < G₀ t.C ∧ 0 < t.b₁ ∧
    G₀ t.C + 6 ≤ 2 * (t.b₁ * ν₀) ∧ t.B + G₀ t.C + 4 ≤ K t - t.C - 2 := by
  obtain ⟨hg, hc, _, hb, _, h₁, h₂, h₃, hB, _, _, _, _⟩ := ht
  have hr : rho = 1 / 96 := by
    norm_num [rho, WidthSpec.rho0, WidthSpec.delta, min_def]
  rw [hr] at hb
  simp only [ν₀, hr]
  simp only [K, G₀] at *
  exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩

private theorem terminal_perron_scales (t : TerminalParameters) (X Y h : ℕ → ℝ)
    (ht : IsAdmissible t) (hs : IsTerminalSize atTop t X Y h) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ᶠ j in atTop,
      let L := SpScaleSpec.L (X j)
      let l := pieceLength t (X j) (h j)
      2 ≤ L ∧ 1 ≤ X j ∧ 2 ≤ Y j ∧ Y j ≤ X j ^ 2 ∧
      (∀ d : ℝ, 1 ≤ d → d ≤ L →
        let T := Y j / d
        let l' := l / d
        1 ≤ T ∧ 1 ≤ l' ∧ l' ≤ T / 2 ∧
        L ^ (t.B + G₀ t.C + 4) ≤ l' ∧
        ∀ U c : ℝ, 1 ≤ U → U ≤ L ^ t.B → 1 ≤ c → c ≤ 16 →
          L ^ (-D) ≤ (c * T / U) / X j ∧ (c * T / U) / X j ≤ L ^ D) := by
  obtain ⟨hX, ⟨D, hD, hY⟩, c, E, hc, hE, hh⟩ := hs
  obtain ⟨hC, hB, hG, _, _, hK⟩ := terminal_exponents ht
  have hL := Real.tendsto_log_atTop.comp hX
  have hone : ∀ᶠ j in atTop, SpScaleSpec.L (X j) ^ (E + D + 1) ≤ X j / 2 := by
    have hlittle := (isLittleO_log_rpow_rpow_atTop (E + D + 1) zero_lt_one).def
      (show 0 < (1 / 2 : ℝ) by norm_num)
    filter_upwards [hX.eventually hlittle, hX.eventually_ge_atTop 1,
      hL.eventually_ge_atTop 1] with j hj hjx hjl
    change 1 ≤ Real.log (X j) at hjl
    have hnon : 0 ≤ Real.log (X j) ^ (E + D + 1) := Real.rpow_nonneg (by linarith) _
    rw [Real.norm_of_nonneg hnon, Real.rpow_one, Real.norm_of_nonneg (by linarith)] at hj
    change Real.log (X j) ^ (E + D + 1) ≤ X j / 2
    linarith
  refine ⟨D + t.B + 5, by positivity, ?_⟩
  filter_upwards [hY, hh, hone, hL.eventually_ge_atTop 2, hL.eventually_ge_atTop (2 / c),
    hX.eventually_ge_atTop 1] with j hjY hjh hjpoly hjL hjLc hjX
  let L := SpScaleSpec.L (X j)
  let l := pieceLength t (X j) (h j)
  change 2 ≤ L at hjL
  change 2 / c ≤ L at hjLc
  change L ^ (E + D + 1) ≤ X j / 2 at hjpoly
  change L ^ (-D) ≤ Y j / X j ∧ Y j / X j ≤ L ^ D at hjY
  have hL₁ : 1 ≤ L := by linarith
  have hLp : 0 < L := by linarith
  have hXp : 0 < X j := zero_lt_one.trans_le hjX
  have hYlo : L ^ (-D) * X j ≤ Y j := (le_div_iff₀ hXp).mp hjY.1
  have hYhi : Y j ≤ L ^ D * X j := (div_le_iff₀ hXp).mp hjY.2
  have hXlo : 2 * L ^ (D + 1) ≤ X j := by
    have he := Real.rpow_le_rpow_of_exponent_le hL₁ (show D + 1 ≤ E + D + 1 by linarith)
    linarith
  have hpow : 2 * L ≤ Y j := by
    have hm := mul_le_mul_of_nonneg_left hXlo (Real.rpow_nonneg hLp.le (-D))
    rw [← mul_assoc, mul_comm (L ^ (-D)) 2, mul_assoc, ← Real.rpow_add hLp] at hm
    rw [show -D + (D + 1) = 1 by ring, Real.rpow_one] at hm
    exact hm.trans hYlo
  have hY2 : Y j ≤ X j ^ 2 := by
    have he := (Real.rpow_le_rpow_of_exponent_le hL₁ (show D ≤ D + 1 by linarith))
    have hLd : L ^ D ≤ X j := by linarith
    simpa [pow_two] using hYhi.trans (mul_le_mul_of_nonneg_right hLd hXp.le)
  let m := (pieceCount t (X j) : ℝ)
  have hm₁ : L ^ t.C ≤ m := Nat.le_ceil _
  have hLC : 1 ≤ L ^ t.C := Real.one_le_rpow hL₁ hC
  have hmp : 0 < m := zero_lt_one.trans_le (hLC.trans hm₁)
  have hm₂ : m ≤ 2 * L ^ t.C := by
    have hceil := Nat.ceil_lt_add_one (show 0 ≤ L ^ t.C by positivity)
    change m < L ^ t.C + 1 at hceil
    linarith
  have hl1 : l ≤ h j := (div_le_iff₀ hmp).mpr
    (le_mul_of_one_le_right (show 0 ≤ h j from (by positivity : 0 ≤ c * L ^ K t).trans hjh.1)
      (hLC.trans hm₁))
  have hℓY : l ≤ Y j / 2 := by
    have hp := (Real.rpow_le_rpow_of_exponent_le hL₁ (show E + D ≤ E + D + 1 by linarith)).trans hjpoly
    have hk := mul_le_mul_of_nonneg_left hp (Real.rpow_nonneg hLp.le (-D))
    rw [← Real.rpow_add hLp, show -D + (E + D) = E by ring] at hk
    exact hl1.trans (hjh.2.trans (hk.trans (by linarith [hYlo])))
  refine ⟨hjL, hjX, by linarith, hY2, ?_⟩
  intro d hd hdL
  dsimp only
  have hdp : 0 < d := by linarith
  have hT : 1 ≤ Y j / d := (le_div_iff₀ hdp).mpr (by linarith)
  have hl' : l / d ≤ Y j / d / 2 := by
    rw [div_right_comm (Y j) d 2]
    exact div_le_div_of_nonneg_right hℓY hdp.le
  have hpiece : L ^ (K t - t.C - 2) ≤ l / d := by
    change _ ≤ (h j / m) / d
    rw [div_div, le_div_iff₀ (mul_pos hmp hdp)]
    calc
      _ ≤ L ^ (K t - t.C - 2) * (2 * L ^ t.C * L) := by gcongr
      _ = (2 / L) * L ^ K t := by
        calc
          _ = 2 * (L ^ (K t - t.C - 2) * L ^ t.C * L ^ (1 : ℝ)) := by
            rw [Real.rpow_one]; ring
          _ = 2 * L ^ (K t - 1) := by
            rw [← Real.rpow_add hLp, ← Real.rpow_add hLp]
            congr 2
            ring
          _ = _ := by rw [Real.rpow_sub hLp, Real.rpow_one]; ring
      _ ≤ c * L ^ K t := by
        gcongr
        exact (div_le_iff₀ hLp).2 (by linarith [(div_le_iff₀ hc).1 hjLc])
      _ ≤ h j := hjh.1
  have hpiece' := (Real.rpow_le_rpow_of_exponent_le hL₁ hK).trans hpiece
  refine ⟨hT, (Real.one_le_rpow hL₁ (by positivity)).trans hpiece', hl', hpiece', ?_⟩
  intro U c' hU hUL hc' hc'₁
  have hUp : 0 < U := by linarith
  have hYp : 0 < Y j := by linarith
  let D' := D + t.B + 5
  constructor
  · rw [le_div_iff₀ hXp, le_div_iff₀ hUp, ← mul_div_assoc, le_div_iff₀ hdp,
      mul_assoc (_ * X j) U d]
    calc
      _ ≤ L ^ (-D') * X j * (L ^ t.B * L) := by gcongr
      _ = X j * L ^ (-D - 4) := by
        calc
          _ = X j * (L ^ (-D') * (L ^ t.B * L ^ (1 : ℝ))) := by rw [Real.rpow_one]; ring
          _ = _ := by
            rw [← Real.rpow_add hLp, ← Real.rpow_add hLp]
            congr 2
            dsimp [D']
            ring
      _ ≤ X j * L ^ (-D) := by gcongr; linarith
      _ ≤ c' * Y j := by
        rw [mul_comm (X j)]
        exact hYlo.trans (le_mul_of_one_le_left hYp.le hc')
  · rw [div_le_iff₀ hXp]
    have hstep : c' * (Y j / d) / U ≤ 16 * Y j := by
      have hd' : Y j / d ≤ Y j := div_le_self hYp.le hd
      exact (div_le_self (by positivity) hU).trans (by gcongr)
    refine hstep.trans ?_
    calc
      _ ≤ 16 * (L ^ D * X j) := by gcongr
      _ ≤ L ^ D' * X j := by
        have hL4 := pow_le_pow_left₀ (show 0 ≤ (2 : ℝ) by norm_num) hjL 4
        have he := Real.rpow_le_rpow_of_exponent_le hL₁ (show 4 ≤ t.B + 5 by linarith)
        have h16 : 16 ≤ L ^ (t.B + 5) := by
          have hcast : L ^ (4 : ℝ) = L ^ (4 : ℕ) := Real.rpow_natCast L 4
          rw [hcast] at he
          norm_num at hL4
          exact hL4.trans he
        rw [show D' = (t.B + 5) + D by dsimp [D']; ring, Real.rpow_add hLp]
        exact (mul_le_mul_of_nonneg_right h16 (by positivity : 0 ≤ L ^ D * X j)).trans_eq (by ring)

open scoped Asymptotics

/-- A subpower bound along every admissible choice of length is uniform
with a fixed positive logarithmic power to spare. -/
private theorem uniform_long_range_moment {X : ℕ → ℝ} (hX : Tendsto X atTop atTop)
    {D : ℝ} (hD : 0 ≤ D) (m : ℕ → ℝ → ℝ)
    (hm : ∀ Z : ℕ → ℝ, SpScaleSpec.IsLogarithmicScale atTop X Z →
      (fun j => m j (Z j)) =O[atTop] (fun j => SpScaleSpec.L (X j) ^ (1 / 2 : ℝ))) :
    ∀ᶠ j in atTop, ∀ Z : ℝ, SpScaleSpec.L (X j) ^ (-D) ≤ Z / X j →
      Z / X j ≤ SpScaleSpec.L (X j) ^ D → m j Z ≤ SpScaleSpec.L (X j) := by
  classical
  let L := fun j => SpScaleSpec.L (X j)
  let bad := fun j Z => L j ^ (-D) ≤ Z / X j ∧ Z / X j ≤ L j ^ D ∧ L j < m j Z
  let Z (j : ℕ) : ℝ := if h : ∃ z, bad j z then h.choose else X j
  have hchoice (j : ℕ) (hj : ∃ z, bad j z) : bad j (Z j) := by
    simpa only [Z, dite_eq_left hj] using hj.choose_spec
  have hL : Tendsto L atTop atTop := Real.tendsto_log_atTop.comp hX
  have hZ : SpScaleSpec.IsLogarithmicScale atTop X Z := by
    refine ⟨D, hD, ?_⟩
    filter_upwards [hL.eventually_ge_atTop 1, hX.eventually_ge_atTop 1] with j hjL hjX
    change L j ^ (-D) ≤ Z j / X j ∧ Z j / X j ≤ L j ^ D
    by_cases hj : ∃ z, bad j z
    · exact ⟨(hchoice j hj).1, (hchoice j hj).2.1⟩
    · rw [show Z j = X j by simp [Z, hj], div_self (by linarith : X j ≠ 0)]
      exact ⟨Real.rpow_le_one_of_one_le_of_nonpos hjL (by linarith),
        Real.one_le_rpow hjL hD⟩
  obtain ⟨C, hC⟩ := (hm Z hZ).bound
  have hC' := ((tendsto_rpow_atTop (show 0 < (1 / 2 : ℝ) by norm_num)).comp hL)
    |>.eventually_ge_atTop C
  filter_upwards [hC, hC', hL.eventually_ge_atTop 1] with j hj hjC hjL
  intro z hz₁ hz₂
  by_contra! hb
  have hbad : ∃ z, bad j z := ⟨z, hz₁, hz₂, hb⟩
  have hbad' := (hchoice j hbad).2.2
  have hpow : 0 ≤ L j ^ (1 / 2 : ℝ) := Real.rpow_nonneg (by linarith) _
  rw [Real.norm_of_nonneg hpow] at hj
  have hmul := mul_le_mul_of_nonneg_right hjC hpow
  change C * L j ^ (1 / 2 : ℝ) ≤ L j ^ (1 / 2 : ℝ) * L j ^ (1 / 2 : ℝ) at hmul
  rw [← Real.rpow_add (show 0 < L j by linarith), show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num,
    Real.rpow_one] at hmul
  exact (not_lt_of_ge ((le_abs_self _).trans (hj.trans hmul))) hbad'

private theorem positive_initialSegment_sum (M : ℝ) (F : ℕ → ℝ) (hM : 0 ≤ M) :
    (∑ n ∈ (⟨0, M⟩ : ShortInterval).integers,
      (SpecdefSpec.intervalWeight F n) ^ 2) =
        ∑ n ∈ initialSegment ⌊M⌋₊, F n ^ 2 := by
  classical
  symm
  refine Finset.sum_bij (fun n _ => (n : ℤ)) ?_ ?_ ?_ ?_
  · intro n hn
    obtain ⟨hnL, hnR⟩ := Finset.mem_Icc.mp hn
    apply (mem_integers ⟨0, M⟩ (n : ℤ)).2
    change 0 < ((n : ℤ) : ℝ) ∧ ((n : ℤ) : ℝ) ≤ 0 + M
    rw [zero_add, Int.cast_natCast]
    exact ⟨by exact_mod_cast hnL, (Nat.le_floor_iff hM).1 hnR⟩
  · intro n hn n' hn' he
    exact_mod_cast he
  · intro q hq
    have hq' := (mem_integers ⟨0, M⟩ q).1 hq
    change 0 < (q : ℝ) ∧ (q : ℝ) ≤ 0 + M at hq'
    have hqp : 0 < q := by exact_mod_cast hq'.1
    have he : (q.toNat : ℤ) = q := Int.toNat_of_nonneg hqp.le
    refine ⟨q.toNat, Finset.mem_Icc.mpr ⟨?_, ?_⟩, he⟩
    · exact_mod_cast (show (1 : ℤ) ≤ (q.toNat : ℤ) by rw [he]; omega)
    · apply (Nat.le_floor_iff hM).2
      rw [← Int.cast_natCast, he, ← zero_add M]
      exact hq'.2
  · intro n hn
    have hn' := (Finset.mem_Icc.mp hn).1
    have hp : (0 : ℤ) < (n : ℤ) := by exact_mod_cast hn'
    simp [SpecdefSpec.intervalWeight, Nat.ne_of_gt (show 0 < n from hn')]

private theorem square_energy_sum {ι : Type*} (s : Finset ι) (F : ι → ℝ → ℂ)
    (S : Set ℝ) (hF : ∀ i ∈ s, IntegrableOn (fun z => ‖F i z‖ ^ 2) S)
    (hFm : ∀ i ∈ s, AEStronglyMeasurable (F i) (volume.restrict S)) :
    IntegrableOn (fun z => ‖∑ i ∈ s, F i z‖ ^ 2) S ∧
      (∫ z in S, ‖∑ i ∈ s, F i z‖ ^ 2) ≤
        (s.card : ℝ) * ∑ i ∈ s, ∫ z in S, ‖F i z‖ ^ 2 := by
  let q := fun z => ‖∑ i ∈ s, F i z‖ ^ 2
  let g := fun z => (s.card : ℝ) * ∑ i ∈ s, ‖F i z‖ ^ 2
  have hqi : AEStronglyMeasurable q (volume.restrict S) :=
    by
      convert (Finset.aestronglyMeasurable_sum s hFm).norm.pow 2 using 1
      ext z
      simp only [q, Finset.sum_apply, Pi.pow_apply]
  have hgi : IntegrableOn g S := (integrable_finsetSum _ hF).const_mul _
  have hpoint (z : ℝ) : q z ≤ g z := by
    refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
    have hc := Finset.sum_mul_sq_le_sq_mul_sq s (fun i => (1 : ℝ)) (fun i => ‖F i z‖)
    simpa [q, g] using hc
  have hq : IntegrableOn q S := hgi.mono' hqi
    (.of_forall fun z => by
      rw [Real.norm_of_nonneg (show 0 ≤ q z from sq_nonneg _)]
      exact hpoint z)
  refine ⟨hq, ?_⟩
  calc
    _ ≤ ∫ z in S, g z := integral_mono hq hgi hpoint
    _ = _ := by unfold g; rw [integral_const_mul, integral_finsetSum _ hF]

private theorem square_energy_scaled {f : ℝ → ℂ} (c : ℂ) (S : Set ℝ)
    (hf : IntegrableOn (fun z => ‖f z‖ ^ 2) S) :
    IntegrableOn (fun z => ‖c * f z‖ ^ 2) S ∧
      (∫ z in S, ‖c * f z‖ ^ 2) = ‖c‖ ^ 2 * ∫ z in S, ‖f z‖ ^ 2 := by
  simp_rw [norm_mul, mul_pow]
  exact ⟨hf.const_mul _, integral_const_mul _ _⟩

private theorem square_energy_three (e₀ e₁ e₂ : ℝ → ℂ) (S : Set ℝ)
    (hm₀ : AEStronglyMeasurable e₀ (volume.restrict S))
    (hm₁ : AEStronglyMeasurable e₁ (volume.restrict S))
    (hm₂ : AEStronglyMeasurable e₂ (volume.restrict S))
    (hi₀ : IntegrableOn (fun z => ‖e₀ z‖ ^ 2) S)
    (hi₁ : IntegrableOn (fun z => ‖e₁ z‖ ^ 2) S)
    (hi₂ : IntegrableOn (fun z => ‖e₂ z‖ ^ 2) S) :
    IntegrableOn (fun z => ‖e₀ z + e₁ z - e₂ z‖ ^ 2) S ∧
      (∫ z in S, ‖e₀ z + e₁ z - e₂ z‖ ^ 2) ≤
        3 * ((∫ z in S, ‖e₀ z‖ ^ 2) + (∫ z in S, ‖e₁ z‖ ^ 2) +
          ∫ z in S, ‖e₂ z‖ ^ 2) := by
  let g := fun z => 3 * (‖e₀ z‖ ^ 2 + ‖e₁ z‖ ^ 2 + ‖e₂ z‖ ^ 2)
  have hg : IntegrableOn g S := ((hi₀.add hi₁).add hi₂).const_mul _
  have hpoint (z : ℝ) : ‖e₀ z + e₁ z - e₂ z‖ ^ 2 ≤ g z := by
    have htriangle := (norm_sub_le (e₀ z + e₁ z) (e₂ z)).trans
      (add_le_add_left (norm_add_le (e₀ z) (e₁ z)) _)
    refine (pow_le_pow_left₀ (norm_nonneg _) htriangle 2).trans ?_
    dsimp [g]
    nlinarith [sq_nonneg (‖e₀ z‖ - ‖e₁ z‖), sq_nonneg (‖e₀ z‖ - ‖e₂ z‖),
      sq_nonneg (‖e₁ z‖ - ‖e₂ z‖)]
  have he : IntegrableOn (fun z => ‖e₀ z + e₁ z - e₂ z‖ ^ 2) S :=
    hg.mono' (((hm₀.add hm₁).sub hm₂).norm.pow _)
      (.of_forall fun z => by
      rw [Real.norm_of_nonneg (show 0 ≤ ‖e₀ z + e₁ z - e₂ z‖ ^ 2 from sq_nonneg _)]
      exact hpoint z)
  refine ⟨he, (integral_mono he hg hpoint).trans_eq ?_⟩
  unfold g
  rw [integral_const_mul]
  congr 1
  have hI : IntegrableOn (fun z => ‖e₀ z‖ ^ 2 + ‖e₁ z‖ ^ 2) S := hi₀.add hi₁
  rw [integral_add hI hi₂, integral_add hi₀ hi₁]

private theorem square_energy_div_argument {f : ℝ → ℂ} {Y d : ℝ} (hY : 0 ≤ Y) (hd : 0 < d)
    (hf : IntegrableOn (fun z => ‖f z‖ ^ 2) (Icc (Y / d) ((5 / 2) * (Y / d)))) :
    IntegrableOn (fun x => ‖f (x / d)‖ ^ 2) (Icc Y (5 * Y / 2)) ∧
      (∫ x in Icc Y (5 * Y / 2), ‖f (x / d)‖ ^ 2) =
        d * ∫ z in Icc (Y / d) ((5 / 2) * (Y / d)), ‖f z‖ ^ 2 := by
  let g := fun z => ‖f z‖ ^ 2
  have heq : (5 / 2) * (Y / d) = (5 * Y / 2) / d := by ring
  rw [heq] at hf ⊢
  have h₁ : Y ≤ 5 * Y / 2 := by linarith
  have h₂ : Y / d ≤ (5 * Y / 2) / d := div_le_div_of_nonneg_right h₁ hd.le
  constructor
  · apply (intervalIntegrable_iff_integrableOn_Icc_of_le h₁ (by finiteness)).1
    have hi : IntervalIntegrable g volume (Y / d) ((5 * Y / 2) / d) :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le h₂ (by finiteness)).2 hf
    simpa [div_eq_mul_inv, mul_assoc, hd.ne'] using hi.comp_mul_right (c := d⁻¹)
  · rw [integral_Icc_eq_integral_Ioc, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le h₁, ← intervalIntegral.integral_of_le h₂]
    exact intervalIntegral.integral_comp_div (f := g) hd.ne'

private theorem supported_coeff_square (M m L : ℝ) (hM : 0 < M)
    (b : ArithmeticSequence) (w : ℕ → ℝ)
    (hb : ∀ n, ‖b n‖ ≤ m * w n)
    (hs : ∀ n : ℕ, b n ≠ 0 → M / 64 ≤ (n : ℝ))
    (hw : (∑ n ∈ initialSegment ⌊M⌋₊, w n ^ 2) ≤ M * L) :
    (∑ n ∈ initialSegment ⌊M⌋₊, ‖b n / (n : ℂ)‖ ^ 2) ≤ 4096 * m ^ 2 * L / M := by
  have hpoint (n : ℕ) (hn : n ∈ initialSegment ⌊M⌋₊) :
      ‖b n / (n : ℂ)‖ ^ 2 ≤ (64 / M) ^ 2 * m ^ 2 * w n ^ 2 := by
    by_cases hz : b n = 0
    · simp only [hz, zero_div, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)]
      positivity
    · have hnp : 0 < (n : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hn).1
      have hm : 0 ≤ m * w n := (norm_nonneg _).trans (hb n)
      rw [norm_div, Complex.norm_natCast]
      have hle : ‖b n‖ / (n : ℝ) ≤ (64 / M) * (m * w n) := by
        calc
          _ ≤ (m * w n) / (n : ℝ) := div_le_div_of_nonneg_right (hb n) hnp.le
          _ ≤ (m * w n) / (M / 64) := div_le_div_of_nonneg_left hm (by positivity) (hs n hz)
          _ = _ := by ring
      exact (pow_le_pow_left₀ (by positivity) hle 2).trans_eq (by ring)
  calc
    _ ≤ ∑ n ∈ initialSegment ⌊M⌋₊, (64 / M) ^ 2 * m ^ 2 * w n ^ 2 :=
      Finset.sum_le_sum hpoint
    _ = (64 / M) ^ 2 * m ^ 2 * ∑ n ∈ initialSegment ⌊M⌋₊, w n ^ 2 :=
      (Finset.mul_sum ..).symm
    _ ≤ (64 / M) ^ 2 * m ^ 2 * (M * L) :=
      mul_le_mul_of_nonneg_left hw (by positivity)
    _ = _ := by field_simp; ring

private theorem log_endpoint {T X : ℝ} (hT : 1 ≤ T) (hX : 1 ≤ X) (hTX : T ≤ X ^ 2)
    (hL : 1 ≤ SpScaleSpec.L X) :
    (1 + Real.log (1 + 16 * T)) ^ 2 ≤ (3 + Real.log 17) ^ 2 * (SpScaleSpec.L X) ^ 2 := by
  have hXp : 0 < X := zero_lt_one.trans_le hX
  have hXX : 1 ≤ X ^ 2 := one_le_pow₀ hX
  have hle := Real.log_le_log (show 0 < 1 + 16 * T by linarith)
    (show 1 + 16 * T ≤ 17 * X ^ 2 by linarith)
  rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow] at hle
  norm_num at hle
  have h₁ := Real.log_nonneg (show 1 ≤ 1 + 16 * T by linarith)
  have h₂ := Real.log_nonneg (show 1 ≤ (17 : ℝ) by norm_num)
  have hL' : 1 ≤ Real.log X := hL
  rw [← mul_pow]
  refine pow_le_pow_left₀ (by linarith) ?_ 2
  change 1 + Real.log (1 + 16 * T) ≤ (3 + Real.log 17) * Real.log X
  nlinarith [mul_nonneg (sub_nonneg.mpr hL') h₂]

private theorem terminal_numeric_savings {t : TerminalParameters} (ht : IsAdmissible t)
    {L h U : ℝ} (hL : 1 ≤ L) (hh : L ^ (t.B + G₀ t.C + 4) ≤ h)
    (_hU : 1 ≤ U) (hUL : U ≤ L ^ t.B) :
    U ≤ h ∧ L ^ 3 ≤ h ^ 2 * L ^ (-G₀ t.C) ∧
    L ^ 5 * ((L ^ t.b₁) ^ (-ν₀)) ^ 2 ≤ L ^ (-G₀ t.C) ∧
    1 ≤ h ^ 2 * L ^ (-G₀ t.C) := by
  obtain ⟨_, hB, hG, _, hsave, _⟩ := terminal_exponents ht
  have hLp := zero_lt_one.trans_le hL
  have hhG : L ^ (G₀ t.C + 3) ≤ h :=
    (Real.rpow_le_rpow_of_exponent_le hL (by linarith)).trans hh
  have hh₁ : 1 ≤ h :=
    (Real.one_le_rpow hL (by linarith : 0 ≤ G₀ t.C + 3)).trans hhG
  have hmain : L ^ 3 ≤ h ^ 2 * L ^ (-G₀ t.C) := by
    calc
      _ = L ^ (G₀ t.C + 3) * L ^ (-G₀ t.C) := by
        rw [← Real.rpow_add hLp, show G₀ t.C + 3 + -G₀ t.C = 3 by ring]
        exact (Real.rpow_natCast L 3).symm
      _ ≤ h * L ^ (-G₀ t.C) := by gcongr
      _ ≤ _ := by gcongr; nlinarith
  refine ⟨hUL.trans ((Real.rpow_le_rpow_of_exponent_le hL (by linarith)).trans hh),
    hmain, ?_, (one_le_pow₀ hL).trans hmain⟩
  have hp : ((L ^ t.b₁) ^ (-ν₀)) ^ (2 : ℕ) = L ^ (-(2 * (t.b₁ * ν₀))) := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (Real.rpow_nonneg hLp.le _),
      ← Real.rpow_mul hLp.le]
    congr 2
    push_cast
    ring
  rw [hp, ← Real.rpow_natCast L 5, ← Real.rpow_add hLp]
  exact Real.rpow_le_rpow_of_exponent_le hL (by push_cast; linarith)

private theorem band_parameters {t : TerminalParameters} (ht : IsAdmissible t) :
    MassSpec.IsBandParameters t := by
  obtain ⟨h₁, h₂, h₃, h₄, _, h₅, h₆, h₇, _⟩ := ht
  exact ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩

private theorem terminal_block_upper {t : TerminalParameters} (ht : IsAdmissible t) (X : ℝ)
    (hL : 1 ≤ SpScaleSpec.L X) (j : Fin 2) (k : ℕ) (hk : k ∈ dyadicBlocks t X j) :
    (2 : ℝ) ^ k ≤ SpScaleSpec.L X ^ t.B := by
  obtain ⟨p, hp⟩ := (TerminalData.mem_dyadicBlocks t X j k).mp hk
  obtain ⟨hp, hl, _⟩ := Finset.mem_filter.mp hp
  have hupper : (p : ℝ) ≤ SpScaleSpec.L X ^ t.B := by
    obtain ⟨_, _, _, _, _, h₁, h₂, h₃, _⟩ := ht
    by_cases hj : j = 0
    · rw [band, ite_eq_left hj, SpecdefSpec.logPrimeBand, mem_completePrimeBand] at hp
      exact hp.2.2.trans (Real.rpow_le_rpow_of_exponent_le hL (by linarith))
    · rw [band, ite_eq_right hj, SpecdefSpec.logPrimeBand, mem_completePrimeBand] at hp
      exact hp.2.2
  exact hl.le.trans hupper

private theorem terminal_block_count {t : TerminalParameters} (ht : IsAdmissible t) (X : ℝ)
    (hL : 1 ≤ SpScaleSpec.L X) (j : Fin 2) :
    ((dyadicBlocks t X j).card : ℝ) ≤ (t.B / Real.log 2 + 1) * SpScaleSpec.L X := by
  let L := SpScaleSpec.L X
  let R := t.B * Real.log L / Real.log 2
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hB := (terminal_exponents ht).2.1
  have hR : 0 ≤ R := by
    dsimp [R]
    exact div_nonneg (mul_nonneg hB.le (Real.log_nonneg hL)) hlog.le
  have hsub : dyadicBlocks t X j ⊆ Finset.range (⌊R⌋₊ + 1) := by
    intro k hk
    have hlog' := Real.log_le_log (show 0 < (2 : ℝ) ^ k by positivity)
      (terminal_block_upper ht X hL j k hk)
    rw [Real.log_pow, Real.log_rpow (zero_lt_one.trans_le hL)] at hlog'
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le
      ((Nat.le_floor_iff hR).mpr ((le_div_iff₀ hlog).mpr hlog')))
  have hcard : ((dyadicBlocks t X j).card : ℝ) ≤ (⌊R⌋₊ : ℝ) + 1 := by
    exact_mod_cast ((Finset.card_le_card hsub).trans_eq (Finset.card_range _))
  have hLR : Real.log L ≤ L := (Real.log_le_sub_one_of_pos (zero_lt_one.trans_le hL)).trans (by linarith)
  calc
    _ ≤ R + 1 := add_le_add_left (Nat.floor_le hR) 1 |>.trans' hcard
    _ ≤ t.B * L / Real.log 2 + L := by
      dsimp [R]
      gcongr
    _ = _ := by ring

private theorem truncated_minus_retained {ι : Type*} (s : Finset ι) (F : ι → ℝ → ℂ)
    (hF : ∀ i ∈ s, Continuous (F i))
    {S : Set ℝ} (hS : MeasurableSet S) {a b h T : ℝ}
    (hsub : S ⊆ Icc a b) (hh : 0 ≤ h) (hT : 0 ≤ T) (z : ℝ) :
    (∫ v in -T..T, (∑ i ∈ s, F i v) * shortKernel z h v) -
      (∑ i ∈ s, ∫ v in S, F i v * shortKernel z h v) =
        (∑ i ∈ s, ∫ v in Icc (-T) T \ S, F i v * shortKernel z h v) -
          (∑ i ∈ s, ∫ v in S \ Icc (-T) T, F i v * shortKernel z h v) := by
  rw [intervalIntegral.integral_of_le (by linarith), ← integral_Icc_eq_integral_Ioc]
  simp_rw [Finset.sum_mul]
  rw [integral_finsetSum _ (fun i hi => integrableOn_setKernel (hF i hi)
    measurableSet_Icc Subset.rfl hh z), ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i hi => by
    simpa only [intervalIntegral.integral_of_le (show -T ≤ T by linarith),
      ← integral_Icc_eq_integral_Ioc] using split_frequency_integral (hF i hi) hS hsub hh hT z

private theorem tail_energy {ι : Type*} (s : Finset ι) (A B : ι → ℝ → ℂ)
    (hA : ∀ i ∈ s, Continuous (A i)) (hB : ∀ i ∈ s, Continuous (B i))
    {F : Set ℝ} (hF : MeasurableSet F) {a b h T C J : ℝ} (hsub : F ⊆ Icc a b)
    (hh : 0 ≤ h) (hhT : h ≤ T / 2) (hT : 0 < T) (hC : 0 ≤ C) (_hJ : 0 ≤ J)
    (hcof : ∀ i ∈ s, ∀ v ∈ F, ‖B i v‖ ≤ C)
    (hMass : (∑ i ∈ s, ∫ v in F, ‖A i v‖) ≤ J) :
    let S := Icc T ((5 / 2) * T)
    let e := fun z => ∑ i ∈ s,
      ∫ v in F \ Icc (-T) T, A i v * B i v * shortKernel z h v
    ContinuousOn e S ∧ IntegrableOn (fun z => ‖e z‖ ^ 2) S ∧
      (∫ z in S, ‖e z‖ ^ 2) ≤ (6 * C * J) ^ 2 * ((3 / 2) * T) := by
  dsimp only
  let S := Icc T ((5 / 2) * T)
  let F' := F \ Icc (-T) T
  let e := fun z => ∑ i ∈ s, ∫ v in F', A i v * B i v * shortKernel z h v
  have hF' : MeasurableSet F' := hF.diff measurableSet_Icc
  have hSub' : F' ⊆ Icc a b := sdiff_subset.trans hsub
  have he : ContinuousOn e S := continuousOn_finsetSum _ fun i hi =>
    (continuousOn_setKernel ((hA i hi).mul (hB i hi)) hF' hSub' hh hT).mono
      (fun _ hz => hz.1)
  have hi : IntegrableOn (fun z => ‖e z‖ ^ 2) S := (he.norm.pow 2).integrableOn_Icc
  have hS' : F' = F ∩ {v | T < |v + (0 : ℝ)|} := by
    ext v
    change (v ∈ F ∧ ¬ (-T ≤ v ∧ v ≤ T)) ↔ v ∈ F ∧ T < |v + 0|
    rw [← abs_le, not_le, add_zero]
  have hpoint (z : ℝ) (hz : z ∈ S) : ‖e z‖ ≤ 6 * C * J := by
    unfold e
    refine (norm_sum_le s (fun i => ∫ v in F', A i v * B i v * shortKernel z h v)).trans ?_
    calc
      _ ≤ ∑ i ∈ s, (6 * C) * ∫ v in F, ‖A i v‖ := by
        apply Finset.sum_le_sum
        intro i hi'
        have hz₁ : 0 < z := hT.trans_le hz.1
        have hz₂ : 2 * z + h ≤ 6 * T := by linarith [hz.2]
        have hAi : IntegrableOn (fun v => ‖A i v‖) F :=
          ((hA i hi').norm.integrableOn_Icc.mono_set hsub)
        have hbnd := block_tail_bound (A := A i) (B := B i) (τ := 0)
          hF hC hT hz₁ hh hz₂ hAi (hcof i hi')
        rw [hS']
        simpa only [add_zero] using hbnd
      _ ≤ 6 * C * J := by rw [← Finset.mul_sum]; gcongr
  refine ⟨he, hi, ?_⟩
  calc
    _ ≤ ∫ z in S, (6 * C * J) ^ 2 :=
      setIntegral_mono_on hi (by exact integrableOn_const measure_Icc_lt_top.ne) measurableSet_Icc
        (fun z hz => pow_le_pow_left₀ (norm_nonneg _) (hpoint z hz) _)
    _ = _ := by
      rw [setIntegral_const, Real.volume_real_Icc_of_le (show T ≤ (5 / 2) * T by linarith)]
      simp only [smul_eq_mul]
      ring

private theorem band_mass_pair_bounds (hMertens : SpWeightSpec.harmonicMassStatement)
    (t : TerminalParameters) (ht : IsAdmissible t) :
    ∃ m M : ℝ, 0 < m ∧ 0 < M ∧ ∀ᶠ X : ℝ in atTop,
      m ≤ mass t X 0 ∧ mass t X 0 ≤ M ∧ m ≤ mass t X 1 ∧ mass t X 1 ≤ M := by
  obtain ⟨_, _, _, hb, _, _⟩ := terminal_exponents ht
  obtain ⟨_, _, _, _, _, h₁, h₂, h₃, _⟩ := ht
  have hb₂ : 0 < t.b₂ := by linarith
  let d₁ := Real.log (t.B₁ / t.b₁)
  let d₂ := Real.log (t.B / t.b₂)
  have hd₁ : 0 < d₁ := Real.log_pos ((lt_div_iff₀ hb).mpr (by simpa))
  have hd₂ : 0 < d₂ := Real.log_pos ((lt_div_iff₀ hb₂).mpr (by simpa))
  let m := (min d₁ d₂) / 2
  let M := 2 * max d₁ d₂
  have hm : 0 < m := div_pos (lt_min hd₁ hd₂) (by norm_num)
  have hM : 0 < M := mul_pos (by norm_num) (hd₁.trans_le (le_max_left _ _))
  have hlog : Tendsto (fun X : ℝ => Real.log (SpScaleSpec.L X)) atTop atTop :=
    Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
  have hbound (b B : ℝ) (hb : 0 < b) (hbB : b < B) :
      ∀ᶠ X : ℝ in atTop, ‖harmonicMass (SpecdefSpec.logPrimeBand X b B) -
        Real.log (B / b)‖ ≤ m := by
    obtain ⟨C, hC⟩ := (hMertens b B hb hbB).bound
    filter_upwards [hC, hlog.eventually_ge_atTop (max 1 (C / m))] with X hx hy
    have hpos : 0 < Real.log (SpScaleSpec.L X) :=
      zero_lt_one.trans_le ((le_max_left _ _).trans hy)
    have hl := (le_max_right 1 (C / m)).trans hy
    rw [Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), ← div_eq_mul_inv] at hx
    exact hx.trans ((div_le_iff₀ hpos).mpr (by
      have hh := (div_le_iff₀ hm).mp hl
      linarith))
  refine ⟨m, M, hm, hM, ?_⟩
  filter_upwards [hbound t.b₁ t.B₁ hb h₁, hbound t.b₂ t.B hb₂ h₃] with X hX₁ hX₂
  change ‖mass t X 0 - d₁‖ ≤ m at hX₁
  change ‖mass t X 1 - d₂‖ ≤ m at hX₂
  rw [Real.norm_eq_abs, abs_le] at hX₁ hX₂
  have hm₁ : 2 * m ≤ d₁ := by dsimp [m]; linarith [min_le_left d₁ d₂]
  have hm₂ : 2 * m ≤ d₂ := by dsimp [m]; linarith [min_le_right d₁ d₂]
  have hM₁ : 2 * d₁ ≤ M := by dsimp [M]; linarith [le_max_left d₁ d₂]
  have hM₂ : 2 * d₂ ≤ M := by dsimp [M]; linarith [le_max_right d₁ d₂]
  exact ⟨by linarith [hX₁.1], by linarith [hX₁.2], by linarith [hX₂.1], by linarith [hX₂.2]⟩

private theorem terminal_long_moment_sums (hMom : SpWeightSpec.longMomentsStatement.{0})
    (t : TerminalParameters) (X Y h P : ℕ → ℝ) (ν : ℕ → ℕ → ℝ)
    (ht : IsTerminalData atTop t X Y h P ν) (D : ℝ) (hD : 0 ≤ D) :
    ∀ᶠ j in atTop, ∀ M : ℝ, SpScaleSpec.L (X j) ^ (-D) ≤ M / X j →
      M / X j ≤ SpScaleSpec.L (X j) ^ D →
      ((∑ n ∈ initialSegment ⌊M⌋₊, W t (X j) (P j) (ν j) n ^ 2) ≤ M * SpScaleSpec.L (X j)) ∧
      ((∑ n ∈ initialSegment ⌊M⌋₊, (W₀ t (P j) (ν j) n * bandMark t (X j) 1 n) ^ 2) ≤
        M * SpScaleSpec.L (X j)) := by
  classical
  let L := fun j => SpScaleSpec.L (X j)
  let weight := fun k j => SpWeightSpec.subproduct k (X j) (P j) (ν j) t.sStar
    t.b₁ t.B₁ (some (t.b₂, t.B))
  let K₁ : Finset (Fin 3) := {0, 1, 2}
  let K₂ : Finset (Fin 3) := {0, 2}
  obtain ⟨ht, hs, hw⟩ := ht
  have hX := hs.1
  have hL : Tendsto L atTop atTop := Real.tendsto_log_atTop.comp hX
  have hu (k : Finset (Fin 3)) :
      ∀ᶠ j in atTop, ∀ M : ℝ, L j ^ (-D) ≤ M / X j → M / X j ≤ L j ^ D →
        SpWeightSpec.weightMoment ⟨0, M⟩ (weight k j) 2 ≤ L j := by
    apply uniform_long_range_moment hX hD
    intro Z hZ
    let J : ℕ → ShortInterval := fun j => ⟨0, Z j⟩
    have hJ : SpWeightSpec.IsLongInterval atTop X J := ⟨hZ, .of_forall fun _ => le_rfl⟩
    exact hMom atTop X P ν t.aStar t.b₁ t.B₁ t.sStar (some (t.b₂, t.B)) J
      hX hw hJ k 2 (by norm_num) (1 / 2) (by norm_num)
  filter_upwards [hu K₁, hu K₂, hX.eventually_ge_atTop 1, hL.eventually_ge_atTop 1]
    with j hj₁ hj₂ hjX hjL
  intro M hlow hhigh
  have hMp : 0 < M := by
    have hdiv : 0 < M / X j :=
      (Real.rpow_pos_of_pos (zero_lt_one.trans_le hjL) _).trans_le hlow
    rw [lt_div_iff₀ (zero_lt_one.trans_le hjX), zero_mul] at hdiv
    exact hdiv
  have hsum (k : Finset (Fin 3))
      (hk : SpWeightSpec.weightMoment ⟨0, M⟩ (weight k j) 2 ≤ L j) :
      (∑ n ∈ initialSegment ⌊M⌋₊, weight k j n ^ 2) ≤ M * L j := by
    unfold SpWeightSpec.weightMoment at hk
    dsimp only at hk
    rw [positive_initialSegment_sum M _ hMp.le] at hk
    simpa [mul_comm] using (div_le_iff₀ hMp).1 hk
  have hW₁ (n : ℕ) : weight K₁ j n = W t (X j) (P j) (ν j) n := by
    simp [weight, K₁, SpWeightSpec.subproduct, SpWeightSpec.weightFactor,
      W, SpecdefSpec.terminalWeight, SpecdefSpec.intermediateWeight]
    ring
  have hW₂ (n : ℕ) : weight K₂ j n = W₀ t (P j) (ν j) n * bandMark t (X j) 1 n := by
    simp [weight, K₂, SpWeightSpec.subproduct, SpWeightSpec.weightFactor, W₀,
      bandMark, band, SpecdefSpec.logPrimeBandWeight]
  exact ⟨by simpa only [hW₁] using hsum K₁ (hj₁ M hlow hhigh),
    by simpa only [hW₂] using hsum K₂ (hj₂ M hlow hhigh)⟩

open private continuous_primePolynomial measurable_exceptional from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Mass

set_option maxHeartbeats 2200000 in
theorem retained_formula : PerronErrorSpec.retainedFormulaStatement := by
  classical
  intro t X Y h P ν r a κ ht hr hκ hlong
  obtain ⟨cp, hcp, hper⟩ := Perron.truncated_formula
  obtain ⟨cs, hcs, hsq⟩ := OrdinarySquare.ordinaryMeanSquare
  obtain ⟨ce, hce, heng⟩ := Gshort.shortEnergyOn 1 (5 / 2) zero_lt_one (by norm_num)
  have heng' := fun X h U V b hh hX hU hV hc hb ht => by
    simpa only [one_mul] using heng X h U V b hh hX hU hV hc hb ht
  obtain ⟨D, hD, hscales⟩ := terminal_perron_scales t X Y h ht.1 ht.2.1
  have hm := terminal_long_moment_sums SpWeight.longMoments t X Y h P ν ht D hD
  obtain ⟨m, M, hm₀, hM₀, hmasses⟩ := band_mass_pair_bounds SpWeight.harmonicMass t ht.1
  obtain ⟨cj, hcj, hjoint⟩ := Mass.jointMass t (band_parameters ht.1) D hD
  obtain ⟨cb, hcb, hcof⟩ := cofactor_bound t X Y h P ν r a κ ht hr hκ hlong
  have hrecomb := recombination t X Y h P ν r a ht hr
  have hsecond := Cofactor.second_majorant t X Y h P ν r a ht hr
  obtain ⟨_, hB, hG, _, _, _⟩ := terminal_exponents ht.1
  let R := t.B / Real.log 2 + 1
  have hR : 0 < R := by
    dsimp [R]
    have := div_pos hB (Real.log_pos (by norm_num : (1 : ℝ) < 2))
    linarith
  let qmax := ((2 * Real.pi) * (m * m))⁻¹
  let Cend := 16 * (1536 * cp) ^ 2 * (3 + Real.log 17) ^ 2 * 16
  let Cblock := ce * cs * 4096 * M ^ 2 * 2
  let Ccomp := qmax ^ 2 * R ^ 4 * Cblock
  let Ctail := qmax ^ 2 * (6 * cb * (cj * (M * M))) ^ 2 * (3 / 2)
  have hpip : 0 < 2 * Real.pi := by positivity
  have hqmax : 0 < qmax := by dsimp [qmax]; positivity
  have hCend : 0 ≤ Cend := by dsimp [Cend]; positivity
  have hCblock : 0 ≤ Cblock := by dsimp [Cblock]; positivity
  have hCcomp : 0 ≤ Ccomp := by dsimp [Ccomp]; positivity
  have hCtail : 0 ≤ Ctail := by dsimp [Ctail]; positivity
  refine ⟨3 * (Cend + Ccomp + Ctail) + 1, by positivity, ?_⟩
  filter_upwards [hscales, hm, ht.2.1.1.eventually hmasses, ht.2.1.1.eventually hjoint,
    hcof, hrecomb, hsecond, hr] with j hjScale hjMoment hmj hJ hBv hRec hSec hrj
  intro Q _ hQ χ d hd hdL τ hτ
  let Xj := X j
  let Yj := Y j
  let L := SpScaleSpec.L Xj
  let l := pieceLength t Xj (h j)
  let T := Yj / (d : ℝ)
  let δ := l / (d : ℝ)
  let Ω := exceptionalFrequencies t Xj Yj (a j) χ
  let F := (fun v : ℝ => v - τ) ⁻¹' Ω
  let I := Icc (-T) T
  let S := Icc T ((5 / 2) * T)
  let s := (dyadicBlocks t Xj 0) ×ˢ (dyadicBlocks t Xj 1)
  let m₁ := mass t Xj 0
  let m₂ := mass t Xj 1
  let q := ((2 * Real.pi : ℂ) * ((m₁ : ℂ) * (m₂ : ℂ)))⁻¹
  let q₀ := ((m₁ : ℂ) * (m₂ : ℂ))⁻¹
  let coeff : ArithmeticSequence := fun n =>
    recombinedCoeff t Xj Yj (P j) (ν j) d Q (r j) (a j) n * characterSequence χ n
  let A (i : ℕ × ℕ) (v : ℝ) := primePolynomial t Xj 0 ((2 : ℝ) ^ i.1) (a j) χ (v - τ)
  let A' (i : ℕ × ℕ) (v : ℝ) := primePolynomial t Xj 1 ((2 : ℝ) ^ i.2) (a j) χ (v - τ)
  let B (i : ℕ × ℕ) (v : ℝ) :=
    cofactorPolynomial t (P j) (ν j) (cofactorScale Yj ((2 : ℝ) ^ i.1) ((2 : ℝ) ^ i.2))
      d (r j) χ (v - τ)
  let G (i : ℕ × ℕ) (v : ℝ) := A i v * A' i v * B i v
  let e₀ := fun z => finitePiece ⌊16 * T⌋₊ (fun n => coeff n * archimedeanTwist τ n) δ z -
    truncatedIntegral ⌊16 * T⌋₊ coeff T τ δ z
  let e₁ := fun z => q * ∑ i ∈ s, ∫ v in I \ F, G i v * shortKernel z δ v
  let e₂ := fun z => q * ∑ i ∈ s, ∫ v in F \ I, G i v * shortKernel z δ v
  let H := T * δ ^ 2 * L ^ (-G₀ t.C)
  obtain ⟨hL, hXj, hYj, hYj2, hScale⟩ := hjScale
  have hL₁ : 1 ≤ L := by linarith
  have hLp : 0 < L := by linarith
  have hd₁ : 1 ≤ (d : ℝ) := by exact_mod_cast hd.1
  have hdp : 0 < (d : ℝ) := by positivity
  obtain ⟨hT, hδ, hδT, hδpow, hZ⟩ := hScale d hd₁ hdL
  have hTp : 0 < T := by linarith
  have hδp : 0 ≤ δ := by linarith
  have hYp : 0 < Yj := by linarith
  have hTX : T ≤ Xj ^ 2 := (div_le_self hYp.le hd₁).trans hYj2
  have hq : ‖q‖ ≤ qmax := by
    dsimp [q, qmax]
    norm_cast
    rw [norm_inv, norm_mul, norm_mul, norm_mul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), Real.norm_of_nonneg Real.pi_pos.le,
      Real.norm_of_nonneg (hm₀.le.trans hmj.1), Real.norm_of_nonneg (hm₀.le.trans hmj.2.2.1)]
    exact inv_anti₀ (by positivity)
      (mul_le_mul_of_nonneg_left (mul_le_mul hmj.1 hmj.2.2.1 hm₀.le
        (hm₀.le.trans hmj.1)) hpip.le)
  obtain ⟨hpoly, hcoeff, hMaj, hSupp⟩ := hRec Q hQ χ d hd hdL
  have hSupport (n : ℕ) (hn : coeff n ≠ 0) : (n : ℝ) ∈ Icc (T / 8) (16 * T) :=
    hSupp n hn
  have hMaj' : (∑ n ∈ initialSegment ⌊16 * T⌋₊, ‖coeff n‖ ^ 2) ≤ 16 * T * L := by
    obtain ⟨hz₁, hz₂⟩ := hZ 1 16 le_rfl (Real.one_le_rpow hL₁ hB.le) (by norm_num) le_rfl
    simp only [div_one] at hz₁ hz₂
    refine (Finset.sum_le_sum fun n hn => pow_le_pow_left₀ (norm_nonneg _) (hMaj n) 2).trans ?_
    exact (hjMoment (16 * T) hz₁ hz₂).1
  have hE₀ := endpoint_error_energy cp hcp.le hper hT hδp hδT coeff τ hSupport
  have hEnd : (∫ z in S, ‖e₀ z‖ ^ 2) ≤ Cend * H := by
    refine hE₀.2.trans ?_
    have hlog := log_endpoint hT hXj hTX hL₁
    have hs := (terminal_numeric_savings ht.1 hL₁ hδpow le_rfl
      (Real.one_le_rpow hL₁ hB.le)).2.1
    calc
      _ ≤ 16 * (1536 * cp) ^ 2 * ((3 + Real.log 17) ^ 2 * L ^ 2) * (16 * T * L) := by gcongr
      _ = Cend * T * L ^ 3 := by dsimp [Cend]; ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ Cend * T)).trans_eq
        (by dsimp [H]; ring)
  have hEm : MeasurableSet Ω := measurable_exceptional t Xj Yj (a j) χ
  have hFm : MeasurableSet F := hEm.preimage (continuous_id.sub continuous_const).measurable
  let V := Yj ^ (t.C₁ + 3)
  have hFsub : F ⊆ Icc (-V + τ) (V + τ) := by
    intro v hv
    have hv' : |v - τ| ≤ V := hv.1
    obtain ⟨hlow, hhigh⟩ := abs_le.mp hv'
    exact ⟨by linarith, by linarith⟩
  have hAc (i : ℕ × ℕ) : Continuous (A i) :=
    (continuous_primePolynomial t Xj _ 0 (a j) χ).comp (continuous_id.sub continuous_const)
  have hA'c (i : ℕ × ℕ) : Continuous (A' i) :=
    (continuous_primePolynomial t Xj _ 1 (a j) χ).comp (continuous_id.sub continuous_const)
  have hBc (i : ℕ × ℕ) : Continuous (B i) :=
    (continuous_cofactorPolynomial t (P j) (ν j) _ d (r j) χ).comp
      (continuous_id.sub continuous_const)
  have hGc (i : ℕ × ℕ) : Continuous (G i) := ((hAc i).mul (hA'c i)).mul (hBc i)
  have hcof' (i : ℕ × ℕ) (hi : i ∈ s) (v : ℝ) (hv : v ∈ F) : ‖B i v‖ ≤ cb := by
    obtain ⟨hi₁, hi₂⟩ := Finset.mem_product.mp hi
    exact (hBv Q hQ χ d hd hdL _ hi₁ _ hi₂ (v - τ) hv.1).trans
      (mul_le_of_le_one_right hcb.le (Real.rpow_le_one_of_one_le_of_nonpos hL₁ (by linarith)))
  have hheight : ∀ v ∈ I, |v - τ| ≤ V := by
    intro v hv
    have hvT : |v| ≤ T := abs_le.mpr hv
    have hC₁ : 2 ≤ t.C₁ := ht.1.2.2.1
    have hT' : T ≤ Yj := div_le_self hYp.le hd₁
    have hy : Yj ≤ Yj ^ t.C₁ := by
      simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_le (show 1 ≤ Yj by linarith) (show 1 ≤ t.C₁ by linarith)
    have hpow : 2 ≤ Yj ^ (3 : ℝ) := by
      rw [show Yj ^ (3 : ℝ) = Yj ^ (3 : ℕ) from Real.rpow_natCast Yj 3]
      nlinarith [mul_nonneg (show 0 ≤ Yj - 2 by linarith) (sq_nonneg Yj)]
    calc
      _ ≤ |v| + |τ| := abs_sub _ _
      _ ≤ 2 * Yj ^ t.C₁ := by linarith
      _ ≤ V := by dsimp [V]; rw [Real.rpow_add hYp]; nlinarith [Real.rpow_pos_of_pos hYp t.C₁]
  have hblockBound (i : ℕ × ℕ) (hi : i ∈ s) :
      (∫ z in S, ‖∫ v in I \ F, G i v * shortKernel z δ v‖ ^ 2) ≤
        Cblock * T * δ ^ 2 * (L * (primeMin t Xj ^ (-ν₀)) ^ 2) := by
    obtain ⟨hi₁, hi₂⟩ := Finset.mem_product.mp hi
    let U := (2 : ℝ) ^ i.1
    let M' := 8 * T / U
    have hU : 1 ≤ U := one_le_pow₀ (by norm_num)
    have hUp : 0 < U := zero_lt_one.trans_le hU
    have hU' := terminal_block_upper ht.1 Xj hL₁ 0 i.1 hi₁
    have hM' : 0 < M' := by positivity
    have hsav := terminal_numeric_savings ht.1 hL₁ hδpow hU hU'
    let b : ArithmeticSequence := fun n =>
      secondCoeff t Xj Yj (P j) (ν j) d Q (r j) (a j) i.1 i.2 n * characterSequence χ n
    obtain ⟨hpoly', hmaj', hsup'⟩ := hSec Q hQ χ d hd hdL i.1 hi₁ i.2 hi₂
    have hscale : Yj / ((d : ℝ) * U) = T / U := by dsimp [T]; rw [div_div]
    rw [hscale, show 8 * (T / U) = M' by dsimp [M']; ring] at hpoly'
    rw [hscale] at hsup'
    have hcoef (v : ℝ) : A' i v * B i v = finitePolynomial ⌊M'⌋₊ b (v - τ) := by
      simpa only [A', B, U, finitePolynomial, b, characterTwist, mul_assoc] using hpoly' (v - τ)
    have hWsum : (∑ n ∈ initialSegment ⌊M'⌋₊,
        (W₀ t (P j) (ν j) n * bandMark t Xj 1 n) ^ 2) ≤ M' * L := by
      exact (hjMoment M' (hZ U 8 hU hU' (by norm_num) (by norm_num)).1
        (hZ U 8 hU hU' (by norm_num) (by norm_num)).2).2
    have hcoeff₂ : (∑ n ∈ initialSegment ⌊M'⌋₊, ‖b n / (n : ℂ)‖ ^ 2) ≤
        4096 * m₂ ^ 2 * L / M' := by
      apply supported_coeff_square M' m₂ L hM' b _ _ _ hWsum
      · intro n
        simpa only [b, m₂, mul_assoc, mul_left_comm] using hmaj' n
      · intro n hn
        have hw := (hsup' n hn).1
        change T / U / 8 ≤ ↑n at hw
        convert hw using 1
        dsimp [M']
        ring
    have hsmall (v : ℝ) (hv : v ∈ I \ F) :
        ‖A i v‖ ≤ primeMin t Xj ^ (-ν₀) :=
      first_block_small t Xj Yj (a j) χ hi₁ (hheight v hv.1) hv.2
    have Hraw := block_complement_energy (X := T) (Q' := T) (τ := τ) cs ce hsq heng' hδ (by linarith) hM'
      hcs.le (Real.rpow_nonneg (Real.rpow_nonneg hLp.le _) _) b
      (measurableSet_Icc.diff hFm) sdiff_subset (hAc i) hsmall
    have hfactor (v : ℝ) : A i v * finitePolynomial ⌊M'⌋₊ b (v - τ) = G i v := by
      rw [← hcoef]
      exact (mul_assoc ..).symm
    simp_rw [hfactor] at Hraw
    rw [intervalIntegral.integral_of_le (show T ≤ (5 / 2) * T by linarith),
      ← integral_Icc_eq_integral_Ioc] at Hraw
    have Hraw' := (inv_mul_le_iff₀ hTp).1 Hraw
    refine Hraw'.trans ?_
    have hTdiv : T ≤ δ * M' := by
      rw [show δ * M' = (δ * 8 * T) / U by dsimp [M']; ring]
      rw [le_div_iff₀ hUp]
      calc
        _ ≤ δ * T := by
          simpa only [mul_comm] using mul_le_mul_of_nonneg_right hsav.1 hTp.le
        _ ≤ _ := by nlinarith [mul_nonneg hδp hTp.le]
    have hminor : δ ^ 2 * M' + T * δ ≤ 2 * δ ^ 2 * M' := by
      nlinarith [mul_le_mul_of_nonneg_right hTdiv hδp]
    have hm₂p : 0 < m₂ := hm₀.trans_le hmj.2.2.1
    have hcoeff' : (∑ n ∈ initialSegment ⌊M'⌋₊, ‖b n / (n : ℂ)‖ ^ 2) ≤
        4096 * M ^ 2 * L / M' := by
      refine hcoeff₂.trans ?_
      gcongr
      exact hmj.2.2.2
    calc
      _ ≤ T * (ce * ((primeMin t Xj ^ (-ν₀)) ^ 2 * cs * (4096 * M ^ 2 * L / M')) *
          (2 * δ ^ 2 * M')) := by
        have hc := mul_le_mul_of_nonneg_left hcoeff'
          (mul_nonneg (sq_nonneg (primeMin t Xj ^ (-ν₀))) hcs.le)
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul (mul_le_mul_of_nonneg_left hc hce) hminor
            (by positivity) (by positivity)) hTp.le
      _ = _ := by dsimp [Cblock]; field_simp [hM'.ne'] <;> ring
  have hElc (i : ℕ × ℕ) : ContinuousOn (fun z => ∫ v in I \ F, G i v * shortKernel z δ v) S :=
    (continuousOn_setKernel (hGc i) (measurableSet_Icc.diff hFm) sdiff_subset hδp hTp).mono
      (fun _ hz => hz.1)
  have hEs := square_energy_sum s (fun i z => ∫ v in I \ F, G i v * shortKernel z δ v) S
    (fun i _ => ((hElc i).norm.pow 2).integrableOn_Icc)
    (fun i _ => (hElc i).aestronglyMeasurable measurableSet_Icc)
  have hE₁ := square_energy_scaled q S hEs.1
  have hmcard : (s.card : ℝ) ≤ (R * L) ^ 2 := by
    rw [Finset.card_product, Nat.cast_mul, pow_two]
    exact mul_le_mul (terminal_block_count ht.1 Xj hL₁ 0) (terminal_block_count ht.1 Xj hL₁ 1)
      (by positivity) (by positivity)
  have hComp : (∫ z in S, ‖e₁ z‖ ^ 2) ≤ Ccomp * H := by
    have hsum := Finset.sum_le_sum (fun i hi => hblockBound i hi)
    rw [Finset.sum_const, nsmul_eq_mul] at hsum
    have hval := hEs.2.trans (mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ (s.card : ℝ)))
    rw [hE₁.2]
    have hsave := (terminal_numeric_savings ht.1 hL₁ hδpow le_rfl
      (Real.one_le_rpow hL₁ hB.le)).2.2.1
    calc
      _ ≤ qmax ^ 2 * ((s.card : ℝ) * ((s.card : ℝ) *
          (Cblock * T * δ ^ 2 * (L * (primeMin t Xj ^ (-ν₀)) ^ 2)))) := by
        exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hq 2) hval
          (integral_nonneg fun _ => sq_nonneg _) (by positivity)
      _ ≤ qmax ^ 2 * (((R * L) ^ 2) * (((R * L) ^ 2) *
          (Cblock * T * δ ^ 2 * (L * (primeMin t Xj ^ (-ν₀)) ^ 2)))) := by gcongr
      _ = Ccomp * T * δ ^ 2 * (L ^ 5 * (primeMin t Xj ^ (-ν₀)) ^ 2) := by dsimp [Ccomp]; ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left hsave (by positivity : 0 ≤ Ccomp * T * δ ^ 2)).trans_eq
        (by dsimp [H]; ring)
  have hmass : (∑ i ∈ s, ∫ v in F, ‖A i v * A' i v‖) ≤ cj * (M * M) := by
    obtain ⟨_, _, _, _, hYR⟩ := hScale 1 le_rfl hL₁
    obtain ⟨hyl, hyu⟩ := hYR 1 1 le_rfl (Real.one_le_rpow hL₁ hB.le) le_rfl (by norm_num)
    simp only [one_mul, div_one] at hyl hyu
    have hy₁ := (le_div_iff₀ (show 0 < Xj by linarith)).mp hyl
    have hy₂ := (div_le_iff₀ (show 0 < Xj by linarith)).mp hyu
    let a' : ArithmeticSequence := fun n => if (n : ℝ) ≤ L ^ (t.B + 1) then a j n else 0
    have ha' : PrimeCoefficientsBounded a' := by
      intro p hp
      by_cases hb : (p : ℝ) ≤ L ^ (t.B + 1)
      · simpa [a', hb] using (hrj.2 p hp hb).1
      · simp [a', hb]
    have haeq (j' : Fin 2) (U v : ℝ) :
        primePolynomial t Xj j' U a' χ v = primePolynomial t Xj j' U (a j) χ v := by
      unfold primePolynomial
      apply Finset.sum_congr rfl
      intro p hp
      have hmem := (Finset.mem_filter.mp hp).1
      have hup : (p : ℝ) ≤ L ^ t.B := by
        obtain ⟨_, _, _, _, _, h₁, h₂, h₃, _⟩ := ht.1
        by_cases hj : j' = 0
        · rw [band, ite_eq_left hj, SpecdefSpec.logPrimeBand, mem_completePrimeBand] at hmem
          exact hmem.2.2.trans (Real.rpow_le_rpow_of_exponent_le hL₁ (by linarith))
        · rw [band, ite_eq_right hj, SpecdefSpec.logPrimeBand, mem_completePrimeBand] at hmem
          exact hmem.2.2
      have hup' := hup.trans (Real.rpow_le_rpow_of_exponent_le hL₁ (by linarith : t.B ≤ t.B + 1))
      simp [a', hup']
    have hEeq : exceptionalFrequencies t Xj Yj a' χ = Ω := by
      unfold Ω exceptionalFrequencies
      simp_rw [haeq]
    letI := Fintype.ofFinite (DirichletCharacter ℂ Q)
    have hmass₀ := hJ Yj (by simpa [mul_comm] using hy₁) (by simpa [mul_comm] using hy₂) Q hQ a' ha'
    have hsingle := Finset.single_le_sum (f := fun ψ : DirichletCharacter ℂ Q =>
      ∑ k₁ ∈ dyadicBlocks t Xj 0, ∑ k₂ ∈ dyadicBlocks t Xj 1,
        ∫ v in exceptionalFrequencies t Xj Yj a' ψ,
          ‖primePolynomial t Xj 0 ((2 : ℝ) ^ k₁) a' ψ v *
            primePolynomial t Xj 1 ((2 : ℝ) ^ k₂) a' ψ v‖)
      (fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
        integral_nonneg fun _ => norm_nonneg _) (Finset.mem_univ χ)
    change _ ≤ MassSpec.jointMass t Xj Yj a' Q at hsingle
    rw [hEeq] at hsingle
    simp_rw [haeq] at hsingle
    rw [Finset.sum_product]
    refine (Finset.sum_le_sum fun k₁ hk₁ => Finset.sum_le_sum fun k₂ hk₂ => ?_).trans
      (hsingle.trans (hmass₀.trans (mul_le_mul_of_nonneg_left
        (mul_le_mul hmj.2.1 hmj.2.2.2 (hm₀.le.trans hmj.2.2.1) hM₀.le) hcj.le)))
    let f : ℝ → ℝ := fun v =>
      ‖primePolynomial t Xj 0 ((2 : ℝ) ^ k₁) (a j) χ v *
        primePolynomial t Xj 1 ((2 : ℝ) ^ k₂) (a j) χ v‖
    exact ((measurePreserving_add_right volume (-τ)).setIntegral_preimage_emb
      ((Homeomorph.addRight (-τ)).isClosedEmbedding.measurableEmbedding) f Ω).le
  have hE₂raw := tail_energy s (fun i v => A i v * A' i v) B
    (fun i _ => (hAc i).mul (hA'c i)) (fun i _ => hBc i) hFm hFsub hδp hδT hTp
    hcb.le (by positivity : 0 ≤ cj * (M * M)) hcof' hmass
  have hE₂ := square_energy_scaled q S hE₂raw.2.1
  have hTail : (∫ z in S, ‖e₂ z‖ ^ 2) ≤ Ctail * H := by
    have hsave := (terminal_numeric_savings ht.1 hL₁ hδpow le_rfl
      (Real.one_le_rpow hL₁ hB.le)).2.2.2
    rw [hE₂.2]
    calc
      _ ≤ qmax ^ 2 * ((6 * cb * (cj * (M * M))) ^ 2 * ((3 / 2) * T)) :=
        mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hq 2) hE₂raw.2.2
          (integral_nonneg fun _ => sq_nonneg _) (by positivity)
      _ = Ctail * T := by dsimp [Ctail]; ring
      _ ≤ _ := by
        simpa only [mul_one, H, mul_assoc] using
          mul_le_mul_of_nonneg_left hsave (by positivity : 0 ≤ Ctail * T)
  have h₀m : AEStronglyMeasurable e₀ (volume.restrict S) :=
    (measurable_finitePiece _ _ _).aestronglyMeasurable.sub
      (((continuousOn_truncatedIntegral _ _ _ hTp hδp).mono
        (show S ⊆ Ici T from fun _ hz => hz.1)).aestronglyMeasurable measurableSet_Icc)
  have h₁m : AEStronglyMeasurable e₁ (volume.restrict S) :=
    ((continuousOn_finsetSum s fun i _ => hElc i).const_mul q).aestronglyMeasurable measurableSet_Icc
  have h₂m : AEStronglyMeasurable e₂ (volume.restrict S) :=
    (hE₂raw.1.const_mul q).aestronglyMeasurable measurableSet_Icc
  let e := fun z => e₀ z + e₁ z - e₂ z
  obtain ⟨heI, he⟩ := square_energy_three e₀ e₁ e₂ S h₀m h₁m h₂m hE₀.1 hE₁.1 hE₂.1
  have hErr₀ : (∫ z in S, ‖e z‖ ^ 2) ≤ (3 * (Cend + Ccomp + Ctail)) * H := by
    refine he.trans ((mul_le_mul_of_nonneg_left
      (add_le_add (add_le_add hEnd hComp) hTail) (by norm_num)).trans_eq ?_)
    ring
  obtain ⟨hResI, hRes⟩ := square_energy_div_argument hYp.le hdp heI
  refine ⟨fun x => e (x / (d : ℝ)), hResI, ?_, ?_⟩
  · intro x hx
    have hxT : T ≤ x / (d : ℝ) := div_le_div_of_nonneg_right hx.1 hdp.le
    have hxT' : x / (d : ℝ) ≤ (5 / 2) * T := by
      rw [show (5 / 2) * T = (5 * Yj / 2) / (d : ℝ) by dsimp [T]; ring]
      exact div_le_div_of_nonneg_right hx.2 hdp.le
    have hxl : (x + l) / (d : ℝ) ≤ 3 * T := by
      rw [add_div]
      linarith
    have hf (n : ℕ) (hn : ⌊16 * T⌋₊ < n) :
        coeff n * archimedeanTwist τ n = 0 := by
      have h0 : coeff n = 0 := by
        by_contra h
        exact (Nat.not_le_of_gt hn) ((Nat.le_floor_iff (show 0 ≤ 16 * T by positivity)).2 (hSupport n h).2)
      simp [h0]
    have hfEq := finitePiece_eq ⌊16 * T⌋₊ (fun n => coeff n * archimedeanTwist τ n)
      hf (hTp.le.trans hxT) hδp
    rw [← add_div] at hfEq
    have hpiece := pieceSum_from_coefficients t Xj Yj (P j) (ν j) (r j) (a j) χ d τ x l
      hxT hxl hcoeff
    rw [← hfEq] at hpiece
    have hpoly' (v : ℝ) : finitePolynomial ⌊16 * T⌋₊ coeff (v - τ) = q₀ * ∑ i ∈ s, G i v := by
      rw [Finset.sum_product]
      unfold finitePolynomial
      simpa only [A, A', B, G, coeff, characterTwist, mul_assoc] using (hpoly (v - τ)).symm
    have htrunc₀ :
        truncatedIntegral ⌊16 * T⌋₊ coeff T τ δ (x / (d : ℝ)) =
          q * ∫ v in -T..T, (∑ i ∈ s, G i v) * shortKernel (x / (d : ℝ)) δ v := by
      unfold truncatedIntegral
      simp_rw [hpoly', mul_assoc, intervalIntegral.integral_const_mul]
      dsimp [q, q₀]
      rw [show (↑(2 * Real.pi) : ℂ) = (2 : ℂ) * (Real.pi : ℂ) by push_cast; rfl,
        div_eq_mul_inv]
      simp only [mul_inv_rev]
      ring
    have hret : retainedIntegral t Xj Yj (P j) (ν j) (r j) (a j) χ d τ x l =
        q * ∑ i ∈ s, ∫ v in F, G i v * shortKernel (x / (d : ℝ)) δ v := by
      unfold retainedIntegral PerronErrorSpec.retainedIntegral
      rw [Finset.sum_product]
      congr 1
      apply Finset.sum_congr rfl
      intro k₁ hk₁
      apply Finset.sum_congr rfl
      intro k₂ hk₂
      let f : ℝ → ℂ := fun v =>
        primePolynomial t Xj 0 ((2 : ℝ) ^ k₁) (a j) χ v *
        primePolynomial t Xj 1 ((2 : ℝ) ^ k₂) (a j) χ v *
        cofactorPolynomial t (P j) (ν j)
          (cofactorScale Yj ((2 : ℝ) ^ k₁) ((2 : ℝ) ^ k₂)) d (r j) χ v *
        shortKernel (x / (d : ℝ)) δ (v + τ)
      symm
      convert translate_setIntegral f Ω (-τ) using 2 <;>
        ext v <;> simp [f, G, A, A', B, sub_eq_add_neg]
    have hspl := truncated_minus_retained s G (fun i _ => hGc i) hFm hFsub hδp hTp.le
      (x / (d : ℝ))
    have heq : truncatedIntegral ⌊16 * T⌋₊ coeff T τ δ (x / (d : ℝ)) -
        retainedIntegral t Xj Yj (P j) (ν j) (r j) (a j) χ d τ x l =
          e₁ (x / (d : ℝ)) - e₂ (x / (d : ℝ)) := by
      rw [htrunc₀, hret, ← mul_sub, hspl, mul_sub]
    change pieceSum t Xj (P j) (ν j) (r j) χ d τ x l =
      retainedIntegral t Xj Yj (P j) (ν j) (r j) (a j) χ d τ x l + e (x / (d : ℝ))
    rw [hpiece]
    dsimp only [e, e₀]
    linear_combination heq
  · rw [hRes]
    have hRes' := mul_le_mul_of_nonneg_left hErr₀ hdp.le
    refine hRes'.trans ?_
    have hδle : δ ≤ l := div_le_self (by
      have : l = δ * (d : ℝ) := ((div_eq_iff hdp.ne').mp (show l / (d : ℝ) = δ from rfl))
      rw [this]
      positivity) hd₁
    have hTd : (d : ℝ) * T = Yj := by dsimp [T]; field_simp
    calc
      _ = (3 * (Cend + Ccomp + Ctail)) * Yj * δ ^ 2 * L ^ (-G₀ t.C) := by
        dsimp [H]
        rw [← hTd]
        ring
      _ ≤ _ := by gcongr <;> linarith

end
end LocalUniformity.PerronError
