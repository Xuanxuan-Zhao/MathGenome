import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.MixedResidual
import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.ResidualRounding
import MathGenome.Internal.ShiftLimits.ShiftLimits.Phases.PhaseExtension
import Mathlib.Analysis.PSeries

open Filter
open scoped BigOperators Topology

namespace ComplexShiftLimits.ResidualRounding

open ResidualRoundingSpec
open ShiftLimits

noncomputable section

/-- The height of the vertical chord of the unit circle at the real part of z. -/
private def chordHeight (z : ℂ) : ℝ := Real.sqrt (1 - z.re ^ 2)

private theorem im_abs_le_chordHeight {z : ℂ} (hz : ‖z‖ ≤ 1) :
    |z.im| ≤ chordHeight z := by
  have heq := Complex.sq_norm z
  rw [Complex.normSq_apply] at heq
  have hsq : ‖z‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg z]
  unfold chordHeight
  apply (Real.le_sqrt (abs_nonneg _) (by nlinarith)).2
  rw [sq_abs]
  nlinarith

/-- Both possible outcomes have real part z.re. -/
private def chord (z : ℂ) (hz : ‖z‖ ≤ 1) (b : Bool) : Circle :=
  let w : ℂ := ⟨z.re, if b then chordHeight z else -chordHeight z⟩
  ⟨w, mem_sphere_zero_iff_norm.mpr (by
    have heq := Complex.sq_norm w
    have hsq : chordHeight z ^ 2 = 1 - z.re ^ 2 := by
      have hh := Complex.sq_norm z
      rw [Complex.normSq_apply] at hh
      exact Real.sq_sqrt (by nlinarith [norm_nonneg z])
    rw [Complex.normSq_apply] at heq
    have hre : w.re = z.re := rfl
    have him : w.im * w.im = chordHeight z ^ 2 := by
      dsimp [w]
      split <;> ring
    rw [hre, him] at heq
    nlinarith [norm_nonneg w])⟩

private theorem chord_re (z : ℂ) (hz : ‖z‖ ≤ 1) (b : Bool) :
    (chord z hz b : ℂ).re = z.re := rfl

private def chordWeight (z : ℂ) (b : Bool) : ℝ :=
  let t := if chordHeight z = 0 then 0 else (1 + z.im / chordHeight z) / 2
  if b then t else 1 - t

private theorem chordWeight_nonneg (z : ℂ) (hz : ‖z‖ ≤ 1) (b : Bool) :
    0 ≤ chordWeight z b := by
  have him := abs_le.mp (im_abs_le_chordHeight hz)
  have h := Real.sqrt_nonneg (1 - z.re ^ 2)
  change 0 ≤ chordHeight z at h
  by_cases h0 : chordHeight z = 0
  · cases b <;> simp [chordWeight, h0]
  · have hp : 0 < chordHeight z := lt_of_le_of_ne h (Ne.symm h0)
    have hl : -1 ≤ z.im / chordHeight z := (le_div_iff₀ hp).2 (by linarith [him.1])
    have hu : z.im / chordHeight z ≤ 1 := (div_le_iff₀ hp).2 (by linarith [him.2])
    cases b <;> simp [chordWeight, h0] <;> linarith

private theorem sum_chordWeight (z : ℂ) : ∑ b : Bool, chordWeight z b = 1 := by
  simp [chordWeight]

private theorem sum_chord (z : ℂ) (hz : ‖z‖ ≤ 1) :
    ∑ b : Bool, (chordWeight z b : ℂ) * (chord z hz b : ℂ) = z := by
  have him := abs_le.mp (im_abs_le_chordHeight hz)
  by_cases h0 : chordHeight z = 0
  · have hi : z.im = 0 := by rw [h0] at him; linarith [him.1, him.2]
    apply Complex.ext <;> simp [chord, chordWeight, h0, hi]
  · apply Complex.ext
    · simp [chord, chordWeight, h0, Complex.add_re, Complex.mul_re]
      ring
    · simp [chord, chordWeight, h0, Complex.add_im, Complex.mul_im]
      field_simp
      ring

private theorem circle_sub_one_sq (w : Circle) : ‖(w : ℂ) - 1‖ ^ 2 = 2 * (1 - (w : ℂ).re) := by
  have h := Complex.sq_norm ((w : ℂ) - 1)
  have hw := Complex.sq_norm (w : ℂ)
  have hnorm := Circle.norm_coe w
  rw [Complex.normSq_apply] at h hw
  simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, sub_zero] at h
  nlinarith

private theorem phase_factorization_uniform {k : ℕ} {N : ℕ → ShiftSpec.Positive}
    {r : ℕ → Fin k → ShiftSpec.Positive → ℂ} {h : Fin k → ℤ}
    (hN : Tendsto (fun j => (N j : ℕ)) atTop atTop) (hh : Function.Injective h)
    (hp : ∀ i (p : ShiftSpec.Positive), (p : ℕ).Prime →
      Tendsto (fun j => r j i p) atTop (𝓝 1))
    (hd : ∀ i, ∃ C : ℝ, ∀ j, distanceToOne (N j : ℕ) (r j i) ≤ C)
    (a : ℕ → Fin k → Phase)
    (ha : ∀ j i p (hp : Nat.Prime p), (a j i p : ℂ).re = (r j i ⟨p, hp.pos⟩).re) :
    Tendsto (fun j =>
      (∑ n ∈ Finset.Icc 1 (N j : ℕ), ∏ i, ((a j i).circleExtend ((n : ℤ) + h i) : ℂ)) /
        ((N j : ℕ) : ℂ) -
      ∏ i, (∑ n ∈ Finset.Icc 1 (N j : ℕ), (a j i n : ℂ)) /
        ((N j : ℕ) : ℂ)) atTop (𝓝 0) := by
  apply MixedResidual.factorization (fun j => (N j : ℕ)) a h (fun j => (N j).property) hN hh
  · intro i p hprime
    apply Metric.tendsto_atTop.2
    intro ε hε
    have ht := (Complex.continuous_re.tendsto (1 : ℂ)).comp (hp i ⟨p, hprime.pos⟩ hprime)
    obtain ⟨J, hJ⟩ := Metric.tendsto_atTop.1 ht (ε ^ 2 / 2) (by positivity)
    refine ⟨J, fun j hj => ?_⟩
    have hs := hJ j hj
    change dist (r j i ⟨p, hprime.pos⟩).re (1 : ℂ).re < ε ^ 2 / 2 at hs
    rw [Complex.one_re, Real.dist_eq] at hs
    change dist (a j i p : ℂ) ((1 : Circle) : ℂ) < ε
    rw [Circle.coe_one, dist_eq_norm]
    have he := circle_sub_one_sq (a j i p)
    rw [ha j i p hprime] at he
    nlinarith [neg_abs_le ((r j i ⟨p, hprime.pos⟩).re - 1), norm_nonneg ((a j i p : ℂ) - 1)]
  · intro i
    obtain ⟨C, hC⟩ := hd i
    refine ⟨2 * C, ?_⟩
    intro j
    apply le_trans ?_ (mul_le_mul_of_nonneg_left (hC j) (by positivity))
    unfold Phase.delta distanceToOne
    rw [Finset.mul_sum]
    apply le_of_eq
    apply Finset.sum_congr rfl
    intro p hmem
    have hp' := (Finset.mem_filter.mp hmem).2
    have hmax : max p 1 = p := max_eq_left hp'.pos
    rw [Phase.one_eval, Circle.coe_one, circle_sub_one_sq, ha j i p hp']
    simp only [hmax]
    ring


private theorem norm_prod_sub_prod {ι : Type*} (s : Finset ι) (f g : ι → ℂ)
    (hf : ∀ x ∈ s, ‖f x‖ ≤ 1) (hg : ∀ x ∈ s, ‖g x‖ ≤ 1) :
    ‖(∏ x ∈ s, f x) - ∏ x ∈ s, g x‖ ≤ ∑ x ∈ s, ‖f x - g x‖ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    rw [Finset.prod_insert hx, Finset.prod_insert hx, Finset.sum_insert hx]
    rw [show f x * (∏ y ∈ s, f y) - g x * (∏ y ∈ s, g y) =
      (f x - g x) * (∏ y ∈ s, f y) + g x * ((∏ y ∈ s, f y) - ∏ y ∈ s, g y) by ring]
    have hf' y hy := hf y (Finset.mem_insert_of_mem hy)
    have hg' y hy := hg y (Finset.mem_insert_of_mem hy)
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul]
    apply add_le_add
    · exact mul_le_of_le_one_right (norm_nonneg _) (by
        rw [Complex.norm_prod]
        exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) hf')
    · exact (mul_le_of_le_one_left (norm_nonneg _) (hg x (Finset.mem_insert_self _ _))).trans
        (ih hf' hg')

private def expectation {α : Type*} [Fintype α] (w : α → ℝ) (f : α → ℂ) : ℂ :=
  ∑ a, (w a : ℂ) * f a

private theorem norm_expectation_le {α : Type*} [Fintype α] {w : α → ℝ}
    (hw : ∀ a, 0 ≤ w a) (hws : ∑ a, w a = 1)
    {f : α → ℂ} {C : ℝ} (hf : ∀ a, ‖f a‖ ≤ C) :
    ‖expectation w f‖ ≤ C := by
  calc
    _ ≤ ∑ a, ‖(w a : ℂ) * f a‖ := norm_sum_le _ _
    _ = ∑ a, w a * ‖f a‖ := by simp [abs_of_nonneg, hw]
    _ ≤ ∑ a, w a * C := Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hf a) (hw a)
    _ = C := by rw [← Finset.sum_mul, hws, one_mul]

private theorem expectation_prod {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α]
    (w : ι → α → ℝ) (f : ι → α → ℂ) :
    expectation (fun b : ι → α => ∏ i, w i (b i)) (fun b => ∏ i, f i (b i)) =
      ∏ i, expectation (w i) (f i) := by
  classical
  simp only [expectation, Complex.ofReal_prod, ← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum fun i a => (w i a : ℂ) * f i a).symm

private theorem prod_weights_sum {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α]
    (w : ι → α → ℝ) (hw : ∀ i, ∑ b, w i b = 1) :
    ∑ b : ι → α, ∏ i, w i (b i) = 1 := by
  classical
  rw [← Fintype.prod_sum w]
  simp [hw]

private theorem expectation_prefix {α : Type*} [Fintype α] (w : α → ℝ)
    (s : Finset ℕ) (N : ℂ) (f : ℕ → α → ℂ) :
    expectation w (fun b => (∑ n ∈ s, f n b) / N) =
      (∑ n ∈ s, expectation w (f n)) / N := by
  simp only [expectation, ← mul_div_assoc, ← Finset.sum_div, Finset.mul_sum]
  rw [Finset.sum_comm]

private theorem expectation_sub {α : Type*} [Fintype α] (w : α → ℝ) (f g : α → ℂ) :
    expectation w (fun b => f b - g b) = expectation w f - expectation w g := by
  simp [expectation, mul_sub, Finset.sum_sub_distrib]

private def moment (z : ℂ) (hz : ‖z‖ ≤ 1) (e : ℕ) : ℂ :=
  expectation (chordWeight z) fun b => (chord z hz b : ℂ) ^ e

private theorem moment_zero (z : ℂ) (hz : ‖z‖ ≤ 1) : moment z hz 0 = 1 := by
  simpa [moment, expectation, ← Complex.ofReal_sum] using
    congrArg (fun x : ℝ => (x : ℂ)) (sum_chordWeight z)

private theorem moment_one (z : ℂ) (hz : ‖z‖ ≤ 1) : moment z hz 1 = z := by
  simpa [moment, expectation] using sum_chord z hz

private theorem norm_moment_le (z : ℂ) (hz : ‖z‖ ≤ 1) (e : ℕ) :
    ‖moment z hz e‖ ≤ 1 :=
  norm_expectation_le (chordWeight_nonneg z hz) (sum_chordWeight z) (by simp)

private def roundPhase (q : ℕ → ℂ) (hq : ∀ p, ‖q p‖ ≤ 1) {M : ℕ}
    (b : Fin M → Bool) : Phase :=
  Phase.ofPrimeValues fun p => chord (q p) (hq p) (if hp : p < M then b ⟨p, hp⟩ else false)

private theorem roundPhase_re {q : ℕ → ℂ} (hq : ∀ p, ‖q p‖ ≤ 1) {M : ℕ}
    (b : Fin M → Bool) {p : ℕ} (hp : p.Prime) :
    (roundPhase q hq b p : ℂ).re = (q p).re := by
  unfold roundPhase
  rw [Phase.ofPrimeValues_apply_prime _ p hp]
  exact chord_re _ _ _

private def roundWeight (q : ℕ → ℂ) {M : ℕ} (b : Fin M → Bool) : ℝ :=
  ∏ p : Fin M, chordWeight (q p) (b p)

private def represented (q : ℕ → ℂ) (hq : ∀ p, ‖q p‖ ≤ 1) (m : ℕ) : ℂ :=
  m.factorization.prod (fun p e => moment (q p) (hq p) e)

private theorem represented_bound (q : ℕ → ℂ) (hq : ∀ p, ‖q p‖ ≤ 1) (m : ℕ) :
    ‖represented q hq m‖ ≤ 1 := by
  rw [represented, Nat.prod_factorization_eq_prod_primeFactors, Complex.norm_prod]
  exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun p _ => norm_moment_le _ _ _)

private theorem factorization_prod_fin {E : Type*} [CommMonoid E] {m M : ℕ}
    (hm : m < M) (f : ℕ → ℕ → E) (hf : ∀ p, f p 0 = 1) :
    m.factorization.prod f = ∏ p : Fin M, f p (m.factorization p) := by
  rw [Nat.prod_factorization_eq_prod_primeFactors, Fin.prod_univ_eq_prod_range (fun p => f p (m.factorization p))]
  refine Finset.prod_subset (fun p hp => Finset.mem_range.mpr ((Nat.le_of_mem_primeFactors hp).trans_lt hm)) ?_
  intro p _ hp
  rw [← Nat.support_factorization, Finsupp.notMem_support_iff] at hp
  rw [hp, hf]

private theorem roundPhase_expectation {q : ℕ → ℂ} (hq : ∀ p, ‖q p‖ ≤ 1)
    {m M : ℕ} (hm : m < M) :
    expectation (roundWeight q (M := M)) (fun b => (roundPhase q hq b m : ℂ)) =
      represented q hq m := by
  have hr (b : Fin M → Bool) :
      (roundPhase q hq b m : ℂ) =
        ∏ p : Fin M, (chord (q p) (hq p) (b p) : ℂ) ^ m.factorization p := by
    change ((m.factorization.prod (fun p e =>
      chord (q p) (hq p) (if hp : p < M then b ⟨p, hp⟩ else false) ^ e) : Circle) : ℂ) = _
    rw [factorization_prod_fin hm _ (fun _ => pow_zero _)]
    change Circle.coeHom (∏ p : Fin M, _) = _
    rw [map_prod]
    apply Finset.prod_congr rfl
    intro p _
    rw [dite_eq_left p.isLt]
    exact Circle.coe_pow _ _
  simp only [hr, represented]
  unfold roundWeight
  rw [factorization_prod_fin hm _ (fun _ => moment_zero _ _)]
  exact expectation_prod (fun p : Fin M => chordWeight (q p))
    (fun p b => (chord (q p) (hq p) b : ℂ) ^ m.factorization p)


private def natRow (r : ShiftSpec.Positive → ℂ) (n : ℕ) : ℂ :=
  ShiftSpec.extend r (n : ℤ)

private theorem natRow_at_pos {r : ShiftSpec.Positive → ℂ} {n : ℕ} (hn : 0 < n) :
    natRow r n = r ⟨n, hn⟩ := by simp [natRow, ShiftSpec.extend, hn]

private theorem natRow_bound {r : ShiftSpec.Positive → ℂ} (hr : ∀ n, ‖r n‖ ≤ 1)
    (n : ℕ) : ‖natRow r n‖ ≤ 1 := by
  by_cases hn : 0 < n
  · rw [natRow_at_pos hn]; exact hr _
  · simp [natRow, ShiftSpec.extend, hn]

private theorem natRow_prod (r : ShiftSpec.Positive → ℂ)
    (hr : ShiftSpec.IsCompletelyMultiplicative r) (h1 : r 1 = 1) (n : ℕ) :
    natRow r n = n.factorization.prod (fun p e => natRow r p ^ e) := by
  induction n using Nat.recOnMul with
  | zero => simp [natRow, ShiftSpec.extend]
  | one => simpa using (natRow_at_pos (r := r) (n := 1) (by decide)).trans h1
  | prime p hp =>
    rw [hp.factorization, Finsupp.prod_single_index (h := fun p e => natRow r p ^ e) (pow_zero _), pow_one]
  | mul a b ha hb =>
    by_cases hap : 0 < a
    · by_cases hbp : 0 < b
      · have hh : natRow r (a * b) = natRow r a * natRow r b := by
          rw [natRow_at_pos (Nat.mul_pos hap hbp), natRow_at_pos hap, natRow_at_pos hbp]
          exact hr ⟨a, hap⟩ ⟨b, hbp⟩
        rw [hh, ha, hb, Nat.factorization_mul hap.ne' hbp.ne']
        exact (Finsupp.prod_add_index' (fun p => pow_zero (natRow r p))
          (fun p => pow_add (natRow r p))).symm
      · have : b = 0 := by omega
        subst b
        simp [natRow, ShiftSpec.extend]
    · have : a = 0 := by omega
      subst a
      simp [natRow, ShiftSpec.extend]

private theorem moment_error_tendsto {q : ℕ → ℂ} {hq : ∀ j, ‖q j‖ ≤ 1}
    (ht : Tendsto q atTop (𝓝 1)) (e : ℕ) :
    Tendsto (fun j => ‖moment (q j) (hq j) e - q j ^ e‖) atTop (𝓝 0) := by
  have hc (b : Bool) : Tendsto (fun j => (chord (q j) (hq j) b : ℂ)) atTop (𝓝 1) := by
    apply Metric.tendsto_atTop.2
    intro ε hε
    have ht' := (Complex.continuous_re.tendsto (1 : ℂ)).comp ht
    obtain ⟨J, hJ⟩ := Metric.tendsto_atTop.1 ht' (ε ^ 2 / 2) (by positivity)
    refine ⟨J, fun j hj => ?_⟩
    have hs := hJ j hj
    change dist (q j).re (1 : ℂ).re < ε ^ 2 / 2 at hs
    rw [Complex.one_re, Real.dist_eq] at hs
    rw [dist_eq_norm]
    have he := circle_sub_one_sq (chord (q j) (hq j) b)
    rw [chord_re] at he
    nlinarith [neg_abs_le ((q j).re - 1), norm_nonneg ((chord (q j) (hq j) b : ℂ) - 1)]
  have hb (b : Bool) : Tendsto (fun j => (chord (q j) (hq j) b : ℂ) ^ e - q j ^ e)
      atTop (𝓝 0) := by simpa using ((hc b).pow e).sub (ht.pow e)
  apply Metric.tendsto_atTop.2
  intro ε hε
  obtain ⟨J, hJ⟩ := Metric.tendsto_atTop.1 (hb false) (ε / 2) (by positivity)
  obtain ⟨K, hK⟩ := Metric.tendsto_atTop.1 (hb true) (ε / 2) (by positivity)
  refine ⟨max J K, fun j hj => ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
  have he : expectation (chordWeight (q j)) (fun _ => q j ^ e) = q j ^ e := by
    simp only [expectation, ← Finset.sum_mul, ← Complex.ofReal_sum, sum_chordWeight,
      Complex.ofReal_one, one_mul]
  rw [moment, ← he, ← expectation_sub]
  refine (norm_expectation_le (C := ε / 2) (chordWeight_nonneg _ (hq j)) (sum_chordWeight _) ?_).trans_lt (by linarith)
  intro b
  cases b
  · simpa [dist_eq_norm] using (hJ j (by omega)).le
  · simpa [dist_eq_norm] using (hK j (by omega)).le

private theorem multiples_card_le (N d : ℕ) (hd : 0 < d) :
    (((Finset.Icc 1 N).filter (d ∣ ·)).card : ℝ) ≤ (N : ℝ) / d := by
  have he : Finset.Icc 1 N = Finset.Ioc 0 N := by ext n; simp; omega
  rw [he, Nat.Ioc_filter_dvd_card_eq_div]
  apply (le_div_iff₀ (by exact_mod_cast hd)).2
  exact_mod_cast Nat.div_mul_le_self N d


private def primeError (r : ShiftSpec.Positive → ℂ) (hr : ∀ n, ‖r n‖ ≤ 1)
    (m : ℕ) : ℝ :=
  ‖represented (natRow r) (natRow_bound hr) m - natRow r m‖

private theorem primeError_prefix (r : ℕ → ShiftSpec.Positive → ℂ)
    (hb : ∀ j n, ‖r j n‖ ≤ 1) (hm : ∀ j, ShiftSpec.IsCompletelyMultiplicative (r j))
    (hp : ∀ (p : ShiftSpec.Positive), (p : ℕ).Prime →
      Tendsto (fun j => r j p) atTop (𝓝 1)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ∀ M : ℕ,
      ∑ m ∈ Finset.Icc 1 M, primeError (r j) (hb j) m ≤ (M : ℝ) * ε := by
  classical
  intro ε hε
  let f : ℕ → ℝ := fun p => 1 / (p : ℝ) ^ 2
  have hs : Summable f := Real.summable_one_div_nat_pow.mpr (by decide)
  obtain ⟨S, hS⟩ := hs.vanishing (Metric.ball_mem_nhds (0 : ℝ) (show 0 < ε / 8 by positivity))
  let B := S.sup id + 1
  have hB : 0 < B := by dsimp [B]; omega
  obtain ⟨J, hJ⟩ := Metric.tendsto_atTop.1
    (tendsto_pow_atTop_nhds_zero_of_lt_one (show (0 : ℝ) ≤ 1/2 by norm_num) (by norm_num))
    (ε / (8 * B)) (by positivity)
  have hsmall : (1 / 2 : ℝ) ^ J < ε / (8 * B) := by
    simpa [Real.dist_eq, abs_of_nonneg (show 0 ≤ (1 / 2 : ℝ) ^ J by positivity)] using hJ J le_rfl
  let d (p : ℕ) := p ^ (if p < B then J else 2)
  let η := ε / (2 * (B : ℝ))
  have hη : 0 < η := by dsimp [η]; positivity
  have h1 : ∀ᶠ j in atTop, r j 1 = 1 := by
    have hn : ∀ᶠ j in atTop, r j ⟨2, by decide⟩ ≠ 0 :=
      (hp ⟨2, by decide⟩ Nat.prime_two).eventually_ne (by norm_num)
    filter_upwards [hn] with j hj
    have he := hm j 1 ⟨2, by decide⟩
    have hmul : (1 : ShiftSpec.Positive) * ⟨2, by decide⟩ = ⟨2, by decide⟩ := by rfl
    rw [hmul] at he
    exact mul_right_cancel₀ hj (he.symm.trans (one_mul _).symm)
  have hlocal : ∀ᶠ j in atTop, ∀ p ∈ (Finset.range B).filter Nat.Prime,
      ∀ e ∈ Finset.range J,
        ‖moment (natRow (r j) p) (natRow_bound (hb j) p) e - natRow (r j) p ^ e‖ < η := by
    refine (Finset.eventually_all _).2 fun p hmem => (Finset.eventually_all _).2 fun e _ => ?_
    have hprime := (Finset.mem_filter.mp hmem).2
    apply (moment_error_tendsto (hq := fun j => natRow_bound (hb j) p) ?_ e).eventually_lt
      tendsto_const_nhds hη
    simpa only [natRow_at_pos hprime.pos] using hp ⟨p, hprime.pos⟩ hprime
  filter_upwards [h1, hlocal] with j hj₁ hj₂
  intro M
  let P := (Finset.range (M + 1)).filter Nat.Prime
  have hpoint (m : ℕ) (hm' : m ∈ Finset.Icc 1 M) :
      primeError (r j) (hb j) m ≤ ε / 2 + ∑ p ∈ P, if d p ∣ m then (2 : ℝ) else 0 := by
    rw [primeError, natRow_prod (r j) (hm j) hj₁ m, represented,
      Nat.prod_factorization_eq_prod_primeFactors, Nat.prod_factorization_eq_prod_primeFactors]
    refine (norm_prod_sub_prod _ _ _ (fun p _ => norm_moment_le _ _ _)
      (fun p _ => by simpa [norm_pow] using pow_le_one₀ (norm_nonneg _) (natRow_bound (hb j) p))).trans ?_
    have hmpos : 0 < m := by have := (Finset.mem_Icc.mp hm').1; omega
    have hterm (p : ℕ) (hpm : p ∈ m.primeFactors) :
        ‖moment (natRow (r j) p) (natRow_bound (hb j) p) (m.factorization p) -
          natRow (r j) p ^ m.factorization p‖ ≤
          (if p < B then η else 0) + (if d p ∣ m then (2 : ℝ) else 0) := by
      have hprime := Nat.prime_of_mem_primeFactors hpm
      by_cases hpdiv : d p ∣ m
      · have hle := norm_sub_le (moment (natRow (r j) p) (natRow_bound (hb j) p)
          (m.factorization p)) (natRow (r j) p ^ m.factorization p)
        have ha := norm_moment_le (natRow (r j) p) (natRow_bound (hb j) p) (m.factorization p)
        have hz : ‖natRow (r j) p ^ m.factorization p‖ ≤ 1 := by
          rw [norm_pow]
          exact pow_le_one₀ (norm_nonneg _) (natRow_bound (hb j) p)
        simp only [hpdiv, ite_true]
        split <;> linarith
      · rw [ite_eq_right hpdiv, add_zero]
        have hex : m.factorization p < (if p < B then J else 2) :=
          lt_of_not_ge (mt (hprime.pow_dvd_iff_le_factorization hmpos.ne').2 hpdiv)
        by_cases hpB : p < B
        · simp only [ite_eq_left hpB] at hex ⊢
          exact (hj₂ p (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hpB, hprime⟩)
            _ (Finset.mem_range.mpr hex)).le
        · simp only [ite_eq_right hpB] at hex ⊢
          have he : m.factorization p = 0 ∨ m.factorization p = 1 := by omega
          rcases he with he | he <;> simp [he, moment_zero, moment_one]
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [Finset.sum_add_distrib]
    apply add_le_add
    · rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      have hc : (m.primeFactors.filter (· < B)).card ≤ B := by
        simpa using Finset.card_le_card (s := m.primeFactors.filter (· < B))
          (t := Finset.range B) (fun _ hp => Finset.mem_range.mpr (Finset.mem_filter.mp hp).2)
      have h := mul_le_mul_of_nonneg_right (show ((m.primeFactors.filter (· < B)).card : ℝ) ≤ B
        by exact_mod_cast hc) hη.le
      refine h.trans_eq ?_
      dsimp [η]
      field_simp
    · refine Finset.sum_le_sum_of_subset_of_nonneg (fun p hpm => ?_) (by intros; split <;> positivity)
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, Nat.prime_of_mem_primeFactors hpm⟩
      have := (Nat.le_of_mem_primeFactors hpm).trans (Finset.mem_Icc.mp hm').2
      omega
  have hP : ∑ p ∈ P, 1 / (d p : ℝ) ≤ ε / 4 := by
    rw [← Finset.sum_filter_add_sum_filter_not P (· < B)]
    have hlo : ∑ p ∈ P.filter (· < B), 1 / (d p : ℝ) ≤ ε / 8 := by
      have hcard : (P.filter (· < B)).card ≤ B := by
        simpa using Finset.card_le_card (s := P.filter (· < B)) (t := Finset.range B)
          (fun _ hp => Finset.mem_range.mpr (Finset.mem_filter.mp hp).2)
      calc
        _ ≤ ∑ p ∈ P.filter (· < B), (1 / 2 : ℝ) ^ J := by
          apply Finset.sum_le_sum
          intro p hmem
          have ⟨hP', hlt⟩ := Finset.mem_filter.mp hmem
          have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Finset.mem_filter.mp hP').2.two_le
          rw [show d p = p ^ J by simp [d, hlt], Nat.cast_pow, ← one_div_pow]
          exact pow_le_pow_left₀ (by positivity) (one_div_le_one_div_of_le (by norm_num) hp2) _
        _ = ((P.filter (· < B)).card : ℝ) * (1 / 2 : ℝ) ^ J := by simp
        _ ≤ (B : ℝ) * (1 / 2 : ℝ) ^ J :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
        _ ≤ ε / 8 := by
          have hb' : 0 < (B : ℝ) := by positivity
          apply le_of_lt
          have h := (lt_div_iff₀ (show 0 < 8 * (B : ℝ) by positivity)).mp hsmall
          nlinarith
    have hhi : ∑ p ∈ P.filter (fun p => ¬ p < B), 1 / (d p : ℝ) ≤ ε / 8 := by
      have hdis : Disjoint (P.filter (fun p => ¬ p < B)) S := by
        rw [Finset.disjoint_left]
        intro p hp hps
        have hle : p ≤ S.sup id := Finset.le_sup (f := id) hps
        exact (Finset.mem_filter.mp hp).2 (by dsimp [B]; omega)
      have hh := hS _ hdis
      rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hh
      have he : ∑ p ∈ P.filter (fun p => ¬ p < B), 1 / (d p : ℝ) =
          ∑ p ∈ P.filter (fun p => ¬ p < B), f p := by
        apply Finset.sum_congr rfl
        intro p hp
        simp [d, f, (Finset.mem_filter.mp hp).2]
      rw [he]
      exact (le_abs_self _).trans hh.le
    linarith
  calc
    _ ≤ ∑ m ∈ Finset.Icc 1 M, (ε / 2 + ∑ p ∈ P, if d p ∣ m then (2 : ℝ) else 0) :=
      Finset.sum_le_sum hpoint
    _ = (M : ℝ) * (ε / 2) + ∑ p ∈ P, ∑ m ∈ Finset.Icc 1 M, if d p ∣ m then (2 : ℝ) else 0 := by
      rw [Finset.sum_add_distrib, Finset.sum_comm (s := Finset.Icc 1 M)]
      simp [Nat.card_Icc]
    _ ≤ (M : ℝ) * (ε / 2) + ∑ p ∈ P, 2 * ((M : ℝ) / (d p : ℝ)) := by
      gcongr with p hpm
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
      have hp := (Finset.mem_filter.mp hpm).2
      exact mul_le_mul_of_nonneg_left (multiples_card_le M (d p) (pow_pos hp.pos _)) (by norm_num)
    _ ≤ (M : ℝ) * ε := by
      have he : (∑ p ∈ P, 2 * ((M : ℝ) / (d p : ℝ))) =
          (2 * (M : ℝ)) * ∑ p ∈ P, 1 / (d p : ℝ) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro p _
        ring
      rw [he]
      nlinarith [mul_le_mul_of_nonneg_left hP (show 0 ≤ 2 * (M : ℝ) by positivity)]


private theorem natRow_toNat (r : ShiftSpec.Positive → ℂ) (z : ℤ) :
    natRow r z.toNat = ShiftSpec.extend r z := by
  by_cases hz : 0 < z
  · have he := Int.toNat_of_nonneg hz.le
    simp [natRow, he]
  · have he : z.toNat = 0 := by omega
    simp [natRow, ShiftSpec.extend, he, hz]

private theorem sum_shifted_error (r : ShiftSpec.Positive → ℂ) (hr : ∀ n, ‖r n‖ ≤ 1)
    (N : ℕ) (h : ℤ) :
    ∑ n ∈ Finset.Icc 1 N, primeError r hr ((n : ℤ) + h).toNat ≤
      ∑ m ∈ Finset.Icc 1 (N + h.natAbs), primeError r hr m := by
  classical
  let φ (n : ℕ) := ((n : ℤ) + h).toNat
  let T := (Finset.Icc 1 N).filter (fun n => 0 < φ n)
  have hz : primeError r hr 0 = 0 := by
    simp [primeError, represented, natRow, ShiftSpec.extend]
  change ∑ n ∈ Finset.Icc 1 N, primeError r hr (φ n) ≤ _
  rw [← Finset.sum_subset (s₁ := T) (Finset.filter_subset _ _) (fun n hn hnT => ?_)]
  · have hinj : Set.InjOn φ (T : Set ℕ) := by
      intro a ha b hb he
      have ha' := (Finset.mem_filter.mp ha).2
      have hb' := (Finset.mem_filter.mp hb).2
      dsimp [φ] at he ha' hb'
      omega
    rw [← Finset.sum_image hinj]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => norm_nonneg _)
    intro m hmem
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hmem
    obtain ⟨hni, hpos⟩ := Finset.mem_filter.mp hn
    have hnle := (Finset.mem_Icc.mp hni).2
    have habs := Int.le_natAbs (a := h)
    apply Finset.mem_Icc.mpr
    dsimp [φ] at *
    constructor <;> omega
  · have hh : ¬ 0 < φ n := fun h' => hnT (Finset.mem_filter.mpr ⟨hn, h'⟩)
    rw [show φ n = 0 by omega, hz]

private def prefixMean (N : ℕ) (v : ℕ → ℂ) : ℂ :=
  (∑ n ∈ Finset.Icc 1 N, v n) / (N : ℂ)

private theorem prefix_bound {N : ℕ} (v : ℕ → ℂ) (hv : ∀ n ∈ Finset.Icc 1 N, ‖v n‖ ≤ 1) :
    ‖prefixMean N v‖ ≤ 1 := by
  by_cases hN : N = 0
  · simp [prefixMean, hN]
  rw [prefixMean, norm_div, Complex.norm_natCast]
  apply (div_le_iff₀ (by exact_mod_cast Nat.pos_of_ne_zero hN)).2
  calc
    _ ≤ ∑ n ∈ Finset.Icc 1 N, ‖v n‖ := norm_sum_le _ _
    _ ≤ ∑ n ∈ Finset.Icc 1 N, (1 : ℝ) := Finset.sum_le_sum hv
    _ = 1 * (N : ℝ) := by simp [Nat.card_Icc]

private theorem prefix_sub_bound (N : ℕ) (v w : ℕ → ℂ) :
    ‖prefixMean N v - prefixMean N w‖ ≤ (∑ n ∈ Finset.Icc 1 N, ‖v n - w n‖) / (N : ℝ) := by
  rw [prefixMean, prefixMean, ← sub_div, ← Finset.sum_sub_distrib, norm_div, Complex.norm_natCast]
  exact div_le_div_of_nonneg_right (norm_sum_le _ _) (by positivity)

private def defect {k : ℕ} (N : ℕ) (h : Fin k → ℤ) (v : Fin k → ℕ → ℂ) : ℂ :=
  prefixMean N (fun n => ∏ i, v i ((n : ℤ) + h i).toNat) - ∏ i, prefixMean N (v i)

private theorem defect_sub_bound {k N : ℕ} (h : Fin k → ℤ) (v w : Fin k → ℕ → ℂ)
    (hv : ∀ i n, ‖v i n‖ ≤ 1) (hw : ∀ i n, ‖w i n‖ ≤ 1) :
    ‖defect N h v - defect N h w‖ ≤
      (∑ i, (∑ n ∈ Finset.Icc 1 N, ‖v i ((n : ℤ) + h i).toNat -
        w i ((n : ℤ) + h i).toNat‖) / (N : ℝ)) +
      ∑ i, (∑ n ∈ Finset.Icc 1 N, ‖v i n - w i n‖) / (N : ℝ) := by
  let A (v : Fin k → ℕ → ℂ) := prefixMean N (fun n => ∏ i, v i ((n : ℤ) + h i).toNat)
  let B (v : Fin k → ℕ → ℂ) := ∏ i, prefixMean N (v i)
  change ‖(A v - B v) - (A w - B w)‖ ≤ _
  rw [show (A v - B v) - (A w - B w) = (A v - A w) - (B v - B w) by ring]
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
  · refine (prefix_sub_bound N _ _).trans ?_
    rw [← Finset.sum_div, Finset.sum_comm (s := Finset.univ)]
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply Finset.sum_le_sum
    intro n _
    exact norm_prod_sub_prod _ _ _ (fun i _ => hv i _) (fun i _ => hw i _)
  · refine (norm_prod_sub_prod _ _ _ (fun i _ => prefix_bound _ (fun n _ => hv i n))
      (fun i _ => prefix_bound _ (fun n _ => hw i n))).trans ?_
    exact Finset.sum_le_sum fun i _ => prefix_sub_bound N (v i) (w i)

private theorem expectation_defect {k N : ℕ} {α : Type*} [Fintype α]
    (h : Fin k → ℤ) (w : Fin k → α → ℝ) (v : Fin k → α → ℕ → ℂ) :
    expectation (fun b : Fin k → α => ∏ i, w i (b i)) (fun b => defect N h (fun i => v i (b i))) =
      defect N h (fun i n => expectation (w i) (fun b => v i b n)) := by

  simp only [defect, expectation_sub]
  congr 1
  · unfold prefixMean
    rw [expectation_prefix]
    congr 1
    apply Finset.sum_congr rfl
    intro n _
    exact expectation_prod w (fun i b => v i b ((n : ℤ) + h i).toNat)
  · rw [expectation_prod w (fun i b => prefixMean N (v i b))]
    apply Finset.prod_congr rfl
    intro i _
    exact expectation_prefix (w i) _ _ (fun n b => v i b n)


theorem factorization : factorizationStatement := by
  classical
  intro k N r h hN hh hm hb hp hd
  let H : ℕ := Finset.univ.sup (fun i : Fin k => (h i).natAbs)
  have hH (i : Fin k) : (h i).natAbs ≤ H :=
    Finset.le_sup (f := fun i : Fin k => (h i).natAbs) (Finset.mem_univ i)
  let M (j : ℕ) := (N j : ℕ) + H + 1
  let q (j : ℕ) (i : Fin k) := natRow (r j i)
  have hq (j : ℕ) (i : Fin k) : ∀ m, ‖q j i m‖ ≤ 1 := natRow_bound (hb j i)
  let v (j : ℕ) (i : Fin k) (b : Fin (M j) → Bool) (m : ℕ) : ℂ :=
    (roundPhase (q j i) (hq j i) b m : ℂ)
  let w (j : ℕ) (i : Fin k) (b : Fin (M j) → Bool) : ℝ := roundWeight (q j i) b
  let u (j : ℕ) (i : Fin k) := represented (q j i) (hq j i)
  have hu (j : ℕ) (i : Fin k) : ∀ m, ‖u j i m‖ ≤ 1 := represented_bound _ _
  have hrounded (ε : ℝ) (hε : 0 < ε) : ∀ᶠ j in atTop,
      ∀ b : Fin k → Fin (M j) → Bool, ‖defect (N j : ℕ) h (fun i => v j i (b i))‖ < ε := by
    have hex (j : ℕ) : ∃ b : Fin k → Fin (M j) → Bool,
        (∃ c : Fin k → Fin (M j) → Bool, ε ≤ ‖defect (N j : ℕ) h (fun i => v j i (c i))‖) →
          ε ≤ ‖defect (N j : ℕ) h (fun i => v j i (b i))‖ := by
      by_cases he : ∃ c : Fin k → Fin (M j) → Bool, ε ≤ ‖defect (N j : ℕ) h (fun i => v j i (c i))‖
      · obtain ⟨b, hb'⟩ := he
        exact ⟨b, fun _ => hb'⟩
      · exact ⟨fun _ _ => false, fun hc => (he hc).elim⟩
    choose b hb' using hex
    let a (j : ℕ) (i : Fin k) := roundPhase (q j i) (hq j i) (b j i)
    have ha j i p (hprime : Nat.Prime p) :
        (a j i p : ℂ).re = (r j i ⟨p, hprime.pos⟩).re := by
      rw [roundPhase_re (hq j i) (b j i) hprime]
      exact congrArg Complex.re (natRow_at_pos hprime.pos)
    have ha' : Tendsto (fun j => defect (N j : ℕ) h (fun i n => (a j i n : ℂ))) atTop (𝓝 0) :=
      phase_factorization_uniform hN hh hp hd a ha
    filter_upwards [Metric.tendsto_nhds.1 ha' ε hε] with j hj c
    rw [dist_zero_right] at hj
    exact lt_of_not_ge (fun hc => (not_le_of_gt hj) (hb' j ⟨c, hc⟩))
  have hrep (ε : ℝ) (hε : 0 < ε) : ∀ᶠ j in atTop, ‖defect (N j : ℕ) h (u j)‖ ≤ ε := by
    filter_upwards [hrounded ε hε] with j hj
    have hexp (i : Fin k) (m : ℕ) (hm' : m < M j) :
        expectation (w j i) (fun b => v j i b m) = u j i m := roundPhase_expectation (hq j i) hm'
    have hdef : defect (N j : ℕ) h (u j) =
        expectation (fun b : Fin k → Fin (M j) → Bool => ∏ i, w j i (b i))
          (fun b => defect (N j : ℕ) h (fun i => v j i (b i))) := by
      rw [expectation_defect]
      unfold defect prefixMean
      congr 1
      · congr 1
        apply Finset.sum_congr rfl
        intro n hn
        apply Finset.prod_congr rfl
        intro i _
        have hn' := (Finset.mem_Icc.mp hn).2
        have hi := hH i
        have habs := Int.le_natAbs (a := h i)
        apply (hexp i _ ?_).symm
        dsimp [M]
        omega
      · apply Finset.prod_congr rfl
        intro i _
        congr 1
        apply Finset.sum_congr rfl
        intro n hn
        apply (hexp i n ?_).symm
        have hn' := (Finset.mem_Icc.mp hn).2
        dsimp [M]
        omega
    rw [hdef]
    apply norm_expectation_le
    · intro b
      apply Finset.prod_nonneg
      intro i _
      apply Finset.prod_nonneg
      intro p _
      exact chordWeight_nonneg _ (hq j i p) _
    · exact prod_weights_sum (w j) (fun i => prod_weights_sum _ fun p => sum_chordWeight (q j i p))
    · exact fun b => (hj b).le
  have hclose (ε : ℝ) (hε : 0 < ε) : ∀ᶠ j in atTop,
      ‖defect (N j : ℕ) h (u j) - defect (N j : ℕ) h (q j)‖ ≤ ε / 2 := by
    let η := ε / (8 * ((k : ℝ) + 1))
    have hη : 0 < η := by dsimp [η]; positivity
    have herr : ∀ᶠ j in atTop, ∀ i : Fin k, ∀ L : ℕ,
        ∑ m ∈ Finset.Icc 1 L, primeError (r j i) (hb j i) m ≤ (L : ℝ) * η :=
      eventually_all.2 fun i => primeError_prefix (fun j => r j i) (fun j => hb j i)
        (fun j => hm j i) (hp i) η hη
    filter_upwards [herr, hN.eventually (eventually_ge_atTop H)] with j hj hjH
    have hpos : (0 : ℝ) < (N j : ℕ) := by exact_mod_cast (N j).property
    refine (defect_sub_bound h (u j) (q j) (hu j) (hq j)).trans ?_
    have hshift (i : Fin k) :
        (∑ n ∈ Finset.Icc 1 (N j : ℕ),
          ‖u j i ((n : ℤ) + h i).toNat - q j i ((n : ℤ) + h i).toNat‖) /
            ((N j : ℕ) : ℝ) ≤ 2 * η := by
      apply (div_le_iff₀ hpos).2
      refine (sum_shifted_error (r j i) (hb j i) (N j : ℕ) (h i)).trans ((hj i _).trans ?_)
      rw [Nat.cast_add]
      have ht : ((h i).natAbs : ℝ) ≤ (N j : ℕ) := by exact_mod_cast (hH i).trans hjH
      nlinarith [mul_le_mul_of_nonneg_right ht hη.le]
    have hunshift (i : Fin k) :
        (∑ n ∈ Finset.Icc 1 (N j : ℕ), ‖u j i n - q j i n‖) / ((N j : ℕ) : ℝ) ≤ η := by
      apply (div_le_iff₀ hpos).2
      rw [mul_comm η]
      exact hj i (N j : ℕ)
    refine (add_le_add (Finset.sum_le_sum fun i _ => hshift i)
      (Finset.sum_le_sum fun i _ => hunshift i)).trans ?_
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have he : (8 * ((k : ℝ) + 1)) * η = ε := by
      dsimp [η]
      field_simp
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) k) hη.le]
  have hlim : Tendsto (fun j => defect (N j : ℕ) h (q j)) atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.2
    intro ε hε
    filter_upwards [hrep (ε / 4) (by positivity), hclose ε hε] with j hj hj'
    rw [dist_zero_right]
    have he := norm_sub_le (defect (N j : ℕ) h (u j))
      (defect (N j : ℕ) h (u j) - defect (N j : ℕ) h (q j))
    rw [sub_sub_cancel] at he
    linarith
  simpa only [defect, prefixMean, q, natRow_toNat, natRow] using hlim

end
end ComplexShiftLimits.ResidualRounding
