import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CompleteTwists
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CharacterDefs
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.DistanceHeights
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.LongMean
import Mathlib.Analysis.SumIntegralComparisons

namespace OrdinaryV89.CompleteTwists

open Filter Set MeasureTheory
open scoped BigOperators Topology
open LocalUniformity (archimedeanTwist primesUpTo mem_primesUpTo)
open LocalUniformity.EulerSpec
open LocalUniformity.LongConvolutionSpec (onLine positiveUpTo)
open LocalUniformity.GhalSpec (heightMaximum)

open private seriesMaximum continuousOn_seriesMaximum heightMaximum_le dirichlet_norm_le
  from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Ghal
open private onLine_re twist_radius
  from MathGenome.Internal.LocalUniformity.LocalUniformity2026.LongConvolution

private theorem archNorm (t : ℝ) (n : ℕ) : ‖archimedeanTwist t n‖ = 1 := by
  simp only [archimedeanTwist, Complex.norm_exp, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    mul_zero, zero_mul, sub_zero, Real.exp_zero]

private theorem archAdd (v t : ℝ) (n : ℕ) :
    archimedeanTwist (v + t) n = archimedeanTwist v n * archimedeanTwist t n := by
  simp [archimedeanTwist, add_mul, Complex.exp_add]

private theorem archMul (v : ℝ) {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    archimedeanTwist v (m * n) = archimedeanTwist v m * archimedeanTwist v n := by
  rw [archimedeanTwist, Nat.cast_mul, Real.log_mul (by positivity) (by positivity)]
  simp [archimedeanTwist, mul_add, Complex.exp_add]

private noncomputable def twisted {q : ℕ} [NeZero q] (b : ArithmeticSequence)
    (χ : DirichletCharacter ℂ q) (v : ℝ) : ArithmeticSequence :=
  fun n => b n * star (characterSequence χ n) * archimedeanTwist (-v) n

private theorem twistedBounded {q : ℕ} [NeZero q] {b : ArithmeticSequence}
    (hb : OneBounded b) (χ : DirichletCharacter ℂ q) (v : ℝ) : OneBounded (twisted b χ v) := by
  intro n hn
  rw [twisted, norm_mul, norm_mul, norm_star, archNorm, mul_one]
  exact (mul_le_of_le_one_right (norm_nonneg _) (χ.norm_le_one _)).trans (hb n hn)

private theorem twistedMultiplicative {q : ℕ} [NeZero q] {b : ArithmeticSequence}
    (hb : CompletelyMultiplicative b) (χ : DirichletCharacter ℂ q) (v : ℝ) :
    CompletelyMultiplicative (twisted b χ v) := by
  refine ⟨?_, ?_⟩
  · simp [twisted, hb.1, characterSequence, LocalUniformity.characterSequence, archimedeanTwist]
  · intro m n hm hn
    simp [twisted, hb.2 m n hm hn, archMul _ hm hn, characterSequence,
      LocalUniformity.characterSequence, Nat.cast_mul, star_mul]
    ring

private theorem primeTermLine (f : ArithmeticSequence) (p : Nat.Primes) (a t : ℝ) :
    primeTerm f p (onLine a t) =
      f p * archimedeanTwist (-t) p * ((p : ℝ) ^ (-a) : ℝ) := by
  rw [primeTerm, twist_radius f p.prop]
  have hp : (p : ℂ) ≠ 0 := by exact_mod_cast p.prop.ne_zero
  rw [Complex.cpow_def_of_ne_zero hp, ← Complex.ofReal_natCast,
    ← Complex.ofReal_log (Nat.cast_nonneg (p : ℕ))]
  push_cast [archimedeanTwist]
  rw [mul_comm (Complex.log _) _]

private theorem primeLogGap (f : ArithmeticSequence) (hf : OneBounded f)
    (a t : ℝ) (i : Nat.Primes × ℕ) :
    0 ≤ (logTerm 1 i (onLine a 0)).re - (logTerm f i (onLine a t)).re := by
  obtain ⟨p, k⟩ := i
  let r := (p : ℝ) ^ (-a)
  have hr : 0 ≤ r := by dsimp [r]; positivity
  have hk : 0 < (k : ℝ) + 1 := by positivity
  have hnorm : ‖f p * archimedeanTwist (-t) p‖ ≤ 1 := by
    rw [norm_mul, archNorm, mul_one]
    exact hf p p.prop.pos
  have hunit : logTerm 1 (p, k) (onLine a 0) = ((r ^ (k + 1) / ((k : ℝ) + 1) : ℝ) : ℂ) := by
    simp [logTerm, primeTermLine, archimedeanTwist, r]
  rw [hunit, Complex.ofReal_re, sub_nonneg]
  refine (Complex.re_le_norm _).trans ?_
  rw [logTerm, primeTermLine, norm_div, norm_pow, norm_mul, Complex.norm_of_nonneg hr,
    ← Complex.ofReal_natCast, ← Complex.ofReal_one, ← Complex.ofReal_add,
    Complex.norm_of_nonneg hk.le]
  gcongr
  exact mul_le_of_le_one_left hr hnorm

private theorem sumPrimeGap (f : ArithmeticSequence) (hf : OneBounded f)
    (hm : CompletelyMultiplicative f) {a : ℝ} (ha : 1 < a) (X t : ℝ) :
    (∑ p ∈ primesUpTo X,
      (1 - (f p * archimedeanTwist (-t) p).re) * (p : ℝ) ^ (-a)) ≤
      (eulerLogarithm 1 (onLine a 0)).re - (eulerLogarithm f (onLine a t)).re := by
  classical
  let s := primesUpTo X
  let embed : {p // p ∈ s} ↪ Nat.Primes × ℕ :=
    ⟨fun p => (⟨p.val, ((mem_primesUpTo X p.val).mp p.prop).1⟩, 0),
      fun _ _ h => Subtype.ext (congrArg (fun i : Nat.Primes × ℕ => i.1.val) h)⟩
  let gap : Nat.Primes × ℕ → ℝ :=
    fun i => (logTerm 1 i (onLine a 0)).re - (logTerm f i (onLine a t)).re
  have hsum (g : ArithmeticSequence) (hg : OneBounded g)
      (hmg : CompletelyMultiplicative g) (u : ℝ) :
      Summable (fun i => logTerm g i (onLine a u)) :=
    ((LocalUniformity.Euler.euler_logarithm g hg hmg.2 hmg.1).2.2 _
      (by simpa [rightHalfPlane, onLine_re] using ha)).1.of_norm
  have hu := hsum 1 (by intro n hn; simp) ⟨rfl, by intro m n hm hn; simp⟩ 0
  have h_f := hsum f hf hm t
  have hg := (Complex.reCLM.summable hu).sub (Complex.reCLM.summable h_f)
  have heq : (∑' i, gap i) =
      (eulerLogarithm 1 (onLine a 0)).re - (eulerLogarithm f (onLine a t)).re := by
    rw [eulerLogarithm, eulerLogarithm, Complex.re_tsum hu, Complex.re_tsum h_f]
    exact (Complex.reCLM.summable hu).tsum_sub (Complex.reCLM.summable h_f)
  rw [← heq]
  calc
    _ = ∑ i ∈ s.attach.map embed, gap i := by
      rw [Finset.sum_map, ← Finset.sum_attach s]
      apply Finset.sum_congr rfl
      intro p _
      change _ = gap ((⟨p.val, ((mem_primesUpTo X p.val).mp p.prop).1⟩ : Nat.Primes), 0)
      simp [gap, logTerm, primeTermLine, archimedeanTwist, Complex.mul_re, sub_mul]
    _ ≤ ∑' i, gap i := hg.sum_le_tsum _ (fun i _ => primeLogGap f hf a t i)

private theorem zetaSumBound {σ : ℝ} (hσ : 0 < σ) :
    (∑' n : ℕ, 1 / (n : ℝ) ^ (1 + σ)) ≤ 1 + 1 / σ := by
  let f : ℝ → ℝ := fun x => x ^ (-(1 + σ))
  have hsum := Real.summable_one_div_nat_rpow.mpr (show 1 < 1 + σ by linarith)
  have hanti : AntitoneOn f (Ici 1) := by
    intro x hx y _ hxy
    exact Real.rpow_le_rpow_of_nonpos (zero_lt_one.trans_le hx) hxy (by linarith)
  have htail := AntitoneOn.tsum_comp_add_le_integral (f := f) 1 (by simpa using hanti)
    (integrableOn_Ioi_rpow_of_lt (a := -(1 + σ)) (by linarith) (by norm_num))
    (fun x hx => Real.rpow_nonneg (zero_le_one.trans (show (1 : ℝ) < x by simpa using hx).le) _)
  rw [show (∫ x in Ioi (↑(1 : ℕ) : ℝ), f x) = 1 / σ by
    norm_cast
    dsimp [f]
    rw [integral_Ioi_rpow_of_lt (by linarith) zero_lt_one, Real.one_rpow]
    rw [show -(1 + σ) + 1 = -σ by ring]
    simp] at htail
  rw [← hsum.sum_add_tsum_nat_add 2]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.cast_zero,
    Nat.cast_one, Real.zero_rpow (by linarith : 1 + σ ≠ 0), div_zero, add_zero,
    Real.one_rpow, zero_add, div_one]
  apply add_le_add_right _ _
  simpa only [f, Real.rpow_neg (Nat.cast_nonneg _), one_div, Nat.add_assoc] using htail

private theorem zetaMajorant {σ : ℝ} (hσ : 0 < σ) (hσ1 : σ ≤ 1) :
    σ * (∑' n : ℕ, 1 / (n : ℝ) ^ (1 + σ)) ≤ 2 := by
  calc
    _ ≤ σ * (1 + 1 / σ) := mul_le_mul_of_nonneg_left (zetaSumBound hσ) hσ.le
    _ = σ + 1 := by field_simp
    _ ≤ 2 := by linarith

/-- Compare the real Euler logarithms term by term. Discarding the gaps at
the other prime powers only increases the upper bound. -/
private theorem seriesBound (f : ArithmeticSequence) (hf : OneBounded f)
    (hm : CompletelyMultiplicative f) {σ : ℝ} (hσ : 0 < σ) (hσ1 : σ ≤ 1) (X t : ℝ) :
    ‖dirichletSeries f (onLine (1 + σ) t)‖ ≤
      (2 / σ) * Real.exp (-(∑ p ∈ primesUpTo X,
        (1 - (f p * archimedeanTwist (-t) p).re) * (p : ℝ) ^ (-(1 + σ)))) := by
  let a := 1 + σ
  have ha : 1 < a := by dsimp [a]; linarith
  have hexp (g : ArithmeticSequence) (hg : OneBounded g)
      (hmg : CompletelyMultiplicative g) (u : ℝ) :=
    ((LocalUniformity.Euler.euler_logarithm g hg hmg.2 hmg.1).2.2 (onLine a u)
      (by simpa [rightHalfPlane, onLine_re] using ha)).2
  have hu : OneBounded (1 : ArithmeticSequence) := by intro n hn; simp
  have hm₁ : CompletelyMultiplicative (1 : ArithmeticSequence) :=
    ⟨rfl, by intro m n hm hn; simp⟩
  rw [← hexp f hf hm t, Complex.norm_exp]
  change Real.exp (eulerLogarithm f _).re ≤ _
  refine (Real.exp_le_exp.mpr (le_sub_comm.mp (sumPrimeGap f hf hm ha X t))).trans ?_
  rw [Real.exp_sub, ← Complex.norm_exp, hexp 1 hu hm₁ 0, div_eq_mul_inv, ← Real.exp_neg]
  exact mul_le_mul_of_nonneg_right
    (dirichlet_norm_le hσ 1 hu (zetaMajorant hσ hσ1)) (Real.exp_pos _).le

private theorem weightedDistance {q : ℕ} [NeZero q] {b : ArithmeticSequence}
    (hb : OneBounded b) (χ : DirichletCharacter ℂ q) {A X K σ v t : ℝ}
    (hA : 1 ≤ A) (hX : 2 ≤ X) (hσ : 0 < σ) (hK : σ * Real.log X ≤ K)
    (hv : |v| ≤ X ^ A) (ht : |t| ≤ Real.log X) :
    Real.exp (-K) * minimumDistanceSq b χ (A + 1) X ≤
      ∑ p ∈ primesUpTo X,
        (1 - (twisted b χ v p * archimedeanTwist (-t) p).re) * (p : ℝ) ^ (-(1 + σ)) := by
  have hX1 : 1 ≤ X := by linarith
  have hX0 : 0 < X := by linarith
  have hfreq : |v + t| ≤ X ^ (A + 1) := by
    rw [Real.rpow_add hX0, Real.rpow_one]
    have hXA := Real.one_le_rpow hX1 (by linarith : 0 ≤ A)
    calc
      _ ≤ X ^ A + Real.log X := (abs_add_le v t).trans (add_le_add hv ht)
      _ ≤ X ^ A + X ^ A * (X - 1) := by
        gcongr
        exact (Real.log_le_sub_one_of_pos hX0).trans
          (le_mul_of_one_le_left (by linarith) hXA)
      _ = X ^ A * X := by ring
  have hmin := (minimumDistanceSq_attained b χ (A + 1) X hX0.le).2
    ⟨v + t, (mem_frequencyBox _ _ _).2 hfreq, rfl⟩
  refine (mul_le_mul_of_nonneg_left hmin (Real.exp_pos _).le).trans ?_
  change Real.exp (-K) * pretentiousDistanceSq b (characterTwist χ (v + t)) X ≤ _
  rw [pretentiousDistanceSq_twist, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro p hp
  obtain ⟨hp', hpX⟩ := (mem_primesUpTo X p).mp hp
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp'.pos
  have hphase : b p * star (characterSequence χ p) * archimedeanTwist (-(v + t)) p =
      twisted b χ v p * archimedeanTwist (-t) p := by
    rw [neg_add, archAdd, twisted, mul_assoc (b p * _)]
  rw [hphase, show -(1 + σ) = -1 + -σ by ring, Real.rpow_add hp0, Real.rpow_neg_one]
  have hmass : 0 ≤ 1 - (twisted b χ v p * archimedeanTwist (-t) p).re := by
    rw [sub_nonneg]
    refine (Complex.re_le_norm _).trans ?_
    rw [norm_mul, archNorm, mul_one]
    exact twistedBounded hb χ v p hp'.pos
  have hweight : Real.exp (-K) ≤ (p : ℝ) ^ (-σ) := by
    rw [Real.rpow_def_of_pos hp0]
    apply Real.exp_le_exp.mpr
    have := mul_le_mul_of_nonneg_left (Real.log_le_log hp0 hpX) hσ.le
    linarith
  rw [div_eq_mul_inv, mul_comm (Real.exp (-K)) _, ← mul_assoc]
  exact mul_le_mul_of_nonneg_left hweight (mul_nonneg hmass (by positivity))

private theorem normalizedSeriesBound (f : ArithmeticSequence) {σ L E : ℝ}
    (hL : 0 ≤ L)
    (h : ∀ t : ℝ, |t| ≤ L → ‖dirichletSeries f (onLine (1 + σ) t)‖ ≤ E)
    (hσ : 0 < σ) :
    seriesMaximum f L σ ≤ E := by
  apply heightMaximum_le hL
  intro t ht
  have hden : 1 ≤ ‖onLine (1 + σ) t‖ := by
    have hn := Complex.re_le_norm (onLine (1 + σ) t)
    rw [onLine_re] at hn
    linarith
  rw [norm_div]
  exact (div_le_self (norm_nonneg _) hden).trans (h t (abs_le.mpr ht))

private theorem integralInverseSquare {a b c : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    (∫ σ in a..b, c / σ / σ) = c * (a⁻¹ - b⁻¹) := by
  have hz : (0 : ℝ) ∉ uIcc a b := by
    rw [uIcc_of_le hab]
    exact fun h => ha.not_ge h.1
  calc
    _ = ∫ σ in a..b, c * σ ^ (-2 : ℝ) := by
      apply intervalIntegral.integral_congr
      intro σ hσ
      rw [uIcc_of_le hab] at hσ
      have hs : 0 < σ := ha.trans_le hσ.1
      change c / σ / σ = c * σ ^ (-2 : ℝ)
      rw [Real.rpow_neg hs.le, Real.rpow_ofNat]
      ring
    _ = _ := by
      rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inr ⟨by norm_num, hz⟩)]
      simp only [show (-2 : ℝ) + 1 = -1 by norm_num, Real.rpow_neg_one, div_neg, div_one]
      ring

/-- Apply (G.5) with the split at K / log X. -/
theorem meanBound : CompleteTwistsSpec.meanBoundStatement := by
  obtain ⟨C, X₀, hC, hX₀, hmean⟩ := LongMean.halaszBound
  refine ⟨2 * C, by positivity, ?_⟩
  intro b hb hm _ A hA q _ χ K hK
  filter_upwards [eventually_ge_atTop X₀, Real.tendsto_log_atTop.eventually_ge_atTop K]
    with X hX hL v hv
  let L := Real.log X
  let d := 1 / L
  let e := K / L
  let E := Real.exp (-Real.exp (-K) * minimumDistanceSq b χ (A + 1) X)
  let f := twisted b χ v
  have hf : OneBounded f := twistedBounded hb χ v
  have hfm : CompletelyMultiplicative f := twistedMultiplicative hm χ v
  have hX2 : 2 ≤ X := hX₀.trans hX
  have hXp : 0 < X := by linarith
  have hLp : 0 < L := by dsimp [L]; linarith
  have hd : 0 < d := by positivity
  have hde : d ≤ e := div_le_div_of_nonneg_right hK.le hLp.le
  have he : e ≤ 1 := (div_le_one hLp).mpr hL
  have he0 : 0 < e := hd.trans_le hde
  have hEp : 0 < E := Real.exp_pos _
  let G := fun σ => seriesMaximum f L σ / σ
  have hG : ContinuousOn G (Ici d) :=
    (continuousOn_seriesMaximum hd hLp.le f hf).div continuousOn_id
      (fun σ hσ => (hd.trans_le hσ).ne')
  have intG {a c : ℝ} (ha : d ≤ a) (hac : a ≤ c) : IntervalIntegrable G volume a c :=
    (hG.mono (by rw [uIcc_of_le hac]; exact fun _ hx => ha.trans hx.1)).intervalIntegrable
  have intModel {a c : ℝ} (ha : 0 < a) (hac : a ≤ c) (B : ℝ) :
      IntervalIntegrable (fun σ : ℝ => B / σ / σ) volume a c := by
    have hpos : ∀ σ ∈ uIcc a c, σ ≠ 0 := by
      rw [uIcc_of_le hac]
      exact fun σ hσ => (ha.trans_le hσ.1).ne'
    exact ((continuousOn_const.div continuousOn_id hpos).div continuousOn_id hpos).intervalIntegrable
  have hfirst : (∫ σ in d..e, G σ) ≤ (2 * E) * L := by
    calc
      _ ≤ ∫ σ in d..e, (2 * E) / σ / σ := by
        apply intervalIntegral.integral_mono_on hde (intG le_rfl hde) (intModel hd hde _)
        intro σ hσ
        have hσp : 0 < σ := hd.trans_le hσ.1
        have hσ1 : σ ≤ 1 := hσ.2.trans he
        have hσK : σ * L ≤ K := (le_div_iff₀ hLp).mp hσ.2
        apply div_le_div_of_nonneg_right _ hσp.le
        rw [show (2 * E) / σ = (2 / σ) * E by ring]
        refine normalizedSeriesBound f hLp.le (fun t ht => ?_) hσp
        refine (seriesBound f hf hfm hσp hσ1 X t).trans ?_
        apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) (by positivity)
        simpa only [E, neg_mul, f] using
          neg_le_neg (weightedDistance hb χ hA hX2 hσp hσK hv ht)
      _ = (2 * E) * (d⁻¹ - e⁻¹) := integralInverseSquare hd hde
      _ ≤ (2 * E) * L := by
        rw [show d⁻¹ = L by simp [d]]
        exact mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity)) (by positivity)
  have hsecond : (∫ σ in e..1, G σ) ≤ 2 * (L / K) := by
    calc
      _ ≤ ∫ σ in e..1, 2 / σ / σ := by
        apply intervalIntegral.integral_mono_on he (intG hde he) (intModel he0 he 2)
        intro σ hσ
        have hσp : 0 < σ := he0.trans_le hσ.1
        apply div_le_div_of_nonneg_right _ hσp.le
        exact normalizedSeriesBound f hLp.le (fun t _ =>
          dirichlet_norm_le hσp f hf (zetaMajorant hσp hσ.2)) hσp
      _ = 2 * (e⁻¹ - 1⁻¹) := integralInverseSquare he0 he
      _ ≤ _ := by
        rw [show e⁻¹ = L / K by simp [e]]
        gcongr
        exact sub_le_self _ (by norm_num)
  have hJ : d * (∫ σ in d..1, G σ) ≤ 2 * (E + K⁻¹) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (intG le_rfl hde) (intG hde he)]
    calc
      _ ≤ d * ((2 * E) * L + 2 * (L / K)) :=
        mul_le_mul_of_nonneg_left (add_le_add hfirst hsecond) hd.le
      _ = _ := by dsimp [d]; field_simp
  have hnormalized : ‖twistedPrefixAverage b χ v X‖ =
      ‖∑ n ∈ positiveUpTo X, f n‖ / X := by
    rw [twistedPrefixNorm_eq b χ v X hXp, one_div, div_eq_mul_inv, mul_comm]
    rfl
  have herror : 0 ≤ Real.log L / L := by
    exact div_nonneg (Real.log_nonneg (hK.le.trans hL)) hLp.le
  rw [hnormalized]
  refine (hmean X hX f hf hfm.2 hfm.1).trans ?_
  change C * (d * (∫ σ in d..1, G σ) + Real.log L / L) ≤
    2 * C * (E + K⁻¹ + Real.log L / L)
  calc
    _ ≤ C * (2 * (E + K⁻¹) + Real.log L / L) :=
      mul_le_mul_of_nonneg_left (add_le_add_left hJ _) hC.le
    _ ≤ _ := by nlinarith [mul_nonneg hC.le herror]

theorem twists : CompleteTwistsSpec.twistsStatement := by
  intro b hb hm hD
  apply (t_iff_uniform b).2
  intro A hA q _ χ ε hε
  obtain ⟨C, hC, hbound⟩ := meanBound
  have hA' : 1 ≤ A + 1 := by linarith
  have hM := (DistanceHeights.heightInvariant b hb (A + 1) hA').mp hD q χ
  have hε' : 0 < ε / (3 * C) := by positivity
  obtain ⟨K, hK⟩ := ((tendsto_inv_atTop_zero (𝕜 := ℝ)).eventually
    (gt_mem_nhds hε')).and (eventually_gt_atTop (1 : ℝ)) |>.exists
  have hExp : Tendsto (fun X => Real.exp (-Real.exp (-K) * minimumDistanceSq b χ (A + 1) X))
      atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (hM.const_mul_atTop_of_neg (neg_lt_zero.mpr (Real.exp_pos _)))
  have hlog : Tendsto (fun X : ℝ => Real.log (Real.log X) / Real.log X) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp Real.tendsto_log_atTop
  filter_upwards [hbound b hb hm hD A hA q χ K hK.2,
    hExp.eventually (gt_mem_nhds hε'), hlog.eventually (gt_mem_nhds hε')] with X hX he hl v hv
  refine (hX v hv).trans_lt ?_
  have hsmall := add_lt_add (add_lt_add he hK.1) hl
  calc
    _ < C * (ε / (3 * C) + ε / (3 * C) + ε / (3 * C)) :=
      mul_lt_mul_of_pos_left hsmall hC
    _ = ε := by field_simp; ring

end OrdinaryV89.CompleteTwists
