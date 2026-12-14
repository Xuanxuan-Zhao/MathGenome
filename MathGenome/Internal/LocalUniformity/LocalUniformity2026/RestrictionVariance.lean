import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.RestrictionVariance
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.FiniteFourier
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

open scoped BigOperators ComplexConjugate
open Finset

namespace LocalUniformity.RestrictionVariance

open RestrictionVarianceSpec FiniteFourierSpec

noncomputable section

private abbrev character (p : ℕ) [NeZero p] (b : ZMod p) : AddChar (ZMod p) ℂ :=
  AddChar.zmodAddEquiv b

private theorem character_zero (p : ℕ) [NeZero p] (r : ZMod p) : character p 0 r = 1 := by
  rw [show character p 0 = 0 from map_zero AddChar.zmodAddEquiv]
  rfl

private def positiveCoefficient {p : ℕ} [NeZero p] (f : ZMod p → ℂ) (b : ZMod p) :=
  finiteAverage univ (fun r => f r * character p b r)

private theorem positiveCoefficient_parseval {p : ℕ} [NeZero p] (f : ZMod p → ℂ) :
    (∑ b : ZMod p, ‖positiveCoefficient f b‖ ^ 2) =
      finiteAverage univ (fun r => ‖f r‖ ^ 2) := by
  have h (b : ZMod p) :
      positiveCoefficient f b = conj (cyclicFourier (fun r => conj (f r)) b) := by
    simp [positiveCoefficient, cyclicFourier, coefficient, finiteAverage, cyclicCharacters,
      Fintype.expect_eq_sum_div_card, LocalUniformity.conjugate]
  calc
    _ = ∑ b : ZMod p, ‖cyclicFourier (fun r => conj (f r)) b‖ ^ 2 := by
      apply Finset.sum_congr rfl
      intro b _
      rw [h, Complex.norm_conj]
    _ = _ := by
      simpa only [Complex.norm_conj] using
        LocalUniformity.FiniteFourier.cyclicParseval (fun r => conj (f r))

private theorem positiveCoefficient_restricted {p : ℕ} [NeZero p]
    (N : ℕ) (V : ℝ) (C : ℕ → ℂ) (b : ZMod p) :
    positiveCoefficient (restrictedMean p N V C) b =
      (∑ i ∈ initialSegment N, C i * character p b (i : ZMod p)) / (V : ℂ) := by
  classical
  have h (i : ℕ) : (𝔼 r : ZMod p, (if (i : ZMod p) = r then C i else 0) *
      character p b r) = (C i * character p b (i : ZMod p)) / (p : ℂ) := by
    rw [Fintype.expect_eq_sum_div_card, ZMod.card]
    congr 1
    simp_rw [ite_mul, zero_mul]
    simp [Finset.sum_ite_eq]
  unfold positiveCoefficient restrictedMean finiteAverage
  simp_rw [mul_assoc, ← Finset.mul_expect, Finset.sum_mul, Finset.expect_sum_comm, h]
  rw [← Finset.sum_div]
  have hp : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  field_simp

theorem restrictionMean : restrictionMeanStatement := by
  intro p _ N V C
  simpa only [positiveCoefficient, intervalMean, character_zero, mul_one] using
    positiveCoefficient_restricted N V C (0 : ZMod p)

private theorem centered_coefficient {p : ℕ} [NeZero p]
    (N : ℕ) (V : ℝ) (C : ℕ → ℂ) (b : ZMod p) :
    positiveCoefficient (fun r => restrictedMean p N V C r - intervalMean N V C) b =
      if b = 0 then 0 else
        (∑ i ∈ initialSegment N, C i * character p b (i : ZMod p)) / (V : ℂ) := by
  classical
  have hconst : (finiteAverage univ fun r => character p b r) =
      if b = 0 then (1 : ℂ) else 0 := by
    have hb : character p b = 0 ↔ b = 0 := by
      rw [← (map_zero (AddChar.zmodAddEquiv (n := p)))]; exact AddChar.zmodAddEquiv.injective.eq_iff
    simpa only [finiteAverage, hb] using (character p b).expect_eq_ite
  have hlin : positiveCoefficient (fun r => restrictedMean p N V C r - intervalMean N V C) b =
      positiveCoefficient (restrictedMean p N V C) b -
        intervalMean N V C * (finiteAverage univ fun r => character p b r) := by
    simp [positiveCoefficient, finiteAverage, sub_mul, Finset.expect_sub_distrib, Finset.mul_expect]
  rw [hlin, positiveCoefficient_restricted, hconst]
  split_ifs with hb
  · subst b
    simp only [character_zero, intervalMean, mul_one, sub_self]
  · simp

private theorem sum_nonzero_residues {p : ℕ} [NeZero p] (f : ℕ → ℝ) :
    (∑ b ∈ (univ : Finset (ZMod p)).erase 0, f b.val) =
      ∑ b ∈ initialSegment (p - 1), f b := by
  classical
  apply Finset.sum_bij (fun b _ => b.val)
  · intro b hb
    have hb0 : b ≠ 0 := (Finset.mem_erase.mp hb).1
    have hpos := Nat.pos_of_ne_zero (fun h => hb0 ((ZMod.val_eq_zero b).mp h))
    have hlt := ZMod.val_lt b
    simp [initialSegment]
    omega
  · intro b _ c _ h
    simpa using congrArg (fun n : ℕ => (n : ZMod p)) h
  · intro b hb
    have hb' := Finset.mem_Icc.mp hb
    have hp : p ≠ 0 := NeZero.ne p
    have hlt : b < p := by omega
    refine ⟨(b : ZMod p), ?_, ZMod.val_natCast_of_lt hlt⟩
    refine Finset.mem_erase.mpr ⟨fun he => ?_, Finset.mem_univ _⟩
    have hz := (ZMod.val_eq_zero _).mpr he
    rw [ZMod.val_natCast_of_lt hlt] at hz
    omega
  · intros
    rfl

theorem restrictionVariance : restrictionVarianceStatement := by
  classical
  intro p _ N V C
  unfold RestrictionVarianceSpec.restrictionVariance
  rw [← positiveCoefficient_parseval]
  simp_rw [centered_coefficient]
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (0 : ZMod p))]
  simp only [ite_true, eq_self, norm_zero, zero_pow (by decide : 2 ≠ 0), add_zero]
  have hterm (b : ZMod p) (hb : b ∈ (univ : Finset (ZMod p)).erase 0) :
      ‖if b = 0 then 0 else
        (∑ i ∈ initialSegment N, C i * character p b (i : ZMod p)) / (V : ℂ)‖ ^ 2 =
      ‖∑ i ∈ initialSegment N, C i * additivePhase ((b.val : ℝ) * (i : ℝ) / p)‖ ^ 2 / V ^ 2 := by
    rw [ite_eq_right (Finset.mem_erase.mp hb).1]
    have hphase (i : ℕ) : character p b (i : ZMod p) =
        additivePhase ((b.val : ℝ) * (i : ℝ) / p) := by
      change cyclicCharacters p b (i : ZMod p) = _
      simpa only [Int.cast_natCast, ZMod.natCast_zmod_val] using
        LocalUniformity.FiniteFourier.cyclicPhase p (b.val : ℤ) (i : ℤ)
    simp_rw [hphase, norm_div, Complex.norm_real, Real.norm_eq_abs, div_pow, sq_abs]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_div]
  exact congrArg (fun x : ℝ => x / V ^ 2) (sum_nonzero_residues
    (fun b => ‖∑ i ∈ initialSegment N, C i * additivePhase ((b : ℝ) * (i : ℝ) / p)‖ ^ 2))

private theorem residue_card_le {p : ℕ} [NeZero p] (N : ℕ) (r : ZMod p) :
    ((initialSegment N).filter fun i : ℕ => (i : ZMod p) = r).card ≤ N / p + 1 := by
  classical
  rw [← Finset.card_range (N / p + 1)]
  refine Finset.card_le_card_of_injOn (fun i => i / p) ?_ ?_
  · intro i hi
    have hiN := (Finset.mem_Icc.mp (Finset.mem_filter.mp hi).1).2
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right hiN))
  · intro i hi j hj hij
    change i / p = j / p at hij
    have hmod : i % p = j % p := by
      simpa [ZMod.val_natCast] using congrArg ZMod.val
        ((Finset.mem_filter.mp hi).2.trans (Finset.mem_filter.mp hj).2.symm)
    calc
      i = i % p + p * (i / p) := (Nat.mod_add_div i p).symm
      _ = j % p + p * (j / p) := by rw [hmod, hij]
      _ = j := Nat.mod_add_div j p

theorem deviation : deviationStatement := by
  classical
  intro p _ N V C hV hC r
  let s := (initialSegment N).filter fun i : ℕ => (i : ZMod p) = r
  have hsum (t : Finset ℕ) (ht : t ⊆ initialSegment N) :
      ‖∑ i ∈ t, C i‖ ≤ (t.card : ℝ) :=
    (norm_sum_le _ _).trans (by
      simpa using (Finset.sum_le_sum (s := t) (g := fun _ => (1 : ℝ))
        (fun i hi => hC i (ht hi))))
  have hp : 0 < (p : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne p)
  have hcount : (p : ℝ) * (s.card : ℝ) ≤ (N : ℝ) + p := by
    have hn := Nat.div_mul_le_self N p
    have hs := Nat.mul_le_mul_left p (residue_card_le N r)
    rw [Nat.mul_add, Nat.mul_one, mul_comm p (N / p)] at hs
    exact_mod_cast hs.trans (Nat.add_le_add_right hn p)
  unfold restrictedMean intervalMean
  rw [← Finset.sum_filter]
  change ‖(p : ℂ) / (V : ℂ) * (∑ i ∈ s, C i) -
      (∑ i ∈ initialSegment N, C i) / (V : ℂ)‖ ≤ _
  apply (norm_sub_le _ _).trans
  rw [norm_mul, norm_div, norm_div, Complex.norm_natCast, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hV]
  have hcard : (initialSegment N).card = N := by simp [initialSegment, Nat.card_Icc]
  have hs := hsum s (Finset.filter_subset _ _)
  have hn := hsum (initialSegment N) Subset.rfl
  rw [hcard] at hn
  calc
    (p : ℝ) / V * ‖∑ i ∈ s, C i‖ + ‖∑ i ∈ initialSegment N, C i‖ / V
      ≤ (p : ℝ) / V * (s.card : ℝ) + (N : ℝ) / V :=
        add_le_add (mul_le_mul_of_nonneg_left hs (by positivity)) (div_le_div_of_nonneg_right hn hV.le)
    _ ≤ _ := by
      rw [div_mul_eq_mul_div, ← add_div]
      apply div_le_div_of_nonneg_right _ hV.le
      linarith

/-- The integer-coordinate sample length of the paper's half-open interval
satisfies the length hypothesis in the variance estimate. -/
theorem interval_card_le_length_add_one (I : ShortInterval) (hI : 0 ≤ I.length) :
    (I.integers.card : ℝ) ≤ I.length + 1 := by
  have hfloor : ⌊I.v⌋ ≤ ⌊I.v + I.length⌋ := Int.floor_mono (by linarith)
  have hcard : (I.integers.card : ℤ) = ⌊I.v + I.length⌋ - ⌊I.v⌋ :=
    Int.card_Ioc_of_le _ _ hfloor
  have hcast : (I.integers.card : ℝ) = (⌊I.v + I.length⌋ : ℝ) - (⌊I.v⌋ : ℝ) := by
    exact_mod_cast hcard
  linarith [Int.floor_le (I.v + I.length), Int.lt_floor_add_one I.v]

/-- At the local scales, `N ≤ 2 V` and every current prime satisfies
`p ≤ 2 V`, giving a uniform numerical bound for the deviation. -/
theorem deviation_le_six (p : ℕ) [NeZero p] (N : ℕ) (V : ℝ) (C : ℕ → ℂ)
    (hV : 0 < V) (hN : (N : ℝ) ≤ 2 * V) (hp : (p : ℝ) ≤ 2 * V)
    (hC : ∀ i ∈ initialSegment N, ‖C i‖ ≤ 1) (r : ZMod p) :
    ‖restrictedMean p N V C r - intervalMean N V C‖ ≤ 6 := by
  refine (deviation p N V C hV hC r).trans ((div_le_iff₀ hV).mpr ?_)
  linarith

open MeasureTheory intervalIntegral

private def trigonometricSum (N : ℕ) (C : ℕ → ℂ) (x : ℝ) : ℂ :=
  ∑ i ∈ initialSegment N, C i * additivePhase ((i : ℝ) * x)

private def frequency (i : ℕ) : ℂ := (↑(2 * Real.pi * (i : ℝ)) : ℂ) * Complex.I

private theorem phase_frequency (i : ℕ) (x : ℝ) :
    additivePhase ((i : ℝ) * x) = Complex.exp (frequency i * x) := by
  unfold additivePhase frequency
  congr 1
  push_cast
  ring

private theorem continuous_trigonometricSum (N : ℕ) (C : ℕ → ℂ) :
    Continuous (trigonometricSum N C) := by
  unfold trigonometricSum
  simp_rw [phase_frequency]
  fun_prop

private theorem trigonometricSum_derivative (N : ℕ) (C : ℕ → ℂ) (x : ℝ) :
    HasDerivAt (trigonometricSum N C) (trigonometricSum N (fun i => C i * frequency i) x) x := by
  unfold trigonometricSum
  simp_rw [phase_frequency]
  apply HasDerivAt.fun_sum
  intro i _
  have h : HasDerivAt (fun x : ℝ => frequency i * (x : ℂ)) (frequency i) x := by
    simpa only [mul_one, id_eq] using
      (((hasDerivAt_id (x : ℂ)).const_mul (frequency i)).comp_ofReal)
  convert (h.cexp.const_mul (C i)) using 1
  ring

private theorem integral_exp_frequency_sub (i j : ℕ) :
    (∫ x in (0 : ℝ)..1, Complex.exp ((frequency i - frequency j) * x)) =
      if i = j then 1 else 0 := by
  split_ifs with hij
  · subst j
    simp
  · have hfreq : frequency i - frequency j =
        ((i : ℂ) - (j : ℂ)) * ((2 * Real.pi : ℝ) : ℂ) * Complex.I := by
      unfold frequency
      push_cast
      ring
    have hne : frequency i - frequency j ≠ 0 := by
      rw [hfreq]
      refine mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr ?_) ?_) Complex.I_ne_zero
      · exact_mod_cast hij
      · exact_mod_cast (show 2 * Real.pi ≠ 0 by positivity)
    rw [integral_exp_mul_complex hne]
    push_cast
    rw [mul_zero, Complex.exp_zero, mul_one, hfreq]
    have hexp : Complex.exp (((i : ℂ) - (j : ℂ)) * ((2 * Real.pi : ℝ) : ℂ) * Complex.I) = 1 := by
      rw [Complex.exp_eq_one_iff]
      refine ⟨(i : ℤ) - (j : ℤ), ?_⟩
      push_cast
      ring
    rw [hexp, sub_self, zero_div]

private theorem integral_trigonometricSum_norm_sq (N : ℕ) (C : ℕ → ℂ) :
    (∫ x in (0 : ℝ)..1, ‖trigonometricSum N C x‖ ^ 2) =
      ∑ i ∈ initialSegment N, ‖C i‖ ^ 2 := by
  classical
  let s := initialSegment N
  have hpoint (x : ℝ) : ((‖trigonometricSum N C x‖ ^ 2 : ℝ) : ℂ) =
      ∑ i ∈ s, ∑ j ∈ s,
        (C i * conj (C j)) * Complex.exp ((frequency i - frequency j) * x) := by
    rw [Complex.ofReal_pow, ← Complex.mul_conj']
    unfold trigonometricSum
    simp only [phase_frequency, map_sum, map_mul]
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    have hconj : conj (frequency j * (x : ℂ)) = - (frequency j * (x : ℂ)) := by
      simp only [frequency, map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg, neg_mul]
    rw [← Complex.exp_conj, hconj]
    rw [sub_mul, sub_eq_add_neg, Complex.exp_add]
    ring
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum]
  rw [← intervalIntegral.integral_ofReal]
  simp_rw [hpoint]
  rw [intervalIntegral.integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro i hi
    rw [intervalIntegral.integral_finsetSum]
    · simp_rw [intervalIntegral.integral_const_mul, integral_exp_frequency_sub, mul_ite, mul_one, mul_zero]
      simp [Finset.sum_ite_eq, hi, ← Complex.mul_conj']
    · intro j hj
      exact Continuous.intervalIntegrable (by fun_prop) _ _
  · intro i hi
    exact Continuous.intervalIntegrable (by fun_prop) _ _

private theorem sampling_interval {G G' H : ℝ → ℝ}
    (hG : ∀ x, HasDerivAt G (G' x) x) (hc : Continuous G') (hH : Continuous H)
    (hH₀ : ∀ x, 0 ≤ H x) (hderiv : ∀ x, -G' x ≤ H x)
    (x δ : ℝ) (hδ : 0 < δ) :
    G x ≤ (∫ y in x..x+δ, G y) / δ + ∫ y in x..x+δ, H y := by
  have hGc : Continuous G := continuous_iff_continuousAt.mpr
    (fun y => (hG y).continuousAt)
  have hx : x ≤ x + δ := by linarith
  have hb (y : ℝ) (hy : y ∈ Set.Icc x (x + δ)) :
      G x ≤ G y + ∫ z in x..x+δ, H z := by
    have hft : (∫ z in x..y, -G' z) = G x - G y := by
      rw [intervalIntegral.integral_neg, intervalIntegral.integral_deriv_eq_sub' G
        (funext fun z => (hG z).deriv) (fun z _ => (hG z).differentiableAt)
        hc.continuousOn]
      ring
    have h₁ := intervalIntegral.integral_mono (μ := volume) hy.1 (hc.neg.intervalIntegrable x y)
      (hH.intervalIntegrable x y) hderiv
    have h₂ := intervalIntegral.integral_mono_interval le_rfl hy.1 hy.2
      (Filter.Eventually.of_forall hH₀) (hH.intervalIntegrable (μ := volume) x (x + δ))
    change (∫ z in x..y, -G' z) ≤ (∫ z in x..y, H z) at h₁
    rw [hft] at h₁
    linarith
  have h := intervalIntegral.integral_mono_on hx
    (continuous_const.intervalIntegrable x (x+δ) : IntervalIntegrable (fun _ => G x) volume x (x+δ))
    ((hGc.add continuous_const).intervalIntegrable x (x+δ)) hb
  change (∫ _ in x..x+δ, G x) ≤ (∫ y in x..x+δ, G y + (∫ z in x..x+δ, H z)) at h
  rw [intervalIntegral.integral_add (hGc.intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _),
    intervalIntegral.integral_const, intervalIntegral.integral_const] at h
  simp only [add_sub_cancel_left, smul_eq_mul] at h
  have hh : G x - (∫ z in x..x+δ, H z) ≤ (∫ y in x..x+δ, G y) / δ :=
    (le_div_iff₀ hδ).mpr (by linarith)
  linarith

private theorem sum_intervalIntegral_le {ι : Type*} (s : Finset ι) (a : ι → ℝ)
    (δ : ℝ) (hδ : 0 ≤ δ)
    (ha : ∀ i ∈ s, 0 ≤ a i ∧ a i + δ ≤ 1)
    (hsep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → δ ≤ |a i - a j|)
    (g : ℝ → ℝ) (hg : Continuous g) (hg₀ : ∀ x, 0 ≤ g x) :
    (∑ i ∈ s, ∫ x in a i..a i+δ, g x) ≤ ∫ x in (0 : ℝ)..1, g x := by
  let A (i : ι) := Set.Ioc (a i) (a i + δ)
  have hsub (i : ι) (hi : i ∈ s) : A i ⊆ Set.Ioc (0 : ℝ) 1 := by
    intro x hx
    exact ⟨(ha i hi).1.trans_lt hx.1, hx.2.trans (ha i hi).2⟩
  have hd : Set.Pairwise (↑s : Set ι) (fun i j => Disjoint (A i) (A j)) := by
    intro i hi j hj hij
    have h := hsep i hi j hj hij
    refine Set.disjoint_left.mpr fun x hx hy => ?_
    rcases le_total (a i) (a j) with hle | hle
    · rw [abs_of_nonpos (sub_nonpos.mpr hle)] at h
      exact (not_lt_of_ge hx.2) (by have := hy.1; linarith)
    · rw [abs_of_nonneg (sub_nonneg.mpr hle)] at h
      exact (not_lt_of_ge hy.2) (by have := hx.1; linarith)
  have hgi : IntegrableOn g (Set.Ioc (0 : ℝ) 1) :=
    (hg.intervalIntegrable 0 1).1
  have hab (i : ι) : a i ≤ a i + δ := by linarith
  simp_rw [intervalIntegral.integral_of_le (hab _)]
  rw [← MeasureTheory.integral_biUnion_finset s (fun _ _ => measurableSet_Ioc) hd
    (fun i hi => hgi.mono_set (hsub i hi)), intervalIntegral.integral_of_le zero_le_one]
  apply setIntegral_mono_set hgi (Filter.Eventually.of_forall hg₀)
  exact Filter.Eventually.of_forall (Set.iUnion₂_subset hsub)

private theorem additive_large_sieve {ι : Type*} (s : Finset ι) (a : ι → ℝ)
    (N : ℕ) (C : ℕ → ℂ) (L : ℝ) (hL : 0 < L) (hNL : (N : ℝ) ≤ L)
    (ha : ∀ i ∈ s, 0 ≤ a i ∧ a i + L⁻¹ ≤ 1)
    (hsep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → L⁻¹ ≤ |a i - a j|) :
    (∑ i ∈ s, ‖trigonometricSum N C (a i)‖ ^ 2) ≤
      (2 + (2 * Real.pi) ^ 2) * L * ∑ i ∈ initialSegment N, ‖C i‖ ^ 2 := by
  let F := trigonometricSum N C
  let D := trigonometricSum N (fun i => C i * frequency i)
  let G (x : ℝ) := ‖F x‖ ^ 2
  let G' (x : ℝ) := 2 * (D x * conj (F x)).re
  let H (x : ℝ) := L * G x + L⁻¹ * ‖D x‖ ^ 2
  have hF : Continuous F := continuous_trigonometricSum _ _
  have hD : Continuous D := continuous_trigonometricSum _ _
  have hGc : Continuous G := by dsimp only [G]; fun_prop
  have hG'c : Continuous G' := by dsimp only [G']; fun_prop
  have hH : Continuous H := by dsimp only [H]; fun_prop
  have hH₀ (x : ℝ) : 0 ≤ H x := by dsimp [H, G]; positivity
  have hG (x : ℝ) : HasDerivAt G (G' x) x := by
    have hFD : HasDerivAt F (D x) x := trigonometricSum_derivative N C x
    have hre := Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hFD
    have him := Complex.imCLM.hasFDerivAt.comp_hasDerivAt x hFD
    convert ((hre.pow 2).add (him.pow 2)) using 1
    · ext y
      change ‖F y‖ ^ 2 = (F y).re ^ 2 + (F y).im ^ 2
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      ring
    · simp [G', Complex.mul_re, Complex.conj_re, Complex.conj_im]
      ring
  have hderiv (x : ℝ) : -G' x ≤ H x := by
    have hb : -(D x * conj (F x)).re ≤ ‖D x‖ * ‖F x‖ := by
      calc
        _ ≤ |(D x * conj (F x)).re| := neg_le_abs _
        _ ≤ ‖D x * conj (F x)‖ := Complex.abs_re_le_norm _
        _ = _ := by rw [norm_mul, Complex.norm_conj]
    have hy : 2 * (‖D x‖ * ‖F x‖) ≤ H x := by
      dsimp only [H, G]
      rw [← div_eq_inv_mul]
      have hh := sq_nonneg (L * ‖F x‖ - ‖D x‖)
      have hh' : (2 * (‖D x‖ * ‖F x‖) - L * ‖F x‖ ^ 2) * L ≤ ‖D x‖ ^ 2 := by nlinarith
      have := (le_div_iff₀ hL).mpr hh'
      linarith
    dsimp only [G']
    linarith
  have hsumG := sum_intervalIntegral_le s a L⁻¹ (inv_nonneg.mpr hL.le)
    ha hsep G hGc (fun _ => sq_nonneg _)
  have hsumH := sum_intervalIntegral_le s a L⁻¹ (inv_nonneg.mpr hL.le) ha hsep H hH hH₀
  have hsum : (∑ i ∈ s, G (a i)) ≤ L * (∫ x in (0 : ℝ)..1, G x) +
      ∫ x in (0 : ℝ)..1, H x := by
    calc
      _ ≤ ∑ i ∈ s, ((∫ x in a i..a i+L⁻¹, G x) / L⁻¹ +
          ∫ x in a i..a i+L⁻¹, H x) :=
        Finset.sum_le_sum fun i _ => sampling_interval hG hG'c hH hH₀ hderiv _ _ (inv_pos.mpr hL)
      _ ≤ _ := by
        rw [Finset.sum_add_distrib, ← Finset.sum_div, div_inv_eq_mul, mul_comm L]
        exact add_le_add (mul_le_mul_of_nonneg_right hsumG hL.le) hsumH
  have hHG : (∫ x in (0 : ℝ)..1, H x) = L * (∫ x in (0 : ℝ)..1, G x) +
      L⁻¹ * (∫ x in (0 : ℝ)..1, ‖D x‖ ^ 2) := by
    unfold H
    rw [intervalIntegral.integral_add, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    · exact (continuous_const.mul hGc).intervalIntegrable _ _
    · exact (continuous_const.mul (hD.norm.pow 2)).intervalIntegrable _ _
  have hfrequency (i : ℕ) (hi : i ∈ initialSegment N) :
      ‖frequency i‖ ≤ 2 * Real.pi * L := by
    have hi' : (i : ℝ) ≤ L := (Nat.cast_le.mpr (Finset.mem_Icc.mp hi).2).trans hNL
    simp only [frequency, norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs]
    simp only [abs_of_nonneg Real.pi_pos.le, abs_of_nonneg (Nat.cast_nonneg i : (0 : ℝ) ≤ i), abs_of_nonneg (show (0 : ℝ) ≤ 2 by norm_num)]
    exact mul_le_mul_of_nonneg_left hi' (mul_nonneg (by norm_num) Real.pi_pos.le)
  have henergy : (∑ i ∈ initialSegment N, ‖C i * frequency i‖ ^ 2) ≤
      (2 * Real.pi * L) ^ 2 * ∑ i ∈ initialSegment N, ‖C i‖ ^ 2 := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i hi
    rw [norm_mul, mul_pow, mul_comm ((2 * Real.pi * L) ^ 2)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hfrequency i hi) 2)
      (sq_nonneg _)
  rw [hHG] at hsum
  change (∑ i ∈ s, G (a i)) ≤ _
  refine hsum.trans ?_
  dsimp only [G, D, F]
  rw [integral_trigonometricSum_norm_sq, integral_trigonometricSum_norm_sq]
  refine (add_le_add_right (add_le_add_right
    (mul_le_mul_of_nonneg_left henergy (inv_nonneg.mpr hL.le)) _) _).trans ?_
  field_simp
  ring_nf
  exact le_rfl

private theorem fractions_cross_ne {p q b d : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hb : 0 < b) (hbp : b < p) (hpair : p ≠ q ∨ b ≠ d) : b * q ≠ d * p := by
  intro he
  by_cases hpq : p = q
  · subst q
    exact (hpair.resolve_left (not_not_intro rfl)) (mul_right_cancel₀ hp.ne_zero he)
  · have hdvd : p ∣ b * q := he ▸ dvd_mul_left p d
    rcases hp.dvd_mul.mp hdvd with h | h
    · exact (not_le_of_gt hbp) (Nat.le_of_dvd hb h)
    · exact hpq ((Nat.prime_dvd_prime_iff_eq hp hq).mp h)

private theorem fraction_gap {p q b d : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hb : 0 < b) (hbp : b < p)
    (hpair : p ≠ q ∨ b ≠ d) (P : ℝ) (hpP : (p : ℝ) ≤ 2 * P)
    (hqP : (q : ℝ) ≤ 2 * P) :
    (4 * P ^ 2)⁻¹ ≤ |(b : ℝ) / p - (d : ℝ) / q| := by
  have hp₀ : 0 < (p : ℝ) := by exact_mod_cast hp.pos
  have hq₀ : 0 < (q : ℝ) := by exact_mod_cast hq.pos
  have hP : 0 < P := by linarith
  have hne : (b : ℤ) * q - (d : ℤ) * p ≠ 0 := by
    apply sub_ne_zero.mpr
    exact_mod_cast fractions_cross_ne hp hq hb hbp hpair
  have hnum : 1 ≤ |(b : ℝ) * q - (d : ℝ) * p| := by
    exact_mod_cast Int.one_le_abs hne
  have he : (b : ℝ) / p - (d : ℝ) / q = ((b : ℝ) * q - (d : ℝ) * p) / (p * q) := by
    field_simp
  rw [he, abs_div, abs_of_pos (mul_pos hp₀ hq₀)]
  calc
    _ ≤ ((p : ℝ) * q)⁻¹ := by
      apply inv_anti₀ (mul_pos hp₀ hq₀)
      nlinarith [mul_le_mul hpP hqP hq₀.le (show 0 ≤ 2 * P by positivity)]
    _ ≤ _ := by
      rw [← one_div]
      exact div_le_div_of_nonneg_right hnum (mul_nonneg hp₀.le hq₀.le)

theorem averageVariance : averageVarianceStatement := by
  classical
  let A : ℝ := 2 + (2 * Real.pi) ^ 2
  refine ⟨16 * A, by dsimp [A]; positivity, ?_⟩
  intro P primes ν hP law N V C hV hN hC
  let L : ℝ := (N : ℝ) + 4 * P ^ 2
  let pairs := primes.sigma (fun p => initialSegment (p - 1))
  let a (u : Σ _ : ℕ, ℕ) : ℝ := (u.2 : ℝ) / (u.1 : ℝ)
  let E (p : ℕ) : ℝ := ∑ b ∈ initialSegment (p - 1),
    ‖trigonometricSum N C ((b : ℝ) / p)‖ ^ 2
  have hL : 0 < L := by dsimp [L]; positivity
  have hL' : (4 * P ^ 2)⁻¹ ≥ L⁻¹ :=
    inv_anti₀ (by positivity) (by dsimp [L]; linarith [Nat.cast_nonneg (α := ℝ) N])
  have hb (u : Σ _ : ℕ, ℕ) (hu : u ∈ pairs) : 0 < u.2 ∧ u.2 < u.1 := by
    have h := Finset.mem_sigma.mp hu
    have hh := Finset.mem_Icc.mp h.2
    have hp := (law.2 _ h.1).1.pos
    omega
  have ha (u : Σ _ : ℕ, ℕ) (hu : u ∈ pairs) : 0 ≤ a u ∧ a u + L⁻¹ ≤ 1 := by
    have hp := (law.2 _ (Finset.mem_sigma.mp hu).1)
    have hp₀ : 0 < (u.1 : ℝ) := by exact_mod_cast hp.1.pos
    have hbu : (u.2 : ℝ) + 1 ≤ (u.1 : ℝ) := by exact_mod_cast (hb u hu).2
    refine ⟨by dsimp [a]; positivity, ?_⟩
    have hinv : L⁻¹ ≤ (u.1 : ℝ)⁻¹ := hL'.trans (inv_anti₀ hp₀ (by nlinarith))
    calc
      _ ≤ a u + (u.1 : ℝ)⁻¹ := add_le_add le_rfl hinv
      _ ≤ _ := by
        dsimp [a]
        rw [← one_div, ← add_div, div_le_iff₀ hp₀, one_mul]
        exact hbu
  have hs (u) (hu : u ∈ pairs) (v) (hv : v ∈ pairs) (hne : u ≠ v) :
      L⁻¹ ≤ |a u - a v| := by
    have hpu := law.2 _ (Finset.mem_sigma.mp hu).1
    have hpv := law.2 _ (Finset.mem_sigma.mp hv).1
    refine hL'.trans (fraction_gap hpu.1 hpv.1 (hb u hu).1 (hb u hu).2 ?_ P hpu.2.2.1 hpv.2.2.1)
    rcases u with ⟨p, b⟩
    rcases v with ⟨q, d⟩
    by_cases hpq : p = q
    · subst q
      exact Or.inr (fun he => hne (congrArg (fun k => (⟨p,k⟩ : Σ _ : ℕ, ℕ)) he))
    · exact Or.inl hpq
  have hNL : (N : ℝ) ≤ L := by dsimp [L]; linarith [sq_nonneg P]
  have hsieve := additive_large_sieve pairs a N C L hL hNL ha hs
  have hsum : (∑ p ∈ primes, E p) ≤ A * L * ∑ i ∈ initialSegment N, ‖C i‖ ^ 2 := by
    simpa only [pairs, Finset.sum_sigma, E, a, A] using hsieve
  have hn : (∑ i ∈ initialSegment N, ‖C i‖ ^ 2) ≤ (N : ℝ) := by
    calc
      _ ≤ ∑ _ ∈ initialSegment N, (1 : ℝ) := Finset.sum_le_sum fun i hi => by
        simpa using pow_le_pow_left₀ (norm_nonneg _) (hC i hi) 2
      _ = _ := by simp [initialSegment, Nat.card_Icc]
  have hVp : 0 < V := by linarith
  have hm : 0 < (primes.card : ℝ) := by
    by_contra! h
    have hc : primes.card = 0 := by exact Nat.eq_zero_of_le_zero (by exact_mod_cast h)
    have he := Finset.card_eq_zero.mp hc
    simpa [he] using law.1.2
  have hvform (p : primes) : @RestrictionVarianceSpec.restrictionVariance p.val
      ⟨(law.2 p.val p.property).1.ne_zero⟩ N V C = E p.val / V ^ 2 := by
    let : NeZero p.val := ⟨(law.2 p.val p.property).1.ne_zero⟩
    rw [restrictionVariance p.val N V C]
    congr 1
    unfold E trigonometricSum
    apply Finset.sum_congr rfl
    intro b _
    have he (i : ℕ) : (b : ℝ) * (i : ℝ) / (p.val : ℝ) =
        (i : ℝ) * ((b : ℝ) / (p.val : ℝ)) := by ring
    simp_rw [he]
  have hLle : L ≤ 4 * (V + P ^ 2) := by dsimp [L]; linarith
  have hNV : (N : ℝ) ≤ 2 * V := by linarith
  calc
    _ ≤ ∑ p ∈ primes.attach, (2 / (primes.card : ℝ)) * (E p.val / V ^ 2) := by
      apply Finset.sum_le_sum
      intro p _
      rw [hvform]
      exact mul_le_mul_of_nonneg_right (law.2 p.val p.property).2.2.2.2
        (div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _))
    _ = (2 / (primes.card : ℝ)) * ((∑ p ∈ primes, E p) / V ^ 2) := by
      rw [← Finset.mul_sum, ← Finset.sum_div, Finset.sum_attach]
    _ ≤ (2 / (primes.card : ℝ)) * (A * L * (N : ℝ) / V ^ 2) := by
      gcongr
      exact hsum.trans (mul_le_mul_of_nonneg_left hn (by dsimp [A]; positivity))
    _ ≤ (2 / (primes.card : ℝ)) * (A * (4 * (V + P ^ 2)) * (2 * V) / V ^ 2) := by
      gcongr
    _ = _ := by field_simp; ring

/-- The finite-scale upper bound in the form used at a change of scale.
At levels `j ≥ 1`, the lower length bound `c * h * P^j` yields the
hypothesis with `P`, since `P ≥ 1`. -/
theorem variance_scale_comparison {P M V h c Q : ℝ} (hP : 0 < P) (hM : 0 < M)
    (hh : 0 < h) (hc : 0 < c) (hV : c * h * P ≤ V) (hQ : P / M ≤ Q) :
    (V + P ^ 2) / (M * V) ≤ Q / P + Q / (c * h) := by
  have hVp : 0 < V := (mul_pos (mul_pos hc hh) hP).trans_le hV
  have hch : 0 < c * h := mul_pos hc hh
  have hpv : P / V ≤ 1 / (c * h) := by
    rw [div_le_div_iff₀ hVp hch, one_mul]
    simpa [mul_comm P] using hV
  have hq : 0 ≤ Q := (div_pos hP hM).le.trans hQ
  calc
    _ = (P / M) / P + (P / M) * (P / V) := by field_simp
    _ ≤ Q / P + Q * (1 / (c * h)) := add_le_add
      (div_le_div_of_nonneg_right hQ hP.le)
      (mul_le_mul hQ hpv (div_pos hP hVp).le hq)
    _ = _ := by ring

/-- The variance and individual deviation bounds for the paper's integer sample
of a half-open interval. The lower length comparison is used at level `j ≥ 1`
once `c * h ≥ 1`. -/
theorem interval_variance_and_deviation :
    ∃ K : ℝ, 0 < K ∧
      ∀ (P : ℝ) (primes : Finset ℕ) (ν : ℕ → ℝ)
        (law : QuantSpec.PrimeBandLaw P primes ν) (I : ShortInterval) (C : ℕ → ℂ)
        (h c Q : ℝ) (j : ℕ),
        1 ≤ P → 0 < h → 0 < c → 1 ≤ c * h → 1 ≤ j →
        c * (h * P ^ j) ≤ I.length → P / (primes.card : ℝ) ≤ Q →
        (∀ i ∈ initialSegment I.integers.card, ‖C i‖ ≤ 1) →
          (∑ p ∈ primes.attach, ν p.val * @RestrictionVarianceSpec.restrictionVariance p.val
            ⟨(law.2 p.val p.property).1.ne_zero⟩ I.integers.card I.length C) ≤
            K * (Q / P + Q / (c * h)) ∧
          ∀ (p : primes) (r : ZMod p.val),
            ‖restrictedMean p.val I.integers.card I.length C r -
              intervalMean I.integers.card I.length C‖ ≤ 6 := by
  obtain ⟨K, hK, hvariance⟩ := averageVariance
  refine ⟨K, hK, ?_⟩
  intro P primes ν law I C h c Q j hP hh hc hch hj hlen hQ hC
  have hPpow : P ≤ P ^ j := by
    simpa using pow_le_pow_right₀ hP hj
  have hlo : c * h * P ≤ I.length := by
    calc
      _ ≤ c * h * P ^ j := mul_le_mul_of_nonneg_left hPpow (mul_nonneg hc.le hh.le)
      _ = c * (h * P ^ j) := mul_assoc _ _ _
      _ ≤ _ := hlen
  have hPV : P ≤ I.length := calc
    P = 1 * P := (one_mul _).symm
    _ ≤ c * h * P := mul_le_mul_of_nonneg_right hch (zero_le_one.trans hP)
    _ ≤ _ := hlo
  have hV : 1 ≤ I.length := hP.trans hPV
  have hN := interval_card_le_length_add_one I (zero_le_one.trans hV)
  have hM : 0 < (primes.card : ℝ) := by
    by_contra! hzero
    have he : primes = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero (by exact_mod_cast hzero))
    simpa [he] using law.1.2
  constructor
  · have hvar := hvariance P primes ν hP law I.integers.card I.length C hV hN hC
    rw [mul_div_assoc] at hvar
    exact hvar.trans (mul_le_mul_of_nonneg_left
      (variance_scale_comparison (zero_lt_one.trans_le hP) hM hh hc hlo hQ) hK.le)
  · intro p r
    letI : NeZero p.val := ⟨(law.2 p.val p.property).1.ne_zero⟩
    exact deviation_le_six p.val I.integers.card I.length C (zero_lt_one.trans_le hV)
      (by linarith) (by linarith [(law.2 p.val p.property).2.2.1]) hC r

end
end LocalUniformity.RestrictionVariance
