import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.ShiftSymbol
import Mathlib.Algebra.MvPolynomial.Funext

noncomputable section
open Real MeasureTheory MvPolynomial
open scoped FourierTransform LineDeriv ComplexConjugate SchwartzMap ENNReal
namespace FourVolumes.EQ01.ShiftSymbol
open FourVolumes.EQ01.Spatial.Spec Spec
variable {n : ℕ}

theorem dirac : diracType := fun _ => TemperedDistribution.fourier_delta_zero

theorem derivative : derivativeType := by
  intro n T v
  have hg : (fun ζ : Space n => (inner ℝ ζ v : ℂ)).HasTemperateGrowth := by fun_prop
  have e : (fun ζ : Space n => Complex.I * (inner ℝ ((2 * π) • ζ) v : ℂ)) =
      (2 * (π : ℂ) * Complex.I) • (fun ζ => (inner ℝ ζ v : ℂ)) := by
    funext ζ
    simp only [Pi.smul_apply, smul_eq_mul, real_inner_smul_left]
    push_cast
    ring
  rw [TemperedDistribution.fourier_lineDerivOp_eq, e,
    TemperedDistribution.smulLeftCLM_smul hg]
  rfl

private theorem scale_top (P : Poly n) (x : Space n) (c : ℝ) :
    eval (fun j => ((c • x) j : ℂ)) (homogeneousComponent P.totalDegree P) =
      (c : ℂ)^P.totalDegree * eval (fun j => (x j : ℂ)) (homogeneousComponent P.totalDegree P) := by
  rw [homogeneousComponent_apply, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have he := (Finset.mem_filter.mp hd).2
  rw [eval_monomial, eval_monomial]
  simp only [PiLp.smul_apply, smul_eq_mul, Complex.ofReal_mul, mul_pow,
    Finsupp.prod, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  change d.support.sum d = P.totalDegree at he
  rw [he]
  ring

theorem direction : directionType := by
  intro n P hp
  let H := homogeneousComponent P.totalDegree P
  have hn : H ≠ 0 := by
    intro h
    have hs : P.support.Nonempty := by
      by_contra! h'
      simp [totalDegree, h'] at hp
    obtain ⟨d, hd, he⟩ := Finset.exists_mem_eq_sup P.support hs
      (fun d => d.sum fun _ e => e)
    have he' : d.degree = P.totalDegree := he.symm
    have hc := congrArg (fun R : Poly n => R.coeff d) h
    simp [H, coeff_homogeneousComponent, he', (mem_support_iff.mp hd)] at hc
  obtain ⟨x, hx⟩ : ∃ x : Space n, eval (fun j => (x j : ℂ)) H ≠ 0 := by
    by_contra! h
    apply hn
    apply MvPolynomial.funext_set (fun _ => Set.range Complex.ofReal)
      (fun _ => Set.infinite_range_of_injective Complex.ofReal_injective)
    intro z hz
    choose y hy using (fun i => hz i (Set.mem_univ i) : ∀ i, ∃ r : ℝ, (r : ℂ) = z i)
    rw [map_zero, ← _root_.funext hy]
    exact h (WithLp.toLp 2 y)
  have h0 : x ≠ 0 := by
    intro e
    apply hx
    simpa [H, e, zero_pow hp.ne'] using scale_top P x 0
  refine ⟨‖x‖⁻¹ • x, norm_smul_inv_norm h0, ?_⟩
  rw [scale_top]
  exact mul_ne_zero (pow_ne_zero _ (by exact_mod_cast inv_ne_zero (norm_ne_zero_iff.mpr h0))) hx

open FourierTransform
private theorem word_test (a : ℂ) (η : Space n) (t : ℝ) (T : TD n) (l : List (Fin n))
    (φ : SchwartzMap (Space n) ℂ) :
    ∃ ψ : SchwartzMap (Space n) ℂ, 𝓕 (word a η t T l) φ = 𝓕 T ψ ∧
      ∀ ζ, ψ ζ = (l.map (argument a η t ((2 * π) • ζ))).prod * φ ζ := by
  induction l generalizing φ with
  | nil => exact ⟨φ, rfl, fun ζ => by simp⟩
  | cons j l ih =>
    let v : Space n := EuclideanSpace.single j 1
    let g := fun ζ : Space n => Complex.I * (inner ℝ ((2 * π) • ζ) v : ℂ)
    have hg : g.HasTemperateGrowth := by unfold g; fun_prop
    let χ := a • SchwartzMap.smulLeftCLM ℂ g φ + ((t : ℂ) * η j) • φ
    obtain ⟨ψ, hψ, he⟩ := ih χ
    refine ⟨ψ, ?_, fun ζ => ?_⟩
    · rw [← hψ, word, FourierTransform.fourier_add, FourierTransform.fourier_smul, FourierTransform.fourier_smul, derivative]
      simp [χ, g, v]
    · rw [he]
      simp only [χ, add_apply, smul_apply,
        SchwartzMap.smulLeftCLM_apply hg, smul_eq_mul, List.map_cons, List.prod_cons]
      simp [g, v, EuclideanSpace.inner_single_right, argument]
      ring

private theorem shifted_test (P : Poly n) (a : ℂ) (η : Space n) (t : ℝ) (T : TD n)
    (φ : SchwartzMap (Space n) ℂ) :
    ∃ ψ : SchwartzMap (Space n) ℂ, 𝓕 (shifted P a η t T) φ = 𝓕 T ψ ∧
      ∀ ζ, ψ ζ = eval (argument a η t ((2 * π) • ζ)) P * φ ζ := by
  simp only [shifted, eval_eq]
  classical
  induction P.support using Finset.induction_on with
  | empty => exact ⟨0, by simp, fun ζ => by simp⟩
  | @insert d s hd ih =>
    obtain ⟨ψ, hψ, he⟩ := ih
    obtain ⟨χ, hχ, hc⟩ := word_test a η t T (d.toMultiset.sort (· ≤ ·)) φ
    refine ⟨P.coeff d • χ + ψ, ?_, fun ζ => ?_⟩
    · rw [Finset.sum_insert hd, FourierTransform.fourier_add, FourierTransform.fourier_smul]
      simp only [add_apply, smul_apply, map_add, map_smul, hχ, hψ]
    · rw [add_apply, smul_apply, smul_eq_mul, he, hc,
        Finset.sum_insert hd, ← Multiset.prod_coe, ← Multiset.map_coe, Multiset.sort_eq,
        Finset.prod_multiset_map_count, Finsupp.toFinset_toMultiset]
      simp only [Finsupp.count_toMultiset]
      ring

theorem product (P : Poly n) (η : Space n) (t : ℝ) (ξ : Space n) :
    symbol P η t ξ * ratio P η t ξ =
      eval (argument (-1) η t ξ) (MvPolynomial.map (starRingEnd ℂ) P) := by
  have e : (starRingEnd ℂ) ∘ argument 1 η t ξ = argument (-1) η t ξ := by
    funext j
    simp [argument]
  rw [← e, ← MvPolynomial.map_eval]
  change _ = conj (symbol P η t ξ)
  unfold ratio
  by_cases h : symbol P η t ξ = 0
  · simp [h]
  · field_simp

theorem solution : solutionType := by
  intro n P η t
  have hc : Continuous (symbol P η t) := by
    unfold symbol
    simp only [eval_eq, argument]
    fun_prop
  have hm : Measurable (ratio P η t) :=
    (Complex.continuous_conj.comp hc).measurable.div hc.measurable
  have hb : ∀ ξ, ‖ratio P η t ξ‖ ≤ 1 := by
    intro ξ
    rw [ratio, norm_div, RCLike.norm_conj]
    by_cases h : symbol P η t ξ = 0
    · simp [h]
    · rw [div_self (norm_ne_zero_iff.mpr h)]
  refine ⟨hm, hb, product P η t, ?_⟩
  let b := fun ζ : Space n => ratio P η t ((2 * π) • ζ)
  have hl : MemLp b ∞ volume := memLp_top_of_bound
    (hm.comp (by fun_prop : Measurable (fun ζ : Space n => (2 * π) • ζ))).aestronglyMeasurable
    1 (Filter.Eventually.of_forall fun ζ => hb _)
  let B : TD n := MeasureTheory.Lp.toTemperedDistribution (hl.toLp b)
  have hB : ∀ φ : SchwartzMap (Space n) ℂ, B φ = ∫ ζ, φ ζ * b ζ := by
    intro φ
    unfold B
    rw [MeasureTheory.Lp.toTemperedDistribution_apply]
    apply integral_congr_ae
    filter_upwards [hl.coeFn_toLp] with ζ hζ
    rw [hζ, smul_eq_mul]
  refine ⟨B, hB, ?_⟩
  suffices h : 𝓕 (shifted P 1 η t (𝓕⁻ B)) =
      𝓕 (shifted (MvPolynomial.map (starRingEnd ℂ) P) (-1) η t
        (TemperedDistribution.delta 0)) by
    simpa only [FourierTransform.fourierInv_fourier_eq] using
      congrArg (fun S : TD n => 𝓕⁻ S) h
  ext φ
  obtain ⟨ψ, hψ, he⟩ := shifted_test P 1 η t (𝓕⁻ B) φ
  obtain ⟨χ, hχ, hf⟩ := shifted_test (MvPolynomial.map (starRingEnd ℂ) P) (-1) η t
    (TemperedDistribution.delta 0) φ
  rw [hψ, hχ, FourierTransform.fourier_fourierInv_eq, hB, dirac]
  change _ = ∫ ζ, χ ζ
  apply integral_congr_ae
  filter_upwards with ζ
  rw [he, hf, ← product]
  unfold b symbol
  ring

end FourVolumes.EQ01.ShiftSymbol
