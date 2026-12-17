import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.JointRows
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.ResidualRounding
import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.FourierTests
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

open Filter MeasureTheory
open scoped BigOperators Topology ENNReal

namespace ComplexShiftLimits.JointRows

noncomputable section

open ShiftSpec (Positive extend)
open ShiftLimits.ProcessSpec (Path ProcessLaw iid empiricalLaw shiftedRow uniformPrefix)
open ResidualRoundingSpec (distanceToOne)

private structure Residual (N : ℕ → Positive) (f : ℕ → Positive → ℂ) : Prop where
  mul : ∀ j, ShiftSpec.IsCompletelyMultiplicative (f j)
  bounded : ∀ j n, ‖f j n‖ ≤ 1
  prime : ∀ p : Positive, (p : ℕ).Prime → Tendsto (fun j => f j p) atTop (𝓝 1)
  distance : ∃ C : ℝ, ∀ j, distanceToOne (N j : ℕ) (f j) ≤ C

private theorem realDefect_mul {z w : ℂ} (hz : ‖z‖ ≤ 1) (hw : ‖w‖ ≤ 1) :
    1 - (z * w).re ≤ 2 * ((1 - z.re) + (1 - w.re)) := by
  have sq_bound (v : ℂ) (hv : ‖v‖ ≤ 1) : ‖1 - v‖ ^ 2 ≤ 2 * (1 - v.re) := by
    have hn : ‖v‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg v]
    rw [Complex.sq_norm] at hn ⊢
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.one_re, Complex.one_im] at hn ⊢
    nlinarith
  have herr : -((1 - z) * (1 - w)).re ≤ ‖1 - z‖ * ‖1 - w‖ := by
    rw [← norm_mul]
    exact (neg_le_abs _).trans (Complex.abs_re_le_norm _)
  have hre : ((1 - z) * (1 - w)).re = 1 - z.re - w.re + (z * w).re := by
    simp only [Complex.mul_re, Complex.sub_re, Complex.sub_im,
      Complex.one_re, Complex.one_im]
    ring
  rw [hre] at herr
  nlinarith [sq_bound z hz, sq_bound w hw, sq_nonneg (‖1 - z‖ - ‖1 - w‖)]

private theorem Residual.one (N : ℕ → Positive) : Residual N (fun _ _ => 1) :=
  ⟨by intro j m n; simp, by simp, fun _ _ => tendsto_const_nhds,
    ⟨0, by intro j; simp [distanceToOne]⟩⟩

private theorem Residual.prodTwo {N : ℕ → Positive} {f g : ℕ → Positive → ℂ}
    (hf : Residual N f) (hg : Residual N g) :
    Residual N (fun j n => f j n * g j n) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro j m n
    dsimp only
    rw [hf.mul j m n, hg.mul j m n]
    ac_rfl
  · intro j n
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_left (hg.bounded j n) (norm_nonneg _)).trans
      (by simpa using hf.bounded j n)
  · intro p hp
    simpa using (hf.prime p hp).mul (hg.prime p hp)
  · obtain ⟨A, hA⟩ := hf.distance
    obtain ⟨B, hB⟩ := hg.distance
    refine ⟨2 * (A + B), fun j => ?_⟩
    calc
      _ ≤ 2 * (distanceToOne (N j : ℕ) (f j) + distanceToOne (N j : ℕ) (g j)) := by
        unfold distanceToOne
        rw [← Finset.sum_add_distrib, Finset.mul_sum]
        apply Finset.sum_le_sum
        intro p hp
        rw [← add_div, ← mul_div_assoc]
        exact div_le_div_of_nonneg_right
          (realDefect_mul (hf.bounded _ _) (hg.bounded _ _)) (Nat.cast_nonneg _)
      _ ≤ _ := by linarith [hA j, hB j]

private theorem Residual.conj {N : ℕ → Positive} {f : ℕ → Positive → ℂ}
    (hf : Residual N f) : Residual N (fun j n => star (f j n)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro j m n
    dsimp only
    rw [hf.mul j m n, star_mul, mul_comm]
  · simpa using hf.bounded
  · intro p hp
    simpa [Function.comp_def] using (continuous_star.tendsto (1 : ℂ)).comp (hf.prime p hp)
  · obtain ⟨C, hC⟩ := hf.distance
    refine ⟨C, fun j => ?_⟩
    refine le_trans (le_of_eq ?_) (hC j)
    unfold distanceToOne
    exact Finset.sum_congr rfl fun p _ => by
      dsimp only
      rw [show ∀ z : ℂ, (star z).re = z.re from Complex.conj_re]

private theorem Residual.pow {N : ℕ → Positive} {f : ℕ → Positive → ℂ}
    (hf : Residual N f) (a : ℕ) : Residual N (fun j n => f j n ^ a) := by
  induction a with
  | zero => simpa using Residual.one N
  | succ a ih => simpa only [pow_succ] using ih.prodTwo hf

private theorem Residual.prod {ι : Type*} {N : ℕ → Positive}
    (s : Finset ι) (f : ι → ℕ → Positive → ℂ) (hf : ∀ i ∈ s, Residual N (f i)) :
    Residual N (fun j n => ∏ i ∈ s, f i j n) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Residual.one N
  | insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    exact (hf i (Finset.mem_insert_self _ _)).prodTwo
      (ih fun a ha => hf a (Finset.mem_insert_of_mem ha))

private theorem integral_uniformPrefix_complex (N : Positive) (f : ℕ → ℂ) :
    (∫ n, f n ∂(uniformPrefix N : Measure ℕ)) =
      (∑ n ∈ Finset.Icc 1 (N : ℕ), f n) / ((N : ℕ) : ℂ) := by
  let s := Finset.Icc 1 (N : ℕ)
  have hs : (s : Set ℕ) = Set.Icc 1 (N : ℕ) := by simp [s]
  have hcard : s.card = (N : ℕ) := by simp [s]
  have hf : IntegrableOn f (s : Set ℕ) Measure.count := by
    refine Measure.integrableOn_of_bounded (by simp)
      (measurable_of_countable f).aestronglyMeasurable (M := ∑ i ∈ s, ‖f i‖) ?_
    rw [ae_restrict_iff' s.measurableSet]
    exact Eventually.of_forall fun i hi =>
      Finset.single_le_sum (fun j _ => norm_nonneg (f j)) hi
  change (∫ n, f n ∂ProbabilityTheory.uniformOn (Set.Icc 1 (N : ℕ))) = _
  rw [← hs, ProbabilityTheory.uniformOn, ProbabilityTheory.cond, integral_smul_measure,
    setIntegral_finset s hf, Measure.count_apply_finset, hcard]
  simp [measureReal_def, Complex.real_smul, div_eq_inv_mul, s]

private abbrev Exponents (k : ℕ) := Fin k → ℕ × ℕ

private def siteMonomial {k : ℕ} {E : Type*} [TopologicalSpace E]
    (v : Fin k → C(E, ℂ)) (a : Exponents k) : C(E, ℂ) :=
  ∏ i, (v i) ^ (a i).1 * star (v i) ^ (a i).2

private theorem siteMonomial_apply {k : ℕ} {E : Type*} [TopologicalSpace E]
    (v : Fin k → C(E, ℂ)) (a : Exponents k) (x : E) :
    siteMonomial v a x = ∏ i, v i x ^ (a i).1 * star (v i x) ^ (a i).2 := by
  simp [siteMonomial]

private def pathMonomial {k : ℕ} {E : Type*} [TopologicalSpace E]
    (v : Fin k → C(E, ℂ)) (a : ℤ →₀ Exponents k) : C(Path E, ℂ) :=
  a.prod fun h b => (siteMonomial v b).comp ⟨fun x => x h, continuous_apply h⟩

private theorem pathMonomial_apply {k : ℕ} {E : Type*} [TopologicalSpace E]
    (v : Fin k → C(E, ℂ)) (a : ℤ →₀ Exponents k) (x : Path E) :
    pathMonomial v a x = ∏ h ∈ a.support, siteMonomial v (a h) (x h) := by
  simp [pathMonomial, Finsupp.prod]

private theorem siteMonomial_zero {k : ℕ} {E : Type*} [TopologicalSpace E]
    (v : Fin k → C(E, ℂ)) : siteMonomial v 0 = 1 := by simp [siteMonomial]

private theorem siteMonomial_add {k : ℕ} {E : Type*} [TopologicalSpace E]
    (v : Fin k → C(E, ℂ)) (a b : Exponents k) :
    siteMonomial v (a + b) = siteMonomial v a * siteMonomial v b := by
  ext x
  simp only [siteMonomial_apply, Pi.add_apply, Prod.fst_add, Prod.snd_add, pow_add,
    ContinuousMap.mul_apply, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => by ac_rfl

private theorem pathMonomial_add {k : ℕ} {E : Type*} [TopologicalSpace E]
    (v : Fin k → C(E, ℂ)) (a b : ℤ →₀ Exponents k) :
    pathMonomial v (a + b) = pathMonomial v a * pathMonomial v b := by
  unfold pathMonomial
  apply Finsupp.prod_add_index'
  · intro h
    simp [siteMonomial_zero]
  · intro h a b
    ext x
    simp [siteMonomial_add]

private def swapExponents {k : ℕ} : Exponents k →+ Exponents k where
  toFun a i := ((a i).2, (a i).1)
  map_zero' := rfl
  map_add' _ _ := rfl

private theorem pathMonomial_star {k : ℕ} {E : Type*} [TopologicalSpace E]
    (v : Fin k → C(E, ℂ)) (a : ℤ →₀ Exponents k) :
    star (pathMonomial v a) =
      pathMonomial v (a.mapRange swapExponents swapExponents.map_zero) := by
  classical
  ext x
  change star (pathMonomial v a x) = _
  simp only [pathMonomial_apply, star_prod]
  have hs : (a.mapRange swapExponents swapExponents.map_zero).support = a.support := by
    ext h
    simp only [Finsupp.mem_support_iff, Finsupp.mapRange_apply]
    have hinj (b : Exponents k) : swapExponents (swapExponents b) = b := by
      funext i
      exact Prod.eta _
    apply not_congr
    constructor
    · intro hb
      have he := congrArg (fun b : Exponents k => swapExponents b) hb
      simpa only [hinj, map_zero] using he
    · intro hb
      simp [hb]
  rw [hs]
  apply Finset.prod_congr rfl
  intro h _
  simp only [siteMonomial_apply, star_prod, Finsupp.mapRange_apply]
  exact Finset.prod_congr rfl fun i _ => by
    simp [swapExponents, star_mul, star_pow]

private abbrev PathPolynomials {k : ℕ} {E : Type*} [TopologicalSpace E]
    (v : Fin k → C(E, ℂ)) : Submodule ℂ C(Path E, ℂ) :=
  Submodule.span ℂ (Set.range (pathMonomial v))

private theorem pathMonomial_mem {k : ℕ} {E : Type*} [TopologicalSpace E]
    (v : Fin k → C(E, ℂ)) (a : ℤ →₀ Exponents k) : pathMonomial v a ∈ PathPolynomials v :=
  Submodule.subset_span (Set.mem_range_self a)

private def pathPolynomialAlgebra {k : ℕ} {E : Type*} [TopologicalSpace E]
    (v : Fin k → C(E, ℂ)) : StarSubalgebra ℂ C(Path E, ℂ) where
  carrier := PathPolynomials v
  zero_mem' := (PathPolynomials v).zero_mem
  add_mem' := (PathPolynomials v).add_mem
  one_mem' := by simpa [pathMonomial] using pathMonomial_mem v 0
  algebraMap_mem' c := by
    rw [Algebra.algebraMap_eq_smul_one]
    exact (PathPolynomials v).smul_mem c (by simpa [pathMonomial] using pathMonomial_mem v 0)
  mul_mem' := by
    intro p q hp hq
    have hm := Submodule.mul_mem_mul hp hq
    change _ ∈ Submodule.span _ _ * Submodule.span _ _ at hm
    rw [Submodule.span_mul_span] at hm
    refine Submodule.span_le.mpr ?_ hm
    rintro _ ⟨_, ⟨a, rfl⟩, _, ⟨b, rfl⟩, rfl⟩
    change pathMonomial v a * pathMonomial v b ∈ PathPolynomials v
    rw [← pathMonomial_add]
    exact pathMonomial_mem v _
  star_mem' := by
    intro p hp
    change star p ∈ PathPolynomials v
    change p ∈ Submodule.span _ _ at hp
    induction hp using Submodule.span_induction with
    | mem p hp =>
      obtain ⟨a, rfl⟩ := hp
      rw [pathMonomial_star]
      exact pathMonomial_mem v _
    | zero => simp
    | add p q _ _ hp hq => simpa only [star_add] using (PathPolynomials v).add_mem hp hq
    | smul c p _ hp => simpa only [star_smul] using (PathPolynomials v).smul_mem (star c) hp

private theorem pathPolynomialAlgebra_separatesPoints {k : ℕ} {E : Type*}
    [TopologicalSpace E] (v : Fin k → C(E, ℂ))
    (hv : Function.Injective (fun x i => v i x)) : (pathPolynomialAlgebra v).SeparatesPoints := by
  classical
  intro x y hxy
  obtain ⟨h, hh⟩ : ∃ h, x h ≠ y h := Function.ne_iff.mp hxy
  obtain ⟨i, hi⟩ : ∃ i, v i (x h) ≠ v i (y h) :=
    Function.ne_iff.mp (fun heq => hh (hv heq))
  let a : Exponents k := fun j => if j = i then (1, 0) else 0
  let b := Finsupp.single h a
  have heval (z : Path E) : pathMonomial v b z = v i (z h) := by
    unfold pathMonomial b
    rw [Finsupp.prod_single_index (by simp [siteMonomial_zero])]
    rw [ContinuousMap.comp_apply, siteMonomial_apply]
    refine (Finset.prod_eq_single i (fun j _ hj => ?_) (by simp)).trans ?_
    · simp [a, hj]
    · simp [a]
  refine ⟨pathMonomial v b, ⟨_, pathMonomial_mem v _, rfl⟩, ?_⟩
  simpa only [heval] using hi

private theorem continuous_integral_test {X : Type*} [TopologicalSpace X] [T2Space X]
    [CompactSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    (μ : ProbabilityMeasure X) : Continuous (fun f : C(X, ℂ) => ∫ x, f x ∂(μ : Measure X)) := by
  apply LipschitzWith.continuous (K := 1)
  apply LipschitzWith.of_dist_le_mul
  intro f g
  have hf : Integrable f (μ : Measure X) :=
    f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)
  have hg : Integrable g (μ : Measure X) :=
    g.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace g)
  rw [dist_eq_norm, ← integral_sub hf hg, NNReal.coe_one, one_mul, dist_eq_norm]
  simpa [measureReal_def] using
    (norm_integral_le_of_norm_le_const (μ := (μ : Measure X))
      (Eventually.of_forall (fun x => ContinuousMap.norm_coe_le_norm (f - g) x)))

private theorem law_eq_of_pathMoments {k : ℕ} {E : Type*}
    [TopologicalSpace E] [T2Space E] [CompactSpace E] [PolishSpace E]
    [MeasurableSpace E] [BorelSpace E] (v : Fin k → C(E, ℂ))
    (hv : Function.Injective (fun x i => v i x)) (μ ν : ProcessLaw E)
    (heq : ∀ a, (∫ x, pathMonomial v a x ∂(μ : Measure (Path E))) =
      ∫ x, pathMonomial v a x ∂(ν : Measure (Path E))) : μ = ν := by
  have hclosed : IsClosed {f : C(Path E, ℂ) |
      (∫ x, f x ∂(μ : Measure (Path E))) = ∫ x, f x ∂(ν : Measure (Path E))} :=
    isClosed_eq (continuous_integral_test μ) (continuous_integral_test ν)
  have hspan (f : C(Path E, ℂ)) (hf : f ∈ PathPolynomials v) :
      (∫ x, f x ∂(μ : Measure (Path E))) = ∫ x, f x ∂(ν : Measure (Path E)) := by
    have hintegrable (f : C(Path E, ℂ)) (ρ : ProcessLaw E) :
        Integrable f (ρ : Measure (Path E)) :=
      f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)
    induction hf using Submodule.span_induction with
    | mem f hf => obtain ⟨a, rfl⟩ := hf; exact heq a
    | zero => simp
    | add f g _ _ hf hg =>
      simp only [ContinuousMap.add_apply, integral_add (hintegrable f _) (hintegrable g _), hf, hg]
    | smul c f _ hf => simp only [ContinuousMap.smul_apply, integral_smul, hf]
  have hdense := ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints _
    (pathPolynomialAlgebra_separatesPoints v hv)
  have hall (f : C(Path E, ℂ)) : (∫ x, f x ∂(μ : Measure (Path E))) =
      ∫ x, f x ∂(ν : Measure (Path E)) := by
    have ht : f ∈ (pathPolynomialAlgebra v).topologicalClosure := by rw [hdense]; trivial
    exact closure_minimal (fun g hg => hspan g hg) hclosed ht
  apply ProbabilityMeasure.toMeasure_injective
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  have hf := hall (⟨fun x => (f x : ℂ), Complex.continuous_ofReal.comp f.continuous⟩ :
    C(Path E, ℂ))
  exact Complex.ofReal_injective (by simpa only [ContinuousMap.coe_mk, integral_complex_ofReal] using hf)

private theorem iid_pathMoment {k : ℕ} {E : Type*} [TopologicalSpace E] [SecondCountableTopology E]
    [MeasurableSpace E] [BorelSpace E] (v : Fin k → C(E, ℂ))
    (ν : ProbabilityMeasure E) (a : ℤ →₀ Exponents k) :
    (∫ x, pathMonomial v a x ∂(iid ν : Measure (Path E))) =
      ∏ h : a.support, ∫ x, siteMonomial v (a h) x ∂(ν : Measure E) := by
  let H := a.support
  let F (x : H → E) := ∏ h : H, siteMonomial v (a h) (x h)
  have hF : Continuous F :=
    continuous_finsetProd _ fun h _ => (siteMonomial v (a h)).continuous.comp (continuous_apply h)
  have he (x : Path E) : pathMonomial v a x = F (H.restrict x) := by
    rw [pathMonomial_apply, ← Finset.prod_coe_sort]
    rfl
  simp_rw [he]
  rw [← integral_map (Finset.measurable_restrict H).aemeasurable hF.aestronglyMeasurable]
  change (∫ x, F x ∂((Measure.infinitePi fun _ : ℤ => (ν : Measure E)).map H.restrict)) = _
  rw [Measure.infinitePi_map_restrict]
  exact integral_fintype_prod_eq_prod _

private theorem integral_empirical_complex {E : Type*} [TopologicalSpace E] [SecondCountableTopology E]
    [MeasurableSpace E] [BorelSpace E] (row : Path E) (N : Positive) (g : C(Path E, ℂ)) :
    (∫ x, g x ∂(empiricalLaw row N : Measure (Path E))) =
      (∑ n ∈ Finset.Icc 1 (N : ℕ), g (shiftedRow row n)) / ((N : ℕ) : ℂ) := by
  change (∫ x, g x ∂((uniformPrefix N : Measure ℕ).map (shiftedRow row))) = _
  rw [integral_map (measurable_of_countable _).aemeasurable g.continuous.aestronglyMeasurable]
  exact integral_uniformPrefix_complex N _

private theorem integral_site_marginal {E : Type*} [TopologicalSpace E]
    [MeasurableSpace E] [BorelSpace E] (μ : ProcessLaw E) (g : C(E, ℂ)) :
    (∫ x, g x ∂(μ.map (fun x => x (0 : ℤ)) : Measure E)) =
      ∫ x, g (x 0) ∂(μ : Measure (Path E)) :=
  integral_map (measurable_pi_apply (0 : ℤ)).aemeasurable g.continuous.aestronglyMeasurable

private theorem compact_independence {k : ℕ} {E : Type*}
    [TopologicalSpace E] [T2Space E] [CompactSpace E] [PolishSpace E]
    [MeasurableSpace E] [BorelSpace E] (v : Fin k → C(E, ℂ))
    (hv : Function.Injective (fun x i => v i x))
    (N : ℕ → Positive) (rows : ℕ → Path E) (μ : ProcessLaw E)
    (f : ℕ → Fin k → Positive → ℂ) (hf : ∀ i, Residual N (fun j => f j i))
    (hrows : ∀ j h i, v i (rows j h) = extend (f j i) h)
    (hN : Tendsto (fun j => (N j : ℕ)) atTop atTop)
    (hweak : Tendsto (fun j => empiricalLaw (rows j) (N j)) atTop (𝓝 μ)) :
    μ = iid (μ.map (fun x => x (0 : ℤ))) := by
  classical
  let ν := μ.map (fun x => x (0 : ℤ))
  apply law_eq_of_pathMoments v hv
  intro a
  rw [iid_pathMoment]
  let H := a.support
  let g (h : H) := siteMonomial v (a h)
  let r (h : H) (j : ℕ) (n : Positive) :=
    ∏ i, f j i n ^ (a h i).1 * star (f j i n) ^ (a h i).2
  have hr (h : H) : Residual N (r h) :=
    Residual.prod Finset.univ _ fun i _ =>
      ((hf i).pow (a h i).1).prodTwo ((hf i).conj.pow (a h i).2)
  have hin (h : H) (j : ℕ) (l : ℤ) : g h (rows j l) = extend (r h j) l := by
    simp only [g, siteMonomial_apply, hrows]
    by_cases hl : 0 < l <;> simp [ShiftSpec.extend, hl, r]
  let e := (Fintype.equivFin H).symm
  have hfac := (show ResidualRoundingSpec.factorizationStatement from ResidualRounding.factorization)
    N (fun j i => r (e i) j) (fun i => (e i : ℤ)) hN
    (Subtype.val_injective.comp e.injective) (fun j i => (hr (e i)).mul j)
    (fun j i => (hr (e i)).bounded j) (fun i => (hr (e i)).prime)
    (fun i => (hr (e i)).distance)
  let A (j : ℕ) := ∫ x, pathMonomial v a x ∂(empiricalLaw (rows j) (N j) : Measure (Path E))
  let B (h : H) (j : ℕ) := ∫ x, g h (x 0) ∂(empiricalLaw (rows j) (N j) : Measure (Path E))
  have hAB : Tendsto (fun j => A j - ∏ h, B h j) atTop (𝓝 0) := by
    convert hfac using 1
    funext j
    congr 1
    · dsimp only [A]
      rw [integral_empirical_complex]
      congr 1
      apply Finset.sum_congr rfl
      intro n _
      rw [pathMonomial_apply, ← Finset.prod_coe_sort, ← e.prod_comp]
      exact Finset.prod_congr rfl fun i _ => hin (e i) j _
    · rw [← e.prod_comp]
      apply Finset.prod_congr rfl
      intro i _
      change (∫ x, (g (e i)).comp ⟨fun x : Path E => x 0, continuous_apply 0⟩ x
        ∂(empiricalLaw (rows j) (N j) : Measure (Path E))) = _
      rw [integral_empirical_complex]
      congr 1
      exact Finset.sum_congr rfl fun n _ => by simpa [shiftedRow] using hin (e i) j (n : ℤ)
  have hA := (ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).mp hweak
    (BoundedContinuousFunction.mkOfCompact (pathMonomial v a))
  have hB (h : H) : Tendsto (B h) atTop
      (𝓝 (∫ x, g h x ∂(ν : Measure E))) := by
    rw [integral_site_marginal]
    exact (ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).mp hweak
      (BoundedContinuousFunction.mkOfCompact
        ((g h).comp ⟨fun x : Path E => x 0, continuous_apply 0⟩))
  exact sub_eq_zero.mp (tendsto_nhds_unique
    (hA.sub (tendsto_finsetProd Finset.univ fun h _ => hB h)) hAB)

private theorem map_empirical {E F : Type*} [MeasurableSpace E] [MeasurableSpace F]
    (v : E → F) (hv : Measurable v) (row : Path E) (N : Positive) :
    (empiricalLaw row N).map (fun (x : Path E) h => v (x h)) =
      empiricalLaw (fun h => v (row h)) N := by
  apply ProbabilityMeasure.toMeasure_injective
  change ((uniformPrefix N : Measure ℕ).map (shiftedRow row)).map
    (fun (x : Path E) h => v (x h)) =
      (uniformPrefix N : Measure ℕ).map (shiftedRow fun h => v (row h))
  exact Measure.map_map (Measurable.of_eval fun h => hv.comp (measurable_pi_apply h))
    (measurable_of_countable _)

private theorem map_iid {E F : Type*} [MeasurableSpace E] [MeasurableSpace F]
    (v : E → F) (hv : Measurable v) (ν : ProbabilityMeasure E) :
    (iid ν).map (fun (x : Path E) h => v (x h)) = iid (ν.map v) :=
  ProbabilityMeasure.toMeasure_injective
    (Measure.infinitePi_map_pi (fun _ : ℤ => (ν : Measure E)) fun _ => hv)

/-- Ordinary limits of disk-valued residual vectors are iid over the sites,
with the actual joint single-site marginal. -/
theorem independence : JointRowsSpec.independenceStatement := by
  classical
  intro k N r μ hm hb hp hd hlim
  let D := FourierTestsSpec.UnitDisc
  let : CompactSpace D := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let : PolishSpace D := (Metric.isClosed_closedBall : IsClosed (Metric.closedBall (0 : ℂ) 1)).polishSpace
  let v (i : Fin k) : C((Fin k → D), ℂ) :=
    ⟨fun x => (x i : ℂ), continuous_subtype_val.comp (continuous_apply i)⟩
  have hv : Function.Injective (fun x i => v i x) := by
    intro x y h
    funext i
    exact Subtype.ext (congrFun h i)
  have hb' (j : ℕ) (h : ℤ) (i : Fin k) : ‖extend (r j i) h‖ ≤ 1 := by
    by_cases hh : 0 < h
    · simpa [ShiftSpec.extend, hh] using hb j i ⟨h.toNat, by omega⟩
    · simp [ShiftSpec.extend, hh]
  let rows (j : ℕ) (h : ℤ) (i : Fin k) : D :=
    ⟨extend (r j i) h, mem_closedBall_zero_iff.mpr (hb' j h i)⟩
  let V (x : Fin k → D) (i : Fin k) := v i x
  let P (x : Path (Fin k → D)) (h : ℤ) := V (x h)
  have hV : Continuous V := continuous_pi fun i => (v i).continuous
  have hP : Continuous P := continuous_pi fun h => hV.comp (continuous_apply h)
  have hPi : Function.Injective P := fun x y he => funext fun h => hv (congrFun he h)
  let push (ρ : ProcessLaw (Fin k → D)) := ρ.map P
  have hpush : Continuous push := ProbabilityMeasure.continuous_map hP
  have hpushi : Function.Injective push := by
    intro ρ σ he
    apply ProbabilityMeasure.toMeasure_injective
    exact (hP.isClosedEmbedding hPi).measurableEmbedding.map_injective
      (congrArg ProbabilityMeasure.toMeasure he)
  have hclosed := hpush.isClosedEmbedding hpushi
  have hemp (j : ℕ) :
      push (empiricalLaw (rows j) (N j)) = empiricalLaw (ShiftSpec.jointRow (r j)) (N j) :=
    map_empirical V hV.measurable (rows j) (N j)
  have hweak : Tendsto (fun j => push (empiricalLaw (rows j) (N j))) atTop (𝓝 μ) := by
    have hw := hlim.2
    change Tendsto (fun j => empiricalLaw (ShiftSpec.jointRow (r j)) (N j)) atTop (𝓝 μ) at hw
    simpa only [hemp] using hw
  have hmem : μ ∈ Set.range push := hclosed.isClosed_range.mem_of_tendsto hweak
    (Eventually.of_forall fun j => Set.mem_range_self (empiricalLaw (rows j) (N j)))
  obtain ⟨ρ, rfl⟩ := hmem
  have hρ := hclosed.tendsto_nhds_iff.mpr hweak
  have hiid := compact_independence v hv N rows ρ r (fun i => ⟨fun j => hm j i,
    fun j => hb j i, hp i, hd i⟩) (fun _ _ _ => rfl) hlim.1 hρ
  have hsite : (push ρ).map (fun x => x (0 : ℤ)) =
      (ρ.map (fun x => x (0 : ℤ))).map V := by
    apply ProbabilityMeasure.toMeasure_injective
    change ((ρ : Measure (Path (Fin k → D))).map P).map (fun x => x (0 : ℤ)) = _
    rw [Measure.map_map (measurable_pi_apply 0) hP.measurable,
      ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_map,
      Measure.map_map hV.measurable (measurable_pi_apply 0)]
    rfl
  rw [hsite]
  change ρ.map P = _
  nth_rw 1 [hiid]
  exact map_iid V hV.measurable _

/-- Circle-valued residual vectors have the same independence conclusion on
the torus path space itself. -/
theorem circleIndependence : JointRowsSpec.circleIndependenceStatement := by
  intro k N r μ hm hp hd hlim
  let : CompactSpace Circle := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : ℂ) 1)
  let : PolishSpace Circle :=
    (Metric.isClosed_sphere : IsClosed (Metric.sphere (0 : ℂ) 1)).polishSpace
  let v (i : Fin k) : C((Fin k → Circle), ℂ) :=
    ⟨fun x => (x i : ℂ), continuous_subtype_val.comp (continuous_apply i)⟩
  have hv : Function.Injective (fun x i => v i x) := by
    intro x y h
    funext i
    exact Circle.coe_injective (congrFun h i)
  let f (j : ℕ) (i : Fin k) (n : Positive) := (r j i n : ℂ)
  have hf (i : Fin k) : Residual N (fun j => f j i) := by
    refine ⟨?_, by simp [f], ?_, hd i⟩
    · intro j m n
      simp [f, hm j i m n]
    · intro p hprime
      have hc : Continuous (fun z : Circle => (z : ℂ)) := continuous_subtype_val
      simpa [f, Function.comp_def] using (hc.tendsto 1).comp (hp i p hprime)
  apply compact_independence v hv N (fun j => ShiftSpec.jointRow (r j)) μ f hf
    (fun j h i => ?_) hlim.1 hlim.2
  change ((extend (r j i) h : Circle) : ℂ) = _
  by_cases hh : 0 < h <;> simp [ShiftSpec.extend, hh, f]

end
end ComplexShiftLimits.JointRows
