import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.TaylorPaths
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.Background
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.Extract
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Algebra.Group.ForwardDiff
import Mathlib.MeasureTheory.Measure.Portmanteau
import Batteries.Tactic.OpenPrivate

open Filter MeasureTheory Set
open scoped Topology BigOperators ENNReal

namespace ArithmeticShiftLaws.TaylorPaths

noncomputable section

open private map_map from MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.Extract

abbrev taylorAngle := TaylorPathsSpec.taylorAngle
abbrev frequencyCoefficient := @TaylorPathsSpec.frequencyCoefficient
abbrev polynomialPath := TaylorPathsSpec.polynomialPath
abbrev multiplicativeDifference := TaylorPathsSpec.multiplicativeDifference

private theorem logRemainder (D : ℕ) {y : ℝ} (hy : |y| < 1) :
    |Real.log (1 + y) - ∑ k ∈ Finset.range D,
      (-1 : ℝ) ^ k * y ^ (k + 1) / ((k + 1 : ℕ) : ℝ)| ≤
      |y| ^ (D + 1) / (1 - |y|) := by
  have hb := Real.abs_log_sub_add_sum_range_le (x := -y) (by simpa using hy) D
  rw [abs_neg, sub_neg_eq_add] at hb
  have he (k : ℕ) :
      (-y) ^ (k + 1) / ((k + 1 : ℕ) : ℝ) =
        -((-1 : ℝ) ^ k * y ^ (k + 1) / ((k + 1 : ℕ) : ℝ)) := by
    rw [neg_pow, pow_succ (-1 : ℝ)]
    ring
  push_cast at he
  simp_rw [he, Finset.sum_neg_distrib] at hb
  simpa only [neg_add_eq_sub, Nat.cast_add, Nat.cast_one] using hb

private theorem taylorBound (D : ℕ) {δ M n t K : ℝ} (h : ℤ)
    (hδ : 0 < δ) (hM : 0 < M) (hn : δ ≤ n / M)
    (hh : 2 * |(h : ℝ)| ≤ δ * M) (hK : 0 ≤ K) (ht : |t| ≤ K * M ^ D) :
    0 < n + h ∧
      |t * Real.log (n + h) - taylorAngle D M t (n / M) h| ≤
        (2 * K * |(h : ℝ)| ^ (D + 1) / δ ^ (D + 1)) / M := by
  have hbulk : δ * M ≤ n := (le_div_iff₀ hM).mp hn
  have hnpos := (mul_pos hδ hM).trans_le hbulk
  have hy : |(h : ℝ) / n| ≤ 1 / 2 := by
    rw [abs_div, abs_of_pos hnpos, div_le_iff₀ hnpos]
    linarith [hh.trans hbulk]
  have hsum : 0 < 1 + (h : ℝ) / n := by linarith [(abs_le.mp hy).1]
  have heq : n + (h : ℝ) = n * (1 + (h : ℝ) / n) := by field_simp
  refine ⟨heq ▸ mul_pos hnpos hsum, ?_⟩
  have hlog : Real.log n = Real.log M + Real.log (n / M) := by
    rw [Real.log_div hnpos.ne' hM.ne']
    ring
  have he (k : ℕ) :
      (-1 : ℝ) ^ k * t * (h : ℝ) ^ (k + 1) /
          (((k + 1 : ℕ) : ℝ) * M ^ (k + 1) * (n / M) ^ (k + 1)) =
        t * ((-1 : ℝ) ^ k * ((h : ℝ) / n) ^ (k + 1) / ((k + 1 : ℕ) : ℝ)) := by
    rw [mul_assoc ((k + 1 : ℕ) : ℝ), ← mul_pow, mul_div_cancel₀ _ hM.ne', div_pow]
    have hk : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp
  change |t * Real.log (n + h) - TaylorPathsSpec.taylorAngle D M t (n / M) h| ≤ _
  unfold TaylorPathsSpec.taylorAngle
  simp_rw [he, ← Finset.mul_sum, ← mul_add t (Real.log M), ← hlog,
    heq, Real.log_mul hnpos.ne' hsum.ne', mul_add, add_sub_add_left_eq_sub, ← mul_sub, abs_mul]
  calc
    _ ≤ |t| * (|(h : ℝ) / n| ^ (D + 1) / (1 - |(h : ℝ) / n|)) :=
      mul_le_mul_of_nonneg_left (logRemainder D (hy.trans_lt (by norm_num))) (abs_nonneg _)
    _ ≤ (K * M ^ D) * (|(h : ℝ) / n| ^ (D + 1) * 2) := by
      refine mul_le_mul ht ?_ (div_nonneg (by positivity) (by linarith)) (by positivity)
      apply (div_le_iff₀ (by linarith : 0 < 1 - |(h : ℝ) / n|)).mpr
      rw [mul_assoc]
      exact le_mul_of_one_le_right (by positivity) (by linarith)
    _ ≤ (K * M ^ D) * ((|(h : ℝ)| / (δ * M)) ^ (D + 1) * 2) := by
      rw [abs_div, abs_of_pos hnpos]
      gcongr
    _ = _ := by
      rw [div_pow, mul_pow, pow_succ M]
      field_simp

theorem uniformTaylor : TaylorPathsSpec.uniformTaylorStatement := by
  intro I N t S D C K δ hC hD hK hδ hN ht ε hε
  have hM : Tendsto (fun j => ((N j : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hN
  have hh : ∀ᶠ j in atTop, ∀ p ∈ S,
      2 * |(p.2 : ℝ)| ≤ δ * ((N j : ℕ) : ℝ) ∧
      (2 * K * |(p.2 : ℝ)| ^ (D + 1) / δ ^ (D + 1)) / ((N j : ℕ) : ℝ) < ε := by
    rw [eventually_all_finset]
    intro p _
    filter_upwards [hM.eventually (eventually_ge_atTop (2 * |(p.2 : ℝ)| / δ)),
      hM.eventually (eventually_gt_atTop ((2 * K * |(p.2 : ℝ)| ^ (D + 1) / δ ^ (D + 1)) / ε))] with j hb he
    have hp : (0 : ℝ) < ((N j : ℕ) : ℝ) := by exact_mod_cast (N j).2
    exact ⟨by simpa [mul_comm] using (div_le_iff₀ hδ).mp hb,
      (div_lt_iff₀ hp).mpr (by simpa [mul_comm] using (div_lt_iff₀ hε).mp he)⟩
  filter_upwards [hh, ht] with j hj htj n _ hn p hp
  have hnpos : (0 : ℝ) < ((N j : ℕ) : ℝ) := by exact_mod_cast (N j).2
  have hbase : (1 : ℝ) ≤ ((N j : ℕ) : ℝ) := by exact_mod_cast (N j).2
  have hpow : (((N j : ℕ) : ℝ) ^ C) ≤ ((N j : ℕ) : ℝ) ^ D := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hbase hD.le
  obtain ⟨hpos, hb⟩ := taylorBound D p.2 hδ hnpos hn (hj p hp).1 hK
    ((htj p hp).trans (mul_le_mul_of_nonneg_left hpow hK))
  exact ⟨by exact_mod_cast hpos, hb.trans_lt (hj p hp).2⟩

private theorem sumTaylorAngles {I : Type*} (S : Finset (I × ℤ)) (a : I × ℤ → ℤ)
    (D : ℕ) (M x : ℝ) (t : I → ℝ) :
    (∑ p ∈ S, (a p : ℝ) * taylorAngle D M (t p.1) x p.2) =
      frequencyCoefficient S a M t 0 * Real.log M +
      frequencyCoefficient S a M t 0 * Real.log x +
      ∑ k ∈ Finset.range D, (-1 : ℝ) ^ k * frequencyCoefficient S a M t (k + 1) /
        (((k + 1 : ℕ) : ℝ) * x ^ (k + 1)) := by
  simp only [taylorAngle, TaylorPathsSpec.taylorAngle, frequencyCoefficient,
    TaylorPathsSpec.frequencyCoefficient, pow_zero, inv_one, mul_one, one_mul,
    mul_add, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm (s := S) (t := Finset.range D)]
  congr 1
  · congr 1 <;> (apply Finset.sum_congr rfl; intro p hp; ring)
  · apply Finset.sum_congr rfl
    intro k hk
    simp only [div_eq_mul_inv, mul_inv_rev, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro p hp
    ring

theorem uniformMonomialTaylor : TaylorPathsSpec.uniformMonomialTaylorStatement := by
  intro I N t S a D C K δ hC hD hK hδ hN ht ε hε
  let A : ℝ := ∑ p ∈ S, |(a p : ℝ)|
  have hA : 0 ≤ A := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hden : 0 < A + 1 := by linarith
  have hsmall := uniformTaylor N t S D C K δ hC hD hK hδ hN ht
    (ε / (A + 1)) (div_pos hε hden)
  filter_upwards [hsmall] with j hj n hn hx
  dsimp only
  rw [← sumTaylorAngles S a]
  simp only [← Finset.sum_sub_distrib, ← mul_sub]
  calc
    _ ≤ ∑ p ∈ S, |(a p : ℝ) * (t j p.1 * Real.log ((n : ℝ) + p.2) -
        taylorAngle D (N j : ℕ) (t j p.1) ((n : ℝ) / (N j : ℕ)) p.2)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ p ∈ S, |(a p : ℝ)| * (ε / (A + 1)) := by
      apply Finset.sum_le_sum
      intro p hp
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hj n hn hx p hp).2.le (abs_nonneg _)
    _ < ε := by
      rw [← Finset.sum_mul]
      change A * (ε / (A + 1)) < ε
      rw [← mul_div_assoc, div_lt_iff₀ hden]
      nlinarith

private theorem exp_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    Circle.exp (∑ j ∈ s, f j) = ∏ j ∈ s, Circle.exp (f j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj IH => simp [hj, IH, Circle.exp_add]

private theorem polynomialPath_exp (D : ℕ) (c : Fin (D + 1) → ℝ) (h : ℤ) :
    polynomialPath D (fun k => Circle.exp (c k)) h =
      Circle.exp (∑ k, c k * (h : ℝ) ^ (k : ℕ)) := by
  rw [exp_sum]
  apply Finset.prod_congr rfl
  intro k _
  rw [← Circle.exp_zsmul]
  congr 1
  rw [zsmul_eq_mul, Int.cast_pow, mul_comm]

private theorem exp_iterateDifference (D : ℕ) (f : ℤ → ℝ) :
    (multiplicativeDifference^[D]) (Circle.exp ∘ f) =
      Circle.exp ∘ ((fwdDiff (1 : ℤ))^[D]) f := by
  induction D with
  | zero => rfl
  | succ D IH =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', IH]
    funext h
    exact (Circle.exp_sub _ _).symm

private theorem powerDifference (D k : ℕ) (hk : k < D + 1) (b : ℤ) :
    ((fwdDiff (1 : ℤ))^[D + 1]) (fun z : ℤ => ((z + b : ℤ) : ℝ) ^ k) = 0 := by
  have he (m : ℕ) (f : ℝ → ℝ) :
      ((fwdDiff (1 : ℤ))^[m]) (fun z : ℤ => f (↑(z + b))) =
      fun z : ℤ => ((fwdDiff (1 : ℝ))^[m]) f (↑(z + b)) := by
    induction m with
    | zero => rfl
    | succ m IH =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', IH]
      funext z
      simp [fwdDiff, Int.cast_add, add_right_comm]
  rw [he (D + 1) (fun r => r ^ k), fwdDiff_iter_pow_eq_zero_of_lt hk]
  rfl

private theorem boundedMonomialDifference {I : Type*} (S : Finset (I × ℤ))
    (a : I × ℤ → ℤ) (d : I → ℕ) (D : ℕ) (T : ℤ → I → Circle)
    (hD : ∀ p ∈ S, d p.1 ≤ D)
    (hT : ∀ i, ∃ c : Fin (d i + 1) → Circle, ∀ h, T h i = polynomialPath (d i) c h)
    (h : ℤ) : (multiplicativeDifference^[D + 1])
      (fun z => ∏ p ∈ S, T (z + p.2) p.1 ^ a p) h = 1 := by
  classical
  choose c hc using hT
  let θ (i : I) (k : Fin (d i + 1)) : ℝ := Complex.arg (c i k : ℂ)
  have hθ (i : I) (k : Fin (d i + 1)) : Circle.exp (θ i k) = c i k := Circle.exp_arg _
  let f : ℤ → ℝ := ∑ p ∈ S, (a p : ℝ) •
    (∑ k : Fin (d p.1 + 1), θ p.1 k • fun z : ℤ => ((z + p.2 : ℤ) : ℝ) ^ (k : ℕ))
  have hf : (fun z => ∏ p ∈ S, T (z + p.2) p.1 ^ a p) = Circle.exp ∘ f := by
    funext z
    simp only [f, Function.comp_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, exp_sum]
    apply Finset.prod_congr rfl
    intro p _
    rw [hc p.1, ← funext (hθ p.1)]
    change polynomialPath (d p.1) (fun k => Circle.exp (θ p.1 k)) (z + p.2) ^ a p = _
    rw [polynomialPath_exp, ← Circle.exp_zsmul]
    rw [zsmul_eq_mul]
  rw [hf, exp_iterateDifference]
  have hz : ((fwdDiff (1 : ℤ))^[D + 1]) f = 0 := by
    simp only [f, fwdDiff_iter_finsetSum, fwdDiff_iter_const_smul]
    apply Finset.sum_eq_zero
    intro p hp
    suffices hzero : (∑ k : Fin (d p.1 + 1), θ p.1 k •
        ((fwdDiff (1 : ℤ))^[D + 1]) (fun z : ℤ => ((z + p.2 : ℤ) : ℝ) ^ (k : ℕ))) = 0 by
      rw [hzero, smul_zero]
    apply Finset.sum_eq_zero
    intro k _
    rw [powerDifference D k (k.isLt.trans_le (Nat.succ_le_succ (hD p hp))) p.2, smul_zero]
  simp [hz]

theorem monomialDifference : TaylorPathsSpec.monomialDifferenceStatement := by
  intro I S a D T hT
  exact boundedMonomialDifference S a (fun _ => D) D T (fun _ _ => le_rfl) hT

private theorem backgroundMarked {I : Type*} [Countable I] (N : ℕ → ℕ+)
    (t : ℕ → I → ℝ) (μ : BackgroundSpec.Law I)
    (h : ShiftLawSpec.IsPrefixLimitAlong N
      (fun j => BackgroundSpec.backgroundEmpiricalLaw (N j) (t j)) μ) :
    ShiftLawSpec.IsMarkedShiftLimit (1 : I → Circle)
      (fun j n i => Circle.exp (t j i * Real.log (n : ℝ))) N μ := by
  refine ⟨id, strictMono_id, h.1, ?_⟩
  have heq (j : ℕ) : (fun n i => BackgroundSpec.frequencyPhase (t j i) n) =
      CoreSpec.signedExtension (1 : I → Circle)
        (fun n i => Circle.exp (t j i * Real.log (n : ℝ))) := by
    funext n i
    by_cases hn : 0 < n
    · simp [BackgroundSpec.frequencyPhase, CoreSpec.signedExtension, hn]
      rw [show (n.toNat : ℝ) = (n : ℝ) by exact_mod_cast Int.toNat_of_nonneg hn.le]
    · simp [BackgroundSpec.frequencyPhase, CoreSpec.signedExtension, hn]
  simpa only [Function.comp_id, ShiftLawSpec.markedEmpiricalLaw,
    BackgroundSpec.backgroundEmpiricalLaw, heq] using h.2

private theorem circlePolish : PolishSpace Circle := by
  change PolishSpace (Metric.sphere (0 : ℂ) 1)
  exact Metric.isClosed_sphere.isClosedEmbedding_subtypeVal.polishSpace

private theorem positivePosition {I : Type*} [Countable I] (N : ℕ → ℕ+)
    (t : ℕ → I → ℝ) (μ : BackgroundSpec.Law I)
    (h : ShiftLawSpec.IsPrefixLimitAlong N
      (fun j => BackgroundSpec.backgroundEmpiricalLaw (N j) (t j)) μ) :
    ∀ᵐ x ∂(μ : Measure (BackgroundSpec.Point I)), 0 < x.2.1 := by
  let : PolishSpace Circle := circlePolish
  have hb := Extract.markedBaseLaw _ _ _ _ (backgroundMarked N t μ h)
  let g : BackgroundSpec.Point I → ResidueSpecs.profiniteIntValue × ℝ :=
    fun x => (x.1, x.2.1)
  have hg : Measurable g := measurable_fst.prodMk measurable_snd.fst
  change μ.map g = _ at hb
  have hmap : Measure.map (fun x : BackgroundSpec.Point I => x.2.1) (μ : Measure _) =
      ResidueSpecs.positionMeasureValue := by
    rw [show (fun x : BackgroundSpec.Point I => x.2.1) = Prod.snd ∘ g from rfl,
      ← Measure.map_map measurable_snd hg, ← ProbabilityMeasure.toMeasure_map μ (f := g), hb]
    change Measure.map Prod.snd
      (ResidueSpecs.haarValue.prod ResidueSpecs.positionMeasureValue) = _
    let : SFinite ResidueSpecs.positionMeasureValue :=
      inferInstanceAs (SFinite (volume.restrict (Icc (0 : ℝ) 1)))
    rw [Measure.map_snd_prod, measure_univ, one_smul]
  apply (ae_map_iff (measurable_snd.fst (α := BackgroundSpec.Point I)).aemeasurable
    (measurableSet_Ioi (a := (0 : ℝ)))).mp
  rw [hmap, ae_iff]
  rw [show {a : ℝ | ¬ 0 < a} = Iic 0 from Set.ext fun _ => not_lt]
  change (volume.restrict (Icc (0 : ℝ) 1)) (Iic 0) = 0
  rw [Measure.restrict_apply measurableSet_Iic]
  exact measure_mono_null (fun x hx => Set.mem_singleton_iff.mpr (le_antisymm hx.1 hx.2.1))
    (measure_singleton (0 : ℝ))

private theorem continuousPolynomialEval (D : ℕ) (h : ℤ) :
    Continuous (fun c : Fin (D + 1) → Circle => polynomialPath D c h) := by
  unfold polynomialPath TaylorPathsSpec.polynomialPath
  exact continuous_finsetProd _ fun k _ => (continuous_apply k).zpow _

private theorem expTaylorAngle (D : ℕ) (M x t : ℝ) (h : ℤ) :
    Circle.exp (taylorAngle D M t x h) =
      polynomialPath D (fun k => Circle.exp
        (if (k : ℕ) = 0 then t * Real.log M + t * Real.log x
          else (-1 : ℝ) ^ ((k : ℕ) - 1) * t / ((k : ℝ) * M ^ (k : ℕ) * x ^ (k : ℕ)))) h := by
  rw [polynomialPath_exp, Fin.sum_univ_succ]
  congr 1
  simp only [Fin.val_zero, pow_zero, ite_eq_left, mul_one, Fin.val_succ, Nat.add_one_ne_zero,
    ite_false, Nat.add_sub_cancel]
  rw [Fin.sum_univ_eq_sum_range (fun k : ℕ => (-1 : ℝ) ^ k * t /
    (((k + 1 : ℕ) : ℝ) * M ^ (k + 1) * x ^ (k + 1)) * (h : ℝ) ^ (k + 1)) D]
  unfold taylorAngle TaylorPathsSpec.taylorAngle
  congr 1
  apply Finset.sum_congr rfl
  intro k hk
  push_cast
  ring

private theorem expClose {r : ℝ} (hr : 0 < r) :
    ∃ ε > 0, ∀ a b : ℝ, |a - b| < ε → dist (Circle.exp a) (Circle.exp b) < r := by
  obtain ⟨ε, hε, hh⟩ := (Metric.continuousAt_iff (a := (0 : ℝ))).mp
    Circle.exp.continuous.continuousAt r hr
  refine ⟨ε, hε, fun a b hab => ?_⟩
  have hclose := hh (x := a - b) (by simpa [Real.dist_eq] using hab)
  rw [Circle.exp_sub, Circle.exp_zero] at hclose
  convert hclose using 1
  change dist ((Circle.exp a : Circle) : ℂ) ((Circle.exp b : Circle) : ℂ) =
    dist (((Circle.exp a : Circle) : ℂ) / ((Circle.exp b : Circle) : ℂ)) 1
  have he (u : ℂ) : u / (Circle.exp b : ℂ) - 1 = (u - (Circle.exp b : ℂ)) / (Circle.exp b : ℂ) := by
    rw [sub_div, div_self (Circle.coe_ne_zero _)]
  rw [dist_eq_norm, dist_eq_norm, he, norm_div, Circle.norm_coe, div_one]

private theorem windowLimit {I : Type*} [Countable I] (N : ℕ → ℕ+)
    (t : ℕ → I → ℝ) (μ : BackgroundSpec.Law I)
    (h : ShiftLawSpec.IsPrefixLimitAlong N
      (fun j => BackgroundSpec.backgroundEmpiricalLaw (N j) (t j)) μ)
    (i : I) (D : ℕ) (C K : ℝ) (hC : 1 ≤ C) (hD : C < D) (hK : 0 ≤ K)
    (ht : ∀ᶠ j in atTop, |t j i| ≤ K * (((N j : ℕ) : ℝ) ^ C))
    (H : Finset ℤ) :
    ∀ᵐ x ∂(μ : Measure (BackgroundSpec.Point I)), ∃ c : Fin (D + 1) → Circle,
      ∀ h ∈ H, x.2.2 h i = polynomialPath D c h := by
  classical
  let : PolishSpace Circle := circlePolish
  let proj : BackgroundSpec.Point I → (H → Circle) := fun x k => x.2.2 k i
  let eval : (Fin (D + 1) → Circle) → (H → Circle) := fun c k => polynomialPath D c k
  let P : Set (H → Circle) := range eval
  have hp : Continuous proj := continuous_pi fun k =>
    (continuous_apply i).comp ((continuous_apply (k : ℤ)).comp continuous_snd.snd)
  have he : Continuous eval := continuous_pi fun k => continuousPolynomialEval D k
  have hc : IsClosed P := (isCompact_range he).isClosed
  have hne : P.Nonempty := range_nonempty eval
  let d : BackgroundSpec.Point I → ℝ := fun x => Metric.infDist (proj x) P
  have hd : Continuous d := (Metric.continuous_infDist_pt _).comp hp
  have htest (q r : ℚ) : ∀ᵐ x ∂(μ : Measure (BackgroundSpec.Point I)),
      ¬ ((q : ℝ) < x.2.1 ∧ (r : ℝ) < d x) ∨ q ≤ 0 ∨ r ≤ 0 := by
    by_cases hq : 0 < q
    · by_cases hr : 0 < r
      · suffices hz : (μ : Measure (BackgroundSpec.Point I))
            {x | (q : ℝ) < x.2.1 ∧ (r : ℝ) < d x} = 0 by
          exact (ae_iff.mpr (by simpa using hz)).mono fun _ hx => Or.inl hx
        let G : Set (BackgroundSpec.Point I) := {x | (q : ℝ) < x.2.1 ∧ (r : ℝ) < d x}
        have hG : IsOpen G :=
          (isOpen_lt continuous_const continuous_snd.fst).inter (isOpen_lt continuous_const hd)
        have htend := ProbabilityMeasure.le_liminf_measure_open_of_tendsto h.2 hG
        have hr' : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
        obtain ⟨ε, hε, hclose⟩ := expClose hr'
        let S := H.image (fun z => (i, z))
        have hs : ∀ᶠ j in atTop, ∀ p ∈ S,
            |t j p.1| ≤ K * (((N j : ℕ) : ℝ) ^ C) := ht.mono fun j hj p hp => by
          obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp hp
          exact hj
        have happrox := uniformTaylor N t S D C K q hC hD hK (by exact_mod_cast hq)
          h.1 hs ε hε
        have hem : ∀ᶠ j in atTop,
            (BackgroundSpec.backgroundEmpiricalLaw (N j) (t j) : Measure _) G = 0 := by
          filter_upwards [happrox] with j hj
          let sample (n : ℕ) : BackgroundSpec.Point I :=
            ((n : OrdinaryV89.ProfiniteInt), (n : ℝ) / (N j : ℕ),
              fun h i => BackgroundSpec.frequencyPhase (t j i) ((n : ℤ) + h))
          change (((ShiftLimits.ProcessSpec.uniformPrefix (N j)).map sample :
            ProbabilityMeasure _) : Measure _) G = 0
          rw [ProbabilityMeasure.toMeasure_map _,
            Measure.map_apply (measurable_of_countable sample) hG.measurableSet]
          change ProbabilityTheory.uniformOn (Icc 1 (N j : ℕ)) (sample ⁻¹' G) = 0
          have hz : Icc 1 (N j : ℕ) ∩ sample ⁻¹' G = ∅ := by
            apply eq_empty_iff_forall_notMem.mpr
            intro n hn
            have hx : (q : ℝ) < (n : ℝ) / (N j : ℕ) := hn.2.1
            let c (k : Fin (D + 1)) := Circle.exp
              (if (k : ℕ) = 0 then t j i * Real.log (N j : ℕ) +
                t j i * Real.log ((n : ℝ) / (N j : ℕ))
              else (-1 : ℝ) ^ ((k : ℕ) - 1) * t j i /
                ((k : ℝ) * ((N j : ℕ) : ℝ) ^ (k : ℕ) * ((n : ℝ) / (N j : ℕ)) ^ (k : ℕ)))
            have hdist : dist (proj (sample n)) (eval c) < (r : ℝ) := by
              apply (dist_pi_lt_iff hr').mpr
              intro k
              have hk : (i, (k : ℤ)) ∈ S := Finset.mem_image.mpr ⟨k, k.2, rfl⟩
              obtain ⟨hpos, hb⟩ := hj n hn.1.2 hx.le _ hk
              change dist (BackgroundSpec.frequencyPhase (t j i) ((n : ℤ) + (k : ℤ)))
                (polynomialPath D c k) < _
              rw [← expTaylorAngle D (N j : ℕ) ((n : ℝ) / (N j : ℕ)) (t j i) k]
              simpa [BackgroundSpec.frequencyPhase, hpos] using hclose _ _ hb
            exact (not_lt_of_ge ((Metric.infDist_le_dist_of_mem (mem_range_self c)).trans
              hdist.le)) hn.2.2
          rw [ProbabilityTheory.uniformOn,
            ProbabilityTheory.cond_apply' MeasurableSet.of_discrete, hz, measure_empty, mul_zero]
        have hlim := liminf_congr hem
        rw [liminf_const] at hlim
        exact le_antisymm (htend.trans_eq hlim) bot_le
      · exact ae_of_all _ fun _ => Or.inr (Or.inr (le_of_not_gt hr))
    · exact ae_of_all _ fun _ => Or.inr (Or.inl (le_of_not_gt hq))
  filter_upwards [positivePosition N t μ h, ae_all_iff.mpr fun q => ae_all_iff.mpr (htest q)] with x hx ht
  have hzero : d x = 0 := by
    by_contra hnon
    have hdp : 0 < d x := lt_of_le_of_ne Metric.infDist_nonneg (Ne.symm hnon)
    obtain ⟨q, hq, hqx⟩ := exists_rat_btwn hx
    obtain ⟨r, hr, hrx⟩ := exists_rat_btwn hdp
    rcases ht q r with hg | hq' | hr'
    · exact hg ⟨hqx, hrx⟩
    · exact (not_le_of_gt (by exact_mod_cast hq : 0 < q)) hq'
    · exact (not_le_of_gt (by exact_mod_cast hr : 0 < r)) hr'
  obtain ⟨c, hcx⟩ := (hc.mem_iff_infDist_zero hne).mpr hzero
  exact ⟨c, fun k hk => (congrFun hcx ⟨k, hk⟩).symm⟩

theorem polynomialLimit : TaylorPathsSpec.polynomialLimitStatement := by
  intro I _ N t μ D C K hbound ht h
  have perFrequency (i : I) : ∀ᵐ x ∂(μ : Measure (BackgroundSpec.Point I)),
      ∃ c : Fin (D i + 1) → Circle, ∀ h : ℤ, x.2.2 h i = polynomialPath (D i) c h := by
    filter_upwards [ae_all_iff.mpr fun H => windowLimit N t μ h i (D i) (C i) (K i)
      (hbound i).1 (hbound i).2.1 (hbound i).2.2 (ht i) H] with x hx
    let F (h : ℤ) : Set (Fin (D i + 1) → Circle) :=
      {c | x.2.2 h i = polynomialPath (D i) c h}
    have hF (h : ℤ) : IsClosed (F h) := isClosed_eq continuous_const (continuousPolynomialEval _ _)
    obtain ⟨c, hc⟩ := CompactSpace.iInter_nonempty hF (fun H => by
      obtain ⟨c, hc⟩ := hx H
      exact ⟨c, mem_iInter₂.mpr hc⟩)
    exact ⟨c, mem_iInter.mp hc⟩
  filter_upwards [ae_all_iff.mpr perFrequency] with x hx
  choose c hc using hx
  exact ⟨c, fun h i => hc i h⟩

theorem allowedPolynomialLimit : TaylorPathsSpec.allowedPolynomialLimitStatement := by
  intro I _ μ h
  obtain ⟨N, t, hGrowth, hLimit⟩ := h
  choose C hC using hGrowth
  choose D hD using (fun i => exists_nat_gt (C i))
  exact ⟨D, polynomialLimit N t μ D C C
    (fun i => ⟨(hC i).1, hD i, zero_le_one.trans (hC i).1⟩)
    (fun i => Eventually.of_forall (hC i).2) hLimit⟩

theorem allowedMonomialDifference : TaylorPathsSpec.allowedMonomialDifferenceStatement := by
  intro I _ μ h
  obtain ⟨D, hD⟩ := allowedPolynomialLimit μ h
  refine ⟨D, hD.mono ?_⟩
  intro x hx S a m hm
  obtain ⟨c, hc⟩ := hx
  exact boundedMonomialDifference S a D m x.2.2 hm (fun i => ⟨c i, fun h => hc h i⟩)

theorem expandedStationary : TaylorPathsSpec.expandedStationaryStatement := by
  intro I _ μ h
  obtain ⟨N, t, _, h⟩ := h
  let : PolishSpace Circle := circlePolish
  have hm := Extract.markedStationary _ _ _ _ (backgroundMarked N t μ h)
  change μ.map BackgroundSpec.backgroundShift = μ at hm
  change (μ.map BackgroundSpec.expandBackground).map ShiftLimits.ProcessSpec.shift =
    μ.map BackgroundSpec.expandBackground
  have hb : Measurable (@BackgroundSpec.backgroundShift I) := by
    exact (continuous_fst.add continuous_const).prodMk
      (continuous_snd.fst.prodMk
        ((continuous_pi fun h => continuous_apply (h + 1)).comp continuous_snd.snd)) |>.measurable
  calc
    _ = (μ.map BackgroundSpec.backgroundShift).map BackgroundSpec.expandBackground := by
      rw [map_map _ measurableExpandBackground ShiftLimits.measurable_shift,
        map_map _ hb measurableExpandBackground]
      congr 1
      funext x
      exact (expandBackgroundShift x).symm
    _ = _ := by rw [hm]

end
end ArithmeticShiftLaws.TaylorPaths
