import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.TailCharacterBound
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.Projections
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Independence.Integration
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence

open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Topology ENNReal

namespace ArithmeticShiftLaws.TailCharacterBound

open TailCharacterBoundSpec OrbitCoordinatesSpec

noncomputable section

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {a b : ℕ} {v : Nat.Primes → Ω → ℕ} {d : Nat.Primes → ℕ → GStar a b}
  {B : Ω → GStar a b} {T : ℕ → Ω → GStar a b}

private theorem mem_firstPrimes {p : Nat.Primes} {y : ℕ} :
    p ∈ firstPrimes y ↔ p.val ≤ y := by
  unfold firstPrimes
  exact (Finset.mem_subtype (p := Nat.Prime) (s := Finset.range (y + 1))
    (a := p)).trans (Finset.mem_range.trans Nat.lt_succ_iff)

private theorem valuationField_le (hv : ∀ p, Measurable (v p)) (S : Set Nat.Primes) :
    valuationField v S ≤ mΩ :=
  iSup_le fun p => iSup_le fun _ => (hv p).comap_le

private theorem val_measurable {S : Set Nat.Primes} {p : Nat.Primes} (hp : p ∈ S) :
    Measurable[valuationField v S, inferInstance] (v p) :=
  measurable_iff_comap_le.mpr (le_iSup_of_le p (le_iSup_of_le hp le_rfl))

private theorem continuous_observe {η : Character a b} (hη : Continuous η) :
    Continuous (observe η) :=
  continuous_subtype_val.comp hη

private theorem measurable_observe {η : Character a b} (hη : Continuous η) :
    Measurable[borel (GStar a b), inferInstance] (observe η) := by
  let : MeasurableSpace (GStar a b) := borel _
  let : BorelSpace (GStar a b) := ⟨rfl⟩
  exact (continuous_observe hη).measurable

@[simp] private theorem norm_observe (η : Character a b) (x : GStar a b) :
    ‖observe η x‖ = 1 := Circle.norm_coe _

private theorem observe_add (η : Character a b) (x z : GStar a b) :
    observe η (x + z) = observe η x * observe η z := by
  change (η (Multiplicative.ofAdd x * Multiplicative.ofAdd z) : ℂ) = _
  rw [map_mul, Circle.coe_mul]
  rfl

private theorem observe_sum (η : Character a b) (s : Finset Nat.Primes)
    (f : Nat.Primes → GStar a b) :
    observe η (∑ p ∈ s, f p) = ∏ p ∈ s, observe η (f p) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    change (η 1 : ℂ) = 1
    simp
  | insert p s hp ih => simp [Finset.sum_insert hp, Finset.prod_insert hp, observe_add, ih]

private def block (v : Nat.Primes → Ω → ℕ) (d : Nat.Primes → ℕ → GStar a b)
    (η : Character a b) (s : Finset Nat.Primes) (ω : Ω) : ℂ :=
  ∏ p ∈ s, observe η (d p (v p ω))

@[simp] private theorem norm_block (η : Character a b) (s : Finset Nat.Primes) (ω : Ω) :
    ‖block v d η s ω‖ = 1 := by
  simp [block, norm_prod]

private theorem measurable_block {η : Character a b} {s : Finset Nat.Primes}
    {S : Set Nat.Primes} (hs : ∀ p ∈ s, p ∈ S) :
    Measurable[valuationField v S, inferInstance] (block v d η s) := by
  let : MeasurableSpace Ω := valuationField v S
  exact Finset.measurable_fun_prod s fun p hp =>
    (measurable_of_countable (fun k : ℕ => observe η (d p k))).comp (val_measurable (hs p hp))

omit [IsProbabilityMeasure μ] in
private theorem independent_fields (h : ValuationDecomposition μ v d B T)
    {S U : Set Nat.Primes} (hSU : Disjoint S U) :
    Indep (valuationField v S) (valuationField v U) μ :=
  indep_iSup_of_disjoint (fun p => (h.measurableVal p).comap_le) h.independent hSU

omit [IsProbabilityMeasure μ] in
private theorem block_integral (h : ValuationDecomposition μ v d B T)
    (η : Character a b) (s : Finset Nat.Primes) :
    (∫ ω, block v d η s ω ∂μ) = ∏ p ∈ s, primeMean μ v d η p := by
  classical
  have hind := (h.independent.restrict s).comp (fun p : s => fun k => observe η (d p k))
    (fun _ => measurable_of_countable _)
  have he := hind.integral_fun_prod_eq_prod_integral (fun p : s =>
    ((measurable_of_countable (fun k : ℕ => observe η (d p k))).comp
      (h.measurableVal p)).aestronglyMeasurable)
  change (∫ ω, ∏ p : s, observe η (d p (v p ω)) ∂μ) =
    ∏ p : s, primeMean μ v d η p at he
  have heq (ω : Ω) : (∏ p : s, observe η (d p (v p ω))) = block v d η s ω :=
    Finset.prod_coe_sort s (fun p => observe η (d p (v p ω)))
  simp_rw [heq, Finset.prod_coe_sort s (primeMean μ v d η)] at he
  exact he

theorem conditionalModulus :
    conditionalModulusStatement := by
  intro Ω mΩ μ _ a b v d B T h η hη y
  let f := block v d η (firstPrimes y)
  let g := observe η ∘ T y
  have hf : StronglyMeasurable[prefixField v y] f :=
    (measurable_block (fun _ hp => mem_firstPrimes.mp hp)).stronglyMeasurable
  have hg : StronglyMeasurable[tailField v y] g :=
    ((measurable_observe hη).comp (h.measurableTail y)).stronglyMeasurable
  have hpre : prefixField v y ≤ mΩ := valuationField_le h.measurableVal _
  have htail : tailField v y ≤ mΩ := valuationField_le h.measurableVal _
  have hsplit : observe η ∘ B =ᵐ[μ] fun ω => f ω * g ω :=
    (h.split y).mono fun ω hw => by
      simp only [Function.comp_apply, hw, observe_add, observe_sum, f, g, block]
  have hconst := condExp_indep_eq (μ := μ) htail hpre hg
    (independent_fields h (S := {p | y < p.val}) (U := {p | p.val ≤ y})
      (Set.disjoint_left.mpr fun p hp hq =>
        (not_lt_of_ge (show p.val ≤ y from hq)) (show y < p.val from hp)))
  have hpull := condExp_stronglyMeasurable_bilin_of_bound (μ := μ)
    (ContinuousLinearMap.mul ℝ ℂ) hpre hf
    (Integrable.of_bound (μ := μ) (hg.mono htail).aestronglyMeasurable 1 (Eventually.of_forall fun ω => (norm_observe η _).le))
    1 (Eventually.of_forall fun ω => (norm_block η _ ω).le)
  filter_upwards [condExp_congr_ae (m := prefixField v y) hsplit, hpull, hconst] with ω h₁ h₂ h₃
  change (μ[fun ω => f ω * g ω | prefixField v y]) ω =
    f ω * (μ[g | prefixField v y]) ω at h₂
  rw [h₁, h₂]
  rw [h₃, norm_mul, norm_block, one_mul]
  rfl

theorem tailMultiplication :
    tailMultiplicationStatement := by
  classical
  intro Ω mΩ μ _ a b v d B T h η hη y z hyz
  let s := firstPrimes z \ firstPrimes y
  have hsub : firstPrimes y ⊆ firstPrimes z := fun _ hp =>
    mem_firstPrimes.mpr ((mem_firstPrimes.mp hp).trans hyz)
  have hsplit : observe η ∘ T y =ᵐ[μ]
      fun ω => block v d η s ω * observe η (T z ω) := by
    filter_upwards [h.split y, h.split z] with ω h₁ h₂
    have hsum := Finset.sum_sdiff hsub (f := fun p => d p (v p ω))
    have htail : T y ω = (∑ p ∈ s, d p (v p ω)) + T z ω := by
      apply add_left_cancel (a := ∑ p ∈ firstPrimes y, d p (v p ω))
      rw [← h₁, h₂, ← hsum]
      abel
    simp only [Function.comp_apply, htail, observe_add, observe_sum, block]
  let S : Set Nat.Primes := {p | y < p.val ∧ p.val ≤ z}
  have hf : Measurable[valuationField v S, inferInstance] (block v d η s) :=
    measurable_block fun p hp => by
      rcases Finset.mem_sdiff.mp hp with ⟨hz, hy⟩
      exact ⟨Nat.lt_of_not_ge fun hh => hy (mem_firstPrimes.mpr hh), mem_firstPrimes.mp hz⟩
  have hg : Measurable[tailField v z, inferInstance] (observe η ∘ T z) :=
    (measurable_observe hη).comp (h.measurableTail z)
  have hind : IndepFun (block v d η s) (observe η ∘ T z) μ :=
    indep_of_indep_of_le
      (independent_fields h (S := S) (U := {p | z < p.val})
        (Set.disjoint_left.mpr fun _ hp hq => (not_lt_of_ge hp.2) hq))
      hf.comap_le hg.comap_le
  have hm := hind.integral_fun_mul_eq_mul_integral
    (hf.mono (valuationField_le h.measurableVal S) le_rfl).aestronglyMeasurable
    (hg.mono (valuationField_le h.measurableVal _) le_rfl).aestronglyMeasurable
  change ‖∫ ω, (observe η ∘ T y) ω ∂μ‖ = _
  rw [integral_congr_ae hsplit]
  change ‖∫ ω, block v d η s ω * (observe η ∘ T z) ω ∂μ‖ = _
  rw [hm, block_integral h, norm_mul, norm_prod, mul_comm]
  rfl

private theorem iSup_prefixField :
    (⨆ y, prefixField v y) = valuationField v Set.univ := by
  apply le_antisymm
  · exact iSup_le fun y => iSup_le fun p => iSup_le fun _ =>
      le_iSup_of_le p (le_iSup_of_le (Set.mem_univ p) le_rfl)
  · exact iSup_le fun p => iSup_le fun _ =>
      le_iSup_of_le p.val (le_iSup_of_le p (le_iSup_of_le (show p.val ≤ p.val from le_rfl) le_rfl))

private theorem monotone_prefixField : Monotone (prefixField v) := by
  intro y z hyz
  exact iSup_le fun p => iSup_le fun hp =>
    le_iSup_of_le p (le_iSup_of_le ((show p.val ≤ y from hp).trans hyz) le_rfl)

private theorem norm_L2_of_ae_norm {f : Lp ℂ 2 μ} {c : ℝ} (hc : 0 ≤ c)
    (hf : ∀ᵐ ω ∂μ, ‖f ω‖ = c) : ‖f‖ = c := by
  rw [Lp.norm_def]
  have he : eLpNorm f 2 μ = eLpNorm (fun _ : Ω => c) 2 μ := by
    apply eLpNorm_congr_enorm_ae (Lp.aestronglyMeasurable f) aestronglyMeasurable_const
    filter_upwards [hf] with ω hw
    rw [← ofReal_norm, ← ofReal_norm, hw, Real.norm_of_nonneg hc]
  rw [he, eLpNorm_const _ (by norm_num) (by exact MeasureTheory.IsProbabilityMeasure.ne_zero μ)]
  simp [← ofReal_norm, Real.norm_of_nonneg hc, hc]

private theorem continuous_L2_family {f : ℝ → Ω → ℂ}
    (hm : ∀ t, Measurable (f t)) (hu : ∀ t ω, ‖f t ω‖ = 1)
    (hp : ∀ ω, Continuous (fun t => f t ω))
    (hf : ∀ t, MemLp (f t) 2 μ) : Continuous (fun t => (hf t).toLp (f t)) := by
  rw [continuous_iff_continuousAt]
  intro t
  apply (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' f hf (f t) (hf t)).mpr
  have H : Tendsto (fun u => ∫⁻ ω, ‖f u ω - f t ω‖ₑ ^ (2 : ℝ) ∂μ) (𝓝 t) (𝓝 0) := by
    have hh := tendsto_lintegral_filter_of_dominated_convergence
      (μ := μ) (l := 𝓝 t) (f := fun _ => 0)
      (F := fun u ω => ‖f u ω - f t ω‖ₑ ^ (2 : ℝ)) (fun _ => 4)
      (Eventually.of_forall fun u =>
        (ENNReal.continuous_rpow_const.comp continuous_enorm).measurable.comp ((hm u).sub (hm t)))
      (Eventually.of_forall fun u => Eventually.of_forall fun ω => by
        have hle := norm_sub_le (f u ω) (f t ω)
        rw [hu, hu] at hle
        rw [← ofReal_norm, ENNReal.rpow_two]
        calc
          ENNReal.ofReal ‖f u ω - f t ω‖ ^ 2 ≤ ENNReal.ofReal 2 ^ 2 :=
            pow_le_pow_left' (ENNReal.ofReal_le_ofReal (by linarith)) 2
          _ = 4 := by norm_num)
      (by simp)
      (Eventually.of_forall fun ω => by
        have hzero : Tendsto (fun u => f u ω - f t ω) (𝓝 t) (𝓝 (0 : ℂ)) := by
          simpa using ((hp ω).tendsto t).sub (tendsto_const_nhds (x := f t ω))
        have hlim := ((ENNReal.continuous_rpow_const (y := (2 : ℝ))).comp
          (continuous_enorm : Continuous fun x : ℂ => ‖x‖ₑ)).continuousAt.tendsto.comp hzero
        simpa [Function.comp_def] using hlim)
    simpa using hh
  have hpow := (ENNReal.continuous_rpow_const (y := (1 / 2 : ℝ))).continuousAt.tendsto.comp H
  convert hpow using 1
  · ext u
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by simp) ((hf u).sub (hf t)).aestronglyMeasurable]
    norm_num
  · simp

private theorem uniform_tail_limit (h : ValuationDecomposition μ v d B T)
    (η : ℝ → Character a b) (hη : ∀ t, Continuous (η t))
    (hpar : ∀ x, Continuous fun t => observe (η t) x)
    (K : Set ℝ) (hK : IsCompact K) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ y in atTop, ∀ t ∈ K,
      |‖tailMean μ T (η t) y‖ - 1| < ε := by
  classical
  let f (t : ℝ) : Ω → ℂ := observe (η t) ∘ B
  have hm (t : ℝ) : Measurable[valuationField v Set.univ, inferInstance] (f t) :=
    (measurable_observe (hη t)).comp h.measurableTotal
  have hamb (t : ℝ) : Measurable (f t) :=
    (hm t).mono (valuationField_le h.measurableVal _) le_rfl
  have hf (t : ℝ) : MemLp (f t) 2 μ :=
    MemLp.of_bound (hamb t).aestronglyMeasurable 1 (Eventually.of_forall fun _ => (norm_observe _ _).le)
  let F (t : ℝ) := (hf t).toLp (f t)
  have hF : Continuous F := continuous_L2_family hamb (fun _ _ => norm_observe _ _)
    (fun ω => hpar (B ω)) hf
  have hle (y : ℕ) : prefixField v y ≤ mΩ := valuationField_le h.measurableVal _
  let P (y : ℕ) : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ :=
    letI : Fact (prefixField v y ≤ mΩ) := ⟨hle y⟩
    (lpMeas ℂ ℂ (prefixField v y) 2 μ).starProjection
  have hP (y : ℕ) (t : ℝ) : (P y (F t) : Ω → ℂ) =ᵐ[μ] μ[f t | prefixField v y] :=
    Projections.conditionalProjection (prefixField v y) (hle y) (f t) (hf t)
  have hnorm (y : ℕ) (t : ℝ) : ‖P y (F t)‖ = ‖tailMean μ T (η t) y‖ := by
    apply norm_L2_of_ae_norm (norm_nonneg _)
    filter_upwards [hP y t, conditionalModulus h (η t) (hη t) y] with ω h₁ h₂
    exact (congrArg norm h₁).trans h₂
  have hunit (t : ℝ) : ‖F t‖ = 1 := by
    apply norm_L2_of_ae_norm zero_le_one
    exact ((hf t).coeFn_toLp).mono fun ω hw => (congrArg norm hw).trans (norm_observe _ _)
  have hlim (t : ℝ) : Tendsto (fun y => P y (F t)) atTop (𝓝 (F t)) := by
    have hall : (⨆ y, prefixField v y) ≤ mΩ := iSup_le hle
    have hfm : StronglyMeasurable[⨆ y, prefixField v y] (f t) := by
      rw [iSup_prefixField]
      exact (hm t).stronglyMeasurable
    have hproj := Projections.l2Convergence (prefixField v) (f t) hle
      monotone_prefixField (hf t)
    apply (Lp.tendsto_Lp_iff_tendsto_eLpNorm' (fun y => P y (F t)) (F t)).mpr
    refine hproj.congr' (Eventually.of_forall fun y => ?_)
    apply eLpNorm_congr_ae
    rw [condExp_of_stronglyMeasurable hall hfm ((hf t).integrable (by norm_num))]
    exact (hP y t).symm.sub (hf t).coeFn_toLp.symm
  have hdist (y : ℕ) (u t : ℝ) :
      dist (P y (F u)) (P y (F t)) ≤ dist (F u) (F t) := by
    let : Fact (prefixField v y ≤ mΩ) := ⟨hle y⟩
    simp only [dist_eq_norm, ← map_sub]
    exact Submodule.norm_starProjection_apply_le _ _
  intro ε hε
  let U (t : ℝ) := F ⁻¹' Metric.ball (F t) (ε / 2)
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover U
    (fun t => Metric.isOpen_ball.preimage hF)
    (fun t _ => Set.mem_iUnion.mpr ⟨t, by simp [U, Metric.mem_ball, hε]⟩)
  have hsmall : ∀ᶠ y in atTop, ∀ t ∈ s, dist (P y (F t)) (F t) < ε / 2 :=
    (eventually_all_finset s).mpr fun t _ => (Metric.tendsto_nhds.mp (hlim t)) _ (by positivity)
  filter_upwards [hsmall] with y hy t ht
  obtain ⟨u, hu, hut⟩ := Set.mem_iUnion₂.mp (hs ht)
  have ht' : dist (F t) (F u) < ε / 2 := hut
  rw [← hnorm y t, ← hunit u, ← Real.dist_eq]
  calc
    dist ‖P y (F t)‖ ‖F u‖ ≤ dist (P y (F t)) (F u) := by simpa only [dist_eq_norm] using dist_norm_norm_le (P y (F t)) (F u)
    _ ≤ dist (P y (F t)) (P y (F u)) + dist (P y (F u)) (F u) := dist_triangle _ _ _
    _ < ε := by linarith [hdist y t u, hy u hu, ht']

private theorem norm_integral_observe_le_one (η : Character a b) (g : Ω → GStar a b) :
    ‖∫ ω, observe η (g ω) ∂μ‖ ≤ 1 := by
  simpa only [norm_observe, integral_const, probReal_univ, one_smul] using
    norm_integral_le_integral_norm (μ := μ) (fun ω => observe η (g ω))

private theorem finite_defect_bound {s : Finset Nat.Primes} {q : Nat.Primes → ℝ}
    (hprod : 1 / 2 ≤ ∏ p ∈ s, q p) :
    ∑ p ∈ s, (1 - q p ^ 2) ≤ Real.log 4 := by
  have hsq : 1 / 4 ≤ ∏ p ∈ s, q p ^ 2 := by
    rw [Finset.prod_pow]
    nlinarith
  have hexp : (∏ p ∈ s, q p ^ 2) ≤ Real.exp (-(∑ p ∈ s, (1 - q p ^ 2))) := by
    rw [← Finset.sum_neg_distrib, Real.exp_sum]
    apply Finset.prod_le_prod₀ (fun p _ => sq_nonneg (q p))
    intro p _
    linarith [Real.add_one_le_exp (-(1 - q p ^ 2))]
  have hc := hsq.trans hexp
  have hlog := (Real.log_le_iff_le_exp (by norm_num : (0 : ℝ) < 1 / 4)).mpr hc
  rw [Real.log_div (by norm_num) (by norm_num), Real.log_one, zero_sub] at hlog
  linarith

theorem compactCharacterBound :
    compactCharacterBoundStatement := by
  classical
  intro Ω mΩ μ _ a b v d B T h η hη hpar K hK
  have huniform := uniform_tail_limit h η hη hpar K hK
  refine ⟨huniform, ?_⟩
  obtain ⟨y, hy⟩ := eventually_atTop.mp (huniform (1 / 2) (by norm_num))
  refine ⟨(firstPrimes y).card + Real.log 4, fun t ht => ?_⟩
  let q (p : Nat.Primes) := ‖primeMean μ v d (η t) p‖
  have hq (p : Nat.Primes) : 0 ≤ q p := norm_nonneg _
  have hq' (p : Nat.Primes) : q p ≤ 1 :=
    norm_integral_observe_le_one (μ := μ) (η t) fun ω => d p (v p ω)
  have hnonneg (p : Nat.Primes) : 0 ≤ 1 - q p ^ 2 := by nlinarith [hq p, hq' p]
  have hbound (s : Finset Nat.Primes) :
      ∑ p ∈ s, (1 - q p ^ 2) ≤ (firstPrimes y).card + Real.log 4 := by
    let z := max y (s.sup fun p => p.val)
    have hyz : y ≤ z := le_max_left _ _
    have hsub : s ⊆ firstPrimes z := fun p hp =>
      mem_firstPrimes.mpr ((Finset.le_sup (f := fun p : Nat.Primes => p.val) hp).trans
        (le_max_right _ _))
    have hpre : firstPrimes y ⊆ firstPrimes z := fun p hp =>
      mem_firstPrimes.mpr ((mem_firstPrimes.mp hp).trans hyz)
    have hprod : 1 / 2 ≤ ∏ p ∈ firstPrimes z \ firstPrimes y, q p := by
      have hcz := norm_integral_observe_le_one (μ := μ) (η t) (T z)
      have hcy := (abs_lt.mp (hy y le_rfl t ht)).1
      have hmul := tailMultiplication h (η t) (hη t) y z hyz
      have hle := mul_le_mul_of_nonneg_right hcz
        (Finset.prod_nonneg fun p _ => hq p : 0 ≤ ∏ p ∈ firstPrimes z \ firstPrimes y, q p)
      change ‖tailMean μ T (η t) z‖ ≤ 1 at hcz
      change ‖tailMean μ T (η t) z‖ * (∏ p ∈ firstPrimes z \ firstPrimes y, q p) ≤
        1 * (∏ p ∈ firstPrimes z \ firstPrimes y, q p) at hle
      rw [← hmul, one_mul] at hle
      linarith
    have hhead : ∑ p ∈ firstPrimes y, (1 - q p ^ 2) ≤ ((firstPrimes y).card : ℝ) := by
      calc
        _ ≤ ∑ _p ∈ firstPrimes y, (1 : ℝ) :=
          Finset.sum_le_sum fun p _ => sub_le_self 1 (sq_nonneg (q p))
        _ = _ := by simp
    calc
      ∑ p ∈ s, (1 - q p ^ 2) ≤ ∑ p ∈ firstPrimes z, (1 - q p ^ 2) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun p _ _ => hnonneg p)
      _ = (∑ p ∈ firstPrimes z \ firstPrimes y, (1 - q p ^ 2)) +
          ∑ p ∈ firstPrimes y, (1 - q p ^ 2) := (Finset.sum_sdiff hpre).symm
      _ ≤ _ := by linarith [finite_defect_bound hprod]
  exact ⟨summable_of_sum_le hnonneg hbound, Real.tsum_le_of_sum_le hnonneg hbound⟩

theorem realCharacterBound :
    realCharacterBoundStatement := by
  intro Ω mΩ μ _ a b v d B T h i l r
  apply compactCharacterBound h (realCharacter i) _ _ (Set.Icc l r) isCompact_Icc
  · intro t
    change Continuous fun x : GStar a b => Circle.exp (t * x.1 i)
    exact Circle.exp.continuous.comp (continuous_const.mul ((continuous_apply i).comp continuous_fst))
  · intro x
    exact continuous_subtype_val.comp (Circle.exp.continuous.comp (continuous_id.mul continuous_const))

theorem fixedCharacterBound :
    fixedCharacterBoundStatement := by
  intro Ω mΩ μ _ a b v d B T h η hη
  obtain ⟨huniform, C, hC⟩ := compactCharacterBound h (fun _ => η) (fun _ => hη)
    (fun _ => continuous_const) {0} isCompact_singleton
  refine ⟨Metric.tendsto_nhds.mpr fun ε hε => ?_, (hC 0 (by simp)).1⟩
  exact (huniform ε hε).mono fun y hy => by simpa only [Real.dist_eq] using hy 0 (by simp)

end

end ArithmeticShiftLaws.TailCharacterBound
