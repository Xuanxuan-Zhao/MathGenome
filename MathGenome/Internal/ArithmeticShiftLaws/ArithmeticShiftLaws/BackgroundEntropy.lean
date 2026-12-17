import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.BackgroundEntropy
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.TaylorPaths
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.EntropyRates

open Filter MeasureTheory Set
open ShiftLimits.ProcessSpec
open scoped BigOperators ENNReal Topology

namespace ArithmeticShiftLaws.BackgroundEntropy

open ComplexShiftLimits.EntropySpec (processEntropy)
open BackgroundEntropySpec (correctionSet)

noncomputable section

open private map_map from MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.Extract
open private backgroundMarked circlePolish polynomialPath_exp from MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.TaylorPaths
open private floor_grid circleExp_fract_polynomial
  from MathGenome.Internal.ShiftLimits.ShiftLimits.Arithmetic.PolynomialEntropy
open private translate measurePreserving_translate
  from MathGenome.Internal.ShiftLimits.ShiftLimits.Laws.PastRate

private theorem residueMarginal {I : Type*} [Countable I]
    (μ : BackgroundSpec.Law I) (hμ : BackgroundSpec.IsAllowedBackground μ) :
    (μ.map Prod.fst : Measure ResidueSpecs.profiniteIntValue) = ResidueSpecs.haarValue := by
  obtain ⟨N, t, _, h⟩ := hμ
  let : PolishSpace Circle := circlePolish
  let g : BackgroundSpec.Point I → ResidueSpecs.profiniteIntValue × ℝ :=
    fun x => (x.1, x.2.1)
  have hg : Measurable g := measurable_fst.prodMk measurable_snd.fst
  have hb := Extract.markedBaseLaw _ _ _ _ (backgroundMarked N t μ h)
  change μ.map g = _ at hb
  rw [show μ.map Prod.fst = μ.map (Prod.fst ∘ g) from rfl,
    ← map_map μ hg measurable_fst, hb, ProbabilityMeasure.toMeasure_map]
  change Measure.map Prod.fst (ResidueSpecs.haarValue.prod ResidueSpecs.positionMeasureValue) = _
  let : SFinite ResidueSpecs.positionMeasureValue :=
    inferInstanceAs (SFinite (volume.restrict (Icc (0 : ℝ) 1)))
  let : IsProbabilityMeasure ResidueSpecs.positionMeasureValue :=
    ⟨by simp [ResidueSpecs.positionMeasureValue]⟩
  rw [Measure.map_fst_prod, measure_univ, one_smul]

private theorem phaseEntropy {I : Type*} (μ : BackgroundSpec.Law I)
    (i : I) (D : ℕ)
    (hs : Stationary (μ.map (fun x h => x.2.2 h i)))
    (hp : ∀ᵐ x ∂(μ : Measure (BackgroundSpec.Point I)),
      ∃ c : Fin (D + 1) → Circle, ∀ h : ℤ, x.2.2 h i = TaylorPaths.polynomialPath D c h) :
    processEntropy (μ.map (fun x h => x.2.2 h i)) = 0 := by
  apply ComplexShiftLimits.polynomialRadiansEntropyZero D _ hs
  let p : BackgroundSpec.Point I → Path Circle := fun x h => x.2.2 h i
  have hm : Measurable p := Measurable.of_eval fun h =>
    (measurable_pi_apply i).comp ((measurable_pi_apply h).comp measurable_snd.snd)
  let R := range (TaylorPaths.polynomialPath D)
  have hc : Continuous (TaylorPaths.polynomialPath D) :=
    continuous_pi fun h => continuous_finsetProd _ fun j _ => (continuous_apply j).zpow _
  have hR : MeasurableSet R := (isCompact_range hc).isClosed.measurableSet
  have hall : ∀ᵐ y ∂(μ.map p : Measure (Path Circle)), y ∈ R := by
    rw [ProbabilityMeasure.toMeasure_map]
    apply (ae_map_iff hm.aemeasurable hR).2
    filter_upwards [hp] with x hx
    obtain ⟨c, h⟩ := hx
    exact ⟨c, funext fun s => (h s).symm⟩
  filter_upwards [hall] with y hy
  obtain ⟨v, rfl⟩ := hy
  exact ⟨fun j => Complex.arg (v j : ℂ), fun h => by
    simpa only [Circle.exp_arg] using
      polynomialPath_exp D (fun j => Complex.arg (v j : ℂ)) h⟩

theorem entropyZero : BackgroundEntropySpec.entropyZeroStatement := by
  intro I _ μ hμ
  let B := BackgroundSpec.expandedBackgroundLaw μ
  have hB := TaylorPaths.expandedStationary μ hμ
  have hm := measurableExpandBackground (I := I)
  change processEntropy B = 0
  apply ComplexShiftLimits.processEntropyPairZero B hB
  · let r := ComplexShiftLimits.ZeroBackgroundSpec.profiniteResiduePath
    have hr : Measurable r := Measurable.of_eval fun h =>
      (continuous_id.add continuous_const :
        Continuous (fun z : ResidueSpecs.profiniteIntValue =>
          z + ResidueSpecs.diagonalValue h)).measurable
    let f (x : Path (BackgroundSpec.Site I)) : Path ResidueSpecs.profiniteIntValue := fun h => (x h).1
    have hf : Measurable f := Measurable.of_eval fun h => measurable_fst.comp (measurable_pi_apply h)
    have he : firstProcessMarginal B = (μ.map Prod.fst).map r := by
      change ((μ.map BackgroundSpec.expandBackground).map f) = _
      rw [map_map μ hm hf,
        map_map μ measurable_fst hr]
      rfl
    rw [he]
    change processEntropy (ProbabilityMeasure.map (μ.map Prod.fst) r) = 0
    have hres : μ.map Prod.fst =
        (⟨ResidueSpecs.haarValue, inferInstance⟩ :
          ProbabilityMeasure ResidueSpecs.profiniteIntValue) :=
      Subtype.ext (residueMarginal μ hμ)
    rw [hres]
    exact EntropyRates.residueRateZero.2
  · let J := secondProcessMarginal B
    have hJ : Stationary J := ShiftLimits.stationary_symbolCoding hB measurable_snd
    change processEntropy J = 0
    apply ComplexShiftLimits.processEntropyPairZero J hJ
    · let f : BackgroundSpec.Point I → ℝ := fun x => x.2.1
      let read (x : Path (BackgroundSpec.Site I)) : Path (ℝ × (I → Circle)) := fun h => (x h).2
      let pos (x : Path (ℝ × (I → Circle))) : Path ℝ := fun h => (x h).1
      let constant (u : ℝ) : Path ℝ := fun _ => u
      have hread : Measurable read :=
        Measurable.of_eval fun h => measurable_snd.comp (measurable_pi_apply h)
      have hpos : Measurable pos :=
        Measurable.of_eval fun h => measurable_fst.comp (measurable_pi_apply h)
      have hconstant : Measurable constant := Measurable.of_eval fun _ => measurable_id
      have hf : Measurable f := measurable_snd.fst
      have he : firstProcessMarginal J = (μ.map f).map constant := by
        change (((μ.map BackgroundSpec.expandBackground).map read).map pos) = _
        rw [map_map μ hm hread, map_map μ (hread.comp hm) hpos, map_map μ hf hconstant]
        rfl
      rw [he]
      exact EntropyRates.constantRateZero (μ.map f)
    · let P := secondProcessMarginal J
      have hP : Stationary P := ShiftLimits.stationary_symbolCoding hJ measurable_snd
      change processEntropy P = 0
      apply EntropyRates.joiningRateZero P hP
      intro i
      have hi := ShiftLimits.measurable_componentPath (E := fun _ : I => Circle) i
      have hs : Stationary (processMarginal i P) :=
        ShiftLimits.stationary_symbolCoding hP (measurable_pi_apply i)
      have he : processMarginal i P = μ.map (fun x h => x.2.2 h i) := by
        let f : Path (BackgroundSpec.Site I) → Path (ℝ × (I → Circle)) := fun x h => (x h).2
        let g : Path (ℝ × (I → Circle)) → Path (I → Circle) := fun x h => (x h).2
        have hf : Measurable f := Measurable.of_eval fun h => measurable_snd.comp (measurable_pi_apply h)
        have hg : Measurable g := Measurable.of_eval fun h => measurable_snd.comp (measurable_pi_apply h)
        change (((μ.map BackgroundSpec.expandBackground).map f).map g).map (componentPath i) = _
        rw [map_map μ hm hf, map_map μ (hf.comp hm) hg,
          map_map μ (hg.comp (hf.comp hm)) hi]
        rfl
      rw [he] at hs ⊢
      obtain ⟨D, hD⟩ := TaylorPaths.allowedPolynomialLimit μ hμ
      apply phaseEntropy μ i (D i) hs
      filter_upwards [hD] with x hx
      obtain ⟨c, hc⟩ := hx
      exact ⟨c i, fun h => hc h i⟩

private theorem gridBits (D k l : ℕ) (hk : 0 < k) (hl : 0 < l) :
    Real.logb 2 (Nat.card (Fin (D + 1) → Fin (k * (l + 1) ^ D))) ≤
      ((D + 1 : ℝ) * (Real.logb 2 k + D)) * Real.logb 2 (2 * (l : ℝ)) := by
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hlR : (1 : ℝ) ≤ l := by exact_mod_cast hl
  have h₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h₁ : 1 ≤ Real.logb 2 (2 * (l : ℝ)) := by
    rw [Real.logb, le_div_iff₀ h₂, one_mul]
    exact Real.log_le_log (by norm_num) (by linarith)
  have ht : Real.logb 2 ((l : ℝ) + 1) ≤ Real.logb 2 (2 * (l : ℝ)) :=
    div_le_div_of_nonneg_right (Real.log_le_log (by positivity) (by linarith)) h₂.le
  have hlog : 0 ≤ Real.logb 2 k :=
    div_nonneg (Real.log_nonneg (by exact_mod_cast hk)) h₂.le
  simp only [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow,
    Nat.cast_mul, Nat.cast_add, Nat.cast_one, Real.logb, Real.log_pow,
    Real.log_mul hkR.ne' (pow_ne_zero _ (by positivity : (l : ℝ) + 1 ≠ 0))]
  change (((D : ℝ) + 1) * (Real.log k + D * Real.log ((l : ℝ) + 1))) / Real.log 2 ≤ _
  rw [mul_div_assoc, add_div, mul_div_assoc]
  change ((D : ℝ) + 1) * (Real.logb 2 k + D * Real.logb 2 ((l : ℝ) + 1)) ≤ _
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [add_mul]
  exact add_le_add (le_mul_of_one_le_right hlog h₁)
    (mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg _))

theorem coefficientGrid : BackgroundEntropySpec.coefficientGridStatement := by
  intro D η hη
  let τ := 2 * Real.pi
  have hτ : 0 < τ := by dsimp [τ]; positivity
  obtain ⟨k, hk⟩ := exists_nat_gt (τ * (D + 1) / η)
  have hkR : (0 : ℝ) < k := lt_trans (by positivity) hk
  have hkN : 0 < k := Nat.cast_pos.mp hkR
  refine ⟨k, (D + 1 : ℝ) * (Real.logb 2 k + D), hkN, ?_, ?_⟩
  · exact mul_nonneg (by positivity) (add_nonneg
      (div_nonneg (Real.log_nonneg (by exact_mod_cast hkN)) (Real.log_nonneg (by norm_num)))
      (Nat.cast_nonneg _))
  intro l hl
  dsimp only
  refine ⟨gridBits D k l hkN hl, ?_⟩
  intro c
  let N := k * (l + 1) ^ D
  have hN : 0 < N := Nat.mul_pos hkN (pow_pos (Nat.succ_pos l) D)
  let b (j : Fin (D + 1)) := Int.fract (c j / τ)
  choose u hu₀ hu₁ using fun j : Fin (D + 1) =>
    floor_grid N hN (a := b j) ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
  refine ⟨u, fun i => ?_⟩
  let θ := τ * ∑ j, (b j - (u j).val / (N : ℝ)) * (i.val : ℝ) ^ (j : ℕ)
  have hθ : 0 ≤ θ := mul_nonneg hτ.le
    (Finset.sum_nonneg fun j _ => mul_nonneg (hu₀ j) (by positivity))
  refine ⟨θ, ?_, ?_⟩
  · rw [abs_of_nonneg hθ]
    have hsum : (∑ j, (b j - (u j).val / (N : ℝ)) * (i.val : ℝ) ^ (j : ℕ)) ≤
        (D + 1 : ℝ) / k := by
      calc
        _ ≤ ∑ _j : Fin (D + 1), 1 / (k : ℝ) := by
          apply Finset.sum_le_sum
          intro j _
          have hj : (i.val : ℝ) ^ (j : ℕ) ≤ ((l : ℝ) + 1) ^ D :=
            (pow_le_pow_left₀ (by positivity)
              (by exact_mod_cast (show i.val ≤ l + 1 by omega)) _).trans
              (pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) l])
                (Nat.le_of_lt_succ j.isLt))
          refine (mul_le_mul (hu₁ j).le hj (by positivity) (by positivity)).trans_eq ?_
          dsimp [N]
          push_cast
          have hp : ((l : ℝ) + 1) ^ D ≠ 0 := by positivity
          field_simp
        _ = _ := by simp [div_eq_mul_inv]
    exact (mul_le_mul_of_nonneg_left hsum hτ.le).trans_lt (by
      rw [← mul_div_assoc, div_lt_iff₀ hkR]
      exact (div_lt_iff₀ hη).mp hk |>.trans_eq (mul_comm _ _))
  · have hreduce := circleExp_fract_polynomial (fun j => c j / τ) (i.val : ℤ)
    simp only [circleExp, Int.cast_natCast] at hreduce
    change Circle.exp (τ * ∑ j, c j / τ * (i.val : ℝ) ^ (j : ℕ)) =
      Circle.exp (τ * ∑ j, b j * (i.val : ℝ) ^ (j : ℕ)) at hreduce
    rw [Finset.mul_sum] at hreduce
    simp only [← mul_assoc, mul_div_cancel₀ _ hτ.ne'] at hreduce
    rw [hreduce]
    congr 1
    dsimp [θ, τ]
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    ring

private theorem measurableCorrectionSet {b : ℕ} {q : Circle → Fin b}
    (hq : Measurable q) (r : ℝ) : MeasurableSet (correctionSet q r) := by
  have he : correctionSet q r =
      ⋃ a : Fin b, (q ⁻¹' {a}) ∩ ⋃ w : {w : Circle // q w ≠ a}, Metric.ball w.val r := by
    ext z
    constructor
    · rintro ⟨w, hw, hzw⟩
      exact mem_iUnion.mpr ⟨q z, rfl, mem_iUnion.mpr ⟨⟨w, Ne.symm hzw⟩, hw⟩⟩
    · intro hz
      obtain ⟨a, ha, hw⟩ := mem_iUnion.mp hz
      obtain ⟨w, hw⟩ := mem_iUnion.mp hw
      exact ⟨w.val, hw, fun heq => w.property (heq.symm.trans ha)⟩
  rw [he]
  exact MeasurableSet.iUnion fun a =>
    (hq (measurableSet_singleton a)).inter
      ((isOpen_iUnion fun _ => Metric.isOpen_ball).measurableSet)

theorem correctionFraction : BackgroundEntropySpec.correctionFractionStatement := by
  intro b μ hs q hq hb
  let ν := (marginal 0 μ : Measure Circle)
  constructor
  · have hz : ν (⋂ r > (0 : ℝ), correctionSet q r) = 0 := by
      apply measure_mono_null (t := ⋃ a : Fin b, frontier (q ⁻¹' {a})) ?_
        (measure_iUnion_null hb)
      intro z hz
      refine mem_iUnion.mpr ⟨q z, (mem_frontier_iff_notMem_interior (show z ∈ q ⁻¹' {q z} from rfl)).2 ?_⟩
      intro hi
      obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior z hi
      obtain ⟨w, hw, hqw⟩ := mem_iInter.mp (mem_iInter.mp hz r) hr
      have hwcell : w ∈ q ⁻¹' {q z} := interior_subset (hball (by simpa [dist_comm] using hw))
      exact hqw (mem_singleton_iff.mp hwcell).symm
    simpa only [Function.comp_def, hz] using
      (tendsto_measure_biInter_gt (μ := ν) (s := correctionSet q)
        (fun r _ => (measurableCorrectionSet hq r).nullMeasurableSet)
        (fun _ _ _ hrs z ⟨w, hw, hzw⟩ => ⟨w, hw.trans_le hrs, hzw⟩)
        ⟨1, zero_lt_one, measure_ne_top _ _⟩)
  · intro r l Y hY hclose
    by_cases hl : l = 0
    · subst l
      simp
    have hsite (i : Fin l) :
        (μ : Measure (Path Circle)) {x | q (x (i.val : ℤ)) ≠ q (Y i x)} ≤
          ν (correctionSet q r) := by
      let eval (x : Path Circle) := x (i.val : ℤ)
      have heval : MeasurePreserving (fun x : Path Circle => x 0) (μ : Measure (Path Circle)) ν :=
        ⟨measurable_pi_apply 0, rfl⟩
      have hpres : MeasurePreserving eval (μ : Measure (Path Circle)) ν := by
        simpa only [eval, Function.comp_def, translate, zero_add] using
          heval.comp (measurePreserving_translate μ hs (i.val : ℤ))
      rw [← hpres.measure_preimage (measurableCorrectionSet hq r).nullMeasurableSet]
      apply measure_mono_ae
      filter_upwards [hclose i] with x hx hneq
      exact ⟨Y i x, hx, hneq⟩
    have hsum := Finset.sum_le_sum (s := Finset.univ) fun i _ => hsite i
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
    exact (ENNReal.div_le_iff (by exact_mod_cast hl) (ENNReal.natCast_ne_top l)).2
      (by simpa only [mul_comm] using hsum)

end
end ArithmeticShiftLaws.BackgroundEntropy
