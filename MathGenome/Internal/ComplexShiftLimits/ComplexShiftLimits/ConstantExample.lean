import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.ConstantExample
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.TopMoments
import MathGenome.Internal.ShiftLimits.ShiftLimits.Examples.TwistProcess
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.Topology.Algebra.Order.Floor

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology ENNReal

namespace ComplexShiftLimits.ConstantExample

open ConstantExampleSpec ShiftSpec

noncomputable section

private theorem cutoffDiverges : Tendsto (fun j => (cutoff j : ℕ)) atTop atTop := by
  exact tendsto_nat_floor_atTop.comp (Real.tendsto_exp_atTop.comp
    (tendsto_natCast_atTop_atTop.const_mul_atTop (by positivity : 0 < 2 * Real.pi)))

private theorem cutoffPhase : Tendsto (fun j => twist 1 (cutoff j : ℕ)) atTop (𝓝 1) := by
  let s : ℕ → ℝ := fun j => 2 * Real.pi * j
  have hs : Tendsto s atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop (by positivity)
  have hr := tendsto_nat_floor_div_atTop.comp (Real.tendsto_exp_atTop.comp hs)
  have hlog := (Real.continuousAt_log (x := 1) one_ne_zero).tendsto.comp hr
  rw [Real.log_one] at hlog
  have hc := (Circle.exp.continuous.tendsto 0).comp hlog
  rw [Circle.exp_zero] at hc
  apply hc.congr
  intro j
  change Circle.exp (Real.log ((cutoff j : ℕ) / Real.exp (s j))) =
    Circle.exp (1 * Real.log (cutoff j : ℕ))
  rw [Real.log_div (by exact_mod_cast (cutoff j).ne_zero) (Real.exp_ne_zero _),
    Real.log_exp, sub_eq_add_neg, Circle.exp_add, Circle.exp_neg, one_mul]
  have hp : Circle.exp (s j) = 1 := by
    simpa [s] using Circle.exp_two_pi_mul_int (j : ℤ)
  simp [hp]

private def complexPath (x : Path Circle) : Path ℂ := fun h => (x h : ℂ)

private theorem complexPath_continuous : Continuous complexPath :=
  continuous_pi fun h => continuous_subtype_val.comp (continuous_apply h)

private theorem constantPath_continuous : Continuous constantPath :=
  continuous_pi fun _ => continuous_subtype_val

theorem randomConstantLimit : limitStatement := by
  refine ⟨?_, cutoffDiverges, ?_⟩
  · intro m n
    exact congrArg (fun z : Circle => (z : ℂ))
      ((twist 1).map_mul m.pos n.pos)
  · have h := (ShiftLimits.TwistProcess.convergence 1 one_ne_zero cutoff 1
      cutoffDiverges cutoffPhase).2
    have hc := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ h
      complexPath_continuous
    have he (j : ℕ) : empiricalLaw (extend arithmeticFunction) (cutoff j) =
        (empiricalLaw (twist 1).circleExtend (cutoff j)).map complexPath := by
      apply ProbabilityMeasure.toMeasure_injective
      simp only [ShiftLimits.ProcessSpec.empiricalLaw, ProbabilityMeasure.toMeasure_map]
      rw [Measure.map_map complexPath_continuous.measurable (Measurable.of_discrete)]
      congr 1
      funext n i
      change ShiftSpec.extend arithmeticFunction ((n : ℤ) + i) = _
      unfold ShiftSpec.extend ShiftLimits.Phase.circleExtend arithmeticFunction
      split
      · rfl
      · rename_i hn
        change 1 = ((twist 1) ((n : ℤ) + i).toNat : ℂ)
        rw [Int.toNat_eq_zero.mpr (le_of_not_gt hn)]
        simp
    have hl : randomConstant =
        (ShiftLimits.TwistProcessSpec.limitLaw 1 1).map complexPath := by
      apply ProbabilityMeasure.toMeasure_injective
      simp only [randomConstant, ShiftLimits.TwistProcessSpec.limitLaw,
        TopMomentsSpec.fixedTopLaw, ProbabilityMeasure.toMeasure_map]
      have htop : Measurable (TopMomentsSpec.fixedTop 1 1) := by
        unfold TopMomentsSpec.fixedTop
        fun_prop
      have hp : Measurable (fun u : ℝ => fun _ : ℤ => 1 * Circle.exp (1 * Real.log u)) :=
        Measurable.of_eval fun _ => htop
      rw [Measure.map_map constantPath_continuous.measurable htop,
        Measure.map_map complexPath_continuous.measurable hp]
      rfl
    change Tendsto (fun j => empiricalLaw (extend arithmeticFunction) (cutoff j))
      atTop (𝓝 randomConstant)
    simpa only [he, hl] using hc

private theorem shift_measurable : Measurable (shift : Path ℂ → Path ℂ) :=
  Measurable.of_eval fun h => measurable_pi_apply (h + 1)

theorem frozenErgodic : frozenErgodicStatement := by
  intro z
  change Ergodic shift (Measure.dirac (constantPath z))
  refine ⟨⟨shift_measurable, by rw [Measure.map_dirac' shift_measurable]; rfl⟩, ⟨?_⟩⟩
  intro A _ _
  rw [eventuallyEmptyOrUniv_iff, ae_dirac_eq]
  by_cases hz : constantPath z ∈ A
  · exact Or.inl (hz)
  · exact Or.inr (hz)

private theorem topSingleton (z : Circle) :
    (TopMomentsSpec.fixedTopLaw 1 1 : Measure Circle) {z} = 0 := by
  change Measure.map (fun u : ℝ => 1 * Circle.exp (1 * Real.log u))
    (TopMomentsSpec.uniformUnit : Measure ℝ) {z} = 0
  simp only [one_mul]
  change Measure.map (Circle.exp ∘ Real.log) (TopMomentsSpec.uniformUnit : Measure ℝ) {z} = 0
  rw [← Measure.map_map Circle.exp.continuous.measurable Real.measurable_log,
    Measure.map_apply Circle.exp.continuous.measurable (measurableSet_singleton z)]
  have hd := fixedTopAngleDensity 1 one_ne_zero
  simp only [one_mul] at hd
  rw [hd]
  apply withDensity_absolutelyContinuous
  apply Measure.restrict_le_self.absolutelyContinuous
  apply Set.Countable.measure_zero
  obtain ⟨x, rfl⟩ := Circle.exp_surjective z
  refine (Set.countable_range (fun m : ℤ => x + m * (2 * Real.pi))).mono ?_
  intro y hy
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.mp hy
  exact ⟨m, hm.symm⟩

theorem randomConstantDecomposition : decompositionStatement := by
  let μ : Measure (Path ℂ) := randomConstant
  let v : Path ℂ → ℂ := fun x => x 0
  let c : ℂ → Path ℂ := fun w _ => w
  have hc : Measurable c := Measurable.of_eval fun _ => measurable_id
  have hv : Measurable v := measurable_pi_apply 0
  let κ := Kernel.deterministic c hc
  have hμ : μ = Measure.map constantPath (TopMomentsSpec.fixedTopLaw 1 1 : Measure Circle) := rfl
  have hfix : ∀ᵐ x ∂μ, shift x = x ∧ c (v x) = x := by
    rw [hμ, ae_map_iff constantPath_continuous.measurable.aemeasurable]
    · exact Eventually.of_forall fun _ => ⟨rfl, rfl⟩
    · exact (measurableSet_eq_fun shift_measurable measurable_id).inter
        (measurableSet_eq_fun (hc.comp hv) measurable_id)
  have hpres : MeasurePreserving shift μ μ :=
    ⟨shift_measurable, (Measure.map_congr (hfix.mono fun _ h => h.1)).trans Measure.map_id⟩
  refine ⟨hpres, κ, inferInstance, ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · apply Measurable.eventuallyMeasurable
    intro B hB
    refine ⟨hv hB, ?_⟩
    filter_upwards [hfix] with x hx
    change (v (shift x) ∈ B) = (v x ∈ B)
    rw [hx.1]
  · intro A hA
    have hm : MeasurableSet A := hA.1
    refine ⟨c ⁻¹' A, hc hm, ?_⟩
    filter_upwards [hfix] with x hx
    change (x ∈ A) = (c (v x) ∈ A)
    rw [hx.2]
  · change (μ.map v) ⊗ₘ κ = μ.map (fun x => (v x, x))
    have hp : Measurable (fun a : ℂ => (a, c a)) := measurable_id.prodMk hc
    rw [Measure.compProd_deterministic hc, Measure.map_map hp hv]
    apply Measure.map_congr
    filter_upwards [hfix] with x hx
    exact congrArg (Prod.mk (v x)) hx.2
  · intro z
    exact Kernel.deterministic_apply hc _
  · letI : MeasurableSpace (ProcessLaw ℂ) := borel (ProcessLaw ℂ)
    let : BorelSpace (ProcessLaw ℂ) := ⟨rfl⟩
    have hm : Measurable frozenLaw :=
      (continuous_diracProba.comp constantPath_continuous).measurable
    constructor
    · let g : Path ℂ → ProcessLaw ℂ := fun x => diracProba (c (v x))
      have hg : Measurable g :=
        (continuous_diracProba.comp (continuous_pi fun _ => continuous_apply (0 : ℤ))).measurable
      have hκg (x : Path ℂ) :
          (⟨κ (v x), inferInstance⟩ : ProcessLaw ℂ) = g x := by
        apply ProbabilityMeasure.toMeasure_injective
        exact Kernel.deterministic_apply hc _
      change Measure.map frozenLaw (TopMomentsSpec.fixedTopLaw 1 1 : Measure Circle) =
        @Measure.map (Path ℂ) (ProcessLaw ℂ) inferInstance (borel (ProcessLaw ℂ))
          (fun x => ⟨κ (v x), inferInstance⟩) μ
      simp only [hκg]
      rw [hμ, Measure.map_map hg constantPath_continuous.measurable]
      rfl
    · intro ν
      change (Measure.map frozenLaw (TopMomentsSpec.fixedTopLaw 1 1 : Measure Circle)) {ν} = 0
      rw [Measure.map_apply hm (measurableSet_singleton ν)]
      by_cases h : ∃ z, frozenLaw z = ν
      · obtain ⟨z, rfl⟩ := h
        have hi : Function.Injective frozenLaw :=
          injective_diracProba.comp (fun x y hxy => Subtype.ext (congrFun hxy 0))
        have hp : frozenLaw ⁻¹' {frozenLaw z} = {z} := by
          ext x
          exact hi.eq_iff
        rw [hp]
        exact topSingleton z
      · have hempty : frozenLaw ⁻¹' {ν} = ∅ := by
          ext z
          exact iff_false_intro (fun hz => h ⟨z, hz⟩)
        rw [hempty, measure_empty]

private theorem countBad {a M : ℕ} (ha : 0 < a) (hM : a ≤ M)
    (bad : ℕ → Prop) [DecidablePred bad]
    (hbad : ∀ n, 0 < n → bad n ∨ bad (a * n)) :
    M ≤ (4 * a) * ((Finset.Icc 1 M).filter bad).card := by
  let P := Finset.Icc 1 (M / a)
  let B := (Finset.Icc 1 M).filter bad
  have hsub : P ⊆ Finset.Icc 1 M := by
    intro n hn
    obtain ⟨hn₁, hn₂⟩ := Finset.mem_Icc.mp hn
    exact Finset.mem_Icc.mpr ⟨hn₁, hn₂.trans (Nat.div_le_self _ _)⟩
  have hleft : (P.filter bad).card ≤ B.card :=
    Finset.card_le_card (Finset.filter_subset_filter _ hsub)
  have hright : (P.filter fun n => ¬ bad n).card ≤ B.card := by
    apply Finset.card_le_card_of_injOn (a * ·)
    · intro n hn
      obtain ⟨hnP, hnot⟩ := Finset.mem_filter.mp hn
      obtain ⟨hn₁, hn₂⟩ := Finset.mem_Icc.mp hnP
      refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.mul_pos ha hn₁, ?_⟩,
        (hbad n hn₁).resolve_left hnot⟩
      exact (Nat.mul_le_mul_left _ hn₂).trans (Nat.mul_div_le _ _)
    · intro n _ m _ h
      exact Nat.mul_left_cancel ha h
  have hcard : M / a ≤ 2 * B.card := by
    have h := Finset.card_filter_add_card_filter_not (s := P) bad
    have hp : P.card = M / a := by simp [P]
    omega
  have hdiv : 0 < M / a := Nat.div_pos hM ha
  calc
    M ≤ a * (M / a + 1) := by
      calc
        M = a * (M / a) + M % a := (Nat.div_add_mod M a).symm
        _ ≤ a * (M / a) + a := Nat.add_le_add_left (Nat.mod_lt M ha).le _
        _ = a * (M / a + 1) := by rw [Nat.mul_add, mul_one]
    _ ≤ a * (2 * (M / a)) := Nat.mul_le_mul_left _ (by omega)
    _ ≤ a * (2 * (2 * B.card)) := by gcongr
    _ = (4 * a) * B.card := by ring

private theorem prefixBadMass (M : Positive) (f : Positive → ℂ) (F : Set (Path ℂ))
    (hF : MeasurableSet F) :
    let bad := fun n : ℕ => ShiftLimits.ProcessSpec.shiftedRow (extend f) n ∈ F
    ∀ [DecidablePred bad], (empiricalLaw (extend f) M : Measure (Path ℂ)) F =
      (((Finset.Icc 1 (M : ℕ)).filter bad).card : ℝ≥0∞) / (M : ℕ) := by
  classical
  intro bad _
  let P := Finset.Icc 1 (M : ℕ)
  let B := P.filter bad
  have hm : Measurable (ShiftLimits.ProcessSpec.shiftedRow (extend f)) :=
    Measurable.of_discrete
  change Measure.map _ (ProbabilityMeasure.toMeasure (uniformPrefix M)) F = _
  rw [Measure.map_apply hm hF]
  change ProbabilityTheory.uniformOn (Set.Icc 1 (M : ℕ)) {n | bad n} = _
  rw [← Finset.coe_Icc]
  change ProbabilityTheory.uniformOn (P : Set ℕ) {n | bad n} = _
  have hrestrict : (P : Set ℕ) ∩ {n | bad n} = (B : Set ℕ) := by
    ext n
    simp [B]
  have heq : uniformOn (P : Set ℕ) {n | bad n} = uniformOn (P : Set ℕ) (B : Set ℕ) := by
    have hBP : (B : Set ℕ) ⊆ ↑P := Finset.coe_subset.mpr (Finset.filter_subset _ _)
    simp only [uniformOn, cond_apply P.measurableSet, hrestrict, Set.inter_eq_right.mpr hBP]
  rw [heq, uniformOn_apply_finset, Finset.inter_eq_right.mpr (Finset.filter_subset _ _)]
  simp [P]

private theorem oneEmpirical (M : Positive) :
    empiricalLaw (extend (fun _ : Positive => (1 : ℂ))) M = frozenLaw 1 := by
  apply ProbabilityMeasure.toMeasure_injective
  have hrow : ShiftLimits.ProcessSpec.shiftedRow (extend (fun _ : Positive => (1 : ℂ))) =
      fun _ : ℕ => constantPath 1 := by
    funext n i
    simp [ShiftLimits.ProcessSpec.shiftedRow, ShiftSpec.extend, constantPath]
  change Measure.map _ (uniformPrefix M : Measure ℕ) = Measure.dirac _
  rw [hrow, Measure.map_const, measure_univ, one_smul]

private theorem oneLimit {N : ℕ → Positive} (hN : Tendsto (fun j => (N j : ℕ)) atTop atTop) :
    IsOrdinaryShiftLimitAlong (fun _ : Positive => (1 : ℂ)) N (frozenLaw 1) := by
  refine ⟨hN, ?_⟩
  simpa only [ShiftLimits.ProcessSpec.WeakConverges, oneEmpirical] using
    (tendsto_const_nhds : Tendsto (fun _ : ℕ => frozenLaw 1) atTop (𝓝 (frozenLaw 1)))

private theorem onlyOne {z : Circle} {f : Positive → ℂ} {N : ℕ → Positive}
    (hmul : IsCompletelyMultiplicative f)
    (hlim : IsOrdinaryShiftLimitAlong f N (frozenLaw z)) : z = 1 := by
  classical
  have hfa (a : Positive) : f a = 1 := by
    by_contra ha
    have hz : (z : ℂ) ≠ 0 := by exact Circle.coe_ne_zero z
    let D : ℝ := ‖f a * (z : ℂ) - z‖
    have hD : D > 0 := by
      apply norm_pos_iff.mpr
      have hp := mul_ne_zero (sub_ne_zero.mpr ha) hz
      simpa only [sub_mul, one_mul] using hp
    let ε : ℝ := D / (‖f a‖ + 1)
    have hε : 0 < ε := div_pos hD (by positivity)
    have hεeq : (‖f a‖ + 1) * ε = D := by
      dsimp [ε]
      field_simp
    let F : Set (Path ℂ) := {x | ε ≤ ‖x 0 - (z : ℂ)‖}
    have hF : IsClosed F := isClosed_le continuous_const (by fun_prop)
    let bad : ℕ → Prop := fun n => ShiftLimits.ProcessSpec.shiftedRow (extend f) n ∈ F
    have hcases (n : ℕ) (hn : 0 < n) : bad n ∨ bad ((a : ℕ) * n) := by
      let b : Positive := ⟨n, hn⟩
      have eval (c : Positive) :
          ShiftLimits.ProcessSpec.shiftedRow (extend f) (c : ℕ) 0 = f c := by
        change ShiftSpec.extend f (((c : ℕ) : ℤ) + 0) = f c
        rw [add_zero]
        unfold ShiftSpec.extend
        rw [dite_eq_left (by exact_mod_cast c.pos)]
        rfl
      change (ε ≤ ‖ShiftLimits.ProcessSpec.shiftedRow (extend f) (b : ℕ) 0 - z‖) ∨
        (ε ≤ ‖ShiftLimits.ProcessSpec.shiftedRow (extend f) ((a * b : Positive) : ℕ) 0 - z‖)
      rw [eval, eval, hmul]
      by_contra hh
      push Not at hh
      have htriangle : D ≤ ‖f a‖ * ‖f b - (z : ℂ)‖ + ‖f a * f b - z‖ := by
        calc
          D ≤ ‖f a * (z : ℂ) - f a * f b‖ + ‖f a * f b - z‖ := by simpa only [dist_eq_norm] using dist_triangle (f a * (z : ℂ)) (f a * f b) (z : ℂ)
          _ = _ := by rw [← mul_sub, norm_mul, norm_sub_rev (z : ℂ) (f b)]
      have hsmall := mul_le_mul_of_nonneg_left hh.1.le (norm_nonneg (f a))
      linarith
    let k : ℝ≥0∞ := (4 * (a : ℕ) : ℕ)
    have hk₀ : k ≠ 0 := by simp [k, a.ne_zero]
    have hkTop : k ≠ ∞ := ENNReal.natCast_ne_top _
    have hm : ∀ᶠ j in atTop, (a : ℕ) ≤ (N j : ℕ) := hlim.1.eventually_ge_atTop _
    have hmass : ∀ᶠ j in atTop, k⁻¹ ≤ (empiricalLaw (extend f) (N j) : Measure _) F := by
      filter_upwards [hm] with j hj
      rw [prefixBadMass (N j) f F hF.measurableSet]
      change k⁻¹ ≤ (((Finset.Icc 1 (N j : ℕ)).filter bad).card : ℝ≥0∞) / (N j : ℕ)
      rw [(ENNReal.le_div_iff_mul_le (Or.inl (by simp [(N j).ne_zero]))
        (Or.inl (ENNReal.natCast_ne_top _)))]
      calc
        k⁻¹ * (N j : ℕ) ≤ k⁻¹ * (k * (((Finset.Icc 1 (N j : ℕ)).filter bad).card : ℝ≥0∞)) := by
          gcongr
          dsimp [k]
          exact_mod_cast countBad a.pos hj bad hcases
        _ = _ := by rw [← mul_assoc, ENNReal.inv_mul_cancel hk₀ hkTop, one_mul]
    have hbound := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hlim.2 hF
    have hzero : (frozenLaw z : Measure (Path ℂ)) F = 0 := by
      change Measure.dirac (constantPath z) F = 0
      rw [Measure.dirac_apply' _ hF.measurableSet, indicator_of_notMem]
      simpa [F, constantPath] using hε
    rw [hzero] at hbound
    have hpos : 0 < k⁻¹ := ENNReal.inv_pos.mpr hkTop
    exact (hpos.not_ge <| (le_limsup_of_frequently_le hmass.frequently (by isBoundedDefault)).trans hbound)
  have hLaw := oneLimit hlim.1
  have hfun : f = fun _ => 1 := funext hfa
  rw [hfun] at hlim
  have hEq := tendsto_nhds_unique hlim.2 hLaw.2
  exact Subtype.ext (congrFun (injective_diracProba hEq) 0)

theorem realizableFrozen : realizableStatement := by
  intro z
  constructor
  · rintro ⟨f, N, hmul, hlim⟩
    exact onlyOne hmul hlim
  · rintro rfl
    refine ⟨fun _ => 1, cutoff, fun _ _ => by simp, cutoffDiverges, ?_⟩
    exact (oneLimit cutoffDiverges).2

theorem almostNoFrozenRealization : almostNoneStatement := by
  change ∀ᵐ z ∂(TopMomentsSpec.fixedTopLaw 1 1 : Measure Circle), _
  have h : ∀ᵐ z ∂(TopMomentsSpec.fixedTopLaw 1 1 : Measure Circle), z ∉ ({1} : Set Circle) :=
    ae_iff.mpr (by simpa using topSingleton 1)
  filter_upwards [h] with z hz
  exact fun hreal => hz ((realizableFrozen z).mp hreal)

end
end ComplexShiftLimits.ConstantExample
