import MathGenome.Internal.ShiftLimits.ShiftLimits.Words.CodeBound
import MathGenome.Internal.ShiftLimits.ShiftLimits.Entropy.ArcRate
import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Words.GapLimit

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace ShiftLimits

noncomputable section

open private letterEntropy_map letterEntropy_pair_le measurePreserving_translate
  from MathGenome.Internal.ShiftLimits.ShiftLimits.Laws.PastRate
open private pooledResidual_apply groupingClassEntropy_nonneg integrable_binary_arc
  from MathGenome.Internal.ShiftLimits.ShiftLimits.Words.CodeBound
open private measurableSet_translatedArc arcProbability_mem_Icc continuous_binaryEntropy
  from MathGenome.Internal.ShiftLimits.ShiftLimits.Entropy.ArcContinuity
open private wordEntropy_bounds from MathGenome.Internal.ShiftLimits.ShiftLimits.Entropy.ArcRate

private theorem letterEntropyReal_comp_injective {Ω A B : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (f : Ω → A) (g : A → B) (hg : Function.Injective g) :
    OrdinaryV89.ApEntropyDefsSpec.letterEntropyReal P (g ∘ f) =
      OrdinaryV89.ApEntropyDefsSpec.letterEntropyReal P f := by
  classical
  simp only [OrdinaryV89.ApEntropyDefsSpec.letterEntropyReal,
    OrdinaryV89.ApEntropyDefsSpec.letterEntropy, OrdinaryV89.ApEntropyDefsSpec.entropy]
  congr 1
  let term := fun b => ENNReal.ofReal (Real.negMulLog
    (OrdinaryV89.ApEntropyDefsSpec.letterLaw P (g ∘ f) b))
  calc
    ∑' b, term b = ∑' b : range g, term b := by
      rw [tsum_subtype]
      apply tsum_congr
      intro b
      by_cases hb : b ∈ range g
      · simp [hb]
      · have he : (g ∘ f) ⁻¹' {b} = ∅ := by
          ext x
          simp only [mem_preimage, mem_singleton_iff, Function.comp_apply, mem_empty_iff_false]
          exact iff_false_intro fun h => hb ⟨f x, h⟩
        simp [term, hb, OrdinaryV89.ApEntropyDefsSpec.letterLaw, he]
    _ = ∑' a, term (g a) := ((Equiv.ofInjective g hg).tsum_eq _).symm
    _ = _ := by
      apply tsum_congr
      intro a
      have he : (g ∘ f) ⁻¹' {g a} = f ⁻¹' {a} := by
        ext x
        simp [hg.eq_iff]
      simp [term, OrdinaryV89.ApEntropyDefsSpec.letterLaw, he]

private theorem groupingEntropy_eq {m : ℕ} (W : ProbabilityMeasure (CircleWord m))
    (c : WordGrouping m) :
    groupingClassEntropy (groupingJointLaw W c) =
      OrdinaryV89.ApEntropyDefsSpec.letterEntropyReal (W : Measure _) c.val / Real.log 2 := by
  unfold groupingClassEntropy GroupingSpec.groupingClassEntropy
    groupingJointLaw GroupingSpec.groupingJointLaw
  congr 1
  change OrdinaryV89.ApEntropyDefsSpec.entropyReal _ = OrdinaryV89.ApEntropyDefsSpec.entropyReal _
  apply congrArg OrdinaryV89.ApEntropyDefsSpec.entropyReal
  funext w
  unfold OrdinaryV89.ApEntropyDefsSpec.letterLaw
  have hg : Measurable (fun x => (x, c.val x)) := measurable_id.prodMk c.property.1
  rw [ProbabilityMeasure.map_apply' _ hg.aemeasurable
    (measurable_snd (measurableSet_singleton w))]
  rfl

private def leftWord {m n : ℕ} (w : CircleWord (m + n)) : CircleWord m :=
  fun i => w (Fin.castAdd n i)

private def rightWord {m n : ℕ} (w : CircleWord (m + n)) : CircleWord n :=
  fun i => w (Fin.natAdd m i)

private theorem measurable_leftWord (m n : ℕ) : Measurable (@leftWord m n) :=
  measurable_pi_iff.mpr fun i => measurable_pi_apply (Fin.castAdd n i)

private theorem measurable_rightWord (m n : ℕ) : Measurable (@rightWord m n) :=
  measurable_pi_iff.mpr fun i => measurable_pi_apply (Fin.natAdd m i)

private def appendGrouping {m n : ℕ} (c : WordGrouping m) (d : WordGrouping n) :
    WordGrouping (m + n) := by
  refine ⟨fun w => Fin.append (c.val (leftWord w)) (d.val (rightWord w)), ?_, ?_⟩
  · apply measurable_pi_iff.mpr
    intro i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simpa only [Fin.append_left, Function.comp_def] using
        (measurable_pi_apply j).comp (c.property.1.comp (measurable_leftWord m n))
    · simpa only [Fin.append_right, Function.comp_def] using
        (measurable_pi_apply j).comp (d.property.1.comp (measurable_rightWord m n))
  · refine ((c.property.2.prod d.property.2).image
        (fun p : CircleWord m × CircleWord n => Fin.append p.1 p.2)).subset ?_
    rintro _ ⟨w, rfl⟩
    exact ⟨(c.val (leftWord w), d.val (rightWord w)),
      ⟨mem_range_self _, mem_range_self _⟩, rfl⟩

private theorem appendGrouping_entropy {m n : ℕ}
    (W : ProbabilityMeasure (CircleWord (m + n))) (c : WordGrouping m) (d : WordGrouping n) :
    groupingClassEntropy (groupingJointLaw W (appendGrouping c d)) ≤
      groupingClassEntropy (groupingJointLaw (W.map (@leftWord m n)) c) +
      groupingClassEntropy (groupingJointLaw (W.map (@rightWord m n)) d) := by
  let A := range c.val
  let B := range d.val
  let : Finite A := c.property.2.to_subtype
  let : Finite B := d.property.2.to_subtype
  let c' (w : CircleWord m) : A := ⟨c.val w, mem_range_self w⟩
  let d' (w : CircleWord n) : B := ⟨d.val w, mem_range_self w⟩
  have hc : Measurable c' := c.property.1.subtype_mk
  have hd : Measurable d' := d.property.1.subtype_mk
  let join (p : A × B) : CircleWord (m + n) := Fin.append p.1.val p.2.val
  have hj : Function.Injective join := by
    intro x y h
    apply Prod.ext
    · apply Subtype.ext
      funext i
      simpa [join] using congrFun h (Fin.castAdd n i)
    · apply Subtype.ext
      funext i
      simpa [join] using congrFun h (Fin.natAdd m i)
  rw [groupingEntropy_eq, groupingEntropy_eq, groupingEntropy_eq]
  rw [show (appendGrouping c d).val =
      join ∘ (fun w => (c' (leftWord w), d' (rightWord w))) from rfl,
    letterEntropyReal_comp_injective _ _ _ hj,
    show c.val = Subtype.val ∘ c' from rfl,
    letterEntropyReal_comp_injective _ _ _ Subtype.val_injective,
    show d.val = Subtype.val ∘ d' from rfl,
    letterEntropyReal_comp_injective _ _ _ Subtype.val_injective]
  change letterEntropyBits (W : Measure _) (fun w => (c' (leftWord w), d' (rightWord w))) ≤
    letterEntropyBits (W.map (@leftWord m n) : Measure _) c' +
      letterEntropyBits (W.map (@rightWord m n) : Measure _) d'
  have hleft : MeasurePreserving (@leftWord m n) (W : Measure _)
      (W.map (@leftWord m n) : Measure _) := ⟨measurable_leftWord m n, rfl⟩
  have hright : MeasurePreserving (@rightWord m n) (W : Measure _)
      (W.map (@rightWord m n) : Measure _) := ⟨measurable_rightWord m n, rfl⟩
  rw [← letterEntropy_map hleft hc, ← letterEntropy_map hright hd]
  exact letterEntropy_pair_le _ (hc.comp (measurable_leftWord m n))
    (hd.comp (measurable_rightWord m n))

/-- The sum of coordinate residual masses before dividing by the word length. -/
private def residualMass {m : ℕ} (W : ProbabilityMeasure (CircleWord m))
    (c : WordGrouping m) (s : Set Circle) : ℝ :=
  ∑ i : Fin m, (W : Measure _).real ((fun w => w i * (c.val w i)⁻¹) ⁻¹' s)

private theorem residualMass_bounds {m : ℕ} (W : ProbabilityMeasure (CircleWord m))
    (c : WordGrouping m) (s : Set Circle) :
    0 ≤ residualMass W c s ∧ residualMass W c s ≤ m := by
  constructor
  · exact Finset.sum_nonneg fun _ _ => measureReal_nonneg
  · calc
      _ ≤ ∑ _i : Fin m, (1 : ℝ) := Finset.sum_le_sum fun _ _ => measureReal_le_one
      _ = m := by simp

private theorem pooledResidual_real {m : ℕ} [NeZero m] (W : ProbabilityMeasure (CircleWord m))
    (c : WordGrouping m) {s : Set Circle} (hs : MeasurableSet s) :
    (pooledResidual (groupingJointLaw W c) : Measure Circle).real s =
      residualMass W c s / m := by
  rw [measureReal_def, pooledResidual_apply _ hs, ENNReal.toReal_mul, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, div_eq_mul_inv]
  congr 1
  rw [ENNReal.toReal_sum (fun _ _ => measure_ne_top _ _)]
  apply Finset.sum_congr rfl
  intro i _
  have hg : Measurable (fun x => (x, c.val x)) := measurable_id.prodMk c.property.1
  have hi : Measurable (fun p : CircleWord m × CircleWord m => p.1 i * (p.2 i)⁻¹) :=
    ((measurable_pi_apply i).comp measurable_fst).mul
      (((measurable_pi_apply i).comp measurable_snd).inv)
  unfold groupingJointLaw GroupingSpec.groupingJointLaw
  rw [ProbabilityMeasure.map_apply' _ hg.aemeasurable (hi hs)]
  rfl

private theorem appendGrouping_residual {m n : ℕ}
    (W : ProbabilityMeasure (CircleWord (m + n))) (c : WordGrouping m) (d : WordGrouping n)
    {s : Set Circle} (hs : MeasurableSet s) :
    residualMass W (appendGrouping c d) s =
      residualMass (W.map (@leftWord m n)) c s + residualMass (W.map (@rightWord m n)) d s := by
  unfold residualMass
  rw [Fin.sum_univ_add]
  congr 1
  · apply Finset.sum_congr rfl
    intro i _
    have hi : Measurable (fun w => w i * (c.val w i)⁻¹) :=
      (measurable_pi_apply i).mul (((measurable_pi_apply i).comp c.property.1).inv)
    rw [measureReal_def, measureReal_def, ProbabilityMeasure.map_apply'
      _ (measurable_leftWord m n).aemeasurable (hi hs)]
    simp only [appendGrouping, Fin.append_left]
    rfl
  · apply Finset.sum_congr rfl
    intro i _
    have hi : Measurable (fun w => w i * (d.val w i)⁻¹) :=
      (measurable_pi_apply i).mul (((measurable_pi_apply i).comp d.property.1).inv)
    rw [measureReal_def, measureReal_def, ProbabilityMeasure.map_apply'
      _ (measurable_rightWord m n).aemeasurable (hi hs)]
    simp only [appendGrouping, Fin.append_right]
    rfl

private theorem leftWord_law (μ : ProcessLaw Circle) (m n : ℕ) :
    (wordLaw (m + n) μ).map (@leftWord m n) = wordLaw m μ := by
  apply Subtype.ext
  exact Measure.map_map (measurable_leftWord _ _) (measurable_word _)

private theorem rightWord_law (μ : ProcessLaw Circle) (hμ : Stationary μ) (m n : ℕ) :
    (wordLaw (m + n) μ).map (@rightWord m n) = wordLaw n μ := by
  apply Subtype.ext
  change Measure.map _ (Measure.map _ (μ : Measure (Path Circle))) = _
  rw [Measure.map_map (measurable_rightWord _ _) (measurable_word _)]
  let S : Path Circle → Path Circle := fun x i => x (i + (m : ℤ))
  have hS : MeasurePreserving S (μ : Measure (Path Circle)) μ :=
    measurePreserving_translate μ hμ (m : ℤ)
  have he : (@rightWord m n) ∘ word (m + n) = word n ∘ S := by
    funext x i
    change x ((m + (i : ℕ) : ℕ) : ℤ) = x ((i : ℕ) + (m : ℤ))
    push_cast
    rw [add_comm]
  rw [he, ← Measure.map_map (measurable_word n) hS.measurable, hS.map_eq]
  rfl

private def trivialGrouping (m : ℕ) : WordGrouping m :=
  ⟨fun _ => 1, measurable_const, by simp⟩

private theorem trivialGrouping_entropy {m : ℕ} (W : ProbabilityMeasure (CircleWord m)) :
    groupingClassEntropy (groupingJointLaw W (trivialGrouping m)) = 0 := by
  classical
  rw [groupingEntropy_eq]
  have hl : OrdinaryV89.ApEntropyDefsSpec.letterLaw (W : Measure _) (trivialGrouping m).val =
      fun w => if w = 1 then 1 else 0 := by
    funext w
    by_cases h : w = 1
    · subst w
      simp [OrdinaryV89.ApEntropyDefsSpec.letterLaw, trivialGrouping]
    · have he : (trivialGrouping m).val ⁻¹' {w} = ∅ := by ext x; simp [trivialGrouping, Ne.symm h]
      simp [OrdinaryV89.ApEntropyDefsSpec.letterLaw, h, he]
  simp [OrdinaryV89.ApEntropyDefsSpec.letterEntropyReal,
    OrdinaryV89.ApEntropyDefsSpec.letterEntropy, OrdinaryV89.ApEntropyDefsSpec.entropy, hl,
    apply_ite Real.negMulLog]

/-- Place the same rule on each complete block and assign phase one on the remainder. -/
private theorem repeat_grouping (μ : ProcessLaw Circle) (hμ : Stationary μ)
    {l : ℕ} (c : WordGrouping l) (q r : ℕ) :
    ∃ d : WordGrouping (r + l * q),
      groupingClassEntropy (groupingJointLaw (wordLaw (r + l * q) μ) d) ≤
        (q : ℝ) * groupingClassEntropy (groupingJointLaw (wordLaw l μ) c) ∧
      ∀ s : Set Circle, MeasurableSet s →
        residualMass (wordLaw (r + l * q) μ) d s =
          (q : ℝ) * residualMass (wordLaw l μ) c s +
            residualMass (wordLaw r μ) (trivialGrouping r) s := by
  induction q with
  | zero =>
    simp only [Nat.cast_zero, zero_mul, zero_add]
    exact ⟨trivialGrouping r, (trivialGrouping_entropy _).le, fun _ _ => rfl⟩
  | succ q ih =>
    obtain ⟨d, hd, hr⟩ := ih
    rw [Nat.mul_succ, ← add_assoc, add_comm (r + l * q) l]
    refine ⟨appendGrouping c d, ?_, ?_⟩
    · have h := appendGrouping_entropy (wordLaw (l + (r + l * q)) μ) c d
      rw [leftWord_law, rightWord_law μ hμ] at h
      push_cast
      linarith
    · intro s hs
      rw [appendGrouping_residual _ _ _ hs, leftWord_law, rightWord_law μ hμ, hr s hs]
      push_cast
      ring

private theorem repeat_grouping_div (μ : ProcessLaw Circle) (hμ : Stationary μ)
    {l : ℕ} (c : WordGrouping l) (m : ℕ) :
    ∃ d : WordGrouping m,
      groupingClassEntropy (groupingJointLaw (wordLaw m μ) d) ≤
        ((m / l : ℕ) : ℝ) * groupingClassEntropy (groupingJointLaw (wordLaw l μ) c) ∧
      ∀ s : Set Circle, MeasurableSet s →
        residualMass (wordLaw m μ) d s =
          ((m / l : ℕ) : ℝ) * residualMass (wordLaw l μ) c s +
            residualMass (wordLaw (m % l) μ) (trivialGrouping (m % l)) s := by
  let q := m / l
  let r := m % l
  have hm : r + l * q = m := (add_comm _ _).trans (Nat.div_add_mod m l)
  change ∃ d : WordGrouping m, _ ≤ (q : ℝ) * _ ∧ ∀ s : Set Circle, MeasurableSet s →
    _ = (q : ℝ) * _ + residualMass (wordLaw r μ) (trivialGrouping r) s
  exact hm ▸ repeat_grouping μ hμ c q r

private theorem repeat_probability_error {m l : ℕ} [NeZero m] [NeZero l]
    (μ : ProcessLaw Circle) {c : WordGrouping l} {d : WordGrouping m} {s : Set Circle}
    (hs : MeasurableSet s)
    (h : residualMass (wordLaw m μ) d s =
          ((m / l : ℕ) : ℝ) * residualMass (wordLaw l μ) c s +
            residualMass (wordLaw (m % l) μ) (trivialGrouping (m % l)) s) :
    |(pooledResidual (groupingJointLaw (wordLaw m μ) d) : Measure Circle).real s -
        (pooledResidual (groupingJointLaw (wordLaw l μ) c) : Measure Circle).real s| ≤
      ((m % l : ℕ) : ℝ) / m := by
  let p := (pooledResidual (groupingJointLaw (wordLaw l μ) c) : Measure Circle).real s
  have hp : p ∈ Icc (0 : ℝ) 1 := ⟨measureReal_nonneg, measureReal_le_one⟩
  have hl : residualMass (wordLaw l μ) c s = p * l := by
    rw [show p = _ from pooledResidual_real _ _ hs, div_mul_cancel₀ _ (by exact_mod_cast NeZero.ne l)]
  have hm : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m)
  have he : ((m / l : ℕ) : ℝ) * (l : ℝ) + ((m % l : ℕ) : ℝ) = m := by
    exact_mod_cast Nat.div_add_mod' m l
  let t := residualMass (wordLaw (m % l) μ) (trivialGrouping (m % l)) s
  have ht : 0 ≤ t ∧ t ≤ ((m % l : ℕ) : ℝ) := residualMass_bounds _ _ _
  have hd : (pooledResidual (groupingJointLaw (wordLaw m μ) d) : Measure Circle).real s - p =
      (t - ((m % l : ℕ) : ℝ) * p) / m := by
    rw [pooledResidual_real _ _ hs, h, hl]
    change (_ + t) / (m : ℝ) - p = _
    field_simp
    linear_combination p * he
  rw [hd, abs_div, abs_of_pos hm]
  apply div_le_div_of_nonneg_right _ hm.le
  have hb := mul_le_mul_of_nonneg_left hp.2 (Nat.cast_nonneg (m % l) : (0 : ℝ) ≤ _)
  have hn := mul_nonneg (Nat.cast_nonneg (m % l) : (0 : ℝ) ≤ _) hp.1
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private theorem arcEntropy_limit_of_probability {α : ℝ} (hα : IsArcLength α)
    (ρ : ℕ → ProbabilityMeasure Circle) (ν : ProbabilityMeasure Circle)
    (h : ∀ u, Tendsto (fun n => ArcSpec.arcProbability α (ρ n) u) atTop
      (𝓝 (ArcSpec.arcProbability α ν u))) :
    Tendsto (fun n => arcEntropy α (ρ n)) atTop (𝓝 (arcEntropy α ν)) := by
  change Tendsto (fun n => ∫ u, EntropySpec.binaryEntropy (ArcSpec.arcProbability α (ρ n) u)
      ∂(circleHaar : Measure Circle)) atTop
    (𝓝 (∫ u, EntropySpec.binaryEntropy (ArcSpec.arcProbability α ν u) ∂(circleHaar : Measure Circle)))
  refine tendsto_integral_of_dominated_convergence (fun _ => 1)
    (fun n => (integrable_binary_arc hα (ρ n)).aestronglyMeasurable) (integrable_const _) ?_ ?_
  · intro n
    filter_upwards [] with u
    have hp := arcProbability_mem_Icc α (ρ n) u
    have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
    rw [EntropySpec.binaryEntropy, ← Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub,
      Real.norm_of_nonneg (div_nonneg (Real.binEntropy_nonneg hp.1 hp.2) hl.le)]
    exact (div_le_one hl).mpr Real.binEntropy_le_log_two
  · exact Eventually.of_forall fun u => (continuous_binaryEntropy.tendsto _).comp (h u)

private theorem groupingCosts_bdd {m : ℕ} [NeZero m]
    {α coefficient : ℝ} (hα : IsArcLength α) (hcoef : 1 < coefficient)
    (W : ProbabilityMeasure (CircleWord m)) :
    BddBelow (range fun c : WordGrouping m => groupingCost α coefficient (groupingJointLaw W c)) := by
  refine ⟨arcWordEntropy α W, ?_⟩
  rintro _ ⟨c, rfl⟩
  let Γ : RandomizedGrouping W := ⟨_, groupingJointLaw_admissible W c⟩
  have h := groupingCostSubWordEntropy α coefficient hα W Γ
  exact sub_nonneg.mp ((mul_nonneg (sub_nonneg.mpr hcoef.le) (groupingClassEntropy_nonneg W Γ)).trans h)

private theorem eventually_infimum_lt_of_cost {α coefficient : ℝ} (hα : IsArcLength α)
    (hcoef : 1 < coefficient) (μ : ProcessLaw Circle) (hμ : Stationary μ)
    {l : ℕ} [NeZero l] (c : WordGrouping l) {a : ℝ}
    (ha : groupingCost α coefficient (groupingJointLaw (wordLaw l μ) c) / l < a) :
    ∀ᶠ n : ℕ in atTop, groupingInfimum α coefficient (wordLaw (n + 1) μ) / (n + 1 : ℕ) < a := by
  choose d hd hr using repeat_grouping_div μ hμ c
  let ν := pooledResidual (groupingJointLaw (wordLaw l μ) c)
  let ρ (n : ℕ) := pooledResidual (groupingJointLaw (wordLaw (n + 1) μ) (d (n + 1)))
  have hρ : Tendsto (fun n => arcEntropy α (ρ n)) atTop (𝓝 (arcEntropy α ν)) := by
    apply arcEntropy_limit_of_probability hα
    intro u
    have hlim := (tendsto_mod_div_atTop_nhds_zero_nat (Nat.pos_of_ne_zero (NeZero.ne l))).comp
      (tendsto_add_atTop_nat 1)
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hlim ε hε
    refine ⟨N, fun n hn => ?_⟩
    have hbound := repeat_probability_error μ (measurableSet_translatedArc hα u)
      (hr (n + 1) _ (measurableSet_translatedArc hα u))
    rw [Real.dist_eq]
    apply hbound.trans_lt
    have hb := hN n hn
    change dist (((((n + 1) % l : ℕ) : ℝ) / (n + 1 : ℕ))) 0 < ε at hb
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hb
  let H := groupingClassEntropy (groupingJointLaw (wordLaw l μ) c)
  have hH : 0 ≤ H :=
    groupingClassEntropy_nonneg _ ⟨_, groupingJointLaw_admissible _ c⟩
  have hβ : 0 ≤ coefficient := by linarith
  have hl : (0 : ℝ) < l := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne l)
  have ht : Tendsto (fun n => coefficient * H / l + arcEntropy α (ρ n)) atTop
      (𝓝 (coefficient * H / l + arcEntropy α ν)) := tendsto_const_nhds.add hρ
  have hcost : coefficient * H / l + arcEntropy α ν < a := by
    convert ha using 1
    change _ = (coefficient * H + (l : ℝ) * arcEntropy α ν) / (l : ℝ)
    rw [add_div, mul_div_cancel_left₀ _ (ne_of_gt hl)]
  filter_upwards [ht.eventually_lt_const hcost] with n hn
  let m := n + 1
  have hm : (0 : ℝ) < m := by positivity
  have hquot : ((m / l : ℕ) : ℝ) / (m : ℝ) ≤ 1 / (l : ℝ) := by
    apply (div_le_div_iff₀ hm hl).mpr
    rw [one_mul]
    exact_mod_cast Nat.div_mul_le_self m l
  have hi : groupingInfimum α coefficient (wordLaw m μ) ≤
      groupingCost α coefficient (groupingJointLaw (wordLaw m μ) (d m)) :=
    ciInf_le (groupingCosts_bdd hα hcoef _) (d m)
  calc
    _ ≤ groupingCost α coefficient (groupingJointLaw (wordLaw m μ) (d m)) / (m : ℝ) :=
      div_le_div_of_nonneg_right hi hm.le
    _ ≤ coefficient * H / l + arcEntropy α (ρ n) := by
      change (coefficient * groupingClassEntropy (groupingJointLaw (wordLaw m μ) (d m)) +
        (m : ℝ) * arcEntropy α (ρ n)) / (m : ℝ) ≤ _
      rw [add_div, mul_div_cancel_left₀ _ (ne_of_gt hm)]
      apply add_le_add_left
      calc
        _ ≤ coefficient * (((m / l : ℕ) : ℝ) * H) / (m : ℝ) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hd m) hβ) hm.le
        _ = (coefficient * H) * (((m / l : ℕ) : ℝ) / (m : ℝ)) := by ring
        _ ≤ _ := by
          simpa only [div_eq_mul_inv, one_mul] using
            mul_le_mul_of_nonneg_left hquot (mul_nonneg hβ hH)
    _ < a := hn

theorem groupingGap_limit : GapLimitSpec.groupingGapLimitStatement := by
  intro α coefficient hα hcoef μ hμ
  let T (m : ℕ+) := groupingInfimum α coefficient (wordLaw (m : ℕ) μ) / (m : ℕ)
  have hT : BddBelow (range T) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨m, rfl⟩
    apply div_nonneg _ (Nat.cast_nonneg _)
    have hg := (groupingGapBounds α coefficient hα hcoef (wordLaw (m : ℕ) μ)).1
    have hj := (wordEntropy_bounds hα (wordLaw (m : ℕ) μ)).1
    exact hj.trans (sub_nonneg.mp hg)
  have hlim : Tendsto (fun n : ℕ => groupingInfimum α coefficient (wordLaw (n + 1) μ) /
        (n + 1 : ℕ)) atTop (𝓝 (⨅ m, T m)) := by
    rw [tendsto_order]
    constructor
    · intro a ha
      exact Eventually.of_forall fun n => ha.trans_le (ciInf_le hT ⟨n + 1, Nat.succ_pos n⟩)
    · intro a ha
      obtain ⟨m, hm⟩ := exists_lt_of_ciInf_lt ha
      have hmpos : (0 : ℝ) < (m : ℕ) := by exact_mod_cast m.prop
      have hi : groupingInfimum α coefficient (wordLaw (m : ℕ) μ) < a * (m : ℕ) :=
        (div_lt_iff₀ hmpos).mp hm
      change (⨅ c : WordGrouping (m : ℕ), groupingCost α coefficient
        (groupingJointLaw (wordLaw (m : ℕ) μ) c)) < _ at hi
      let : Nonempty (WordGrouping (m : ℕ)) := ⟨trivialGrouping _⟩
      obtain ⟨c, hc⟩ := exists_lt_of_ciInf_lt hi
      exact eventually_infimum_lt_of_cost hα hcoef μ hμ c ((div_lt_iff₀ hmpos).mpr hc)
  have hj := (arcBlockEntropy_limit α hα μ hμ).comp (tendsto_add_atTop_nat 1)
  simpa only [Function.comp_def, GroupingSpec.groupingGap, sub_div, ArcSpec.arcBlockEntropy] using
    hlim.sub hj

end
end ShiftLimits
