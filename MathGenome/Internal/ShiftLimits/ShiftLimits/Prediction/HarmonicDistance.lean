import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Prediction.HarmonicDistance
import MathGenome.Internal.ShiftLimits.ShiftLimits.Laws.SelectedTests
import MathGenome.Internal.ShiftLimits.ShiftLimits.Laws.PrefixLimits
import MathGenome.Internal.ShiftLimits.ShiftLimits.Phases.PhaseAverage
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.SixConditions

open Filter MeasureTheory
open scoped Topology BigOperators ComplexConjugate

namespace ShiftLimits

noncomputable section

private theorem phase_oneBounded (f : Phase) :
    OrdinaryV89.OneBounded f.toArithmeticSequence :=
  fun n _ ↦ (Circle.norm_coe (f n)).le

private theorem phase_multiplicative (f : Phase) :
    OrdinaryV89.Multiplicative f.toArithmeticSequence := by
  refine ⟨by simp, fun m n hm hn _ ↦ ?_⟩
  simp [f.map_mul hm hn]

private theorem prefixAverage_nat_eq_mean (N : ℕ) (b : OrdinaryV89.ArithmeticSequence) :
    OrdinaryV89.prefixAverage (N : ℝ) b = Phase.mean N b := by
  simp [OrdinaryV89.prefixAverage, OrdinaryV89.prefixIndices, LocalUniformity.initialSegment,
    Phase.mean]

/-- Apply condition (E) to distinct translates with the chosen factor in slot zero. -/
private theorem tendsto_mixed_of_E {ι : Type} [Fintype ι] (i₀ : ι)
    (hk : 2 ≤ Fintype.card ι) (g : ι → Phase) (h : ι → ℤ)
    (hh : Function.Injective h) (hE : OrdinaryV89.E (g i₀).toArithmeticSequence) :
    Tendsto (fun N : ℕ ↦ Phase.mixedShiftAverage N g h) atTop (𝓝 0) := by
  classical
  let k := Fintype.card ι
  have hk' : 0 < k := by omega
  let z : Fin k := ⟨0, hk'⟩
  let d : Fin k ≃ ι := (Fintype.equivFin ι).symm
  let e : Fin k ≃ ι := d.trans (Equiv.swap (d z) i₀)
  have he : e z = i₀ := Equiv.swap_apply_left _ _
  let F : OrdinaryV89.MixedAffineFamily (g i₀).toArithmeticSequence k :=
    { arity_pos := hk'
      forms := fun i ↦ ⟨1, h (e i), Nat.one_pos⟩
      factors := fun i ↦ (g (e i)).toArithmeticSequence
      first_factor := by
        change (g (e z)).toArithmeticSequence = _
        rw [he]
      oneBounded := fun i ↦ phase_oneBounded (g (e i))
      multiplicative := fun i ↦ phase_multiplicative (g (e i))
      distinct_ratios := by
        intro i j hij
        have hij' : (h (e i) : ℚ) = (h (e j) : ℚ) := by
          simpa [OrdinaryV89.AffineForm.ratio] using hij
        exact e.injective (hh (by exact_mod_cast hij')) }
  have hlimit := (OrdinaryV89.prefixAverage_tendsto_iff_nat _).mp (hE k hk F)
  have hprod (n : ℕ) : OrdinaryV89.affineProduct F.forms F.factors (n : ℤ) =
      ∏ i, (g i).zeroExtend ((n : ℤ) + h i) := by
    unfold OrdinaryV89.affineProduct
    change (∏ i : Fin k, (g (e i)).zeroExtend (1 * (n : ℤ) + h (e i))) = _
    simp only [one_mul]
    exact e.prod_comp (fun i ↦ (g i).zeroExtend ((n : ℤ) + h i))
  simpa only [prefixAverage_nat_eq_mean, hprod, Phase.mixedShiftAverage] using hlimit

private theorem harmonic_condExp_iff (μ : ProcessLaw Circle) (a : ℤ) :
    StructureSpec.siteConditionalExpectation (μ : Measure (Path Circle))
      {i | i ≠ 0} id 0 (fun z : Circle ↦ (z : ℂ) ^ a)
      =ᵐ[(μ : Measure (Path Circle))] 0 ↔
    ∀ (H : Finset ℤ), 0 ∉ H → ∀ b : ℤ → ℤ,
      (∫ x, (x 0 : ℂ) ^ a * circleMonomial H b x ∂(μ : Measure (Path Circle))) = 0 := by
  have hc : Continuous (fun x : Path Circle ↦ (x 0 : ℂ) ^ a) := by
    simp_rw [← Circle.coe_zpow]
    exact continuous_subtype_val.comp ((continuous_apply (0 : ℤ)).zpow a)
  have hb : ∃ R : ℝ, ∀ᵐ x ∂(μ : Measure (Path Circle)), ‖(x 0 : ℂ) ^ a‖ ≤ R :=
    ⟨1, Eventually.of_forall fun x ↦ by rw [← Circle.coe_zpow, Circle.norm_coe]⟩
  change (μ : Measure (Path Circle))[(fun x ↦ (x 0 : ℂ) ^ a) | selectedField {i | i ≠ 0}]
    =ᵐ[(μ : Measure (Path Circle))] 0 ↔ _
  rw [selected_condExp_ae_eq_zero_iff_circleMonomial μ _ _ hc.measurable.aemeasurable hb]
  constructor
  · intro h H hH b
    exact h H (fun _ hi hi0 ↦ hH (hi0 ▸ hi)) b
  · intro h H hH b
    exact h H (fun hi ↦ hH hi rfl) b

private theorem imp_harmonic_condExp (f : Phase) (a : ℤ)
    (hE : OrdinaryV89.E (f ^ a).toArithmeticSequence) (μ : ProcessLaw Circle)
    (hμ : IsOrdinaryShiftLimit f.circleExtend μ) :
    StructureSpec.siteConditionalExpectation (μ : Measure (Path Circle))
      {i | i ≠ 0} id 0 (fun z : Circle ↦ (z : ℂ) ^ a)
      =ᵐ[(μ : Measure (Path Circle))] 0 := by
  classical
  obtain ⟨N, hN⟩ := hμ
  apply (harmonic_condExp_iff μ a).2
  intro H hH b
  -- Add a distinct constant factor, so the arity is at least two even for the mean.
  obtain ⟨d, hd⟩ := Infinite.exists_notMem_finset (insert 0 H)
  have hd0 : d ≠ 0 := fun h ↦ hd (by simp [h])
  have hdH : d ∉ H := fun h ↦ hd (Finset.mem_insert_of_mem h)
  let K : Finset ℤ := insert 0 (insert d H)
  let c (i : ℤ) : ℤ := if i = 0 then a else if i = d then 0 else b i
  let i₀ : K := ⟨0, Finset.mem_insert_self _ _⟩
  have hcard : 2 ≤ Fintype.card K := by
    rw [Fintype.card_coe, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem hdH]
    · omega
    · simp [hd0.symm, hH]
  have hE' : OrdinaryV89.E ((fun i : K ↦ f ^ c i) i₀).toArithmeticSequence := by
    simpa [i₀, c] using hE
  have hzero := (tendsto_mixed_of_E i₀ hcard (fun i : K ↦ f ^ c i) Subtype.val
    Subtype.val_injective hE').comp hN.1
  have hmoment := PhaseAverage.tendsto_mixedShiftAverage (fun _ ↦ f) N μ K c hN
  have hvanish : processMoment μ K c = 0 := tendsto_nhds_unique hmoment hzero
  convert hvanish using 1
  apply integral_congr_ae
  filter_upwards with x
  change (x 0 : ℂ) ^ a * circleMonomial H b x = ∏ i ∈ K, (x i : ℂ) ^ c i
  rw [Finset.prod_insert (by simp [hd0.symm, hH] : 0 ∉ insert d H), Finset.prod_insert hdH]
  have hc0 : c 0 = a := by simp [c]
  have hcd : c d = 0 := by simp [c, hd0]
  simp only [hc0, hcd, zpow_zero, one_mul]
  congr 1
  apply Finset.prod_congr rfl
  intro i hi
  have hi0 : i ≠ 0 := fun h ↦ hH (h ▸ hi)
  have hid : i ≠ d := fun h ↦ hdH (h ▸ hi)
  have hci : c i = b i := by simp [c, hi0, hid]
  exact congrArg (fun k : ℤ ↦ (x i : ℂ) ^ k) hci.symm

open LocalUniformity (CubeVertex)
open LocalUniformity.CubeSpec (position conjugateAt cornerProduct)

private theorem zeroExtend_cube_power (f : Phase) (a : ℤ) {s : ℕ}
    (ω : CubeVertex s) (n : ℤ) :
    (f ^ (if Even ω.card then a else -a)).zeroExtend n =
      conjugateAt ω ((f ^ a).zeroExtend n) := by
  by_cases hn : 0 < n
  · simp only [Phase.zeroExtend_of_pos _ hn, Phase.zpow_eval]
    by_cases he : Even ω.card
    · simp [conjugateAt, he]
    · simp only [conjugateAt, ite_eq_right he]
      rw [zpow_neg, Circle.coe_inv_eq_conj]
      rfl
  · simp [Phase.zeroExtend_of_nonpos _ (le_of_not_gt hn), conjugateAt, LocalUniformity.conjugate]

private theorem cubeCancellation_of_condExp (f : Phase) (a : ℤ)
    (hcond : ∀ μ : ProcessLaw Circle, IsOrdinaryShiftLimit f.circleExtend μ →
      StructureSpec.siteConditionalExpectation (μ : Measure (Path Circle))
        {i | i ≠ 0} id 0 (fun z : Circle ↦ (z : ℂ) ^ a)
        =ᵐ[(μ : Measure (Path Circle))] 0) :
    OrdinaryV89.B (f ^ a).toArithmeticSequence := by
  classical
  intro s _ h hh
  let p : CubeVertex s → ℤ := position 0 h
  have hp : Function.Injective p := hh
  let K : Finset ℤ := Finset.univ.image p
  let c : ℤ → ℤ := Function.extend p (fun ω ↦ if Even ω.card then a else -a) (fun _ ↦ 0)
  have hc (ω : CubeVertex s) : c (p ω) = if Even ω.card then a else -a :=
    hp.extend_apply _ _ _
  have hp0 : p ∅ = 0 := by simp [p]
  have hK : 0 ∈ K := Finset.mem_image.mpr ⟨∅, Finset.mem_univ _, hp0⟩
  have hc0 : c 0 = a := by
    rw [← hp0, hc]
    simp
  have heq (N : ℕ) :
      Phase.mixedShiftAverage N (fun i : K ↦ f ^ c i) Subtype.val =
        OrdinaryV89.prefixAverage (N : ℝ)
          (OrdinaryV89.cubeCorrelation (f ^ a).toArithmeticSequence h) := by
    rw [prefixAverage_nat_eq_mean]
    unfold Phase.mixedShiftAverage
    congr 1
    funext n
    refine (Finset.prod_coe_sort K (fun i ↦ (f ^ c i).zeroExtend ((n : ℤ) + i))).trans ?_
    change (∏ i ∈ Finset.univ.image p, (f ^ c i).zeroExtend ((n : ℤ) + i)) = _
    rw [Finset.prod_image hp.injOn]
    unfold OrdinaryV89.cubeCorrelation cornerProduct
    apply Finset.prod_congr rfl
    intro ω _
    rw [hc, zeroExtend_cube_power]
    simp only [p, position, zero_add, Phase.zeroExtend]
  apply PNat.tendsto_comp_val_iff.mp
  refine tendsto_of_subseq_tendsto fun N hN ↦ ?_
  obtain ⟨φ, μ, _, hμ, _⟩ := exists_shiftLimit_subsequence (fun _ ↦ f.circleExtend) N
    (tendsto_PNat_val_atTop_atTop.comp hN)
  have hOrd : IsOrdinaryShiftLimit f.circleExtend μ := ⟨N ∘ φ, hμ⟩
  have hm := (harmonic_condExp_iff μ a).mp (hcond μ hOrd)
    (K.erase 0) (Finset.notMem_erase _ _) c
  have hmoment : processMoment μ K c = 0 := by
    convert hm using 1
    apply integral_congr_ae
    filter_upwards with x
    change (∏ i ∈ K, (x i : ℂ) ^ c i) = (x 0 : ℂ) ^ a * ∏ i ∈ K.erase 0, (x i : ℂ) ^ c i
    conv_lhs => rw [← Finset.insert_erase hK, Finset.prod_insert (Finset.notMem_erase _ _), hc0]
  refine ⟨φ, ?_⟩
  have ht := PhaseAverage.tendsto_mixedShiftAverage (fun _ ↦ f) (N ∘ φ) μ K c hμ
  simpa only [heq, hmoment, Function.comp_apply] using ht

/-- Strong aperiodicity of a signed power is equivalent to zero conditional
expectation given the other sites in every ordinary shift limit. -/
theorem harmonicDistance_iff : HarmonicDistanceSpec.harmonicDistanceStatement := by
  intro f a _
  have hc := OrdinaryV89.SixConditions.sixConditions.{0} (f ^ a).toArithmeticSequence
    (phase_oneBounded (f ^ a)) (phase_multiplicative (f ^ a))
  exact ⟨fun h μ hμ ↦ imp_harmonic_condExp f a (hc.2.2.2.2.1.mp h) μ hμ,
    fun h ↦ hc.2.2.2.2.2.2.1.mpr (cubeCancellation_of_condExp f a h)⟩

end
end ShiftLimits
