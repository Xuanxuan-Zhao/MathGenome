import MathGenome.Internal.ShiftLimits.ShiftLimits.Laws.BitRules
import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Laws.EntropyEquality
import Mathlib.InformationTheory.KullbackLeibler.KLFun
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Probability.ProbabilityMassFunction.Constructions

open MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators
open OrdinaryV89.ApEntropyDefsSpec
open ShiftLimits.EntropyEqualitySpec

namespace ShiftLimits

noncomputable section

abbrev conditionallyIndependentWord := @EntropyEqualitySpec.conditionallyIndependentWord

section Rules

variable {Ω α β γ δ ε : Type*} [m : MeasurableSpace Ω]
  [ma : MeasurableSpace α] [MeasurableSingletonClass α] [Finite α]
  [mb : MeasurableSpace β] [MeasurableSingletonClass β] [Finite β]
  [MeasurableSpace γ] [MeasurableSingletonClass γ] [Finite γ]
  [MeasurableSpace δ] [MeasurableSingletonClass δ] [Finite δ]
  [MeasurableSpace ε] [MeasurableSingletonClass ε] [Finite ε]
  (μ : Measure Ω) [IsProbabilityMeasure μ] {G : MeasurableSpace Ω}
  {A : Ω → α} {B : Ω → β} {C : Ω → γ}

private theorem conditionalMutualInformation_as_entropies (hG : G ≤ m)
    (hA : Measurable[m] A) (hB : Measurable[m] B) :
    EntropySpec.conditionalMutualInformationBits (m := m) μ G A B =
      EntropySpec.conditionalEntropyBits (m := m) μ G A + EntropySpec.conditionalEntropyBits (m := m) μ G B -
        EntropySpec.conditionalEntropyBits (m := m) μ G (fun x => (A x, B x)) := by
  let _ : MeasurableSpace Ω := m
  have hswap := conditionalEntropyLossless (α := β × α) (β := α × β) μ hG
    (hB.prodMk hA) Prod.swap_injective.injOn
  have hchain := conditionalEntropyChainRule μ hG hB hA
  change EntropySpec.conditionalEntropyBits (m := m) μ G (fun x => (A x, B x)) = _ at hswap
  unfold EntropySpec.conditionalMutualInformationBits
  rw [hswap, hchain]
  ring

omit [IsProbabilityMeasure μ] in
private theorem conditionalEntropy_nonneg {α : Type*} [Finite α] (A : Ω → α) :
    0 ≤ EntropySpec.conditionalEntropyBits (m := m) μ G A :=
  div_nonneg ENNReal.toReal_nonneg (Real.log_nonneg (by norm_num))

theorem conditionalMutualInformationSymm : conditionalMutualInformationSymmStatement := by
  intro Ω α β m ma _ _ mb _ _ μ _ G A B hG hA hB
  let _ : MeasurableSpace Ω := m
  have hswap := conditionalEntropyLossless (α := β × α) (β := α × β) μ hG
    (hB.prodMk hA) Prod.swap_injective.injOn
  change EntropySpec.conditionalEntropyBits (m := m) μ G (fun x => (A x, B x)) = _ at hswap
  rw [conditionalMutualInformation_as_entropies μ hG hA hB,
    conditionalMutualInformation_as_entropies μ hG hB hA, hswap, add_comm]

theorem conditionalMutualInformationBounds : conditionalMutualInformationBoundsStatement := by
  intro Ω α β m ma _ _ mb _ _ μ _ G A B hG hA hB
  let _ : MeasurableSpace Ω := m
  constructor
  · exact sub_nonneg.mpr (conditionalEntropyDecreases μ le_sup_left
      (sup_le hG hB.comap_le) hA)
  · rw [conditionalMutualInformationSymm μ hG hA hB]
    exact sub_le_self _ (conditionalEntropy_nonneg μ B)

theorem conditionalMutualInformationChainRule : conditionalMutualInformationChainRuleStatement := by
  intro Ω α β γ m ma _ _ mb _ _ mc _ _ μ _ G A B C hG hA hB hC
  unfold EntropySpec.conditionalMutualInformationBits
  have hcomap :
      MeasurableSpace.comap (fun x => (B x, C x)) (mb.prod mc) =
        mb.comap B ⊔ mc.comap C := MeasurableSpace.comap_prodMk B C
  change MeasurableSpace.comap (fun x => (B x, C x)) (inferInstance : MeasurableSpace (β × γ)) =
    _ at hcomap
  rw [hcomap, ← sup_assoc]
  ring

private theorem conditionalMutualInformation_comp_right (hG : G ≤ m)
    (hA : Measurable[m] A) (hB : Measurable[m] B) {g : β → ε} (hg : Measurable g) :
    EntropySpec.conditionalMutualInformationBits (m := m) μ G A (g ∘ B) ≤
      EntropySpec.conditionalMutualInformationBits (m := m) μ G A B := by
  let _ : MeasurableSpace Ω := m
  have hcomap : MeasurableSpace.comap (g ∘ B) inferInstance ≤ mb.comap B := by
    rw [← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono hg.comap_le
  exact sub_le_sub_left
    (conditionalEntropyDecreases μ (sup_le_sup_left hcomap G) (sup_le hG hB.comap_le) hA) _

theorem conditionalMutualInformationDataProcessing :
    conditionalMutualInformationDataProcessingStatement := by
  intro Ω α β δ ε m ma _ _ mb _ _ md _ _ me _ _ μ _ G A B f g hG hA hB hf hg
  let _ : MeasurableSpace Ω := m
  have hfA := hf.comp hA
  calc
    _ ≤ EntropySpec.conditionalMutualInformationBits (m := m) μ G (f ∘ A) B :=
      conditionalMutualInformation_comp_right μ hG hfA hB hg
    _ = EntropySpec.conditionalMutualInformationBits (m := m) μ G B (f ∘ A) :=
      conditionalMutualInformationSymm μ hG hfA hB
    _ ≤ EntropySpec.conditionalMutualInformationBits (m := m) μ G B A :=
      conditionalMutualInformation_comp_right μ hG hB hA hf
    _ = _ := conditionalMutualInformationSymm μ hG hB hA

private theorem mutualInformation_eq_conditional_bot (hA : Measurable[m] A) :
    @EntropySpec.mutualInformationBits Ω α β m _ _ _ _ μ A B = EntropySpec.conditionalMutualInformationBits (m := m) μ ⊥ A B := by
  unfold EntropySpec.mutualInformationBits EntropySpec.conditionalMutualInformationBits
    EntropySpec.conditionalEntropyGivenBits
  rw [conditionalEntropyBot μ hA, bot_sup_eq]

theorem mutualInformationNonneg : mutualInformationNonnegStatement := by
  intro Ω α β m ma _ _ mb _ _ μ _ A B hA hB
  rw [mutualInformation_eq_conditional_bot μ hA]
  exact (conditionalMutualInformationBounds μ bot_le hA hB).1

theorem mutualInformationDataProcessing : mutualInformationDataProcessingStatement := by
  intro Ω α β δ ε m ma _ _ mb _ _ md _ _ me _ _ μ _ A B f g hA hB hf hg
  rw [mutualInformation_eq_conditional_bot μ (hf.comp hA), mutualInformation_eq_conditional_bot μ hA]
  exact conditionalMutualInformationDataProcessing μ bot_le hA hB hf hg

end Rules

section FiniteLaws

open private entropyRealSum from MathGenome.Internal.ShiftLimits.ShiftLimits.Laws.BitRules

private theorem entropyBits_eq_sum {X : Type*} [Fintype X] {p : X → ℝ}
    (hp : IsProbabilityVector p) :
    entropyBits p = (∑ x, Real.negMulLog (p x)) / Real.log 2 :=
  congrArg (· / Real.log 2) (entropyRealSum hp.1 (OrdinaryV89.IsProbabilityVector.le_one hp))

private theorem relativeEntropy_sum_eq_zero_iff {X : Type*} [Fintype X]
    {p q : X → ℝ} (hp : IsProbabilityVector p) (hq : IsProbabilityVector q)
    (hcover : ∀ x, 0 < p x → 0 < q x) :
    (∑ x, p x * Real.log (p x / q x)) = 0 ↔ p = q := by
  open InformationTheory in
  let d (x : X) := q x * klFun (p x / q x)
  have hd (x : X) : 0 ≤ d x :=
    mul_nonneg (hq.1 x) (klFun_nonneg (div_nonneg (hp.1 x) (hq.1 x)))
  have hpoint (x : X) :
      d x = p x * Real.log (p x / q x) + q x - p x := by
    by_cases hz : q x = 0
    · have hpz : p x = 0 := le_antisymm (le_of_not_gt (fun h => (hcover x h).ne' hz)) (hp.1 x)
      simp [d, hz, hpz]
    · have hcancel := div_mul_cancel₀ (p x) hz
      unfold d klFun
      linear_combination (Real.log (p x / q x) - 1) * hcancel
  have hsum : (∑ x, d x) = ∑ x, p x * Real.log (p x / q x) := by
    have hp₁ := OrdinaryV89.IsProbabilityVector.tsum_eq_one hp
    have hq₁ := OrdinaryV89.IsProbabilityVector.tsum_eq_one hq
    rw [tsum_fintype] at hp₁ hq₁
    simp_rw [hpoint, Finset.sum_sub_distrib, Finset.sum_add_distrib, hp₁, hq₁, add_sub_cancel_right]
  rw [← hsum, Finset.sum_eq_zero_iff_of_nonneg (fun x _ => hd x)]
  constructor
  · intro hz
    funext x
    by_cases hqz : q x = 0
    · exact hqz ▸ le_antisymm (le_of_not_gt (fun h => (hcover x h).ne' hqz)) (hp.1 x)
    · have h := (mul_eq_zero.mp (hz x (Finset.mem_univ x))).resolve_left hqz
      exact (div_eq_iff hqz).mp ((klFun_eq_zero_iff (div_nonneg (hp.1 x) (hq.1 x))).mp h) |>.trans (one_mul _)
  · rintro rfl x _
    by_cases hz : p x = 0 <;> simp [d, hz, klFun_one]

private theorem integrable_finite {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X]
    [Finite X] (ρ : Measure X) [IsFiniteMeasure ρ] (f : X → ℝ) : Integrable f ρ :=
  integrableOn_univ.mp (IntegrableOn.of_finite (Set.toFinite Set.univ))

private theorem sum_mass_mul_comp {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSingletonClass X] [MeasurableSingletonClass Y] [Fintype X] [Fintype Y]
    (ρ : Measure X) [IsFiniteMeasure ρ] {f : X → Y} (hf : Measurable f) (g : Y → ℝ) :
    (∑ x, ρ.real {x} * g (f x)) = ∑ y, (ρ.map f).real {y} * g y := by
  have : IsFiniteMeasure (ρ.map f) := Measure.isFiniteMeasure_map ρ f
  rw [← show (∫ x, g (f x) ∂ρ) = ∑ x, ρ.real {x} * g (f x) by
    simpa only [smul_eq_mul, Function.comp_apply] using
      integral_fintype (integrable_finite ρ (g ∘ f))]
  rw [← integral_map hf.aemeasurable (measurable_of_countable g).aestronglyMeasurable]
  simpa only [smul_eq_mul] using integral_fintype (integrable_finite (ρ.map f) g)

private theorem mass_le_map_mass {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSingletonClass Y] (ρ : Measure X) [IsFiniteMeasure ρ] {f : X → Y}
    (hf : Measurable f) (x : X) : ρ.real {x} ≤ (ρ.map f).real {f x} := by
  rw [measureReal_def, measureReal_def, Measure.map_apply hf (measurableSet_singleton _)]
  exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (by simp))

private theorem letterEntropy_map_id {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSingletonClass Y] [Finite Y] (ρ : Measure X) {f : X → Y} (hf : Measurable f) :
    letterEntropyBits ρ f = letterEntropyBits (ρ.map f) id := by
  change entropyBits (letterLaw ρ f) = entropyBits (letterLaw (ρ.map f) id)
  congr 1
  funext y
  simp [letterLaw, Measure.map_apply hf (measurableSet_singleton y)]

private theorem entropy_gap_eq_zero_iff {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X]
    [Fintype X] (ρ σ : Measure X) [IsProbabilityMeasure ρ] [IsProbabilityMeasure σ]
    (hcover : ∀ x, 0 < ρ.real {x} → 0 < σ.real {x}) :
    (∑ x, ρ.real {x} * (Real.log (ρ.real {x}) - Real.log (σ.real {x}))) = 0 ↔ ρ = σ := by
  have hterm (x : X) :
      ρ.real {x} * (Real.log (ρ.real {x}) - Real.log (σ.real {x})) =
        ρ.real {x} * Real.log (ρ.real {x} / σ.real {x}) := by
    by_cases hz : ρ.real {x} = 0
    · simp [hz]
    · have hp : 0 < ρ.real {x} := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hz)
      rw [Real.log_div hz (hcover x hp).ne']
  simp_rw [hterm]
  have hp := OrdinaryV89.letterLaw_isProbabilityVector ρ (A := id) measurable_id
  have hq := OrdinaryV89.letterLaw_isProbabilityVector σ (A := id) measurable_id
  change IsProbabilityVector (fun x => ρ.real {x}) at hp
  change IsProbabilityVector (fun x => σ.real {x}) at hq
  rw [relativeEntropy_sum_eq_zero_iff hp hq hcover]
  constructor
  · intro h
    apply Measure.ext_of_singleton
    intro x
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp (congrFun h x)
  · rintro rfl
    rfl

private theorem letterEntropy_id_eq_sum {X : Type*} [MeasurableSpace X]
    [MeasurableSingletonClass X] [Fintype X] (ρ : Measure X) [IsProbabilityMeasure ρ] :
    letterEntropyBits ρ id = -(∑ x, ρ.real {x} * Real.log (ρ.real {x})) / Real.log 2 := by
  change entropyBits (letterLaw ρ id) = _
  rw [entropyBits_eq_sum (OrdinaryV89.letterLaw_isProbabilityVector ρ measurable_id),
    ← Finset.sum_neg_distrib]
  simp [Real.negMulLog, letterLaw, measureReal_def]

private theorem entropy_identity_pi_eq_iff {ι : Type*} [Fintype ι]
    {X : ι → Type*} [∀ i, MeasurableSpace (X i)] [∀ i, MeasurableSingletonClass (X i)]
    [∀ i, Fintype (X i)] (ρ : Measure (∀ i, X i)) [IsProbabilityMeasure ρ] :
    (letterEntropyBits ρ id = ∑ i, letterEntropyBits ρ (Function.eval i)) ↔
      ρ = Measure.pi (fun i => ρ.map (Function.eval i)) := by
  classical
  let ν (i : ι) := ρ.map (Function.eval i)
  have (i : ι) : IsProbabilityMeasure (ν i) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_pi_apply i).aemeasurable).2 inferInstance
  let σ := Measure.pi ν
  have hmass (x : ∀ i, X i) : σ.real {x} = ∏ i, (ν i).real {x i} := by
    simp [σ, measureReal_def, ENNReal.toReal_prod]
  have hpos (x : ∀ i, X i) (hx : 0 < ρ.real {x}) (i : ι) : 0 < (ν i).real {x i} :=
    hx.trans_le (mass_le_map_mass ρ (measurable_pi_apply i) x)
  have hcover (x : ∀ i, X i) (hx : 0 < ρ.real {x}) : 0 < σ.real {x} := by
    rw [hmass]
    exact Finset.prod_pos fun i _ => hpos x hx i
  have hlog (x : ∀ i, X i) :
      ρ.real {x} * Real.log (σ.real {x}) =
        ∑ i, ρ.real {x} * Real.log ((ν i).real {x i}) := by
    by_cases hz : ρ.real {x} = 0
    · simp [hz]
    · have hx := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hz)
      rw [hmass, Real.log_prod (fun i _ => (hpos x hx i).ne'), Finset.mul_sum]
  have hcross :
      (∑ x, ρ.real {x} * Real.log (σ.real {x})) =
        ∑ i, ∑ a : X i, (ν i).real {a} * Real.log ((ν i).real {a}) := by
    simp_rw [hlog]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ =>
      sum_mass_mul_comp ρ (measurable_pi_apply i) (fun a => Real.log ((ν i).real {a}))
  have heq := entropy_gap_eq_zero_iff ρ σ hcover
  simp_rw [mul_sub, Finset.sum_sub_distrib] at heq
  rw [hcross] at heq
  simp_rw [letterEntropy_map_id ρ (measurable_pi_apply _), letterEntropy_id_eq_sum,
    ← Finset.sum_div, Finset.sum_neg_distrib, div_left_inj' (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne', neg_inj]
  exact sub_eq_zero.symm.trans heq

private theorem entropy_identity_prod_eq_iff {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSingletonClass X] [MeasurableSingletonClass Y] [Fintype X] [Fintype Y]
    (ρ : Measure (X × Y)) [IsProbabilityMeasure ρ] :
    (letterEntropyBits ρ id = letterEntropyBits ρ Prod.fst + letterEntropyBits ρ Prod.snd) ↔
      ρ = (ρ.map Prod.fst).prod (ρ.map Prod.snd) := by
  let ν := ρ.map Prod.fst
  let η := ρ.map Prod.snd
  have : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).2 inferInstance
  have : IsProbabilityMeasure η :=
    (Measure.isProbabilityMeasure_map_iff measurable_snd.aemeasurable).2 inferInstance
  let σ := ν.prod η
  have hmass (x : X × Y) : σ.real {x} = ν.real {x.1} * η.real {x.2} := by
    rcases x with ⟨x, y⟩
    change (ν.prod η {(x, y)}).toReal = _
    rw [← Set.singleton_prod_singleton, Measure.prod_prod, ENNReal.toReal_mul]
    rfl
  have hpos₁ (x : X × Y) (hx : 0 < ρ.real {x}) : 0 < ν.real {x.1} :=
    hx.trans_le (mass_le_map_mass ρ measurable_fst x)
  have hpos₂ (x : X × Y) (hx : 0 < ρ.real {x}) : 0 < η.real {x.2} :=
    hx.trans_le (mass_le_map_mass ρ measurable_snd x)
  have hcover (x : X × Y) (hx : 0 < ρ.real {x}) : 0 < σ.real {x} := by
    rw [hmass]
    exact mul_pos (hpos₁ x hx) (hpos₂ x hx)
  have hlog (x : X × Y) :
      ρ.real {x} * Real.log (σ.real {x}) =
        ρ.real {x} * Real.log (ν.real {x.1}) + ρ.real {x} * Real.log (η.real {x.2}) := by
    by_cases hz : ρ.real {x} = 0
    · simp [hz]
    · have hx := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hz)
      rw [hmass, Real.log_mul (hpos₁ x hx).ne' (hpos₂ x hx).ne', mul_add]
  have hcross :
      (∑ x, ρ.real {x} * Real.log (σ.real {x})) =
        (∑ a : X, ν.real {a} * Real.log (ν.real {a})) +
        ∑ b : Y, η.real {b} * Real.log (η.real {b}) := by
    simp_rw [hlog, Finset.sum_add_distrib]
    exact congrArg₂ (· + ·)
      (sum_mass_mul_comp ρ measurable_fst (fun a => Real.log (ν.real {a})))
      (sum_mass_mul_comp ρ measurable_snd (fun b => Real.log (η.real {b})))
  have heq := entropy_gap_eq_zero_iff ρ σ hcover
  simp_rw [mul_sub, Finset.sum_sub_distrib] at heq
  rw [hcross] at heq
  rw [letterEntropy_map_id ρ measurable_fst, letterEntropy_map_id ρ measurable_snd]
  simp_rw [letterEntropy_id_eq_sum, ← add_div, ← neg_add,
    div_left_inj' (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne', neg_inj]
  exact sub_eq_zero.symm.trans heq

end FiniteLaws

theorem mutualInformationZeroIff : mutualInformationZeroIffStatement := by
  intro Ω α β m ma _ _ mb _ _ μ _ A B hA hB
  let : Fintype α := Fintype.ofFinite α
  let : Fintype β := Fintype.ofFinite β
  let W (x : Ω) := (A x, B x)
  have hW : Measurable W := hA.prodMk hB
  let ρ := μ.map W
  have : IsProbabilityMeasure ρ := (Measure.isProbabilityMeasure_map_iff hW.aemeasurable).2 inferInstance
  have h := entropy_identity_prod_eq_iff ρ
  have h₁ : ρ.map Prod.fst = μ.map A := Measure.map_map measurable_fst hW
  have h₂ : ρ.map Prod.snd = μ.map B := Measure.map_map measurable_snd hW
  rw [letterEntropy_map_id ρ measurable_fst, letterEntropy_map_id ρ measurable_snd, h₁, h₂,
    ← letterEntropy_map_id μ hA, ← letterEntropy_map_id μ hB, ← letterEntropy_map_id μ hW] at h
  rw [mutualInformation_eq_conditional_bot μ hA, conditionalMutualInformation_as_entropies μ bot_le hA hB,
    conditionalEntropyBot μ hA, conditionalEntropyBot μ hB, conditionalEntropyBot μ hW, sub_eq_zero, eq_comm]
  exact h

theorem letterEntropyProd : letterEntropyProdStatement := by
  intro Ω α β m ma _ _ mb _ _ μ _ A B hA hB h
  have hz := (mutualInformationZeroIff μ hA hB).2
    (h.map_prod_eq_prod_map_map hA.aemeasurable hB.aemeasurable)
  rw [mutualInformation_eq_conditional_bot μ hA, conditionalMutualInformation_as_entropies μ bot_le hA hB,
    conditionalEntropyBot μ hA, conditionalEntropyBot μ hB, conditionalEntropyBot μ (hA.prodMk hB),
    sub_eq_zero] at hz
  exact hz.symm

theorem letterEntropyWordEqIff : letterEntropyWordEqIffStatement := by
  intro Ω m n α mα _ _ μ _ A hA
  classical
  let (i : Fin n) : Fintype (α i) := Fintype.ofFinite _
  let W (x : Ω) (i : Fin n) := A i x
  have hW : Measurable W := measurable_pi_iff.mpr hA
  let ρ := μ.map W
  have : IsProbabilityMeasure ρ := (Measure.isProbabilityMeasure_map_iff hW.aemeasurable).2 inferInstance
  have hm (i : Fin n) : ρ.map (Function.eval i) = μ.map (A i) :=
    Measure.map_map (measurable_pi_apply i) hW
  rw [iIndepFun_iff_map_fun_eq_pi_map (fun i => (hA i).aemeasurable)]
  have h := entropy_identity_pi_eq_iff ρ
  simp_rw [letterEntropy_map_id ρ (measurable_pi_apply _), hm, ← letterEntropy_map_id μ (hA _)] at h
  rw [← letterEntropy_map_id μ hW] at h
  exact h

private def probabilityVectorPMF {X : Type*} [Fintype X] (p : X → ℝ)
    (hp : IsProbabilityVector p) : PMF X :=
  PMF.ofFintype (fun x => ENNReal.ofReal (p x)) (by simpa [tsum_fintype] using hp.2)

private theorem probabilityVectorPMF_mass {X : Type*} [Fintype X] [MeasurableSpace X]
    [MeasurableSingletonClass X] (p : X → ℝ) (hp : IsProbabilityVector p) (x : X) :
    (probabilityVectorPMF p hp).toMeasure.real {x} = p x := by
  rw [measureReal_def, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
  exact ENNReal.toReal_ofReal (hp.1 x)

private theorem entropyBits_pi {ι : Type*} [Fintype ι] {X : ι → Type*}
    [∀ i, Fintype (X i)] [∀ i, MeasurableSpace (X i)] [∀ i, MeasurableSingletonClass (X i)]
    (p : (i : ι) → X i → ℝ) (hp : ∀ i, IsProbabilityVector (p i)) :
    entropyBits (fun x : (i : ι) → X i => ∏ i, p i (x i)) = ∑ i, entropyBits (p i) := by
  let ν (i : ι) := (probabilityVectorPMF (p i) (hp i)).toMeasure
  let ρ := Measure.pi ν
  have hmap (i : ι) : ρ.map (Function.eval i) = ν i := (measurePreserving_eval ν i).map_eq
  have h := (entropy_identity_pi_eq_iff ρ).2 (by simp_rw [hmap]; rfl)
  simp_rw [letterEntropy_map_id ρ (measurable_pi_apply _), hmap] at h
  have hν (i : ι) : letterLaw (ν i) id = p i :=
    funext (probabilityVectorPMF_mass (p i) (hp i))
  have hρ : letterLaw ρ id = fun x => ∏ i, p i (x i) := by
    funext x
    change (Measure.pi ν {x}).toReal = _
    rw [Measure.pi_singleton, ENNReal.toReal_prod]
    exact Finset.prod_congr rfl fun i _ => probabilityVectorPMF_mass (p i) (hp i) (x i)
  change entropyBits (letterLaw ρ id) = ∑ i, entropyBits (letterLaw (ν i) id) at h
  simpa only [hρ, hν] using h

section ConditionalWords

open private conditionalFinite entropyLawMeasurable from MathGenome.Internal.ShiftLimits.ShiftLimits.Laws.BitRules

variable {Ω : Type*} [m : MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
  {G : MeasurableSpace Ω}

private theorem conditionalEntropyBits_eq_integral {X : Type*} [Finite X] (hG : G ≤ m) (A : Ω → X) :
    EntropySpec.conditionalEntropyBits (m := m) μ G A =
      ∫ x, entropyBits (conditionalLaw (m := m) μ G A x) ∂μ := by
  change conditionalEntropyReal (m := m) μ G A / Real.log 2 =
    ∫ x, entropyReal (conditionalLaw (m := m) μ G A x) / Real.log 2 ∂μ
  rw [integral_div]
  exact congrArg (· / Real.log 2)
    (OrdinaryV89.conditionalEntropyReal_eq_integral (m := m) μ hG A
      (conditionalFinite (m := m) μ G A))

private theorem integrable_conditional_entropy {X : Type*} [MeasurableSpace X]
    [MeasurableSingletonClass X] [Fintype X] (hG : G ≤ m) {A : Ω → X} (hA : Measurable[m] A) :
    Integrable (fun x => entropyBits (conditionalLaw (m := m) μ G A x)) μ := by
  let _ : MeasurableSpace Ω := m
  have hm := (entropyLawMeasurable (m := m) μ A hG).ennreal_toReal.div_const (Real.log 2)
  refine (integrable_const ((Fintype.card X : ℝ) / Real.log 2)).mono' hm.aestronglyMeasurable ?_
  filter_upwards [OrdinaryV89.conditionalLaw_ae_isProbabilityVector (m := m) μ hG hA] with x hx
  have hnonneg : 0 ≤ entropyBits (conditionalLaw (m := m) μ G A x) :=
    div_nonneg ENNReal.toReal_nonneg (Real.log_nonneg (by norm_num))
  rw [Real.norm_eq_abs, abs_of_nonneg hnonneg, entropyBits_eq_sum hx]
  apply div_le_div_of_nonneg_right _ (Real.log_nonneg (by norm_num))
  calc
    _ ≤ ∑ _ : X, (1 : ℝ) := Finset.sum_le_sum fun a _ =>
      (Real.negMulLog_le_one_sub_self (hx.1 a)).trans (sub_le_self _ (hx.1 a))
    _ = _ := by simp

end ConditionalWords

theorem conditionalEntropyWordAdditive : conditionalEntropyWordAdditiveStatement := by
  intro Ω m n α mα _ _ μ _ A G hG hA hind
  let _ : MeasurableSpace Ω := m
  classical
  let (i : Fin n) : Fintype (α i) := Fintype.ofFinite _
  have hprob := ae_all_iff.2 (fun i =>
      OrdinaryV89.conditionalLaw_ae_isProbabilityVector (m := m) μ hG (hA i))
  simp_rw [conditionalEntropyBits_eq_integral μ hG]
  rw [← integral_finsetSum _ (fun i _ => integrable_conditional_entropy μ hG (hA i))]
  apply integral_congr_ae
  filter_upwards [hind, hprob] with x hx hp
  rw [funext hx]
  exact entropyBits_pi _ hp

theorem conditionalMutualInformationWordBounds : conditionalMutualInformationWordBoundsStatement := by
  intro Ω m n α mα _ _ μ _ A G β mb _ _ B hG hA hB hind
  let _ : MeasurableSpace Ω := m
  constructor
  · unfold EntropySpec.conditionalMutualInformationBits
    rw [Finset.sum_sub_distrib, ← conditionalEntropyWordAdditive μ hG hA hind]
    exact sub_le_sub_left (conditionalEntropyBlockSubadditive μ
      (sup_le hG hB.comap_le) hA) _
  · exact (conditionalMutualInformationBounds μ hG (measurable_pi_iff.mpr hA) hB).2

theorem mutualInformationWordBounds : mutualInformationWordBoundsStatement := by
  intro Ω m n α mα _ _ μ _ A β mb _ _ B hA hB hind
  have hW : Measurable (fun x i => A i x) := measurable_pi_iff.mpr hA
  constructor
  · unfold EntropySpec.mutualInformationBits EntropySpec.conditionalEntropyGivenBits
    rw [Finset.sum_sub_distrib, ← (letterEntropyWordEqIff μ hA).2 hind]
    exact sub_le_sub_left (conditionalEntropyBlockSubadditive μ hB.comap_le hA) _
  · rw [mutualInformation_eq_conditional_bot μ hW, ← conditionalEntropyBot μ hB]
    exact (conditionalMutualInformationBounds μ bot_le hW hB).2

end

end ShiftLimits
