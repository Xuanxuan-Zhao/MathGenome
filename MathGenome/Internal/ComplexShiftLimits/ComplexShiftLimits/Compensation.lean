import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Compensation
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.MarkKernel
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.Pi

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology BigOperators

namespace ComplexShiftLimits.Compensation

open CompensationSpec
open ShiftLimits.ListsSpec (LengthSequence)
open private partitionMarkKernel_eq finite_sizeStrip from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.MarkKernel

noncomputable section

open scoped Classical

set_option backward.isDefEq.respectTransparency false

theorem markedSample : markedSampleStatement := by
  intro μ hμ
  obtain ⟨κ, hκ, he, hd⟩ := noiseDisintegration μ hμ.1
  exact ⟨κ, hκ, he, hd, fun s a => partitionMarkKernel_eq s κ a⟩

private theorem intensity_eq {μ : Measure MarkedPart} {κ : Kernel PartSize Angle}
    [IsMarkovKernel κ] (hμ : IsNoiseIntensity μ) (hκ : IsNoiseDisintegration μ κ) :
    μ = sizeIntensity ⊗ₘ κ := by
  obtain ⟨η, hη, he, hd⟩ := noiseDisintegration μ hμ.1
  rw [he]
  exact Measure.compProd_congr (noiseDisintegrationUnique μ η κ hd hκ)

private theorem measurable_angleStrip (a b : ℝ) : MeasurableSet (angleStrip a b) :=
  measurableSet_Ioc.preimage (measurable_subtype_coe.comp measurable_fst)

private theorem measurable_markStrip (a : ℝ) : MeasurableSet (markStrip a) :=
  measurableSet_lt measurable_const (measurable_subtype_coe.comp measurable_fst)

private theorem finite_markStrip {μ : Measure MarkedPart} (hμ : IsNoiseIntensity μ)
    {a : ℝ} (ha : 0 < a) : IsFiniteMeasure (μ.restrict (markStrip a)) := by
  have : IsFiniteMeasure (sizeIntensity.restrict (sizeStrip a)) := finite_sizeStrip ha
  constructor
  rw [Measure.restrict_apply_univ, show markStrip a = Prod.fst ⁻¹' sizeStrip a from rfl,
    ← Measure.map_apply (μ := μ) measurable_fst (show MeasurableSet (sizeStrip a) from
      measurableSet_lt measurable_const measurable_subtype_coe),
    hμ.1, ← Measure.restrict_apply_univ]
  exact measure_lt_top _ _

private theorem finite_angleStrip {μ : Measure MarkedPart} (hμ : IsNoiseIntensity μ)
    {a b : ℝ} (ha : 0 < a) : IsFiniteMeasure (μ.restrict (angleStrip a b)) := by
  have : IsFiniteMeasure (μ.restrict (markStrip a)) := finite_markStrip hμ ha
  exact isFiniteMeasure_of_le _ (Measure.restrict_mono
    (show angleStrip a b ⊆ markStrip a from fun _ hx => hx.1) le_rfl)

private theorem measurable_length (i : ℕ) : Measurable (fun t : LengthSequence => t i) :=
  (lp.lipschitzWith_one_eval 1 i).continuous.measurable

private def sizeAt (x : ℝ) : PartSize :=
  if hx : x ∈ Ioc (0 : ℝ) 1 then ⟨x, hx⟩ else ⟨1, zero_lt_one, le_rfl⟩

private theorem measurable_sizeAt : Measurable sizeAt :=
  (measurable_id : Measurable (id : PartSize → PartSize)).dite
    measurable_const measurableSet_Ioc

private theorem sizeAt_coe {x : ℝ} (hx : x ∈ Ioc (0 : ℝ) 1) :
    (sizeAt x : ℝ) = x := by simp [sizeAt, hx]

private theorem sizeAt_subtype (x : PartSize) : sizeAt x = x := by
  apply Subtype.ext
  exact sizeAt_coe x.property

private def select (s : ℝ) {k : ℕ} (e : Fin k ↪ ℕ) (p : MarkedPartition) (i : Fin k) :
    MarkedPart := (sizeAt (s * p.1 (e i)), p.2 (e i))

private theorem measurable_select (s : ℝ) {k : ℕ} (e : Fin k ↪ ℕ) :
    Measurable (select s e) :=
  measurable_pi_iff.mpr fun i =>
    (measurable_sizeAt.comp (measurable_const.mul
      ((measurable_length (e i)).comp measurable_fst))).prodMk
      ((measurable_pi_apply (e i)).comp measurable_snd)

private def simplex (s : ℝ) (k : ℕ) : Set (Fin k → MarkedPart) :=
  {u | ∑ i, ((u i).1 : ℝ) < s}

private theorem factorialMeasure_eq {μ : Measure MarkedPart} {κ : Kernel PartSize Angle}
    [IsMarkovKernel κ] (hμ : μ = sizeIntensity ⊗ₘ κ) {s : ℝ} (hs : 0 < s) (hs₁ : s ≤ 1)
    {k : ℕ} (hk : 0 < k) :
    Measure.sum (fun e : Fin k ↪ ℕ => (markedPartitionLaw s κ : Measure MarkedPartition).map
      (select s e)) = (Measure.pi fun _ => μ).restrict (simplex s k) := by
  ext A hA
  let g (z : MarkKernelSpec.MarkedSelection k) (i : Fin k) : MarkedPart :=
    (sizeAt (z.1 i), z.2 i)
  have hg : Measurable g := measurable_pi_iff.mpr fun i =>
    (measurable_sizeAt.comp ((measurable_pi_apply i).comp measurable_fst)).prodMk
      ((measurable_pi_apply i).comp measurable_snd)
  let F := A.indicator (fun _ => (1 : ℝ≥0∞)) ∘ g
  have hF : Measurable F := (measurable_const.indicator hA).comp hg
  have h := (markedFactorial s κ k hs.le hs₁ hk F hF).trans
    (scaledMarkedProductIntensity μ κ hμ s k hs hs₁ F hF)
  calc
    _ = ∑' e : Fin k ↪ ℕ, ∫⁻ p, A.indicator (fun _ => (1 : ℝ≥0∞)) (select s e p)
        ∂(markedPartitionLaw s κ : Measure MarkedPartition) := by
      rw [Measure.sum_apply _ hA]
      apply tsum_congr
      intro e
      rw [Measure.map_apply (measurable_select s e) hA]
      rw [← lintegral_indicator_one ((measurable_select s e) hA)]
      rfl
    _ = ∫⁻ p, ∑' e : Fin k ↪ ℕ, A.indicator (fun _ => (1 : ℝ≥0∞)) (select s e p)
        ∂(markedPartitionLaw s κ : Measure MarkedPartition) :=
      (lintegral_tsum (fun e => ((measurable_const.indicator hA).comp
        (measurable_select s e)).aemeasurable)).symm
    _ = _ := by
      rw [← lintegral_indicator_one hA]
      simp only [F, g, Function.comp_apply, sizeAt_subtype, Prod.eta] at h
      exact h

private theorem ae_partition_parts (s : ℝ) (κ : Kernel PartSize Angle) [IsMarkovKernel κ] :
    ∀ᵐ p ∂(markedPartitionLaw s κ : Measure MarkedPartition),
      (∀ i, p.1 i ∈ Ioc (0 : ℝ) 1) ∧ (∑' i, p.1 i) = 1 := by
  refine Measure.ae_compProd_of_ae_fst (partitionMarkKernel s κ)
    (p := fun t : LengthSequence => (∀ i, t i ∈ Ioc (0 : ℝ) 1) ∧ (∑' i, t i) = 1)
    ?_ poissonDirichletOneParts
  rw [show {x : LengthSequence | (∀ i, x i ∈ Ioc (0 : ℝ) 1) ∧ (∑' i, x i) = 1} =
      (⋂ i, (fun t : LengthSequence => t i) ⁻¹' Ioc (0 : ℝ) 1) ∩
        {x | (∑' i, x i) = (1 : ℝ)} from by ext x; simp]
  exact (MeasurableSet.iInter fun i => (measurable_length i) measurableSet_Ioc).inter
      (measurableSet_eq_fun (Measurable.tsum (L := SummationFilter.unconditional ℕ)
        measurable_length) measurable_const)

private theorem angle_abs_le (θ : Angle) : |(θ : ℝ)| ≤ Real.pi :=
  abs_le.mpr θ.property

private theorem support_cutoff (s a : ℝ) (ha : 0 < a) (p : MarkedPartition)
    (f : ℕ → ℝ) (hf : ∀ i, s * p.1 i ≤ a → f i = 0) :
    (Function.support f).Finite := by
  have hsum : Summable (fun i => ‖p.1 i‖) := by
    simpa using (lp.memℓp p.1).summable (by simp : 0 < (1 : ℝ≥0∞).toReal)
  have hz : Tendsto (fun i => s * p.1 i) atTop (𝓝 0) := by
    have hn : Tendsto (fun i => p.1 i) atTop (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mpr hsum.tendsto_atTop_zero
    simpa using tendsto_const_nhds.mul hn (a := s)
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hz.eventually (gt_mem_nhds ha))
  refine (Finset.range N).finite_toSet.subset ?_
  intro i hi
  rw [Finset.mem_coe, Finset.mem_range]
  exact lt_of_not_ge (fun h => hi (hf i (hN i h).le))

private theorem term_bound {s a : ℝ} (hs : 0 ≤ s) (ha : 0 < a) {C : ℝ} (hC : 0 ≤ C)
    {p : MarkedPartition} (hp : ∀ i, 0 ≤ p.1 i) {f : ℕ → ℝ}
    (hf : ∀ i, f i = 0 ∨ (a < s * p.1 i ∧ |f i| ≤ C)) :
    |∑ᶠ i, f i| ≤ (C * s / a) * ∑' i, p.1 i := by
  have hfin := support_cutoff s a ha p f (fun i hi =>
    (hf i).resolve_right (fun h => hi.not_gt h.1))
  classical
  let I := hfin.toFinset
  have hI : Function.support f ⊆ I := by simp [I]
  have hsum : Summable (fun i => p.1 i) := by
    simpa [Real.norm_of_nonneg (hp _)] using
      (lp.memℓp p.1).summable (by simp : 0 < (1 : ℝ≥0∞).toReal)
  have hcoeff : 0 ≤ C * s / a := by positivity
  rw [finsum_eq_sum_of_support_subset f hI]
  calc
    _ ≤ ∑ i ∈ I, |f i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ I, (C * s / a) * p.1 i := by
      apply Finset.sum_le_sum
      intro i _
      rcases hf i with hz | ⟨hi, hθ⟩
      · simpa [hz] using mul_nonneg hcoeff (hp i)
      · apply hθ.trans
        calc
          C = C * (a / a) := by simp [ha.ne']
          _ ≤ C * ((s * p.1 i) / a) :=
            mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hi.le ha.le) hC
          _ = _ := by ring
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (hsum.sum_le_tsum _ (fun i _ => hp i)) hcoeff

private theorem memLp_angleSum {s a : ℝ} {κ : Kernel PartSize Angle} [IsMarkovKernel κ]
    (hs : 0 ≤ s) (ha : 0 < a) (A : Set ℝ) (hA : MeasurableSet A) (haA : A ⊆ Ioi a)
    (g : Angle → ℝ) (hg : Measurable g) {C : ℝ} (hC : 0 ≤ C) (hbound : ∀ θ, |g θ| ≤ C) :
    MemLp (fun p : MarkedPartition => ∑ᶠ i, if s * p.1 i ∈ A then g (p.2 i) else 0)
      2 (markedPartitionLaw s κ : Measure MarkedPartition) := by
  let f (p : MarkedPartition) (i : ℕ) := if s * p.1 i ∈ A then g (p.2 i) else 0
  have hf (p : MarkedPartition) : (Function.support (f p)).Finite :=
    support_cutoff s a ha p (f p) (fun i hi => ite_eq_right (fun hx => hi.not_gt (haA hx)))
  have hm (i : ℕ) : Measurable (fun p => f p i) :=
    Measurable.ite ((measurable_const.mul ((measurable_length i).comp measurable_fst)) hA)
      (hg.comp ((measurable_pi_apply i).comp measurable_snd)) measurable_const
  have hmeas : Measurable (fun p => ∑ᶠ i, f p i) := by
    have hEq : (fun p => ∑ᶠ i, f p i) = fun p => ∑' i, f p i :=
      funext fun p => (tsum_eq_finsum (hf p)).symm
    rw [hEq]
    exact Measurable.tsum hm
  refine MemLp.of_bound hmeas.aestronglyMeasurable (C * s / a) ?_
  filter_upwards [ae_partition_parts s κ] with p hp
  have h := term_bound hs ha hC (fun i => (hp.1 i).1.le) (f := f p) (fun i => by
    by_cases hi : s * p.1 i ∈ A
    · exact Or.inr ⟨haA hi, by simp [f, hi, hbound]⟩
    · exact Or.inl (ite_eq_right hi))
  simpa only [hp.2, mul_one, Real.norm_eq_abs] using h

private theorem memLp_centred {μ : Measure MarkedPart} {κ : Kernel PartSize Angle}
    [IsMarkovKernel κ] {s a : ℝ} (hs : 0 ≤ s) (ha : 0 < a) :
    MemLp (centredAngleSum μ s a) 2 (markedPartitionLaw s κ : Measure MarkedPartition) :=
  (memLp_angleSum (κ := κ) hs ha (Ioi a) measurableSet_Ioi subset_rfl
    Subtype.val measurable_subtype_coe Real.pi_pos.le angle_abs_le).sub (memLp_const _)

/-- Restricting every slot to a strip whose total possible mass is below the
simplex ceiling removes the simplex constraint. -/
private theorem strip_factorial_integral {μ : Measure MarkedPart} {κ : Kernel PartSize Angle}
    [IsMarkovKernel κ] (hμ : IsNoiseIntensity μ) (hκ : IsNoiseDisintegration μ κ)
    {s a b : ℝ} (hs : 0 < s) (hs₁ : s ≤ 1) (ha : 0 < a)
    {k : ℕ} (hk : 0 < k) (hb : (k : ℝ) * b < s)
    (f : MarkedPart → ℝ) (hf : Measurable f) (hi : Integrable f (μ.restrict (angleStrip a b))) :
    let D := angleStrip a b
    let ν := (markedPartitionLaw s κ : Measure MarkedPartition)
    (∫ p, ∑' e : Fin k ↪ ℕ, ∏ i, D.indicator f (select s e p i) ∂ν) =
      (∫ u in D, f u ∂μ) ^ k := by
  let D := angleStrip a b
  let ν := (markedPartitionLaw s κ : Measure MarkedPartition)
  let T : Set (Fin k → MarkedPart) := (univ : Set (Fin k)).pi (fun _ => D)
  let F (u : Fin k → MarkedPart) := ∏ i, f (u i)
  let G := T.indicator F
  have hD : MeasurableSet D := measurable_angleStrip a b
  have hT : MeasurableSet T := MeasurableSet.pi (to_countable _) (fun _ _ => hD)
  have hF : Measurable F := Finset.measurable_prod _ (fun i _ => hf.comp (measurable_pi_apply i))
  have hG : Measurable G := hF.indicator hT
  have hGT (u : Fin k → MarkedPart) : G u = ∏ i, D.indicator f (u i) := by
    classical
    by_cases h : u ∈ T
    · rw [show G u = F u from indicator_of_mem h _]
      exact Finset.prod_congr rfl (fun i _ => (indicator_of_mem (h i (mem_univ i)) _).symm)
    · rw [show G u = 0 from indicator_of_notMem h _]
      have h' : ∃ i : Fin k, u i ∉ D := by simpa [T, Set.mem_pi] using h
      obtain ⟨i, hi'⟩ := h'
      exact (Finset.prod_eq_zero (Finset.mem_univ i) (indicator_of_notMem hi' _)).symm
  have hTsub : T ⊆ simplex s k := by
    intro u hu
    calc
      ∑ i, ((u i).1 : ℝ) ≤ ∑ _ : Fin k, b :=
        Finset.sum_le_sum (fun i _ => (hu i (mem_univ i)).2)
      _ < s := by simpa using hb
  have hμeq := intensity_eq hμ hκ
  have : SigmaFinite sizeIntensity :=
    SigmaFinite.withDensity_of_ne_top' fun _ => ENNReal.ofReal_ne_top
  have : SigmaFinite μ := SigmaFinite.of_map μ measurable_fst.aemeasurable (hμ.1.symm ▸ inferInstanceAs (SigmaFinite sizeIntensity))
  have : IsFiniteMeasure (μ.restrict D) := finite_angleStrip hμ ha
  have hrestrict : ((Measure.pi fun _ => μ).restrict (simplex s k)).restrict T =
      Measure.pi (fun _ : Fin k => μ.restrict D) := by
    rw [Measure.restrict_restrict hT, inter_eq_left.mpr hTsub]
    exact Measure.restrict_pi_pi _ _
  let M : (Fin k ↪ ℕ) → Measure (Fin k → MarkedPart) := fun e => ν.map (select s e)
  have hM : Measure.sum M = (Measure.pi fun _ => μ).restrict (simplex s k) :=
    factorialMeasure_eq hμeq hs hs₁ hk
  have hInt : Integrable G (Measure.sum M) := by
    rw [hM, integrable_indicator_iff hT, IntegrableOn, hrestrict]
    exact Integrable.fintype_prod (fun _ : Fin k => hi)
  have hFinite : (∑' e : Fin k ↪ ℕ, ∫⁻ p, ‖G (select s e p)‖ₑ ∂ν) ≠ ∞ := by
    have h := hInt.hasFiniteIntegral.ne
    rw [lintegral_sum_measure] at h
    convert h using 1
    apply tsum_congr
    intro e
    exact (lintegral_map hG.enorm (measurable_select s e)).symm
  change (∫ p, ∑' e : Fin k ↪ ℕ, ∏ i, D.indicator f (select s e p i) ∂ν) = _
  simp_rw [← hGT]
  calc
    _ = ∑' e : Fin k ↪ ℕ, ∫ p, G (select s e p) ∂ν :=
      integral_tsum (fun e => (hG.comp (measurable_select s e)).aestronglyMeasurable) hFinite
    _ = ∑' e : Fin k ↪ ℕ, ∫ u, G u ∂M e :=
      tsum_congr fun e => (integral_map (measurable_select s e).aemeasurable
        hG.aestronglyMeasurable).symm
    _ = ∫ u, G u ∂Measure.sum M := (integral_sum_measure hInt).symm
    _ = _ := by
      rw [hM, integral_indicator hT, hrestrict]
      simpa [F] using (integral_fintype_prod_eq_pow (ι := Fin k) (μ := μ.restrict D) f)


private def oneSlot : (Fin 1 ↪ ℕ) ≃ ℕ :=
  Equiv.ofBijective (fun e => e 0) ⟨fun e d h => by
    ext i
    have : i = 0 := Subsingleton.elim _ _
    subst i
    exact h,
    fun n => ⟨⟨fun _ => n, fun _ _ _ => Subsingleton.elim _ _⟩, rfl⟩⟩

private def diagonal : Set (ℕ × ℕ) := {v | v.1 = v.2}

private def diagonalEquiv : ℕ ≃ diagonal where
  toFun i := ⟨(i, i), rfl⟩
  invFun v := v.val.1
  left_inv _ := rfl
  right_inv v := Subtype.ext (Prod.ext rfl v.property)

private def twoSlots : (Fin 2 ↪ ℕ) ≃ (↑(diagonalᶜ) : Type) :=
  Equiv.ofBijective (fun e => ⟨(e 0, e 1), fun he => by
    have : (0 : Fin 2) = 1 := e.injective he
    omega⟩) ⟨fun e d h => by
      ext i
      fin_cases i
      · exact congrArg (fun x : (↑(diagonalᶜ) : Type) => x.val.1) h
      · exact congrArg (fun x : (↑(diagonalᶜ) : Type) => x.val.2) h,
    fun v => by
      let e : Fin 2 ↪ ℕ := ⟨![v.val.1, v.val.2], by
        intro i j h
        fin_cases i <;> fin_cases j
        · rfl
        · exact (v.property h).elim
        · exact (v.property h.symm).elim
        · rfl⟩
      exact ⟨e, Subtype.ext (Prod.ext rfl rfl)⟩⟩

private theorem summable_finite {ι : Type*} (f : ι → ℝ) (hf : (Function.support f).Finite) :
    Summable f := by
  apply (hasSum_sum_of_ne_finset_zero (s := hf.toFinset) (f := f) ?_).summable
  intro i hi
  simpa only [Set.Finite.mem_toFinset, Function.mem_support, not_not] using hi

private theorem square_finsum (f : ℕ → ℝ) (hf : (Function.support f).Finite) :
    (∑ᶠ i, f i) ^ 2 = (∑' i, (f i) ^ 2) + ∑' e : Fin 2 ↪ ℕ, ∏ i, f (e i) := by
  let g (v : ℕ × ℕ) := f v.1 * f v.2
  have hgfin : (Function.support g).Finite :=
    (hf.prod hf).subset (fun v hv => ⟨fun h => hv (by simp [g, h]),
      fun h => hv (by simp [g, h])⟩)
  have hg : Summable g := summable_finite g hgfin
  have h := hg.tsum_subtype_add_tsum_subtype_compl diagonal
  rw [← diagonalEquiv.tsum_eq, ← twoSlots.tsum_eq] at h
  calc
    _ = ∑' v, g v := by
      rw [← tsum_eq_finsum (L := SummationFilter.unconditional ℕ) hf, pow_two, hg.tsum_prod']
      · simp only [g, tsum_mul_left, tsum_mul_right]
      · intro i
        exact (summable_finite f hf).mul_left (f i)
    _ = _ := by
      rw [← h]
      congr 1
      · exact tsum_congr fun i => by simp [g, diagonalEquiv, pow_two]
      · exact tsum_congr fun e => by simp [g, twoSlots, Fin.prod_univ_two]

private def stripTerm (s a b : ℝ) (p : MarkedPartition) (i : ℕ) : ℝ :=
  if s * p.1 i ∈ Ioc a b then (p.2 i : ℝ) else 0

private theorem stripTerm_finite (s a b : ℝ) (ha : 0 < a) (p : MarkedPartition) :
    (Function.support (stripTerm s a b p)).Finite :=
  support_cutoff s a ha p _ (fun _ hi => ite_eq_right (fun h => hi.not_gt h.1))

theorem stripMoments : stripMomentsStatement := by
  intro μ κ _ hμ hκ s a b hs hs₁ ha hab hb
  let ν := (markedPartitionLaw s κ : Measure MarkedPartition)
  let D := angleStrip a b
  let f (u : MarkedPart) : ℝ := u.2
  let S := stripAngleSum s a b
  let m := angleCentre (μ.restrict D)
  have : IsFiniteMeasure (μ.restrict D) := finite_angleStrip hμ ha
  have hf : Measurable f := measurable_subtype_coe.comp measurable_snd
  have hi : Integrable f (μ.restrict D) :=
    Integrable.of_bound hf.aestronglyMeasurable Real.pi (ae_of_all _ fun u => angle_abs_le u.2)
  have hi₂ : Integrable (fun u => f u ^ 2) (μ.restrict D) :=
    Integrable.of_bound (hf.pow_const 2).aestronglyMeasurable (Real.pi ^ 2)
      (ae_of_all _ fun u => by
        rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs (f u)]
        exact pow_le_pow_left₀ (abs_nonneg _) (angle_abs_le u.2) _)
  have hvalid : ∀ᵐ p ∂ν, ∀ i, s * p.1 i ∈ Ioc (0 : ℝ) 1 := by
    filter_upwards [ae_partition_parts s κ] with p hp i
    exact ⟨mul_pos hs (hp.1 i).1,
      (mul_le_mul_of_nonneg_left (hp.1 i).2 hs.le).trans (by simpa using hs₁)⟩
  have hterm {p : MarkedPartition} (hp : ∀ i, s * p.1 i ∈ Ioc (0 : ℝ) 1)
      {k : ℕ} (e : Fin k ↪ ℕ) (i : Fin k) :
      D.indicator f (select s e p i) = stripTerm s a b p (e i) := by
    simp [D, f, angleStrip, stripTerm, select, sizeAt_coe (hp (e i)), indicator]
  have hLp : MemLp S 2 ν := by
    refine MemLp.ae_eq ?_ (memLp_angleSum (κ := κ) hs.le ha (Ioc a b) measurableSet_Ioc
      (fun _ hx => hx.1) Subtype.val measurable_subtype_coe Real.pi_pos.le angle_abs_le)
    exact ae_of_all _ fun p => by
      apply congrArg finsum
      funext i
      by_cases h : s * p.1 i ∈ Ioc a b <;> simp [h]
  have hb₁ : (↑(1 : ℕ) : ℝ) * b < s := by push_cast; linarith
  have hb₂ : (↑(2 : ℕ) : ℝ) * b < s := by push_cast; linarith
  have h₁ : (∫ p, S p ∂ν) = m := by
    have h := strip_factorial_integral hμ hκ hs hs₁ ha (by decide : 0 < 1) hb₁ f hf hi
    simp only [pow_one] at h
    rw [show m = ∫ u in D, f u ∂μ from rfl, ← h]
    change (∫ p, S p ∂ν) = ∫ p, ∑' e : Fin 1 ↪ ℕ, ∏ i, D.indicator f (select s e p i) ∂ν
    apply integral_congr_ae
    filter_upwards [hvalid] with p hp
    change (∑ᶠ i, stripTerm s a b p i) = _
    rw [← tsum_eq_finsum (L := SummationFilter.unconditional ℕ) (stripTerm_finite s a b ha p)]
    simp only [Fin.prod_univ_one, hterm hp]
    exact (oneSlot.tsum_eq (stripTerm s a b p)).symm
  have hdiag : (∫ p, ∑' i, (stripTerm s a b p i)^2 ∂ν) = ∫ u in D, f u ^ 2 ∂μ := by
    have h := strip_factorial_integral hμ hκ hs hs₁ ha (by decide : 0 < 1) hb₁
      (fun u => f u ^ 2) (hf.pow_const 2) hi₂
    simp only [pow_one] at h
    rw [← h]
    apply integral_congr_ae
    filter_upwards [hvalid] with p hp
    simp only [Fin.prod_univ_one, ← oneSlot.tsum_eq (fun i => stripTerm s a b p i ^ 2)]
    apply tsum_congr
    intro e
    rw [show oneSlot e = e 0 from rfl, ← hterm hp e 0]
    change (D.indicator f _ ) ^ 2 = D.indicator (fun u => f u ^ 2) _
    by_cases he : select s e p 0 ∈ D <;> simp [he]
  have hoff : (∫ p, ∑' e : Fin 2 ↪ ℕ, ∏ i, stripTerm s a b p (e i) ∂ν) = m ^ 2 := by
    have h := strip_factorial_integral hμ hκ hs hs₁ ha (by decide : 0 < 2) hb₂ f hf hi
    change _ = (∫ u in D, f u ∂μ)^2 at h
    rw [show m = (∫ u in D, f u ∂μ) from rfl, ← h]
    apply integral_congr_ae
    filter_upwards [hvalid] with p hp
    apply tsum_congr
    intro e
    exact Finset.prod_congr rfl (fun i _ => (hterm hp e i).symm)
  have hSq : Integrable (fun p => S p ^ 2) ν :=
    (memLp_two_iff_integrable_sq hLp.aestronglyMeasurable).mp hLp
  have hDiagInt : Integrable (fun p => ∑' i, stripTerm s a b p i ^ 2) ν := by
    have hS := memLp_angleSum (κ := κ) hs.le ha (Ioc a b) measurableSet_Ioc
      (fun _ hx => hx.1) (fun θ : Angle => (θ : ℝ)^2)
      (measurable_subtype_coe.pow_const 2) (sq_nonneg Real.pi) (fun θ => by
        rw [abs_of_nonneg (sq_nonneg _), ← sq_abs (θ : ℝ)]
        exact pow_le_pow_left₀ (abs_nonneg _) (angle_abs_le θ) _)
    apply (hS.integrable (by norm_num)).congr
    apply ae_of_all
    intro p
    have hfinite : (Function.support (fun i => stripTerm s a b p i ^ 2)).Finite :=
      (stripTerm_finite s a b ha p).subset (fun i hi hz => hi (by simp [hz]))
    change _ = ∑' i, stripTerm s a b p i ^ 2
    rw [tsum_eq_finsum (L := SummationFilter.unconditional ℕ) hfinite]
    apply congrArg finsum
    funext i
    by_cases h : s * p.1 i ∈ Ioc a b <;> simp [stripTerm, h]
  have hOffInt : Integrable (fun p => ∑' e : Fin 2 ↪ ℕ, ∏ i, stripTerm s a b p (e i)) ν := by
    apply (hSq.sub hDiagInt).congr
    exact ae_of_all _ fun p => by
      change S p ^ 2 - _ = _
      have he : S p ^ 2 = (∑' i, stripTerm s a b p i ^ 2) +
          ∑' e : Fin 2 ↪ ℕ, ∏ i, stripTerm s a b p (e i) :=
        square_finsum _ (stripTerm_finite s a b ha p)
      exact sub_eq_of_eq_add (he.trans (add_comm _ _))
  have hsecond : (∫ p, S p ^ 2 ∂ν) = (∫ u in D, f u ^ 2 ∂μ) + m ^ 2 := by
    rw [← hdiag, ← hoff, ← integral_add hDiagInt hOffInt]
    exact integral_congr_ae (ae_of_all _ fun p =>
      square_finsum _ (stripTerm_finite s a b ha p))
  have hSInt : Integrable S ν := hLp.integrable (by norm_num)
  have hlinear : Integrable (fun p => (2 * m) * S p) ν := hSInt.const_mul _
  have hconstant : Integrable (fun _ : MarkedPartition => m ^ 2) ν := integrable_const _
  refine ⟨hLp, h₁, ?_⟩
  change (∫ p, (S p - m) ^ 2 ∂ν) = _
  calc
    _ = ∫ p, (S p ^ 2 - (2 * m) * S p) + m ^ 2 ∂ν := by
      congr 1
      funext p
      ring
    _ = ∫ u in D, f u ^ 2 ∂μ := by
      rw [integral_add (f := fun p => S p ^ 2 - (2 * m) * S p)
        (g := fun _ => m ^ 2) (hSq.sub hlinear) hconstant,
        integral_sub (f := fun p => S p ^ 2) (g := fun p => (2 * m) * S p) hSq hlinear,
        integral_const_mul, h₁, integral_const, hsecond]
      simp only [probReal_univ, one_smul]
      ring
    _ = _ := integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => sq_nonneg _)
      (hf.pow_const 2).aestronglyMeasurable

private theorem centre_sub {μ : Measure MarkedPart} (hμ : IsNoiseIntensity μ)
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    angleCentre (μ.restrict (markStrip a)) - angleCentre (μ.restrict (markStrip b)) =
      angleCentre (μ.restrict (angleStrip a b)) := by
  have hu : angleStrip a b ∪ markStrip b = markStrip a := by
    ext u
    change ((a < (u.1 : ℝ) ∧ (u.1 : ℝ) ≤ b) ∨ b < (u.1 : ℝ)) ↔ a < (u.1 : ℝ)
    constructor
    · rintro (h | h)
      · exact h.1
      · exact hab.trans_lt h
    · intro h
      exact (le_or_gt (u.1 : ℝ) b).imp (fun hb => ⟨h, hb⟩) id
  have hd : Disjoint (angleStrip a b) (markStrip b) :=
    Set.disjoint_left.mpr fun _ h hb => not_lt_of_ge h.2 hb
  have he := Measure.restrict_union (μ := μ) hd (measurable_markStrip b)
  rw [hu] at he
  have : IsFiniteMeasure (μ.restrict (angleStrip a b)) := finite_angleStrip hμ ha
  have : IsFiniteMeasure (μ.restrict (markStrip b)) := finite_markStrip hμ (ha.trans_le hab)
  have hi (ν : Measure MarkedPart) [IsFiniteMeasure ν] :
      Integrable (fun u : MarkedPart => (u.2 : ℝ)) ν :=
    Integrable.of_bound (measurable_subtype_coe.comp measurable_snd).aestronglyMeasurable
      Real.pi (ae_of_all _ fun u => angle_abs_le u.2)
  change (∫ u : MarkedPart, (u.2 : ℝ) ∂μ.restrict (markStrip a)) -
    (∫ u : MarkedPart, (u.2 : ℝ) ∂μ.restrict (markStrip b)) =
    ∫ u : MarkedPart, (u.2 : ℝ) ∂μ.restrict (angleStrip a b)
  rw [he, integral_add_measure (hi _) (hi _), add_sub_cancel_right]

private theorem truncation_sub (s a b : ℝ) (ha : 0 < a) (hab : a ≤ b) (p : MarkedPartition) :
    truncatedAngleSum s a p - truncatedAngleSum s b p = stripAngleSum s a b p := by
  let f (c : ℝ) (i : ℕ) := if c < s * p.1 i then (p.2 i : ℝ) else 0
  have hf (c : ℝ) (hc : 0 < c) : (Function.support (f c)).Finite :=
    support_cutoff s c hc p (f c) (fun i hi => ite_eq_right (not_lt_of_ge hi))
  change (∑ᶠ i, f a i) - (∑ᶠ i, f b i) = ∑ᶠ i, stripTerm s a b p i
  rw [← finsum_sub_distrib (hf a ha) (hf b (ha.trans_le hab))]
  congr 1
  funext i
  by_cases hb : b < s * p.1 i
  · have h' := hab.trans_lt hb
    simp [f, hb, h', stripTerm, not_le_of_gt hb]
  · by_cases h' : a < s * p.1 i
    · simp [f, hb, h', stripTerm, le_of_not_gt hb]
    · simp [f, hb, h', stripTerm]

private theorem stripEnergy_lt_top {μ : Measure MarkedPart} (hμ : IsNoiseIntensity μ) (a b : ℝ) :
    stripEnergy μ a b < ∞ :=
  (lintegral_mono' Measure.restrict_le_self (fun _ => le_rfl)).trans_lt hμ.2

theorem cutoffDifference : cutoffDifferenceStatement := by
  intro μ κ _ hμ hκ s a b hs hs₁ ha hab hb
  dsimp only
  let ν := (markedPartitionLaw s κ : Measure MarkedPartition)
  let S := stripAngleSum s a b
  let m := angleCentre (μ.restrict (angleStrip a b))
  have heq : (fun p => centredAngleSum μ s a p - centredAngleSum μ s b p) =
      fun p => S p - m := by
    funext p
    change (truncatedAngleSum s a p - angleCentre (μ.restrict (markStrip a))) -
      (truncatedAngleSum s b p - angleCentre (μ.restrict (markStrip b))) = S p - m
    rw [sub_sub_sub_comm, truncation_sub s a b ha hab p, centre_sub hμ ha hab]
  obtain ⟨hLp, _, hvar⟩ := stripMoments μ κ hμ hκ s a b hs hs₁ ha hab hb
  have hV : MemLp (fun p => S p - m) 2 ν := hLp.sub (memLp_const _)
  rw [heq, eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num) hV.aestronglyMeasurable]
  have hsq : Integrable (fun p => (S p - m) ^ 2) ν :=
    (memLp_two_iff_integrable_sq hV.aestronglyMeasurable).mp hV
  have hi := ofReal_integral_eq_lintegral_ofReal hsq (ae_of_all _ fun _ => sq_nonneg _)
  change (∫ p, (S p - m) ^ 2 ∂ν) = _ at hvar
  rw [hvar, ENNReal.ofReal_toReal (stripEnergy_lt_top hμ a b).ne] at hi
  norm_num only [ENNReal.toReal_ofNat]
  congr 1
  rw [hi]
  apply lintegral_congr
  intro p
  let x := S p - m
  change ‖x‖ₑ ^ (2 : ℝ) = ENNReal.ofReal (x ^ (2 : ℕ))
  calc
    _ = ENNReal.ofReal (‖x‖ ^ (2 : ℝ)) := by
      rw [← ofReal_norm]
      exact ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num)
    _ = _ := by
      apply congrArg ENNReal.ofReal
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) from rfl, Real.rpow_natCast, Real.norm_eq_abs, sq_abs]

private def tailEnergy (μ : Measure MarkedPart) (b : ℝ) : ℝ≥0∞ :=
  ∫⁻ u in {u : MarkedPart | (u.1 : ℝ) ≤ b}, ENNReal.ofReal ((u.2 : ℝ) ^ 2) ∂μ

private theorem tendsto_tailEnergy {μ : Measure MarkedPart} (hμ : IsNoiseIntensity μ) :
    Tendsto (tailEnergy μ) (𝓝 (0 : ℝ)) (𝓝 0) := by
  let g (u : MarkedPart) := ENNReal.ofReal ((u.2 : ℝ) ^ 2)
  let A (b : ℝ) := {u : MarkedPart | (u.1 : ℝ) ≤ b}
  have hm (b : ℝ) : MeasurableSet (A b) :=
    measurableSet_le (measurable_subtype_coe.comp measurable_fst) measurable_const
  have hg : Measurable g := ((measurable_subtype_coe.comp measurable_snd).pow_const 2).ennreal_ofReal
  have hc := tendsto_lintegral_filter_of_dominated_convergence (μ := μ)
    (l := 𝓝 (0 : ℝ)) (F := fun b => (A b).indicator g) (f := fun _ => 0) g
    (Eventually.of_forall fun b => hg.indicator (hm b))
    (Eventually.of_forall fun b => ae_of_all _ (indicator_le_self' (fun _ _ => bot_le)))
    hμ.2.ne (ae_of_all _ fun u => by
      apply tendsto_const_nhds.congr'
      filter_upwards [Iio_mem_nhds u.1.property.1] with b hb
      exact (indicator_of_notMem (show u ∉ A b from not_le_of_gt (show b < (u.1 : ℝ) from hb)) _).symm)
  simp only [lintegral_indicator (hm _), lintegral_zero] at hc
  exact hc

private theorem stripEnergy_le_tail (μ : Measure MarkedPart) (a b d : ℝ) (h : b ≤ d) :
    stripEnergy μ a b ≤ tailEnergy μ d :=
  lintegral_mono' (Measure.restrict_mono (fun _ hu => hu.2.trans h) le_rfl) (fun _ => le_rfl)

theorem compensatedSum : compensatedSumStatement := by
  intro μ κ _ hμ hκ s hs hs₁
  let ν := (markedPartitionLaw s κ : Measure MarkedPartition)
  let A (δ : ℝ) := centredAngleSum μ s δ
  let U (δ : ℝ) : Lp ℝ 2 ν :=
    if h : 0 < δ then (memLp_centred (κ := κ) (μ := μ) hs.le h).toLp (A δ) else 0
  have hU {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b < s / 2) :
      edist (U a) (U b) = stripEnergy μ a b ^ (1 / 2 : ℝ) := by
    simp only [U, dite_eq_left ha, dite_eq_left (ha.trans_le hab)]
    exact (Lp.edist_toLp_toLp _ _ _ _).trans (cutoffDifference μ κ hμ hκ s a b hs hs₁ ha hab hb)
  have hc : Cauchy (Filter.map U (𝓝[>] (0 : ℝ))) := by
    refine EMetric.cauchy_iff.mpr ⟨NeBot.ne (inferInstance : NeBot (Filter.map U (𝓝[>] (0 : ℝ)))),
      fun ε hε => ?_⟩
    have htail : Tendsto (fun b => tailEnergy μ b ^ (1 / 2 : ℝ)) (𝓝 (0 : ℝ)) (𝓝 0) := by
      have h := (ENNReal.continuous_rpow_const (y := (1 / 2 : ℝ))).tendsto 0
      have h' := h.comp (tendsto_tailEnergy hμ)
      rw [ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at h'
      exact h'
    have hg : ∀ᶠ b : ℝ in 𝓝 (0 : ℝ), tailEnergy μ b ^ (1 / 2 : ℝ) < ε :=
      htail.eventually (Iio_mem_nhds hε)
    let D : Set ℝ := {b | 0 < b ∧ b < s / 2 ∧ tailEnergy μ b ^ (1 / 2 : ℝ) < ε}
    have hD : D ∈ 𝓝[>] (0 : ℝ) := by
      refine eventually_nhdsWithin_iff.mpr ?_
      filter_upwards [Iio_mem_nhds (show (0 : ℝ) < s / 2 by positivity), hg] with b hb he hb₀
      exact ⟨hb₀, hb, he⟩
    refine ⟨U '' D, mem_map.2 (mem_of_superset hD (fun _ hx => ⟨_, hx, rfl⟩)), ?_⟩
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    rcases le_total a b with hab | hba
    · rw [hU ha.1 hab hb.2.1]
      exact (ENNReal.rpow_le_rpow (stripEnergy_le_tail μ a b b le_rfl) (by norm_num)).trans_lt hb.2.2
    · rw [edist_comm, hU hb.1 hba ha.2.1]
      exact (ENNReal.rpow_le_rpow (stripEnergy_le_tail μ b a a le_rfl) (by norm_num)).trans_lt ha.2.2
  obtain ⟨Q, hQ⟩ := CompleteSpace.complete hc
  refine ⟨Q, Lp.memLp Q, ?_⟩
  have h : Tendsto U (𝓝[>] (0 : ℝ)) (𝓝 Q) := hQ
  have ht := EMetric.tendsto_nhds.mp h
  apply ENNReal.tendsto_nhds_zero.mpr
  intro ε hε
  filter_upwards [ht ε hε, self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with δ hδ hδpos
  have he : edist (U δ) Q = eLpNorm (fun p => A δ p - Q p) 2 ν := by
    rw [show U δ = (memLp_centred (κ := κ) (μ := μ) hs.le hδpos).toLp (A δ) from dite_eq_left hδpos,
      Lp.edist_def]
    exact eLpNorm_congr_ae ((memLp_centred (κ := κ) (μ := μ) hs.le hδpos).coeFn_toLp.sub (EventuallyEq.refl _ _))
  exact he ▸ hδ.le

theorem compensatedSumVersion : compensatedSumVersionStatement := by
  intro μ κ η _ _ hκ hη s Q R hs hs₁ hQ hR
  have he := markedPartitionLaw_congr s κ η hs.le hs₁ (noiseDisintegrationUnique μ κ η hκ hη)
  refine ⟨he, ?_⟩
  change MemLp Q 2 (markedPartitionLaw s κ : Measure MarkedPartition) ∧ _ at hQ
  change MemLp R 2 (markedPartitionLaw s η : Measure MarkedPartition) ∧
    Tendsto (fun δ => eLpNorm (fun p => centredAngleSum μ s δ p - R p) 2
      (markedPartitionLaw s η : Measure MarkedPartition)) (𝓝[>] (0 : ℝ)) (𝓝 0) at hR
  have he' : (markedPartitionLaw s κ : Measure MarkedPartition) =
      (markedPartitionLaw s η : Measure MarkedPartition) := congrArg (fun x => x.toMeasure) he
  rw [← he'] at hR
  let ν := (markedPartitionLaw s κ : Measure MarkedPartition)
  change Q =ᵐ[ν] R
  change MemLp Q 2 ν ∧ Tendsto (fun δ => eLpNorm (fun p => centredAngleSum μ s δ p - Q p)
    2 ν) (𝓝[>] (0 : ℝ)) (𝓝 0) at hQ
  have hsum := hR.2.add hQ.2
  rw [add_zero] at hsum
  have : NeBot (𝓝[>] (0 : ℝ)) := nhdsGT_neBot _
  have hz : eLpNorm (Q - R) 2 ν ≤ 0 := ge_of_tendsto hsum (Eventually.of_forall fun δ => by
    let F := centredAngleSum μ s δ
    have h := eLpNorm_sub_le (μ := ν) (f := F - R) (g := F - Q) (p := 2) (by norm_num)
    have heq : F - R - (F - Q) = Q - R := by abel
    rw [heq] at h
    exact h)
  have hzero := (eLpNorm_eq_zero_iff (μ := ν) (p := 2) (by norm_num)).mp
    (le_antisymm hz bot_le)
  filter_upwards [hzero] with p hp
  exact sub_eq_zero.mp hp

end
end ComplexShiftLimits.Compensation
