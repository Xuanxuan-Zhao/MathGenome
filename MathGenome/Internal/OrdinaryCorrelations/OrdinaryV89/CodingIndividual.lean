import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CodingIndividual
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingTable
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingTests
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingCode
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingPropagation
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingPhase
import Batteries.Tactic.OpenPrivate
import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondJensen
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.Probability.Kernel.Composition.IntegralCompProd

import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingThird
open Filter MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory
open scoped Topology BigOperators

namespace OrdinaryV89.CodingIndividual

open CodingIndividualSpec CodingCodeSpec CodingModelSpec CodingObservableSpec
open CodingTestsSpec CodingTableSpec CodingRowsSpec

noncomputable section

universe u

private instance : Fintype TestFamily :=
  Fintype.ofList [.q, .r, .tst] (by intro A; cases A <;> simp)

/-- Conditional averaging on one phase atom. Dividing by zero gives the
zero version on atoms with zero conditional probability. -/
private theorem bounded_phaseMean {Ω : Type u} [mΩ : MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {m : MeasurableSpace Ω}
    (_hm : m ≤ mΩ) {S : Set Ω} (hS : MeasurableSet[mΩ] S)
    {g : Ω → ℝ} (hg : Integrable g μ) {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ y, |g y| ≤ C) :
    ∃ k : Ω → ℝ, Measurable[m] k ∧ (∀ y, |k y| ≤ C) ∧
      (∀ y, μ[S.indicator (fun _ => (1 : ℝ)) | m] y = 0 → k y = 0) ∧
      ((μ[S.indicator (fun _ => (1 : ℝ)) | m]) * k =ᵐ[μ] μ[S.indicator g | m]) := by
  let I : Ω → ℝ := S.indicator (fun _ => 1)
  let p := μ[I | m]
  let q := μ[S.indicator g | m]
  let k (y : Ω) := max (-C) (min C (q y / p y))
  have hp : Measurable[m] p := stronglyMeasurable_condExp.measurable
  have hq : Measurable[m] q := stronglyMeasurable_condExp.measurable
  refine ⟨k, measurable_const.max (measurable_const.min (hq.div hp)), ?_, ?_, ?_⟩
  · intro y
    exact abs_le.mpr ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  · intro y hy
    change p y = 0 at hy
    simp [k, hy, min_eq_right hC, max_eq_right (by linarith : -C ≤ 0)]
  have hI : Integrable I μ := (integrable_const _).indicator hS
  have hI₀ : 0 ≤ᵐ[μ] I := ae_of_all μ fun y => by
    unfold I
    by_cases hy : y ∈ S <;> simp [hy]
  have hp₀ : 0 ≤ᵐ[μ] p := condExp_nonneg hI₀
  have hInd := hg.indicator hS
  have hnorm : (fun y => ‖S.indicator g y‖) ≤ᵐ[μ] C • I := ae_of_all μ fun y => by
    by_cases hy : y ∈ S <;> simp [I, hy, Real.norm_eq_abs, hbound]
  have HB := condExp_mono (m := m) hInd.norm (hI.smul C) hnorm
  have HS := condExp_smul (μ := μ) C I m
  have HJ := norm_condExp_le (m := m) (μ := μ) (S.indicator g)
  filter_upwards [hp₀, HB, HS, HJ] with y hy hmono hscale hj
  have habs : |q y| ≤ C * p y := by
    rw [← Real.norm_eq_abs]
    exact hj.trans (hmono.trans_eq hscale)
  change p y * k y = q y
  by_cases h0 : p y = 0
  · have hq0 : q y = 0 := abs_nonpos_iff.mp (by simpa [h0] using habs)
    simp [h0, hq0]
  have hpos := lt_of_le_of_ne hy (Ne.symm h0)
  have hdiv : |q y / p y| ≤ C := by
    rw [abs_div, abs_of_pos hpos]
    exact (div_le_iff₀ hpos).mpr habs
  rw [abs_le] at hdiv
  rw [show k y = q y / p y from by simp [k, min_eq_right hdiv.2, max_eq_right hdiv.1]]
  exact mul_div_cancel₀ _ h0

@[instance_reducible] private def traceField {Ω : Type u} (m : MeasurableSpace Ω) (S : Set Ω) :
    MeasurableSpace Ω where
  MeasurableSet' U := ∃ T : Set Ω, MeasurableSet[m] T ∧ U ∩ S = T ∩ S
  measurableSet_empty := ⟨∅, MeasurableSet.empty, rfl⟩
  measurableSet_compl := by
    rintro U ⟨T, hT, h⟩
    refine ⟨Tᶜ, hT.compl, ?_⟩
    ext y
    by_cases hy : y ∈ S
    · have he := congrArg (fun V : Set Ω => y ∈ V) h
      simpa only [Set.mem_inter_iff, Set.mem_compl_iff, hy, and_true] using not_congr (iff_of_eq
        (by simpa only [Set.mem_inter_iff, hy, and_true] using he))
    · simp [hy]
  measurableSet_iUnion := by
    intro U hU
    choose T hT h using hU
    exact ⟨⋃ n, T n, MeasurableSet.iUnion hT, by simp_rw [Set.iUnion_inter, h]⟩

/-- Adding the phase supplies no extra measurable events on a fixed phase atom. -/
private theorem trace_phase {Ω : Type u} (m : MeasurableSpace Ω)
    {β : Type*} [MeasurableSpace β] (α : Ω → β) (b : β) :
    m ⊔ MeasurableSpace.comap α inferInstance ≤ traceField m (α ⁻¹' {b}) := by
  classical
  apply sup_le
  · exact fun U hU => ⟨U, hU, rfl⟩
  · rintro _ ⟨T, _, rfl⟩
    by_cases hb : b ∈ T
    · refine ⟨Set.univ, MeasurableSet.univ, ?_⟩
      ext y
      by_cases hy : α y = b <;> simp [hy, hb]
    · refine ⟨∅, MeasurableSet.empty, ?_⟩
      ext y
      by_cases hy : α y = b <;> simp [hy, hb]

private theorem phaseMean_agrees {Ω : Type u} [mΩ : MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {m : MeasurableSpace Ω}
    {β : Type*} [MeasurableSpace β] [MeasurableSingletonClass β]
    (hm : m ≤ mΩ) {α : Ω → β} (hα : Measurable[mΩ] α) (b : β)
    {g : Ω → ℝ} (hg : Integrable g μ) {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ y, |g y| ≤ C) :
    ∃ k : Ω → ℝ, Measurable[m] k ∧ (∀ y, |k y| ≤ C) ∧
      (∀ y, μ[(α ⁻¹' {b}).indicator (fun _ => (1 : ℝ)) | m] y = 0 → k y = 0) ∧
      ∀ᵐ y ∂μ, α y = b →
        k y = μ[g | m ⊔ MeasurableSpace.comap α inferInstance] y := by
  let S := α ⁻¹' {b}
  let I : Ω → ℝ := S.indicator (fun _ => 1)
  let m' := m ⊔ MeasurableSpace.comap α inferInstance
  let _ : MeasurableSpace Ω := mΩ
  have hm' : m' ≤ mΩ := sup_le hm hα.comap_le
  have hS : MeasurableSet[mΩ] S := hα (measurableSet_singleton b)
  have hmS : MeasurableSet[m'] S :=
    (le_sup_right : MeasurableSpace.comap α inferInstance ≤ m') S
      ⟨{b}, measurableSet_singleton b, rfl⟩
  obtain ⟨k, hk, hkC, hk0, hEq⟩ := bounded_phaseMean hm hS hg hC hbound
  refine ⟨k, hk, hkC, hk0, ?_⟩
  have hI : Integrable I μ := (integrable_const _).indicator hS
  have hpull := condExp_stronglyMeasurable_mul_of_bound (μ := μ) hm
    hk.stronglyMeasurable hI C (ae_of_all _ fun y => by simpa [Real.norm_eq_abs] using hkC y)
  have hmul : k * I = S.indicator k := by
    funext y
    by_cases hy : y ∈ S <;> simp [I, hy]
  have hpull' : μ[S.indicator k | m] =ᵐ[μ] μ[S.indicator g | m] := by
    rw [← hmul]
    filter_upwards [hpull, hEq] with y h₁ h₂
    exact h₁.trans ((mul_comm _ _).trans h₂)
  have hkI : Integrable k μ := (integrable_const C).mono' (hk.mono hm le_rfl).aestronglyMeasurable
    (ae_of_all μ fun y => by simpa [Real.norm_eq_abs] using hkC y)
  have htest (T : Set Ω) (hT : MeasurableSet[m] T) :
      (∫ y in T ∩ S, k y ∂μ) = ∫ y in T ∩ S, g y ∂μ := by
    rw [← setIntegral_indicator hS, ← setIntegral_indicator hS (f := g),
      ← setIntegral_condExp hm (hkI.indicator hS) hT, ← setIntegral_condExp hm (hg.indicator hS) hT]
    exact integral_congr_ae (ae_restrict_of_ae hpull')
  have hrefined : S.indicator k =ᵐ[μ] μ[S.indicator g | m'] := by
    refine ae_eq_condExp_of_forall_setIntegral_eq hm' (hg.indicator hS)
      (fun _ _ _ => (hkI.indicator hS).integrableOn) ?_
      (((hk.mono le_sup_left le_rfl).indicator hmS).stronglyMeasurable.aestronglyMeasurable)
    intro U hU _
    obtain ⟨T, hT, hUT⟩ := trace_phase m α b U hU
    change U ∩ S = T ∩ S at hUT
    rw [setIntegral_indicator hS, setIntegral_indicator hS, hUT]
    exact htest T hT
  have hmul' : I * g = S.indicator g := by
    funext y
    by_cases hy : y ∈ S <;> simp [I, hy]
  have hpull'' := condExp_mul_of_stronglyMeasurable_left (m := m')
    ((measurable_const.indicator hmS : Measurable[m'] I).stronglyMeasurable)
    (hmul'.symm ▸ hg.indicator hS) hg
  rw [hmul'] at hpull''
  filter_upwards [hrefined.trans hpull''] with y hy hb
  have hyS : y ∈ S := hb
  simpa [I, hyS] using hy

/-- Discarding the middle coordinate leaves a conditional product of the
refined kernel with itself. -/
private theorem map_outer_product {Ω : Type u} [mΩ : MeasurableSpace Ω]
    {m : MeasurableSpace Ω} {μ : @Measure Ω m} [SFinite μ]
    (c b : @Kernel Ω Ω m mΩ) [IsMarkovKernel c] [IsMarkovKernel b] :
    let p (x : (Ω × Ω) × Ω) := (x.1.1, x.2)
    @Measure.map ((Ω × Ω) × Ω) (Ω × Ω) ((mΩ.prod mΩ).prod mΩ) (mΩ.prod mΩ)
      p (@Measure.snd Ω ((Ω × Ω) × Ω) m ((mΩ.prod mΩ).prod mΩ)
        (μ ⊗ₘ ((c ×ₖ b) ×ₖ c))) =
      @Measure.snd Ω (Ω × Ω) m (mΩ.prod mΩ) (μ ⊗ₘ (c ×ₖ c)) := by
  intro p
  let _ : MeasurableSpace Ω := mΩ
  have hp : Measurable p := measurable_fst.fst.prodMk measurable_snd
  apply Measure.ext
  intro S hS
  have hpre := hp hS
  rw [Measure.map_apply hp hS,
    @Measure.snd_apply Ω ((Ω × Ω) × Ω) m ((mΩ.prod mΩ).prod mΩ) _ _ hpre,
    @Measure.snd_apply Ω (Ω × Ω) m (mΩ.prod mΩ) _ _ hS,
    Measure.compProd_apply (@measurable_snd Ω ((Ω × Ω) × Ω) m ((mΩ.prod mΩ).prod mΩ) _ hpre),
    Measure.compProd_apply (@measurable_snd Ω (Ω × Ω) m (mΩ.prod mΩ) _ hS)]
  apply lintegral_congr
  intro y
  change ((c ×ₖ b) ×ₖ c) y (p ⁻¹' S) = (c ×ₖ c) y S
  rw [Kernel.prod_apply, Kernel.prod_apply, Kernel.prod_apply,
    ← Measure.map_apply hp hS]
  change (((c y).prod (b y)).prod (c y)).map (Prod.map Prod.fst id) S = _
  rw [← Measure.map_prod_map _ _ measurable_fst measurable_id, Measure.map_fst_prod,
    measure_univ, one_smul, Measure.map_id]

/-- Events in the original and refined fields can use representatives in a
Borel field agreeing modulo null sets. This property is closed under joins. -/
@[instance_reducible] private def representedField {Ω : Type u} [MeasurableSpace Ω]
    (μ : Measure Ω) (m : MeasurableSpace Ω) : MeasurableSpace Ω where
  MeasurableSet' S := ∃ T : Set Ω, MeasurableSet[m] T ∧ S =ᵐ[μ] T
  measurableSet_empty := ⟨∅, MeasurableSet.empty, .rfl⟩
  measurableSet_compl := fun _ ⟨T, hT, heq⟩ => ⟨Tᶜ, hT.compl, heq.compl⟩
  measurableSet_iUnion := by
    intro S hS
    choose T hT heq using hS
    exact ⟨⋃ j, T j, MeasurableSet.iUnion hT, EventuallyEqSet.countable_iUnion heq⟩

private theorem thirdPair {Ω : Type u} [mΩ : MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {info : MeasurableSpace Ω}
    {k : ℕ} {α : Ω → Fin k} {ν : @Measure (Ω × Ω) (mΩ.prod mΩ)}
    {ξ : @Measure ((Ω × Ω) × Ω) ((mΩ.prod mΩ).prod mΩ)}
    (hc : @CodingThirdSpec.ThirdCoupling Ω mΩ μ info k α ν ξ) :
    @CodingPropagationSpec.ConditionalPair Ω mΩ μ (info ⊔ MeasurableSpace.comap α inferInstance)
      (@Measure.map ((Ω × Ω) × Ω) (Ω × Ω) ((mΩ.prod mΩ).prod mΩ) (mΩ.prod mΩ)
        (fun x => (x.1.1, x.2)) ξ) := by
  obtain ⟨m, hm, hInfo, hM, b, hb, _, _, hm', c, hc, hDiag, hLaw⟩ := hc
  let phaseField := MeasurableSpace.comap α inferInstance
  let refined := m ⊔ phaseField
  let _ : MeasurableSpace Ω := mΩ
  let b' : @Kernel Ω Ω refined mΩ :=
    b.comap id (measurable_id'' (le_sup_left : m ≤ refined))
  have hjoin {f g : MeasurableSpace Ω}
      (h : f ≤ @representedField Ω mΩ μ g) :
      f ⊔ phaseField ≤ @representedField Ω mΩ μ (g ⊔ phaseField) := by
    apply sup_le
    · intro S hS
      obtain ⟨T, hT, heq⟩ := h S hS
      exact ⟨T, (le_sup_left : g ≤ g ⊔ phaseField) T hT, heq⟩
    · intro S hS
      exact ⟨S, (le_sup_right : phaseField ≤ g ⊔ phaseField) S hS, .rfl⟩
  refine ⟨refined, hm', ?_, ?_, c, hc, hDiag, ?_⟩
  · exact hjoin (fun S hS => hInfo S hS)
  · exact hjoin (fun S hS => hM S hS)
  rw [← hLaw]
  exact (map_outer_product c b').symm

private theorem integrable_of_abs_le {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] {f : X → ℝ} (hf : Measurable f)
    {C : ℝ} (hb : ∀ x, |f x| ≤ C) : Integrable f μ :=
  Integrable.of_bound hf.aestronglyMeasurable C
    (ae_of_all _ fun x => by simpa [Real.norm_eq_abs] using hb x)

private theorem compProd_finite {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) [IsFiniteMeasure μ] (c : Kernel X Y) [IsMarkovKernel c] :
    IsFiniteMeasure (μ ⊗ₘ c) :=
  ⟨by rw [Measure.compProd_apply_univ]; exact measure_lt_top μ Set.univ⟩

/-- The diagonal identity lets a measurable function of the conditioning
data be evaluated at either coordinate. -/
private theorem diagonal_integral {Ω : Type u} [mΩ : MeasurableSpace Ω]
    {μ : @Measure Ω mΩ} [IsFiniteMeasure μ] {m : MeasurableSpace Ω}
    (hm : m ≤ mΩ) (c : @Kernel Ω Ω m mΩ) [IsMarkovKernel c]
    (hDiag : (μ.trim hm) ⊗ₘ c =
      @Measure.map Ω (Ω × Ω) mΩ (m.prod mΩ) Function.diag μ)
    {f g : Ω → ℝ} (hf : Measurable[mΩ] f) (hg : Measurable[m] g)
    {C D : ℝ} (hC : ∀ y, |f y| ≤ C) (hD : ∀ y, |g y| ≤ D) :
    (∫ y, g y * (∫ x, f x ∂c y) ∂μ.trim hm) = ∫ x, g x * f x ∂μ := by
  let _ : MeasurableSpace Ω := mΩ
  let _ : MeasurableSpace (Ω × Ω) := m.prod mΩ
  let Q := (μ.trim hm) ⊗ₘ c
  have hF : Measurable[m.prod mΩ] (fun x : Ω × Ω => g x.1 * f x.2) :=
    (hg.comp (@measurable_fst Ω Ω m mΩ)).mul (hf.comp (@measurable_snd Ω Ω m mΩ))
  have hQ : @IsFiniteMeasure (Ω × Ω) (m.prod mΩ) Q :=
    @compProd_finite Ω Ω m mΩ (μ.trim hm) inferInstance c inferInstance
  have hi : Integrable[m.prod mΩ] (fun x => g x.1 * f x.2) Q :=
    @integrable_of_abs_le (Ω × Ω) (m.prod mΩ) Q hQ _ hF (D * C) fun x => by
      rw [abs_mul]
      exact mul_le_mul (hD x.1) (hC x.2) (abs_nonneg _) ((abs_nonneg _).trans (hD x.1))
  have hd : @Measurable Ω (Ω × Ω) mΩ (m.prod mΩ) Function.diag :=
    (measurable_id'' hm).prodMk (@measurable_id Ω mΩ)
  calc
    _ = ∫ y, ∫ x, g y * f x ∂c y ∂μ.trim hm := by simp_rw [integral_const_mul]
    _ = ∫ x : Ω × Ω, g x.1 * f x.2 ∂Q := (Measure.integral_compProd hi).symm
    _ = _ := by
      rw [show Q = _ from hDiag]
      exact integral_map_of_stronglyMeasurable hd hF.stronglyMeasurable

private theorem kernelMean_eq_condExp {Ω : Type u} [mΩ : MeasurableSpace Ω]
    {μ : @Measure Ω mΩ} [IsFiniteMeasure μ] {m : MeasurableSpace Ω}
    (hm : m ≤ mΩ) (c : @Kernel Ω Ω m mΩ) [IsMarkovKernel c]
    (hDiag : (μ.trim hm) ⊗ₘ c =
      @Measure.map Ω (Ω × Ω) mΩ (m.prod mΩ) Function.diag μ)
    {f : Ω → ℝ} (hf : Measurable[mΩ] f) {C : ℝ} (hC : ∀ y, |f y| ≤ C) :
    (fun y => ∫ x, f x ∂c y) =ᵐ[μ] μ[f | m] := by
  let _ : MeasurableSpace Ω := mΩ
  let g (y : Ω) := ∫ x, f x ∂c y
  have hg : StronglyMeasurable[m] g := hf.stronglyMeasurable.integral_kernel
  have hgb (y : Ω) : |g y| ≤ C :=
    by simpa [g, Real.norm_eq_abs] using
      norm_integral_le_of_norm_le_const (f := f)
        (ae_of_all (c y) fun x => by simpa [Real.norm_eq_abs] using hC x)
  have hi : Integrable g μ := integrable_of_abs_le (hg.measurable.mono hm le_rfl) hgb
  refine ae_eq_condExp_of_forall_setIntegral_eq hm (integrable_of_abs_le hf hC)
    (fun _ _ _ => hi.integrableOn) ?_ hg.aestronglyMeasurable
  intro T hT _
  let I : Ω → ℝ := T.indicator (fun _ => 1)
  have hI : Measurable[m] I := measurable_const.indicator hT
  have hbI (y : Ω) : |I y| ≤ 1 := by by_cases h : y ∈ T <;> simp [I, h]
  have h := diagonal_integral hm c hDiag hf hI hC hbI
  change (∫ y, I y * g y ∂μ.trim hm) = ∫ x, I x * f x ∂μ at h
  have heq : (∫ y, I y * g y ∂μ) = ∫ x, I x * f x ∂μ :=
    (integral_trim (μ := μ) hm (hI.stronglyMeasurable.mul hg)).trans h
  have hInd (j : Ω → ℝ) : (fun y => I y * j y) = T.indicator j := by
    funext y
    by_cases hy : y ∈ T <;> simp [I, hy]
  rw [hInd g, hInd f, integral_indicator (hm T hT), integral_indicator (hm T hT)] at heq
  exact heq

/-- A first-coordinate test can be multiplied by the conditional mean of
a second-coordinate letter. -/
private theorem integral_conditional_product {Ω : Type u} [mΩ : MeasurableSpace Ω]
    {μ : @Measure Ω mΩ} [IsFiniteMeasure μ] {m : MeasurableSpace Ω}
    (hm : m ≤ mΩ) (c : @Kernel Ω Ω m mΩ) [IsMarkovKernel c]
    (hDiag : (μ.trim hm) ⊗ₘ c =
      @Measure.map Ω (Ω × Ω) mΩ (m.prod mΩ) Function.diag μ)
    {f g : Ω → ℝ} (hf : Measurable[mΩ] f) (hg : Measurable[mΩ] g)
    {C D : ℝ} (hC : ∀ y, |f y| ≤ C) (hD : ∀ y, |g y| ≤ D) :
    let ν := @Measure.snd Ω (Ω × Ω) m (mΩ.prod mΩ) ((μ.trim hm) ⊗ₘ (c ×ₖ c))
    (∫ x, f x.1 * g x.2 ∂ν) = ∫ y, f y * μ[g | m] y ∂μ := by
  intro ν
  let _ : MeasurableSpace Ω := mΩ
  let Q := (μ.trim hm) ⊗ₘ (c ×ₖ c)
  let G (y : Ω) := ∫ x, g x ∂c y
  have hG : Measurable[m] G := hg.stronglyMeasurable.integral_kernel.measurable
  have hGb (y : Ω) : |G y| ≤ D :=
    by simpa [G, Real.norm_eq_abs] using
      norm_integral_le_of_norm_le_const (f := g)
        (ae_of_all (c y) fun x => by simpa [Real.norm_eq_abs] using hD x)
  have hfg : Measurable (fun x : Ω × Ω => f x.1 * g x.2) :=
    (hf.comp measurable_fst).mul (hg.comp measurable_snd)
  have hs := @measurable_snd Ω (Ω × Ω) m (mΩ.prod mΩ)
  have hQ : @IsFiniteMeasure (Ω × (Ω × Ω)) (m.prod (mΩ.prod mΩ)) Q :=
    @compProd_finite Ω (Ω × Ω) m (mΩ.prod mΩ) (μ.trim hm) inferInstance (c ×ₖ c) inferInstance
  have hInt : Integrable[m.prod (mΩ.prod mΩ)]
      (fun x => f x.2.1 * g x.2.2) Q :=
    @integrable_of_abs_le (Ω × (Ω × Ω)) (m.prod (mΩ.prod mΩ)) Q hQ _
      (hfg.comp hs) (C * D) fun x => by
      rw [abs_mul]
      exact mul_le_mul (hC x.2.1) (hD x.2.2) (abs_nonneg _) ((abs_nonneg _).trans (hC x.2.1))
  calc
    _ = ∫ x : Ω × (Ω × Ω), f x.2.1 * g x.2.2 ∂Q :=
      integral_map_of_stronglyMeasurable hs hfg.stronglyMeasurable
    _ = ∫ y, G y * (∫ x, f x ∂c y) ∂μ.trim hm := by
      rw [Measure.integral_compProd hInt]
      apply integral_congr_ae
      exact ae_of_all _ fun y => by
        change (∫ b : Ω × Ω, f b.1 * g b.2 ∂(c ×ₖ c) y) = G y * ∫ x, f x ∂c y
        rw [Kernel.prod_apply, integral_prod_mul]
        exact mul_comm _ _
    _ = ∫ y, G y * f y ∂μ := diagonal_integral hm c hDiag hf hG hC hGb
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [kernelMean_eq_condExp hm c hDiag hg hD] with y hy
      exact (mul_comm _ _).trans (congrArg (f y * ·) hy)

/-- Conditional expectations on the completed space agree when all events
in their conditioning fields have counterparts modulo null sets. -/
private theorem condExp_of_representedFields {Ω : Type u} [mΩ : MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {m l : MeasurableSpace Ω}
    (hm : m ≤ mΩ)
    (hl : l ≤ (@NullMeasurableSpace.instMeasurableSpace Ω mΩ μ))
    (hml : m ≤ @representedField Ω mΩ μ l)
    (hlm : l ≤ @representedField Ω mΩ μ m)
    {f : Ω → ℝ} (hf : Integrable[mΩ] f μ) :
    μ.completion[f | l] =ᵐ[μ] μ[f | m] := by
  let M : MeasurableSpace Ω := @NullMeasurableSpace.instMeasurableSpace Ω mΩ μ
  let j := m ⊔ l
  let _ : MeasurableSpace Ω := M
  let μc : @Measure Ω M := μ.completion
  change μc[f | l] =ᵐ[μ] μ[f | m]
  have hFinite : IsFiniteMeasure μc := ⟨measure_lt_top μ Set.univ⟩
  have hΩ : mΩ ≤ M := fun _ h => h.nullMeasurableSet
  have hj : j ≤ M := sup_le (hm.trans hΩ) hl
  have htrim : μc.trim hΩ = μ :=
    @Measure.ext Ω mΩ _ _ fun S hS => trim_measurableSet_eq hΩ hS
  have hfc : Integrable[M] f μc :=
    integrable_of_integrable_trim hΩ (htrim.symm ▸ hf)
  have hmc : Integrable[M] (μ[f | m]) μc :=
    integrable_of_integrable_trim hΩ (htrim.symm ▸ integrable_condExp)
  have hleft : μc[f | l] =ᵐ[μc] μc[f | j] := by
    refine ae_eq_condExp_of_forall_setIntegral_eq hj hfc
      (fun _ _ _ => integrable_condExp.integrableOn) ?_
      ((stronglyMeasurable_condExp.mono (le_sup_right : l ≤ j)).aestronglyMeasurable)
    intro U hU _
    have hrep : j ≤ @representedField Ω mΩ μ l :=
      sup_le hml fun S hS => ⟨S, hS, .rfl⟩
    obtain ⟨T, hT, heq⟩ := hrep U hU
    rw [Measure.restrict_congr_set (show U =ᵐ[μc] T from heq)]
    exact setIntegral_condExp hl hfc hT
  have hright : μ[f | m] =ᵐ[μc] μc[f | j] := by
    have hSM : StronglyMeasurable[m] (μ[f | m]) := stronglyMeasurable_condExp
    refine ae_eq_condExp_of_forall_setIntegral_eq hj hfc
      (fun _ _ _ => hmc.integrableOn) ?_
      ((hSM.mono (le_sup_left : m ≤ j)).aestronglyMeasurable)
    intro U hU _
    have hrep : j ≤ @representedField Ω mΩ μ m :=
      sup_le (fun S hS => ⟨S, hS, .rfl⟩) hlm
    obtain ⟨T, hT, heq⟩ := hrep U hU
    rw [Measure.restrict_congr_set (show U =ᵐ[μc] T from heq)]
    have hTΩ := hm T hT
    have hres : (μc.restrict T).trim hΩ = μ.restrict T := by
      rw [← restrict_trim hΩ μc hTΩ, htrim]
    have hz {g : Ω → ℝ} (hg : @AEStronglyMeasurable Ω ℝ _ mΩ mΩ g μ) :
        (∫ y in T, g y ∂μc) = ∫ y in T, g y ∂μ :=
      (integral_trim_ae hΩ (hres.symm ▸ hg.mono_measure Measure.restrict_le_self)).trans
        (congrArg (fun ρ : @Measure Ω mΩ => ∫ y, g y ∂ρ) hres)
    rw [hz ((hSM.mono hm).aestronglyMeasurable), hz hf.aestronglyMeasurable]
    exact setIntegral_condExp hm hf hT
  exact hleft.trans hright.symm

/-- Taking the conditional mean of the second copy reduces the weighted
absolute error. The weight is evaluated entirely on the first copy. -/
private theorem weighted_conditional_mean_le {Ω : Type u} [mΩ : MeasurableSpace Ω]
    {μ : @Measure Ω mΩ} [IsFiniteMeasure μ] {m : MeasurableSpace Ω}
    (hm : m ≤ mΩ) (c : @Kernel Ω Ω m mΩ) [IsMarkovKernel c]
    (hDiag : (μ.trim hm) ⊗ₘ c =
      @Measure.map Ω (Ω × Ω) mΩ (m.prod mΩ) Function.diag μ)
    {f w : Ω → ℝ} (hf : Measurable[mΩ] f) (hw : Measurable[mΩ] w)
    {C D : ℝ} (hC : ∀ y, |f y| ≤ C) (hD : ∀ y, |w y| ≤ D) (hw₀ : ∀ y, 0 ≤ w y) :
    let ν := @Measure.snd Ω (Ω × Ω) m (mΩ.prod mΩ) ((μ.trim hm) ⊗ₘ (c ×ₖ c))
    (∫ y, w y * |f y - μ[f | m] y| ∂μ) ≤ ∫ x, w x.1 * |f x.1 - f x.2| ∂ν := by
  classical
  intro ν
  let _ : MeasurableSpace Ω := mΩ
  let q := μ[f | m]
  let t (y : Ω) := if 0 ≤ f y - q y then w y else -w y
  have hq : Measurable q := stronglyMeasurable_condExp.measurable.mono hm le_rfl
  have ht : Measurable t := hw.ite (measurableSet_le measurable_const (hf.sub hq)) hw.neg
  have htb (y : Ω) : |t y| ≤ D := by
    unfold t
    split <;> simpa only [abs_neg] using hD y
  have hsign (y : Ω) : t y * (f y - q y) = w y * |f y - q y| := by
    by_cases h : 0 ≤ f y - q y
    · simp only [t, ite_eq_left h, abs_of_nonneg h]
    · simp only [t, ite_eq_right h, abs_of_neg (lt_of_not_ge h), neg_mul, mul_neg]
  have hν : IsFiniteMeasure ν := ⟨by
    change (@Measure.snd Ω (Ω × Ω) m (mΩ.prod mΩ)
      ((μ.trim hm) ⊗ₘ (c ×ₖ c))) Set.univ < ⊤
    rw [@Measure.snd_univ Ω (Ω × Ω) m (mΩ.prod mΩ), Measure.compProd_apply_univ]
    exact measure_lt_top _ _⟩
  have hprod (g : Ω × Ω → ℝ) (hg : Measurable g) (hb : ∀ x, |g x| ≤ C) :
      Integrable (fun x => t x.1 * g x) ν :=
    integrable_of_abs_le ((ht.comp measurable_fst).mul hg) fun x => by
      rw [abs_mul]
      exact mul_le_mul (htb x.1) (hb x) (abs_nonneg _) ((abs_nonneg _).trans (htb x.1))
  have hL : Integrable (fun x : Ω × Ω => t x.1 * f x.1) ν :=
    hprod _ (hf.comp measurable_fst) fun x => hC x.1
  have hR : Integrable (fun x : Ω × Ω => t x.1 * f x.2) ν :=
    hprod _ (hf.comp measurable_snd) fun x => hC x.2
  have hPhys : Integrable (fun x : Ω × Ω => w x.1 * |f x.1 - f x.2|) ν := by
    apply integrable_of_abs_le ((hw.comp measurable_fst).mul
      (continuous_abs.measurable.comp ((hf.comp measurable_fst).sub (hf.comp measurable_snd)))) (C := D * (C + C))
    intro x
    simp only [Pi.mul_apply, Function.comp_apply]
    rw [abs_mul, abs_abs]
    exact mul_le_mul (hD x.1) ((abs_sub _ _).trans (add_le_add (hC x.1) (hC x.2)))
      (abs_nonneg _) ((abs_nonneg _).trans (hD x.1))
  have hμL : Integrable (fun y => t y * f y) μ :=
    (integrable_of_abs_le hf hC).bdd_mul ht.aestronglyMeasurable
      (ae_of_all μ fun y => by simpa [Real.norm_eq_abs] using htb y)
  have hμR : Integrable (fun y => t y * q y) μ :=
    (integrable_condExp : Integrable q μ).bdd_mul ht.aestronglyMeasurable
      (ae_of_all μ fun y => by simpa [Real.norm_eq_abs] using htb y)
  have hfirst : (∫ x, t x.1 * f x.1 ∂ν) = ∫ y, t y * f y ∂μ := by
    have hb (y : Ω) : |t y * f y| ≤ D * C := by
      rw [abs_mul]
      exact mul_le_mul (htb y) (hC y) (abs_nonneg _) ((abs_nonneg _).trans (htb y))
    simpa only [Pi.mul_apply, mul_one, condExp_const hm (1 : ℝ)] using integral_conditional_product
      hm c hDiag (ht.mul hf) measurable_const hb (fun _ => by norm_num : ∀ y : Ω, |(1 : ℝ)| ≤ 1)
  have hsecond : (∫ x, t x.1 * f x.2 ∂ν) = ∫ y, t y * q y ∂μ :=
    integral_conditional_product hm c hDiag ht hf htb hC
  change (∫ y, w y * |f y - q y| ∂μ) ≤ _
  simp_rw [← hsign, mul_sub]
  rw [integral_sub hμL hμR, ← hfirst, ← hsecond, ← integral_sub hL hR]
  apply integral_mono (hL.sub hR) hPhys
  intro x
  change t x.1 * f x.1 - t x.1 * f x.2 ≤ _
  rw [← mul_sub]
  by_cases h : 0 ≤ f x.1 - q x.1
  · simp only [t, ite_eq_left h]
    exact mul_le_mul_of_nonneg_left (le_abs_self _) (hw₀ x.1)
  · simp only [t, ite_eq_right h, neg_mul, ← mul_neg]
    exact mul_le_mul_of_nonneg_left (neg_le_abs _) (hw₀ x.1)

/-- A phase atom's predictor is readable from the unrevealed information.
On the phase atom it can replace the conditional mean for any refined pair. -/
private theorem phase_predictor {Ω : Type u} [mΩ : MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {info : MeasurableSpace Ω}
    (hInfo : info ≤ @NullMeasurableSpace.instMeasurableSpace Ω mΩ μ)
    {v : ℕ} {α : Ω → Fin v} (hα : Measurable[mΩ] α) (b : Fin v)
    {f : Ω → ℝ} (hf : Measurable[mΩ] f) {C : ℝ} (hC : 0 ≤ C)
    (hfC : ∀ y, |f y| ≤ C) :
    ∃ k : Ω → ℝ, Measurable[info] k ∧ (∀ y, |k y| ≤ C) ∧
      (∀ y, μ.completion[(α ⁻¹' {b}).indicator (fun _ => (1 : ℝ)) | info] y = 0 →
        k y = 0) ∧
      ∀ {ν : @Measure (Ω × Ω) (mΩ.prod mΩ)},
        @CodingPropagationSpec.ConditionalPair Ω mΩ μ
          (info ⊔ MeasurableSpace.comap α inferInstance) ν →
      ∀ {w : Ω → ℝ}, Measurable[mΩ] w → ∀ {D : ℝ}, (∀ y, |w y| ≤ D) →
        (∀ y, α y ≠ b → w y = 0) →
        ((∫ x, w x.1 * f x.2 ∂ν) = ∫ y, w y * k y ∂μ) ∧
        ((∀ y, 0 ≤ w y) →
          (∫ y, w y * |f y - k y| ∂μ) ≤ ∫ x, w x.1 * |f x.1 - f x.2| ∂ν) := by
  let M : MeasurableSpace Ω := @NullMeasurableSpace.instMeasurableSpace Ω mΩ μ
  let μc : @Measure Ω M := μ.completion
  have hFinite : @IsFiniteMeasure Ω M μc := ⟨measure_lt_top μ Set.univ⟩
  have hΩ : mΩ ≤ M := fun _ h => h.nullMeasurableSet
  have hf' : Measurable[M] f := hf.mono hΩ le_rfl
  have hα' : Measurable[M] α := hα.mono hΩ le_rfl
  have hfI : Integrable[mΩ] f μ := @integrable_of_abs_le Ω mΩ μ inferInstance f hf C hfC
  obtain ⟨k, hk, hkC, hk0, hkeq⟩ :=
    @phaseMean_agrees Ω M μc hFinite info (Fin v) _ _ hInfo α hα' b f
      (@integrable_of_abs_le Ω M μc hFinite f hf' C hfC) C hC hfC
  refine ⟨k, hk, hkC, hk0, ?_⟩
  intro ν hν w hw D hD hwS
  let l := info ⊔ MeasurableSpace.comap α inferInstance
  obtain ⟨m, hm, hlm, hml, c, hc, hDiag, rfl⟩ := hν
  let _ : MeasurableSpace Ω := mΩ
  have hL : l ≤ M := sup_le hInfo hα'.comap_le
  have hv : μc[f | l] =ᵐ[μ] μ[f | m] :=
    condExp_of_representedFields hm hL hml hlm hfI
  have hk' : ∀ᵐ y ∂μ, α y = b → k y = μ[f | m] y := by
    filter_upwards [hv, show ∀ᵐ y ∂μ, α y = b → k y = μc[f | l] y from hkeq]
      with y he₁ he₂ h using (he₂ h).trans he₁
  constructor
  · refine (integral_conditional_product hm c hDiag hw hf hD hfC).trans (integral_congr_ae ?_)
    filter_upwards [hk'] with y hy
    by_cases h : α y = b
    · rw [hy h]
    · rw [hwS y h, zero_mul, zero_mul]
  · intro hw₀
    refine le_of_eq_of_le (integral_congr_ae ?_) (weighted_conditional_mean_le hm c hDiag hf hw hfC hD hw₀)
    filter_upwards [hk'] with y hy
    by_cases h : α y = b
    · rw [hy h]
    · rw [hwS y h, zero_mul, zero_mul]

private theorem phase_word_predictor {Ω : Type u} [mΩ : MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {info : MeasurableSpace Ω}
    (hInfo : info ≤ @NullMeasurableSpace.instMeasurableSpace Ω mΩ μ)
    {v l : ℕ} {α : Ω → Fin v} (hα : Measurable[mΩ] α)
    (b : Fin l → Fin v) (f : Ω → Fin l → ℝ)
    (hf : ∀ i, Measurable[mΩ] (fun y => f y i))
    (hfC : ∀ y i, |f y i| ≤ 1) :
    ∃ k : Ω → Fin l → ℝ, (∀ i, Measurable[info] (fun y => k y i)) ∧
      (∀ y i, |k y i| ≤ 1) ∧
      ∀ {ν : @Measure (Ω × Ω) (mΩ.prod mΩ)} [IsFiniteMeasure ν],
        @CodingPropagationSpec.ConditionalPair Ω mΩ μ
          (info ⊔ MeasurableSpace.comap α inferInstance) ν →
      ∀ {w : Ω → Fin l → ℝ}, (∀ i, Measurable[mΩ] (fun y => w y i)) →
        ∀ {D : ℝ}, (∀ y i, |w y i| ≤ D) →
        (∀ y i, α y ≠ b i → w y i = 0) → (∀ y i, 0 ≤ w y i) →
          (∫ y, ∑ i, w y i * |f y i - k y i| ∂μ) ≤
            ∫ x, ∑ i, w x.1 i * |f x.1 i - f x.2 i| ∂ν := by
  let _ : MeasurableSpace Ω := mΩ
  choose g hg hgC hg0 hg' using fun i =>
    phase_predictor hInfo hα (b i) (hf i) zero_le_one (fun y => hfC y i)
  refine ⟨fun y i => g i y, hg, fun y i => hgC i y, ?_⟩
  intro ν hν hc w hw D hD hS h0
  have hgi (i : Fin l) : AEMeasurable (g i) μ :=
    (show NullMeasurable (g i) μ from fun S hS => hInfo _ (hg i hS)).aemeasurable
  have h₁ (i : Fin l) : Integrable (fun y => w y i * |f y i - g i y|) μ := by
    refine Integrable.of_bound
      ((hw i).aemeasurable.mul (continuous_abs.measurable.comp_aemeasurable
        ((hf i).aemeasurable.sub (hgi i)))).aestronglyMeasurable (D * (1 + 1)) ?_
    exact ae_of_all μ fun y => by
      rw [Real.norm_eq_abs, abs_mul, abs_abs]
      exact mul_le_mul (hD y i) ((abs_sub _ _).trans (add_le_add (hfC y i) (hgC i y)))
        (abs_nonneg _) ((abs_nonneg _).trans (hD y i))
  have h₂ (i : Fin l) : Integrable (fun x : Ω × Ω => w x.1 i * |f x.1 i - f x.2 i|) ν := by
    have hW := (hw i).comp (measurable_fst : Measurable (Prod.fst : Ω × Ω → Ω))
    have hF := ((hf i).comp measurable_fst).sub ((hf i).comp measurable_snd)
    refine Integrable.of_bound
      (hW.mul (continuous_abs.measurable.comp hF)).aestronglyMeasurable (D * (1 + 1)) ?_
    exact ae_of_all ν fun x => by
      rw [Real.norm_eq_abs, abs_mul, abs_abs]
      exact mul_le_mul (hD x.1 i) ((abs_sub _ _).trans (add_le_add (hfC x.1 i) (hfC x.2 i)))
        (abs_nonneg _) ((abs_nonneg _).trans (hD x.1 i))
  rw [integral_finsetSum _ (fun i _ => h₁ i), integral_finsetSum _ (fun i _ => h₂ i)]
  exact Finset.sum_le_sum fun i _ =>
    (hg' i hc (hw i) (fun y => hD y i) (fun y => hS y i)).2 (fun y => h0 y i)

open private pair_event_sharing from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingPropagation

/-- The phase disintegration also applies to an almost everywhere
measurable bounded reconstruction error. -/
private theorem phase_integral_ae {Ω : Type u} [mΩ : MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {info : MeasurableSpace Ω}
    (hInfo : info ≤ @NullMeasurableSpace.instMeasurableSpace Ω mΩ μ)
    {v : ℕ} {α : Ω → Fin v} (hα : Measurable[mΩ] α) (b : Fin v)
    {f : Ω → ℝ} (hf : AEMeasurable f μ) {C : ℝ} (hC : 0 ≤ C)
    (hfC : ∀ y, |f y| ≤ C) :
    ∃ k : Ω → ℝ, Measurable[info] k ∧ (∀ y, |k y| ≤ C) ∧
      (∀ y, μ.completion[(α ⁻¹' {b}).indicator (fun _ => (1 : ℝ)) | info] y = 0 →
        k y = 0) ∧
      ∀ {ν : @Measure (Ω × Ω) (mΩ.prod mΩ)},
        @CodingPropagationSpec.ConditionalPair Ω mΩ μ
          (info ⊔ MeasurableSpace.comap α inferInstance) ν →
      ∀ {w : Ω → ℝ}, Measurable[mΩ] w → ∀ {D : ℝ}, (∀ y, |w y| ≤ D) →
        (∀ y, α y ≠ b → w y = 0) →
        (∫ x, w x.1 * f x.2 ∂ν) = ∫ y, w y * k y ∂μ := by
  let _ : MeasurableSpace Ω := mΩ
  let F (y : Ω) := max (-C) (min C (hf.mk f y))
  have hF : Measurable F := measurable_const.max (measurable_const.min hf.measurable_mk)
  have hFb (y : Ω) : |F y| ≤ C :=
    abs_le.mpr ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  have hEq : f =ᵐ[μ] F := by
    filter_upwards [hf.ae_eq_mk] with y hy
    obtain ⟨h₁, h₂⟩ := abs_le.mp (hfC y)
    dsimp [F]
    rw [← hy, min_eq_right h₂, max_eq_right h₁]
  obtain ⟨k, hk, hkC, hk0, hK⟩ := phase_predictor hInfo hα b hF hC hFb
  refine ⟨k, hk, hkC, hk0, ?_⟩
  intro ν hc w hw D hD hS
  have hg := (pair_event_sharing hc).2.1
  refine (integral_congr_ae ?_).trans (hK hc hw hD hS).1
  filter_upwards [hg.quasiMeasurePreserving.ae hEq] with x hx
  exact congrArg (w x.1 * ·) hx

/-- The finite-word estimate holds for the original letters, whose measurable
versions are taken only modulo the long sample's null sets. -/
private theorem phase_word_predictor_ae {Ω : Type u} [mΩ : MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {info : MeasurableSpace Ω}
    (hInfo : info ≤ @NullMeasurableSpace.instMeasurableSpace Ω mΩ μ)
    {v l : ℕ} {α : Ω → Fin v} (hα : Measurable[mΩ] α)
    (b : Fin l → Fin v) (f : Ω → Fin l → ℝ)
    (hf : ∀ i, AEMeasurable (fun y => f y i) μ)
    (hfC : ∀ y i, |f y i| ≤ 1) :
    ∃ k : Ω → Fin l → ℝ, (∀ i, Measurable[info] (fun y => k y i)) ∧
      (∀ y i, |k y i| ≤ 1) ∧
      ∀ {ν : @Measure (Ω × Ω) (mΩ.prod mΩ)} [IsFiniteMeasure ν],
        @CodingPropagationSpec.ConditionalPair Ω mΩ μ
          (info ⊔ MeasurableSpace.comap α inferInstance) ν →
      ∀ {w : Ω → Fin l → ℝ}, (∀ i, Measurable[mΩ] (fun y => w y i)) →
        ∀ {D : ℝ}, (∀ y i, |w y i| ≤ D) →
        (∀ y i, α y ≠ b i → w y i = 0) → (∀ y i, 0 ≤ w y i) →
          (∫ y, ∑ i, w y i * |f y i - k y i| ∂μ) ≤
            ∫ x, ∑ i, w x.1 i * |f x.1 i - f x.2 i| ∂ν := by
  let _ : MeasurableSpace Ω := mΩ
  let F (y : Ω) (i : Fin l) := max (-1) (min 1 ((hf i).mk (fun y => f y i) y))
  have hF (i : Fin l) : Measurable (fun y => F y i) :=
    measurable_const.max (measurable_const.min (hf i).measurable_mk)
  have hFb (y : Ω) (i : Fin l) : |F y i| ≤ 1 :=
    abs_le.mpr ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  have hEq : ∀ᵐ y ∂μ, ∀ i, f y i = F y i := by
    rw [ae_all_iff]
    intro i
    filter_upwards [(hf i).ae_eq_mk] with y hy
    obtain ⟨h₁, h₂⟩ := abs_le.mp (hfC y i)
    dsimp [F]
    rw [← hy, min_eq_right h₂, max_eq_right h₁]
  obtain ⟨k, hk, hkC, hB⟩ := phase_word_predictor hInfo hα b F hF hFb
  refine ⟨k, hk, hkC, ?_⟩
  intro ν hν hc w hw D hD hS h0
  obtain ⟨hm₁, hm₂, _⟩ := pair_event_sharing hc
  have hleft : (∫ y, ∑ i, w y i * |f y i - k y i| ∂μ) =
      ∫ y, ∑ i, w y i * |F y i - k y i| ∂μ := by
    apply integral_congr_ae
    filter_upwards [hEq] with y hy
    exact Finset.sum_congr rfl fun i _ => by rw [hy i]
  have hright : (∫ x, ∑ i, w x.1 i * |f x.1 i - f x.2 i| ∂ν) =
      ∫ x, ∑ i, w x.1 i * |F x.1 i - F x.2 i| ∂ν := by
    apply integral_congr_ae
    filter_upwards [hm₁.quasiMeasurePreserving.ae hEq, hm₂.quasiMeasurePreserving.ae hEq] with x h₁ h₂
    exact Finset.sum_congr rfl fun i _ => by rw [h₁ i, h₂ i]
  rw [hleft, hright]
  exact hB hc hw hD hS h0

open CodingBackgroundSpec CodingPropagationSpec
open CodingFamilySamplingSpec (rowScale)
open private hitWeight hitWeight_measurable hitWeight_bounds rowFunctional rowFunctional_interval
  rowGap_interval word_aemeasurable from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingPropagation
open private measurable_phaseValue from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingDescent
open private divides_of_dvd from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingRowLaws

private def rowPredictionError {Ω : Type u} [MeasurableSpace Ω] {P : PrefixModel Ω}
    {N : ℕ+} (L : Block P N) (O : Observable P) (p s : ℕ+)
    (W : ProfiniteInt → ℝ) (k : Ω → Fin (N.val * p.val) → ℝ) (y : Ω) : ℝ :=
  rowFunctional L p s W (fun x i => |word O (N.val * p.val) x.1 i - k x.1 i|) (y, y)

private theorem row_predictor_le {Ω : Type u} [mΩ : MeasurableSpace Ω] {P : PrefixModel Ω}
    {N : ℕ+} (L : Block P N) (O : Observable P) {κ : ℝ} (hk : 0 < κ)
    (a : Table κ N.val) (s v : ℕ+) (hvs : v.val ∣ s.val) :
    ∃ k : CodingPhaseSpec.Word a Ω, CodingPhaseSpec.ReadableWord O a hk k ∧
      (∀ y i, |k y i| ≤ 1) ∧
      ∀ {ν : Measure (Ω × Ω)} [IsFiniteMeasure ν],
        ConditionalPair (longMeasure (P := P) a L.T)
          (information O a hk ⊔ MeasurableSpace.comap (samplePhase P.toPrefixData v) inferInstance) ν →
      ∀ {W : ProfiniteInt → ℝ}, Measurable W → ∀ {D : ℝ}, (∀ z, |W z| ≤ D) →
        (∀ z, 0 ≤ W z) →
          (∫ y, rowPredictionError L O (rowScale a) s W k y ∂longMeasure (P := P) a L.T) ≤
            ∫ x, rowGap L O (rowScale a) s W x ∂ν := by
  classical
  let μ := longMeasure (P := P) a L.T
  have hμ : IsProbabilityMeasure μ := P.probability _
  have hInfo : information O a hk ≤ @NullMeasurableSpace.instMeasurableSpace Ω mΩ μ := by
    intro S hS
    obtain ⟨T, hT, heq⟩ := CodingBackground.informationLeCompleted O a hk S hS
    exact ⟨T, hT, (CodingModel.prefix_absolutelyContinuous P.toPrefixData _).ae_le heq⟩
  let b (i : Fin (N.val * scale a)) : Fin v.val := ⟨i.val % v.val, Nat.mod_lt _ v.property⟩
  obtain ⟨k, hkm, hkb, hK⟩ := phase_word_predictor_ae hInfo
    (measurable_phaseValue P v) b (word O (N.val * scale a))
    (word_aemeasurable L O (rowScale a)) (fun y i => O.abs_le_one _)
  refine ⟨k, hkm, hkb, ?_⟩
  intro ν hν hc W hW D hD hW₀
  let w (y : Ω) (i : Fin (N.val * scale a)) :=
    let z := P.z y + (i.val : ProfiniteInt)
    hitWeight s z * (blockWeight L z * W z)
  have hw (i : Fin (N.val * scale a)) : Measurable (fun y => w y i) := by
    have hz : Measurable (fun y : Ω => P.z y + (i.val : ProfiniteInt)) :=
      P.measurable_z.add_const _
    exact ((hitWeight_measurable s).comp hz).mul
      (((CodingWeight.measurable_weight L.law L.w₀).comp hz).mul (hW.comp hz))
  have hwD (y : Ω) (i : Fin (N.val * scale a)) : |w y i| ≤ (s.val : ℝ) * (L.M * D) := by
    dsimp [w]
    rw [abs_mul, abs_mul, abs_of_nonneg (hitWeight_bounds s _).1,
      abs_of_nonneg (CodingCode.weight_nonneg _ _)]
    exact mul_le_mul (hitWeight_bounds s _).2
      (mul_le_mul (L.weight_le _) (hD _) (abs_nonneg _) (zero_le_one.trans L.M_ge_one))
      (mul_nonneg (CodingCode.weight_nonneg _ _) (abs_nonneg _)) (Nat.cast_nonneg _)
  have hw₀ (y : Ω) (i : Fin (N.val * scale a)) : 0 ≤ w y i :=
    mul_nonneg (hitWeight_bounds s _).1 (mul_nonneg (CodingCode.weight_nonneg _ _) (hW₀ _))
  have hwS (y : Ω) (i : Fin (N.val * scale a)) (hi : samplePhase P.toPrefixData v y ≠ b i) :
      w y i = 0 := by
    let _ : NeZero s.val := ⟨s.property.ne'⟩
    let _ : NeZero v.val := ⟨v.property.ne'⟩
    have hn : ¬ ProfiniteInt.Divides s.val (P.z y + (i.val : ProfiniteInt)) := by
      intro hs
      have hv : i ∈ rowIndices (N.val * scale a) v.val (P.z y) := by
        simp only [rowIndices, Finset.mem_filter, Finset.mem_univ, true_and]
        exact divides_of_dvd hvs hs
      have hrow : rowIndices (N.val * scale a) v.val (P.z y) =
          phaseIndices (N.val * scale a) (samplePhase P.toPrefixData v y) :=
        CodingRows.rowIndicesAtPhase _ _ _
      rw [hrow] at hv
      apply hi
      apply Fin.ext
      exact ((Finset.mem_filter.mp hv).2).symm
    simp [w, hitWeight, hn]
  have hK' := hK hc hw hwD hwS hw₀
  have hleft (y : Ω) :
      rowPredictionError L O (rowScale a) s W k y =
        (1 / (N.val * scale a : ℕ) : ℝ) * ∑ i, w y i * |word O _ y i - k y i| := by
    unfold rowPredictionError
    rw [rowFunctional_interval]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by simp only [w, mul_assoc]; rfl
  have hright (x : Ω × Ω) :
      rowGap L O (rowScale a) s W x =
        (1 / (N.val * scale a : ℕ) : ℝ) * ∑ i, w x.1 i * |word O _ x.1 i - word O _ x.2 i| := by
    rw [rowGap_interval]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by simp only [w, delta, mul_assoc]; rfl
  simp_rw [hleft, hright, integral_const_mul]
  exact mul_le_mul_of_nonneg_left hK' (by positivity)

open private weight_measurable weight_nonneg_bound from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingSame

/-- Assemble one prediction for each row, then compare its single-sample
error with the corresponding first/third gap on a fixed table. -/
private theorem predictions_le_testGap {Ω : Type u} [MeasurableSpace Ω] {P : PrefixModel Ω}
    {N : ℕ+} (L : Block P N) (O : Observable P) {κ : ℝ} (hk : 0 < κ)
    (a : Table κ N.val) (B : ℕ) (E : Finset ℕ) (hE : validDilates E) :
    ∃ f : Predictions a B E Ω, Admissible O hk f ∧
      ∀ (r : TestRow E) (hd : 0 < r.2.val) (A' : TestFamily)
        (ν : Measure (Ω × Ω))
        (ξ : ↥(testPrimes B (scale a) r.1) → Measure ((Ω × Ω) × Ω)),
        (∀ v, CodingThirdSpec.ThirdCoupling (longMeasure (P := P) a L.T) (information O a hk)
          (samplePhase P.toPrefixData ⟨v.val.val, v.val.property.pos⟩) ν (ξ v)) →
        predictionError L O a B r hd A' f ≤
          CodingThirdSpec.testGap L O a B r.1 ⟨r.2.val, hd⟩
            (fun v => (ξ v).map (fun x => (x.1.1, x.2)))
            (fun z => 1 + CodingAveragedWeightsSpec.weight (testPrimes B (scale a) A') z) := by
  let d (r : TestRow E) : ℕ+ :=
    ⟨r.2.val, (CodingTests.testDilatesValid E hE r.1).2 _ r.2.property⟩
  let primeStep (p : Nat.Primes) : ℕ+ := ⟨p.val, p.property.pos⟩
  choose f hfm hfb hF using
    fun (r : TestRow E) (v : ↥(testPrimes B (scale a) r.1)) =>
      row_predictor_le L O hk a (d r * primeStep v.val) (primeStep v.val)
        (dvd_mul_left (primeStep v.val).val (d r).val)
  refine ⟨f, fun r v => ⟨hfm r v, hfb r v⟩, ?_⟩
  intro r hd A' ν ξ hξ
  let G := testPrimes B (scale a) A'
  let W (z : ProfiniteInt) : ℝ := 1 + CodingAveragedWeightsSpec.weight G z
  have hW₀ (z : ProfiniteInt) : 0 ≤ W z := add_nonneg zero_le_one (weight_nonneg_bound G z).1
  have hWb (z : ProfiniteInt) :
      |W z| ≤ 1 + (G.card : ℝ)⁻¹ * ∑ q ∈ G, (q.val : ℝ) := by
    rw [abs_of_nonneg (hW₀ z)]
    change 1 + CodingAveragedWeightsSpec.weight G z ≤ _
    gcongr
    exact (weight_nonneg_bound G z).2
  have hWm : Measurable W := measurable_const.add (weight_measurable G)
  have hμ : IsProbabilityMeasure (longMeasure (P := P) a L.T) := P.probability _
  unfold predictionError CodingThirdSpec.testGap
  refine Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left ?_ (by positivity)
  let ρ := (ξ v).map (fun x => (x.1.1, x.2))
  have hc := thirdPair (hξ v)
  have hρ : IsFiniteMeasure ρ := by
    refine ⟨?_⟩
    have h := (pair_event_sharing hc).1.measure_preimage (MeasurableSet.univ.nullMeasurableSet : NullMeasurableSet (Set.univ : Set Ω) (longMeasure (P := P) a L.T))
    simp only [Set.preimage_univ] at h
    exact h.trans_lt (measure_lt_top _ _)
  exact hF r v hc hWm hWb hW₀

/-- An asymmetric weight can be inserted into a two-copy row estimate by
paying the sampling deviation on decoded letters and the two errors. -/
private theorem weighted_sum_abs_sub_le {ι : Type*} (I : Finset ι)
    (U W a b A B : ι → ℝ) (hU : ∀ i, 0 ≤ U i) (hW : ∀ i, 0 ≤ W i) :
    (∑ i ∈ I, U i * W i * |a i - b i|) ≤
      (∑ i ∈ I, U i * |a i - b i|) +
      abs (∑ i ∈ I, U i * (W i - 1) * |A i - B i|) +
      (∑ i ∈ I, U i * (1 + W i) * |a i - A i|) +
      (∑ i ∈ I, U i * (1 + W i) * |b i - B i|) := by
  have hab (x y z t : ℝ) : |x - y| ≤ |z - t| + |x - z| + |y - t| := by
    calc
      |x - y| = |(z - t) + (x - z) - (y - t)| := congrArg abs (by ring)
      _ ≤ |(z - t) + (x - z)| + |y - t| := abs_sub ((z - t) + (x - z)) (y - t)
      _ ≤ _ := by gcongr; exact abs_add_le (z - t) (x - z)
  have h₁ := Finset.sum_le_sum (s := I) fun i _ =>
    mul_le_mul_of_nonneg_left (hab (a i) (b i) (A i) (B i)) (mul_nonneg (hU i) (hW i))
  have h₂ := Finset.sum_le_sum (s := I) fun i _ =>
    mul_le_mul_of_nonneg_left (hab (A i) (B i) (a i) (b i)) (hU i)
  simp only [abs_sub_comm (A _) (a _), abs_sub_comm (B _) (b _)] at h₂
  have heq (i : ι) : U i * W i * |A i - B i| =
      U i * |A i - B i| + U i * (W i - 1) * |A i - B i| := by ring
  have ha (i : ι) : U i * (1 + W i) * |a i - A i| =
      U i * |a i - A i| + U i * W i * |a i - A i| := by ring
  have hb (i : ι) : U i * (1 + W i) * |b i - B i| =
      U i * |b i - B i| + U i * W i * |b i - B i| := by ring
  simp only [ha, hb, Finset.sum_add_distrib]
  simp only [mul_add, heq, Finset.sum_add_distrib] at h₁ h₂
  linarith [le_abs_self (∑ i ∈ I, U i * (W i - 1) * |A i - B i|)]

open CodingFamilySamplingSpec (deviation decodedDifference)
open CodingDescentSpec (rowWord)
open private decodedDelta deviation_eq rowFunctional_integrable rowGap_integrable
  rowWord_bound difference_bound from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingPropagation
open private rowWord_aemeasurable from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingRowError

private def rowDecodingErrorOnPair {Ω : Type u} [MeasurableSpace Ω] {P : PrefixModel Ω}
    {N : ℕ+} (L : Block P N) (O : Observable P) (p s : ℕ+)
    (W : ProfiniteInt → ℝ) (y : Ω × Ω → Ω) (x : Ω × Ω) : ℝ :=
  rowFunctional L p s W (fun x i => |word O (N.val * p.val) (y x) i -
    rowWord L O p s (y x) i|) x

private theorem row_gap_insert_weight {Ω : Type u} [MeasurableSpace Ω] {P : PrefixModel Ω}
    {N : ℕ+} (L : Block P N) (O : Observable P) (p s : ℕ+) (hps : p.val ≤ s.val)
    (W : ProfiniteInt → ℝ) (hW : Measurable W) {C : ℝ}
    (hWb : ∀ z, ‖W z‖ ≤ C) (hW₀ : ∀ z, 0 ≤ W z)
    (ν : Measure (Ω × Ω)) [IsFiniteMeasure ν]
    (hf : MeasurePreserving Prod.fst ν (P.M (scaleCutoff p L.T)))
    (hg : MeasurePreserving Prod.snd ν (P.M (scaleCutoff p L.T))) :
    (∫ x, rowGap L O p s W x ∂ν) ≤
      (∫ x, rowGap L O p s (fun _ => 1) x ∂ν) +
      (∫ x, deviation L p s W Prod.fst (decodedDifference L O p s Prod.fst Prod.snd) x ∂ν) +
      (∫ x, rowDecodingErrorOnPair L O p s (fun z => 1 + W z) Prod.fst x ∂ν) +
      (∫ x, rowDecodingErrorOnPair L O p s (fun z => 1 + W z) Prod.snd x ∂ν) := by
  let h (x : Ω × Ω) := deviation L p s W Prod.fst (decodedDifference L O p s Prod.fst Prod.snd) x
  have hOne (z : ProfiniteInt) : ‖(fun _ : ProfiniteInt => (1 : ℝ)) z‖ ≤ 1 := by simp
  have hPlus (z : ProfiniteInt) : ‖1 + W z‖ ≤ 1 + C :=
    (norm_add_le _ _).trans (add_le_add (by simp) (hWb z))
  have hI := rowGap_integrable L O p s W hW C hWb ν hf hg
  have hI₀ := rowGap_integrable L O p s (fun _ => 1) measurable_const 1 hOne ν hf hg
  have hdec (y : Ω × Ω → Ω)
      (hy : MeasurePreserving y ν (P.M (scaleCutoff p L.T))) (i : Fin (N.val * p.val)) :
      AEMeasurable (fun x => rowWord L O p s (y x) i) ν :=
    (rowWord_aemeasurable L O p s hps i).comp_quasiMeasurePreserving hy.quasiMeasurePreserving
  have ht (w : ProfiniteInt → ℝ) (hw : Measurable w) (c : ℝ) (hc : ∀ z, ‖w z‖ ≤ c) :
      Integrable (rowFunctional L p s w (decodedDelta L O p s)) ν :=
    rowFunctional_integrable L p s w hw c hc ν _
      (fun i => continuous_abs.measurable.comp_aemeasurable ((hdec Prod.fst hf i).sub (hdec Prod.snd hg i)))
      (fun x i => difference_bound (rowWord_bound L O p s x.1 i) (rowWord_bound L O p s x.2 i))
  have hH : Integrable h ν := by
    have hEq : h = fun x => |rowFunctional L p s W (decodedDelta L O p s) x -
        rowFunctional L p s (fun _ => 1) (decodedDelta L O p s) x| :=
      funext (deviation_eq L O p s hps W)
    rw [hEq]
    exact ((ht W hW C hWb).sub (ht _ measurable_const 1 hOne)).abs
  have he (y : Ω × Ω → Ω) (hy : MeasurePreserving y ν (P.M (scaleCutoff p L.T))) :
      Integrable (rowDecodingErrorOnPair L O p s (fun z => 1 + W z) y) ν :=
    rowFunctional_integrable L p s _ (measurable_const.add hW) (1 + C) hPlus ν _
      (fun i => continuous_abs.measurable.comp_aemeasurable
        (((word_aemeasurable L O p i).comp_quasiMeasurePreserving hy.quasiMeasurePreserving).sub
          (hdec y hy i)))
      (fun x i => difference_bound (O.abs_le_one _) (rowWord_bound L O p s (y x) i))
  rw [← integral_add' hI₀ hH, ← integral_add' (hI₀.add hH) (he Prod.fst hf),
    ← integral_add' ((hI₀.add hH).add (he Prod.fst hf)) (he Prod.snd hg)]
  apply integral_mono hI (((hI₀.add hH).add (he Prod.fst hf)).add (he Prod.snd hg))
  intro x
  let _ : NeZero s.val := ⟨s.property.ne'⟩
  let _ : NeZero (N.val * p.val) := ⟨Nat.mul_ne_zero N.property.ne' p.property.ne'⟩
  let I := rowIndices (N.val * p.val) s.val (P.z x.1)
  let U (i : Fin (N.val * p.val)) := blockWeight L (P.z x.1 + (i.val : ProfiniteInt))
  let V (i : Fin (N.val * p.val)) := W (P.z x.1 + (i.val : ProfiniteInt))
  let V₁ := word O (N.val * p.val) x.1
  let V₂ := word O (N.val * p.val) x.2
  let B₁ := rowWord L O p s x.1
  let B₂ := rowWord L O p s x.2
  let factor := (s.val : ℝ) / (N.val * p.val : ℕ)
  have hf₀ : 0 ≤ factor := by dsimp [factor]; positivity
  have hm := mul_le_mul_of_nonneg_left
    (weighted_sum_abs_sub_le I U V V₁ V₂ B₁ B₂
      (fun _ => CodingCode.weight_nonneg _ _) (fun _ => hW₀ _)) hf₀
  have hdev : h x = factor * abs (∑ i ∈ I, U i * (V i - 1) * |B₁ i - B₂ i|) := by
    rw [show h x = _ from deviation_eq L O p s hps W x]
    unfold rowFunctional rowAverage
    change |factor * (∑ i ∈ I, U i * V i * |B₁ i - B₂ i|) -
        factor * (∑ i ∈ I, U i * 1 * |B₁ i - B₂ i|)| = _
    rw [← mul_sub, abs_mul, abs_of_nonneg hf₀, ← Finset.sum_sub_distrib]
    congr 2
    exact Finset.sum_congr rfl fun i _ => by ring
  simp only [Pi.add_apply]
  change rowGap L O p s W x ≤ rowGap L O p s (fun _ => 1) x + h x + _ + _
  rw [hdev]
  simpa only [rowGap, rowDecodingErrorOnPair, rowFunctional, rowAverage, delta,
    factor, I, U, V, V₁, V₂, B₁, B₂, mul_add, mul_one] using hm

private theorem rowAverage_eq_hits (l : ℕ) [NeZero l] (s : ℕ+) (z : ProfiniteInt)
    (F : Fin l → ℝ) :
    letI : NeZero s.val := ⟨s.property.ne'⟩
    rowAverage ℝ l s.val z F =
      (1 / (l : ℝ)) * ∑ i, hitWeight s (z + (i.val : ProfiniteInt)) * F i := by
  classical
  unfold rowAverage
  simp only [rowIndices, Finset.sum_filter, hitWeight]
  rw [show ((s.val : ℝ) / (l : ℝ)) = (1 / (l : ℝ)) * s.val by ring,
    mul_assoc, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by split_ifs <;> simp

/-- Replace the third-copy decoding error on a row by the assembled array
of conditional errors of a single sample. -/
private theorem third_error_array {Ω : Type u} [mΩ : MeasurableSpace Ω] {P : PrefixModel Ω}
    {N : ℕ+} (L : Block P N) (O : Observable P) {κ : ℝ} (hk : 0 < κ)
    (a : Table κ N.val) (s v : ℕ+) (hvs : v.val ∣ s.val) (hps : scale a ≤ s.val) :
    ∃ F : CodingPhaseSpec.Word a Ω, CodingPhaseSpec.ReadableWord O a hk F ∧
      (∀ y i, |F y i| ≤ 2 * L.M) ∧
      ∀ {ν : Measure (Ω × Ω)} [IsFiniteMeasure ν],
        ConditionalPair (longMeasure (P := P) a L.T)
          (information O a hk ⊔ MeasurableSpace.comap (samplePhase P.toPrefixData v) inferInstance) ν →
        (∀ᵐ x ∂ν, ∀ i : Fin (N.val * scale a),
          blockWeight L (P.z x.1 + (i.val : ProfiniteInt)) =
            blockWeight L (P.z x.2 + (i.val : ProfiniteInt))) →
      ∀ {W : ProfiniteInt → ℝ}, Measurable W → ∀ {D : ℝ}, (∀ z, |W z| ≤ D) →
        letI : NeZero s.val := ⟨s.property.ne'⟩
        letI : NeZero (N.val * scale a) :=
          ⟨Nat.mul_ne_zero N.property.ne' (rowScale a).property.ne'⟩
        (∫ x, rowDecodingErrorOnPair L O (rowScale a) s W Prod.snd x ∂ν) =
          ∫ y, rowAverage ℝ (N.val * scale a) s.val (P.z y)
            (fun i => W (P.z y + (i.val : ProfiniteInt)) * F y i) ∂longMeasure (P := P) a L.T := by
  classical
  let μ := longMeasure (P := P) a L.T
  have hμ : IsProbabilityMeasure μ := P.probability _
  have hInfo : information O a hk ≤ @NullMeasurableSpace.instMeasurableSpace Ω mΩ μ := by
    intro S hS
    obtain ⟨T, hT, heq⟩ := CodingBackground.informationLeCompleted O a hk S hS
    exact ⟨T, hT, (CodingModel.prefix_absolutelyContinuous P.toPrefixData _).ae_le heq⟩
  let g (y : Ω) (i : Fin (N.val * scale a)) :=
    blockWeight L (P.z y + (i.val : ProfiniteInt)) *
      |word O (N.val * scale a) y i - rowWord L O (rowScale a) s y i|
  have hg (i : Fin (N.val * scale a)) : AEMeasurable (fun y => g y i) μ := by
    have hZ : Measurable (fun y : Ω => P.z y + (i.val : ProfiniteInt)) :=
      P.measurable_z.add_const _
    exact ((CodingWeight.measurable_weight L.law L.w₀).comp hZ).aemeasurable.mul
      (continuous_abs.measurable.comp_aemeasurable ((word_aemeasurable L O (rowScale a) i).sub
        (rowWord_aemeasurable L O (rowScale a) s hps i)))
  have hgM (y : Ω) (i : Fin (N.val * scale a)) : |g y i| ≤ 2 * L.M := by
    dsimp [g]
    rw [abs_mul, abs_abs, abs_of_nonneg (CodingCode.weight_nonneg _ _), mul_comm 2]
    have hd : |word O (N.val * scale a) y i - rowWord L O (rowScale a) s y i| ≤ 2 := by
      simpa [Real.norm_eq_abs] using
        difference_bound (show |word O (N.val * scale a) y i| ≤ 1 from O.abs_le_one _)
          (rowWord_bound L O (rowScale a) s y i)
    exact mul_le_mul (L.weight_le _) hd (abs_nonneg _) (zero_le_one.trans L.M_ge_one)
  let b (i : Fin (N.val * scale a)) : Fin v.val := ⟨i.val % v.val, Nat.mod_lt _ v.property⟩
  choose F hF hFM hF0 hK using fun i => phase_integral_ae hInfo
    (measurable_phaseValue P v) (b i) (hg i)
    (mul_nonneg (by norm_num) (zero_le_one.trans L.M_ge_one)) (fun y => hgM y i)
  refine ⟨fun y i => F i y, hF, fun y i => hFM i y, ?_⟩
  intro ν hν hc hU W hW D hD
  let _ : NeZero s.val := ⟨s.property.ne'⟩
  let _ : NeZero (N.val * scale a) := ⟨Nat.mul_ne_zero N.property.ne' (rowScale a).property.ne'⟩
  let w (y : Ω) (i : Fin (N.val * scale a)) :=
    let z := P.z y + (i.val : ProfiniteInt)
    hitWeight s z * W z
  have hw (i : Fin (N.val * scale a)) : Measurable (fun y => w y i) := by
    have hZ : Measurable (fun y : Ω => P.z y + (i.val : ProfiniteInt)) :=
      P.measurable_z.add_const _
    exact ((hitWeight_measurable s).comp hZ).mul (hW.comp hZ)
  have hwD (y : Ω) (i : Fin (N.val * scale a)) : |w y i| ≤ (s.val : ℝ) * D := by
    dsimp [w]
    rw [abs_mul, abs_of_nonneg (hitWeight_bounds s _).1]
    exact mul_le_mul (hitWeight_bounds s _).2 (hD _) (abs_nonneg _) (Nat.cast_nonneg _)
  have hwS (y : Ω) (i : Fin (N.val * scale a)) (hi : samplePhase P.toPrefixData v y ≠ b i) :
      w y i = 0 := by
    let _ : NeZero v.val := ⟨v.property.ne'⟩
    have hn : ¬ ProfiniteInt.Divides s.val (P.z y + (i.val : ProfiniteInt)) := by
      intro hs'
      have hv : i ∈ rowIndices (N.val * scale a) v.val (P.z y) := by
        simp only [rowIndices, Finset.mem_filter, Finset.mem_univ, true_and]
        exact divides_of_dvd hvs hs'
      have hrow : rowIndices (N.val * scale a) v.val (P.z y) =
          phaseIndices (N.val * scale a) (samplePhase P.toPrefixData v y) :=
        CodingRows.rowIndicesAtPhase _ _ _
      rw [hrow] at hv
      apply hi
      apply Fin.ext
      exact ((Finset.mem_filter.mp hv).2).symm
    simp [w, hitWeight, hn]
  have hFae (i : Fin (N.val * scale a)) : AEMeasurable (F i) μ :=
    (show NullMeasurable (F i) μ from fun S hS => hInfo _ (hF i hS)).aemeasurable
  have hsnd := (pair_event_sharing hc).2.1
  have hI₁ (i : Fin (N.val * scale a)) : Integrable (fun x : Ω × Ω => w x.1 i * g x.2 i) ν := by
    refine Integrable.of_bound
      (((hw i).comp measurable_fst).aemeasurable.mul
        ((hg i).comp_quasiMeasurePreserving hsnd.quasiMeasurePreserving)).aestronglyMeasurable
      ((s.val : ℝ) * D * (2 * L.M)) ?_
    exact ae_of_all _ fun x => by
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (hwD x.1 i) (hgM x.2 i) (abs_nonneg _) ((abs_nonneg _).trans (hwD x.1 i))
  have hI₂ (i : Fin (N.val * scale a)) : Integrable (fun y => w y i * F i y) μ := by
    refine Integrable.of_bound ((hw i).aemeasurable.mul (hFae i)).aestronglyMeasurable
      ((s.val : ℝ) * D * (2 * L.M)) ?_
    exact ae_of_all _ fun y => by
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (hwD y i) (hFM i y) (abs_nonneg _) ((abs_nonneg _).trans (hwD y i))
  have hleft : rowDecodingErrorOnPair L O (rowScale a) s W Prod.snd =ᵐ[ν]
      fun x => (1 / (N.val * scale a : ℕ) : ℝ) * ∑ i, w x.1 i * g x.2 i := by
    filter_upwards [hU] with x hx
    unfold rowDecodingErrorOnPair
    rw [rowFunctional_interval]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    simp only [w, g, hx i, ← mul_assoc]
    rw [mul_right_comm (hitWeight s (P.z x.1 + (i.val : ProfiniteInt)))
      (blockWeight L (P.z x.2 + (i.val : ProfiniteInt))) (W (P.z x.1 + (i.val : ProfiniteInt)))]
    rfl
  have hright (y : Ω) : rowAverage ℝ (N.val * scale a) s.val (P.z y)
      (fun i => W (P.z y + (i.val : ProfiniteInt)) * F i y) =
        (1 / (N.val * scale a : ℕ) : ℝ) * ∑ i, w y i * F i y := by
    rw [rowAverage_eq_hits (N.val * scale a) s]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by simp only [w, mul_assoc]
  rw [integral_congr_ae hleft]
  simp_rw [hright, integral_const_mul]
  congr 1
  rw [integral_finsetSum _ (fun i _ => hI₁ i), integral_finsetSum _ (fun i _ => hI₂ i)]
  exact Finset.sum_congr rfl fun i _ =>
    hK i hc (hw i) (fun y => hwD y i) (fun y => hwS y i)

open private shared_function agreementField phase_eq_iff_divides_sub
  from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingPropagation
open private blockWeight_congr from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingSame
open private divides_mul_iff from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingRowLaws
open private basePhase_measurable from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingPhaseSingle

private theorem refined_pair_row_sharing {Ω : Type u} [mΩ : MeasurableSpace Ω] {P : PrefixModel Ω}
    {N : ℕ+} (L : Block P N) (O : Observable P) {κ : ℝ} (hk : 0 < κ)
    (a : Table κ N.val) (d v : ℕ+) (hd : d.val ≤ N.val) (hdv : d.val.Coprime v.val)
    {ν : Measure (Ω × Ω)}
    (hc : ConditionalPair (longMeasure (P := P) a L.T)
      (information O a hk ⊔ MeasurableSpace.comap (samplePhase P.toPrefixData v) inferInstance) ν) :
    (∀ S : Set Ω, MeasurableSet[CodingDescentSpec.background P N (d * v)] S →
      (Prod.fst ⁻¹' S) =ᵐ[ν] (Prod.snd ⁻¹' S)) ∧
    (∀ᵐ x ∂ν, samplePhase P.toPrefixData (d * v) x.1 = samplePhase P.toPrefixData (d * v) x.2) ∧
    (∀ᵐ x ∂ν, ∀ i : Fin (N.val * scale a),
      blockWeight L (P.z x.1 + (i.val : ProfiniteInt)) =
        blockWeight L (P.z x.2 + (i.val : ProfiniteInt))) := by
  let _ : NeZero d.val := ⟨d.property.ne'⟩
  let _ : NeZero v.val := ⟨v.property.ne'⟩
  let _ : NeZero (d * v).val := ⟨(d * v).property.ne'⟩
  let μ := longMeasure (P := P) a L.T
  have hμ : IsProbabilityMeasure μ := P.probability _
  let m := information O a hk ⊔ MeasurableSpace.comap (samplePhase P.toPrefixData v) inferInstance
  let _ : MeasurableSpace Ω := mΩ
  have hshare := (pair_event_sharing hc).2.2
  have hIni : initialInformation P.toPrefixData a ≤ m :=
    (le_sup_left : initialInformation P.toPrefixData a ≤ information O a hk).trans le_sup_left
  have hLow : P.toPrefixData.lowPrimeInformation (N.val : ℝ) ≤ m :=
    (le_sup_left : P.toPrefixData.lowPrimeInformation (N.val : ℝ) ≤
      initialInformation P.toPrefixData a).trans hIni
  have hBg : CodingPhaseSingleSpec.background P.toPrefixData a ∅ = initialInformation P.toPrefixData a := by
    have he : (CodingPhaseSingleSpec.phases P.toPrefixData ∅) =
        fun _ => (fun t => False.elim (Finset.notMem_empty _ t.property)) := by
      funext y t
      exact False.elim (Finset.notMem_empty _ t.property)
    rw [CodingPhaseSingleSpec.background, he, MeasurableSpace.comap_const, sup_bot_eq]
  have hD : Measurable[m] (samplePhase P.toPrefixData d) := by
    have hp := basePhase_measurable P.toPrefixData a ∅ hd
    rw [hBg] at hp
    exact hp.mono hIni le_rfl
  have hV : Measurable[m] (samplePhase P.toPrefixData v) :=
    Measurable.of_comap_le le_sup_right
  have hRow : ∀ᵐ x ∂ν, samplePhase P.toPrefixData (d * v) x.1 = samplePhase P.toPrefixData (d * v) x.2 := by
    filter_upwards [shared_function hshare _ hD, shared_function hshare _ hV] with x h₁ h₂
    apply (phase_eq_iff_divides_sub (d * v) _ _).mpr
    exact (divides_mul_iff d.val v.val hdv _).mpr
      ⟨(phase_eq_iff_divides_sub d _ _).mp h₁, (phase_eq_iff_divides_sub v _ _).mp h₂⟩
  refine ⟨?_, hRow, ?_⟩
  · let mAgree := agreementField ν (Prod.fst : Ω × Ω → Ω) Prod.snd
    let _ : MeasurableSpace Ω := mΩ
    have hLe : CodingDescentSpec.background P N (d * v) ≤ mAgree := by
      change (P.toPrefixData.lowPrimeInformation (N.val : ℝ) ⊔ MeasurableSpace.comap
        (samplePhase P.toPrefixData (d * v)) inferInstance) ≤ mAgree
      apply sup_le
      · intro S hS
        exact hshare S (hLow S hS)
      · rintro S ⟨T, _, rfl⟩
        change ((Prod.fst : Ω × Ω → Ω) ⁻¹' (samplePhase P.toPrefixData (d * v) ⁻¹' T)) =ᵐ[ν] _
        filter_upwards [hRow] with x hx
        exact congrArg (fun y => y ∈ T) hx
    exact fun S hS => hLe S hS
  · have hcoord (q : L.primes) :
        (fun x : Ω × Ω => P.z x.1 q.val) =ᵐ[ν] fun x => P.z x.2 q.val := by
      let r : {r : Nat.Primes // (r.val : ℝ) ≤ (N.val : ℝ)} :=
        ⟨q.val, by exact_mod_cast L.primes_le q.val q.property⟩
      refine shared_function hshare (fun x : Ω => P.z x q.val) ?_
      exact Measurable.of_comap_le
        ((le_iSup (fun p : {r : Nat.Primes // (r.val : ℝ) ≤ (N.val : ℝ)} =>
          MeasurableSpace.comap (fun x => P.z x p.val) inferInstance) r).trans
            (le_sup_right.trans hLow))
    filter_upwards [ae_all_iff.mpr hcoord] with x hx i
    exact blockWeight_congr L fun q hq => congrArg
      (fun z : PrimeIntegers q => z + (i.val : PrimeIntegers q)) (hx ⟨q, hq⟩)

open CodingRowErrorSpec (rowWeightedError)
open private rowError_aemeasurable from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingPropagation

private theorem row_error_first {Ω : Type u} [MeasurableSpace Ω] {P : PrefixModel Ω}
    {N : ℕ+} (L : Block P N) (O : Observable P) (p s : ℕ+) (hps : p.val ≤ s.val)
    (W : ProfiniteInt → ℝ) (hW : Measurable W) (ν : Measure (Ω × Ω))
    (hf : MeasurePreserving Prod.fst ν (P.M (scaleCutoff p L.T))) :
    (∫ x, rowDecodingErrorOnPair L O p s W Prod.fst x ∂ν) =
      ∫ y, rowWeightedError L p s O W y ∂P.M (scaleCutoff p L.T) := by
  change (∫ x : Ω × Ω, rowWeightedError L p s O W x.1 ∂ν) = _
  rw [← hf.map_eq, integral_map hf.measurable.aemeasurable]
  rw [hf.map_eq]
  exact (rowError_aemeasurable L O p s hps W hW).aestronglyMeasurable

private theorem row_error_third_unweighted {Ω : Type u} [MeasurableSpace Ω] {P : PrefixModel Ω}
    {N : ℕ+} (L : Block P N) (O : Observable P) (p s : ℕ+) (hps : p.val ≤ s.val)
    (ν : Measure (Ω × Ω))
    (hg : MeasurePreserving Prod.snd ν (P.M (scaleCutoff p L.T)))
    (hphase : ∀ᵐ x ∂ν, samplePhase P.toPrefixData s x.1 = samplePhase P.toPrefixData s x.2)
    (hU : ∀ᵐ x ∂ν, ∀ i : Fin (N.val * p.val),
      blockWeight L (P.z x.1 + (i.val : ProfiniteInt)) =
        blockWeight L (P.z x.2 + (i.val : ProfiniteInt))) :
    (∫ x, rowDecodingErrorOnPair L O p s (fun _ => 1) Prod.snd x ∂ν) =
      ∫ y, rowWeightedError L p s O (fun _ => 1) y ∂P.M (scaleCutoff p L.T) := by
  have h : rowDecodingErrorOnPair L O p s (fun _ => 1) Prod.snd =ᵐ[ν]
      fun x => rowWeightedError L p s O (fun _ => 1) x.2 := by
    let _ : NeZero s.val := ⟨s.property.ne'⟩
    filter_upwards [hphase, hU] with x hp hu
    have hRow (y : Ω) : rowIndices (N.val * p.val) s.val (P.z y) =
        phaseIndices (N.val * p.val) (samplePhase P.toPrefixData s y) :=
      CodingRows.rowIndicesAtPhase _ _ _
    unfold rowDecodingErrorOnPair rowFunctional rowWeightedError rowAverage
    rw [hRow x.1, hRow x.2, hp]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by simp only [hu i]
  rw [integral_congr_ae h, ← hg.map_eq, integral_map hg.measurable.aemeasurable]
  rw [hg.map_eq]
  exact (rowError_aemeasurable L O p s hps (fun _ => 1) measurable_const).aestronglyMeasurable

private theorem rowWeightedError_add {Ω : Type u} [MeasurableSpace Ω] {P : PrefixModel Ω}
    {N : ℕ+} (L : Block P N) (O : Observable P) (p s : ℕ+)
    (W W' : ProfiniteInt → ℝ) (y : Ω) :
    rowWeightedError L p s O (fun z => W z + W' z) y =
      rowWeightedError L p s O W y + rowWeightedError L p s O W' y := by
  simp only [rowWeightedError, rowAverage, mul_add, add_mul, Finset.sum_add_distrib]

private theorem rowGap_add {Ω : Type u} [MeasurableSpace Ω] {P : PrefixModel Ω}
    {N : ℕ+} (L : Block P N) (O : Observable P) (p s : ℕ+)
    (W W' : ProfiniteInt → ℝ) (x : Ω × Ω) :
    rowGap L O p s (fun z => W z + W' z) x =
      rowGap L O p s W x + rowGap L O p s W' x := by
  simp only [rowGap, rowAverage, mul_add, add_mul, Finset.sum_add_distrib]

private theorem rowDecodingErrorOnPair_add {Ω : Type u} [MeasurableSpace Ω] {P : PrefixModel Ω}
    {N : ℕ+} (L : Block P N) (O : Observable P) (p s : ℕ+)
    (W W' : ProfiniteInt → ℝ) (y : Ω × Ω → Ω) (x : Ω × Ω) :
    rowDecodingErrorOnPair L O p s (fun z => W z + W' z) y x =
      rowDecodingErrorOnPair L O p s W y x + rowDecodingErrorOnPair L O p s W' y x := by
  simp only [rowDecodingErrorOnPair, rowFunctional, rowAverage, mul_add, add_mul, Finset.sum_add_distrib]

private def phaseArrayAvg {Ω : Type u} [MeasurableSpace Ω] {P : PrefixModel Ω}
    {κ : ℝ} {N : ℕ+} (a : Table κ N.val) (T : Cutoff) (B : ℕ) (A : TestFamily)
    (d : ℕ+) (F : ↥(testPrimes B (scale a) A) → CodingPhaseSpec.Word a Ω)
    (W : ProfiniteInt → ℝ) : ℝ :=
  letI : NeZero (N.val * scale a) := ⟨Nat.mul_ne_zero N.property.ne' (rowScale a).property.ne'⟩
  ∑ v : ↥(testPrimes B (scale a) A), ((testPrimes B (scale a) A).card : ℝ)⁻¹ *
    (∫ y,
      letI : NeZero (d.val * v.val.val) := ⟨Nat.mul_ne_zero d.property.ne' v.val.property.ne_zero⟩
      rowAverage ℝ (N.val * scale a) (d.val * v.val.val) (P.z y)
        (fun i => W (P.z y + (i.val : ProfiniteInt)) * F v y i) ∂longMeasure (P := P) a T)

private theorem phaseArrayAvg_bound {Ω : Type u} [mΩ : MeasurableSpace Ω] {P : PrefixModel Ω}
    {κ : ℝ} {N : ℕ+} (a : Table κ N.val) (T : Cutoff) (B : ℕ) (A A' : TestFamily)
    (d : ℕ+) (hG : (testPrimes B (scale a) A').Nonempty)
    (F : ↥(testPrimes B (scale a) A) → CodingPhaseSpec.Word a Ω)
    (hF : ∀ v i, AEMeasurable (fun y => F v y i) (longMeasure (P := P) a T))
    {C : ℝ} (hC : ∀ v y i, |F v y i| ≤ C) {ε : ℝ} :
    letI : NeZero (N.val * scale a) := ⟨Nat.mul_ne_zero N.property.ne' (rowScale a).property.ne'⟩
    letI : NeZero d.val := ⟨d.property.ne'⟩
    (∫ y, |CodingPhaseSpec.crossAverage P.toPrefixData _ _ hG (N.val * scale a) d.val F y|
        ∂longMeasure (P := P) a T) ≤ ε →
    phaseArrayAvg (P := P) a T B A d F (CodingAveragedWeightsSpec.weight (testPrimes B (scale a) A')) ≤
      phaseArrayAvg (P := P) a T B A d F (fun _ => 1) + ε := by
  classical
  intro hcross
  let μ := longMeasure (P := P) a T
  have hμ : IsProbabilityMeasure μ := P.probability _
  let G := testPrimes B (scale a) A'
  let W := CodingAveragedWeightsSpec.weight G
  let _ : NeZero (N.val * scale a) := ⟨Nat.mul_ne_zero N.property.ne' (rowScale a).property.ne'⟩
  let row (W' : ProfiniteInt → ℝ) (v : ↥(testPrimes B (scale a) A)) (y : Ω) :=
    letI : NeZero (d.val * v.val.val) := ⟨Nat.mul_ne_zero d.property.ne' v.val.property.ne_zero⟩
    rowAverage ℝ (N.val * scale a) (d.val * v.val.val) (P.z y)
      (fun i => W' (P.z y + (i.val : ProfiniteInt)) * F v y i)
  have hRowI (W' : ProfiniteInt → ℝ) (hW' : Measurable W') (K : ℝ)
      (hK : ∀ z, |W' z| ≤ K) (v : ↥(testPrimes B (scale a) A)) :
      Integrable (row W' v) μ := by
    let s : ℕ+ := d * ⟨v.val.val, v.val.property.pos⟩
    have hr (y : Ω) : row W' v y =
        (1 / (N.val * scale a : ℕ) : ℝ) * ∑ i,
          hitWeight s (P.z y + (i.val : ProfiniteInt)) *
            (W' (P.z y + (i.val : ProfiniteInt)) * F v y i) :=
      rowAverage_eq_hits _ s _ _
    rw [funext hr]
    apply Integrable.const_mul
    apply integrable_finsetSum
    intro i _
    have hZ : Measurable (fun y : Ω => P.z y + (i.val : ProfiniteInt)) :=
      P.measurable_z.add_const _
    refine Integrable.of_bound
      (((hitWeight_measurable s).comp hZ).aemeasurable.mul
        (((hW'.comp hZ).aemeasurable).mul (hF v i))).aestronglyMeasurable
        ((s.val : ℝ) * (K * C)) ?_
    exact ae_of_all _ fun y => by
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (hitWeight_bounds s _).1]
      exact mul_le_mul (hitWeight_bounds s _).2
        (mul_le_mul (hK _) (hC v y i) (abs_nonneg _) ((abs_nonneg (W' (P.z y + (i.val : ProfiniteInt)))).trans
          (hK (P.z y + (i.val : ProfiniteInt)))))
        (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (Nat.cast_nonneg _)
  have hIW := hRowI W (weight_measurable G) _
    (fun z => (abs_of_nonneg (weight_nonneg_bound G z).1).le.trans (weight_nonneg_bound G z).2)
  have hI₀ := hRowI (fun _ => 1) measurable_const 1 (fun _ => by norm_num)
  let t : ℝ := ((testPrimes B (scale a) A).card : ℝ)⁻¹
  have hcrossEq (y : Ω) :
      CodingPhaseSpec.crossAverage P.toPrefixData _ _ hG (N.val * scale a) d.val F y =
        ∑ v, t * (row W v y - row (fun _ => 1) v y) := by
    unfold CodingPhaseSpec.crossAverage
    rw [div_eq_mul_inv, mul_comm, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro v _
    congr 1
    unfold row rowAverage
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    have he := congrFun (CodingAveragedWeights.weight_eq_primeWeight G hG)
      (P.z y + (i.val : ProfiniteInt))
    simp only [sub_mul, one_mul]
    exact congrArg (fun w => w * F v y i - F v y i) he.symm
  have hphase : (∫ y, CodingPhaseSpec.crossAverage P.toPrefixData _ _ hG (N.val * scale a) d.val F y ∂μ) ≤ ε :=
    abs_integral_le_integral_abs.trans hcross |>.trans' (le_abs_self _)
  simp_rw [hcrossEq] at hphase
  rw [integral_finsetSum (f := fun v y => t * (row W v y - row (fun _ => 1) v y))
    Finset.univ (fun v _ => ((hIW v).sub (hI₀ v)).const_mul t)] at hphase
  simp_rw [integral_const_mul, integral_sub (hIW _) (hI₀ _), mul_sub, Finset.sum_sub_distrib] at hphase
  change phaseArrayAvg (P := P) a T B A d F W - phaseArrayAvg (P := P) a T B A d F (fun _ => 1) ≤ ε at hphase
  linarith

open private aemeasurable_information from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingPhase

private theorem phaseArrayAvg_eventually_bound {Ω : Type u} [MeasurableSpace Ω]
    {P : PrefixModel Ω} (O : Observable P) (κ : ℝ) (hk : 0 < κ) (hk' : κ < 1)
    (B : ℕ) (hB : validBase B) (E : Finset ℕ) (hE : validDilates E)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ (N : ℕ+) (_ : N.val = n) (a : Table κ N.val)
      (T : Cutoff) (A A' : TestFamily), A ≠ A' →
      ∀ (d : ℕ+), d.val ∈ insert 1 E →
      ∀ F : ↥(testPrimes B (scale a) A) → CodingPhaseSpec.Word a Ω,
        (∀ v, CodingPhaseSpec.ReadableWord O a hk (F v)) →
        (∀ v y i, |F v y i| ≤ 2 * (N.val : ℝ) ^ (1 / 8 : ℝ)) →
        phaseArrayAvg (P := P) a T B A d F (CodingAveragedWeightsSpec.weight (testPrimes B (scale a) A')) ≤
          phaseArrayAvg (P := P) a T B A d F (fun _ => 1) + ε := by
  filter_upwards [CodingPhase.cross O κ hk hk' B hB E hE ε hε] with n hn
  intro N hN a T A A' hne d hd F hF hb
  subst n
  have hP : 0 < scale a := (rowScale a).property
  have hG := CodingTests.testPrimesNonempty B (scale a) (by have := hB.2; omega) hP A'
  exact phaseArrayAvg_bound a T B A A' d hG F
    (fun v i => aemeasurable_information O a hk (longCutoff a T) (hF v i))
    hb (hn N.property a T A A' hne d.val d.property hd hG F hF hb)

private def sampleErrorAvg {Ω : Type u} [MeasurableSpace Ω] {P : PrefixModel Ω}
    {N : ℕ+} (L : Block P N) (O : Observable P) {κ : ℝ} (a : Table κ N.val)
    (B : ℕ) (A : TestFamily) (d : ℕ+) (W : ProfiniteInt → ℝ) : ℝ :=
  ∑ v : ↥(testPrimes B (scale a) A), ((testPrimes B (scale a) A).card : ℝ)⁻¹ *
    (∫ y, rowWeightedError L (rowScale a) (d * ⟨v.val.val, v.val.property.pos⟩) O W y
      ∂longMeasure (P := P) a L.T)

private def thirdErrorAvg {Ω : Type u} [MeasurableSpace Ω] {P : PrefixModel Ω}
    {N : ℕ+} (L : Block P N) (O : Observable P) {κ : ℝ} (a : Table κ N.val)
    (B : ℕ) (A : TestFamily) (d : ℕ+) (W : ProfiniteInt → ℝ)
    (ν : ↥(testPrimes B (scale a) A) → Measure (Ω × Ω)) : ℝ :=
  ∑ v : ↥(testPrimes B (scale a) A), ((testPrimes B (scale a) A).card : ℝ)⁻¹ *
    (∫ x, rowDecodingErrorOnPair L O (rowScale a) (d * ⟨v.val.val, v.val.property.pos⟩) W
      Prod.snd x ∂ν v)

private theorem third_error_avg_bound {Ω : Type u} [MeasurableSpace Ω] {P : PrefixModel Ω}
    {N : ℕ+} (L : Block P N) (O : Observable P) {κ : ℝ} (hk : 0 < κ) (a : Table κ N.val)
    (B : ℕ) (A A' : TestFamily) (d : ℕ+) (hd : d.val ≤ N.val)
    (ν : ↥(testPrimes B (scale a) A) → Measure (Ω × Ω))
    (hps : ∀ v : ↥(testPrimes B (scale a) A), scale a ≤ d.val * v.val.val)
    (hdv : ∀ v : ↥(testPrimes B (scale a) A), d.val.Coprime v.val.val)
    (hc : ∀ v, ConditionalPair (longMeasure (P := P) a L.T)
      (information O a hk ⊔ MeasurableSpace.comap
        (samplePhase P.toPrefixData ⟨v.val.val, v.val.property.pos⟩) inferInstance) (ν v))
    (ε : ℝ)
    (hPhase : ∀ F : ↥(testPrimes B (scale a) A) → CodingPhaseSpec.Word a Ω,
      (∀ v, CodingPhaseSpec.ReadableWord O a hk (F v)) → (∀ v y i, |F v y i| ≤ 2 * L.M) →
      phaseArrayAvg (P := P) a L.T B A d F (CodingAveragedWeightsSpec.weight (testPrimes B (scale a) A')) ≤
        phaseArrayAvg (P := P) a L.T B A d F (fun _ => 1) + ε) :
    thirdErrorAvg L O a B A d (CodingAveragedWeightsSpec.weight (testPrimes B (scale a) A')) ν ≤
      sampleErrorAvg L O a B A d (fun _ => 1) + ε := by
  let G := testPrimes B (scale a) A'
  let W := CodingAveragedWeightsSpec.weight G
  let _ : IsProbabilityMeasure (longMeasure (P := P) a L.T) := P.probability _
  have hν (v : ↥(testPrimes B (scale a) A)) : IsFiniteMeasure (ν v) := by
    refine ⟨?_⟩
    have h := (pair_event_sharing (hc v)).1.measure_preimage
      (MeasurableSet.univ.nullMeasurableSet : NullMeasurableSet (Set.univ : Set Ω)
        (longMeasure (P := P) a L.T))
    simp only [Set.preimage_univ] at h
    exact h.trans_lt (measure_lt_top _ _)
  let primeStep (p : Nat.Primes) : ℕ+ := ⟨p.val, p.property.pos⟩
  have hSh (v : ↥(testPrimes B (scale a) A)) :=
    refined_pair_row_sharing L O hk a d (primeStep v.val) hd (hdv v) (hc v)
  choose F hm hb hF using fun (v : ↥(testPrimes B (scale a) A)) =>
    third_error_array L O hk a (d * primeStep v.val) (primeStep v.val)
      (dvd_mul_left (primeStep v.val).val d.val) (hps v)
  have har (W' : ProfiniteInt → ℝ) (hW' : Measurable W') {C : ℝ} (hC : ∀ z, |W' z| ≤ C) :
      thirdErrorAvg L O a B A d W' ν = phaseArrayAvg (P := P) a L.T B A d F W' := by
    unfold thirdErrorAvg phaseArrayAvg
    apply Finset.sum_congr rfl
    intro v _
    congr 1
    have := hν v
    exact hF v (hc v) (hSh v).2.2 hW' hC
  have hOne :
      thirdErrorAvg L O a B A d (fun _ => 1) ν = sampleErrorAvg L O a B A d (fun _ => 1) := by
    unfold thirdErrorAvg sampleErrorAvg
    apply Finset.sum_congr rfl
    intro v _
    congr 1
    exact row_error_third_unweighted L O (rowScale a) (d * primeStep v.val) (hps v) (ν v)
      (pair_event_sharing (hc v)).2.1 (hSh v).2.1 (hSh v).2.2
  have hWb (z : ProfiniteInt) : |W z| ≤ (G.card : ℝ)⁻¹ * ∑ q ∈ G, (q.val : ℝ) :=
    (abs_of_nonneg (weight_nonneg_bound G z).1).le.trans (weight_nonneg_bound G z).2
  change thirdErrorAvg L O a B A d W ν ≤ _
  rw [har W (weight_measurable G) hWb, ← hOne,
    har (fun _ => 1) measurable_const (fun _ => by norm_num : ∀ z : ProfiniteInt, |(1 : ℝ)| ≤ 1)]
  exact hPhase F hm hb

private def sampleDeviationAvg {Ω : Type u} [MeasurableSpace Ω] {P : PrefixModel Ω}
    {N : ℕ+} (L : Block P N) (O : Observable P) {κ : ℝ} (a : Table κ N.val)
    (B : ℕ) (A : TestFamily) (d : ℕ+) (W : ProfiniteInt → ℝ)
    (ν : ↥(testPrimes B (scale a) A) → Measure (Ω × Ω)) : ℝ :=
  ∑ v : ↥(testPrimes B (scale a) A), ((testPrimes B (scale a) A).card : ℝ)⁻¹ *
    (∫ x, let s := d * ⟨v.val.val, v.val.property.pos⟩
          deviation L (rowScale a) s W Prod.fst
            (decodedDifference L O (rowScale a) s Prod.fst Prod.snd) x ∂ν v)

private theorem pairRowError_integrable {Ω : Type u} [MeasurableSpace Ω] {P : PrefixModel Ω}
    {N : ℕ+} (L : Block P N) (O : Observable P) (p s : ℕ+) (hps : p.val ≤ s.val)
    (W : ProfiniteInt → ℝ) (hW : Measurable W) (C : ℝ) (hWb : ∀ z, ‖W z‖ ≤ C)
    (ν : Measure (Ω × Ω)) [IsFiniteMeasure ν] (y : Ω × Ω → Ω)
    (hy : MeasurePreserving y ν (P.M (scaleCutoff p L.T))) :
    Integrable (rowDecodingErrorOnPair L O p s W y) ν :=
  rowFunctional_integrable L p s W hW C hWb ν _
    (fun i => continuous_abs.measurable.comp_aemeasurable
      (((word_aemeasurable L O p i).comp_quasiMeasurePreserving hy.quasiMeasurePreserving).sub
        ((rowWord_aemeasurable L O p s hps i).comp_quasiMeasurePreserving hy.quasiMeasurePreserving)))
    (fun x i => difference_bound (O.abs_le_one _) (rowWord_bound L O p s (y x) i))

private theorem singleRowError_integrable {Ω : Type u} [MeasurableSpace Ω] {P : PrefixModel Ω}
    {N : ℕ+} (L : Block P N) (O : Observable P) (p s : ℕ+) (hps : p.val ≤ s.val)
    (W : ProfiniteInt → ℝ) (hW : Measurable W) (C : ℝ) (hWb : ∀ z, ‖W z‖ ≤ C) :
    Integrable (rowWeightedError L p s O W) (P.M (scaleCutoff p L.T)) := by
  let μ := P.M (scaleCutoff p L.T)
  have : IsProbabilityMeasure μ := P.probability _
  let μdiag := μ.map (Function.diag : Ω → Ω × Ω)
  have : IsFiniteMeasure μdiag := Measure.isFiniteMeasure_map ..
  have hfst : MeasurePreserving Prod.fst μdiag μ := by
    refine ⟨measurable_fst, ?_⟩
    unfold μdiag
    have hd : Measurable (Function.diag : Ω → Ω × Ω) := measurable_id.prodMk measurable_id
    rw [Measure.map_map measurable_fst hd]
    exact Measure.map_id
  exact (hfst.integrable_comp
    (rowError_aemeasurable L O p s hps W hW).aestronglyMeasurable).mp
    (pairRowError_integrable L O p s hps W hW C hWb μdiag Prod.fst hfst)

private theorem testGap_weight_insert {Ω : Type u} [MeasurableSpace Ω] {P : PrefixModel Ω}
    {N : ℕ+} (L : Block P N) (O : Observable P) {κ : ℝ} (hk : 0 < κ) (a : Table κ N.val)
    (B : ℕ) (A A' : TestFamily) (d : ℕ+) (hd : d.val ≤ N.val)
    (ν : ↥(testPrimes B (scale a) A) → Measure (Ω × Ω))
    (hps : ∀ v : ↥(testPrimes B (scale a) A), scale a ≤ d.val * v.val.val)
    (hdv : ∀ v : ↥(testPrimes B (scale a) A), d.val.Coprime v.val.val)
    (hc : ∀ v, ConditionalPair (longMeasure (P := P) a L.T)
      (information O a hk ⊔ MeasurableSpace.comap
        (samplePhase P.toPrefixData ⟨v.val.val, v.val.property.pos⟩) inferInstance) (ν v))
    (ε : ℝ)
    (hPhase : ∀ F : ↥(testPrimes B (scale a) A) → CodingPhaseSpec.Word a Ω,
      (∀ v, CodingPhaseSpec.ReadableWord O a hk (F v)) → (∀ v y i, |F v y i| ≤ 2 * L.M) →
      phaseArrayAvg (P := P) a L.T B A d F (CodingAveragedWeightsSpec.weight (testPrimes B (scale a) A')) ≤
        phaseArrayAvg (P := P) a L.T B A d F (fun _ => 1) + ε) :
    let W := CodingAveragedWeightsSpec.weight (testPrimes B (scale a) A')
    CodingThirdSpec.testGap L O a B A d ν (fun z => 1 + W z) ≤
      2 * CodingThirdSpec.testGap L O a B A d ν (fun _ => 1) +
      sampleDeviationAvg L O a B A d W ν + sampleErrorAvg L O a B A d W +
      3 * sampleErrorAvg L O a B A d (fun _ => 1) + ε := by
  classical
  let G := testPrimes B (scale a) A'
  let W := CodingAveragedWeightsSpec.weight G
  let C := (G.card : ℝ)⁻¹ * ∑ q ∈ G, (q.val : ℝ)
  let μ := longMeasure (P := P) a L.T
  let _ : IsProbabilityMeasure μ := P.probability _
  have hW : Measurable W := weight_measurable G
  have hW₀ (z : ProfiniteInt) : 0 ≤ W z := (weight_nonneg_bound G z).1
  have hWb (z : ProfiniteInt) : ‖W z‖ ≤ C := by
    simpa [Real.norm_eq_abs, abs_of_nonneg (hW₀ z)] using (weight_nonneg_bound G z).2
  have hOne (z : ProfiniteInt) : ‖(fun _ : ProfiniteInt => (1 : ℝ)) z‖ ≤ 1 := by simp
  let q (v : ↥(testPrimes B (scale a) A)) : ℕ+ := ⟨v.val.val, v.val.property.pos⟩
  let p := rowScale a
  let s (v : ↥(testPrimes B (scale a) A)) := d * q v
  have hpoint (v : ↥(testPrimes B (scale a) A)) :
      (∫ x, rowGap L O p (s v) (fun z => 1 + W z) x ∂ν v) ≤
        2 * (∫ x, rowGap L O p (s v) (fun _ => 1) x ∂ν v) +
        (∫ x, deviation L p (s v) W Prod.fst
          (decodedDifference L O p (s v) Prod.fst Prod.snd) x ∂ν v) +
        (∫ y, rowWeightedError L p (s v) O W y ∂μ) +
        2 * (∫ y, rowWeightedError L p (s v) O (fun _ => 1) y ∂μ) +
        (∫ x, rowDecodingErrorOnPair L O p (s v) W Prod.snd x ∂ν v) := by
    obtain ⟨hf, hg, _⟩ := pair_event_sharing (hc v)
    have : IsFiniteMeasure (ν v) := ⟨by
      have h := hf.measure_preimage (MeasurableSet.univ.nullMeasurableSet :
        NullMeasurableSet (Set.univ : Set Ω) μ)
      simp only [Set.preimage_univ] at h
      exact h.trans_lt (measure_lt_top _ _)⟩
    have hShare := refined_pair_row_sharing L O hk a d (q v) hd (hdv v) (hc v)
    have h := row_gap_insert_weight L O p (s v) (hps v) W hW hWb hW₀ (ν v) hf hg
    rw [row_error_first L O p (s v) (hps v) (fun z => 1 + W z) (measurable_const.add hW) _ hf] at h
    simp_rw [rowDecodingErrorOnPair_add, rowWeightedError_add] at h
    rw [integral_add (singleRowError_integrable L O p (s v) (hps v) _ measurable_const 1 hOne)
        (singleRowError_integrable L O p (s v) (hps v) W hW C hWb),
      integral_add (pairRowError_integrable L O p (s v) (hps v) _ measurable_const 1 hOne (ν v) Prod.snd hg)
        (pairRowError_integrable L O p (s v) (hps v) W hW C hWb (ν v) Prod.snd hg),
      row_error_third_unweighted L O p (s v) (hps v) (ν v) hg hShare.2.1 hShare.2.2] at h
    simp_rw [rowGap_add]
    rw [integral_add (rowGap_integrable L O p (s v) _ measurable_const 1 hOne (ν v) hf hg)
      (rowGap_integrable L O p (s v) W hW C hWb (ν v) hf hg)]
    have hμeq : P.M (scaleCutoff p L.T) = μ := rfl
    rw [hμeq] at h
    linarith only [h]
  have hSum := Finset.sum_le_sum (s := (Finset.univ : Finset ↥(testPrimes B (scale a) A)))
    (fun v _ => mul_le_mul_of_nonneg_left (hpoint v)
      (inv_nonneg.mpr (Nat.cast_nonneg (α := ℝ) (testPrimes B (scale a) A).card)))
  simp only [mul_add, Finset.sum_add_distrib, mul_left_comm _ (2 : ℝ), ← Finset.mul_sum] at hSum
  have hAvg : CodingThirdSpec.testGap L O a B A d ν (fun z => 1 + W z) ≤
    2 * CodingThirdSpec.testGap L O a B A d ν (fun _ => 1) +
    sampleDeviationAvg L O a B A d W ν + sampleErrorAvg L O a B A d W +
    2 * sampleErrorAvg L O a B A d (fun _ => 1) + thirdErrorAvg L O a B A d W ν := by
    simpa only [CodingThirdSpec.testGap, sampleDeviationAvg, sampleErrorAvg, thirdErrorAvg,
      ← Finset.mul_sum] using hSum
  have hThird := third_error_avg_bound L O hk a B A A' d hd ν hps hdv hc ε hPhase
  exact hAvg.trans (by linarith)

private theorem primeWeight_nonneg (F : Finset Nat.Primes) (z : ProfiniteInt) :
    0 ≤ CodingAveragedWeightsSpec.weight F z := by
  unfold CodingAveragedWeightsSpec.weight
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun p _ => by split <;> positivity)

private theorem predictionError_nonneg {Ω : Type u} [MeasurableSpace Ω]
    {P : PrefixModel Ω} {κ : ℝ} {N : ℕ+} (L : Block P N) (O : Observable P)
    (a : Table κ N.val) (B : ℕ) {E : Finset ℕ} (r : TestRow E)
    (hd : 0 < r.2.val) (A' : TestFamily) (f : Predictions a B E Ω) :
    0 ≤ predictionError L O a B r hd A' f := by
  unfold predictionError
  refine Finset.sum_nonneg fun v _ => mul_nonneg (by positivity) (integral_nonneg fun y => ?_)
  unfold rowAverage
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => ?_)
  exact mul_nonneg
    (mul_nonneg (CodingCode.weight_nonneg _ _) (add_nonneg zero_le_one (primeWeight_nonneg _ _)))
    (abs_nonneg _)

/-- Reduce the averaged individual prediction to the weighted first/third
gap. The predictors are chosen before the second test family is specified. -/
private theorem individual_of_weighted_gaps {Ω : Type u} [MeasurableSpace Ω]
    {P : PrefixModel Ω} {length : ℕ → ℕ+} {κ : ℝ} (hk : 0 < κ)
    (B : ℕ) (E : Finset ℕ) (hE : validDilates E) (O : Observable P)
    (L : ∀ n, Block P (length n))
    (ν : ∀ n, Table κ (length n).val → Measure (Ω × Ω))
    (ξ : ∀ n (a : Table κ (length n).val) (r : TestRow E),
      ↥(testPrimes B (scale a) r.1) → Measure ((Ω × Ω) × Ω))
    (hc : ∀ n a r v, CodingThirdSpec.ThirdCoupling (longMeasure (P := P) a (L n).T)
      (information O a hk) (samplePhase P.toPrefixData ⟨v.val.val, v.val.property.pos⟩)
      (ν n a) (ξ n a r v))
    (hGap : ∀ (r : TestRow E) (hd : 0 < r.2.val) (A' : TestFamily), r.1 ≠ A' →
      Tendsto (fun n => tableAverage fun a : Table κ (length n).val =>
        CodingThirdSpec.testGap (L n) O a B r.1 ⟨r.2.val, hd⟩
          (fun v => (ξ n a r v).map (fun x => (x.1.1, x.2)))
          (fun z => 1 + CodingAveragedWeightsSpec.weight (testPrimes B (scale a) A') z)) atTop (𝓝 0)) :
    ∃ f : ∀ n (a : Table κ (length n).val), Predictions a B E Ω,
      (∀ n a, Admissible O hk (f n a)) ∧
      ∀ (r : TestRow E) (hd : 0 < r.2.val) (A' : TestFamily), r.1 ≠ A' →
        Tendsto (fun n => tableAverage fun a : Table κ (length n).val =>
          predictionError (L n) O a B r hd A' (f n a)) atTop (𝓝 0) := by
  choose f hf hbound using fun n a => predictions_le_testGap (L n) O hk a B E hE
  refine ⟨f, hf, ?_⟩
  intro r hd A' hne
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hGap r hd A' hne)
    (fun n => ?_) (fun n => ?_)
  · unfold tableAverage
    exact Finset.sum_nonneg fun a _ => mul_nonneg
      (CodingTable.tableMassNonnegative _ _ _) (predictionError_nonneg _ _ _ _ _ _ _ _)
  · unfold tableAverage
    exact Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left
      (hbound n a r hd A' (ν n a) (ξ n a r) (hc n a r))
      (CodingTable.tableMassNonnegative _ _ _)

private theorem exists_le_tableAverage {κ : ℝ} {N : ℕ}
    (h : ∑ a : Table κ N, tableMass a = 1) (F : Table κ N → ℝ) :
    ∃ a, F a ≤ tableAverage F := by
  classical
  by_contra! hn
  have hp : ∃ a : Table κ N, 0 < tableMass a := by
    by_contra! hz
    have ht : (∑ a : Table κ N, tableMass a) ≤ 0 := Finset.sum_nonpos fun a _ => hz a
    linarith
  obtain ⟨a, ha⟩ := hp
  have hlt : (∑ b : Table κ N, tableMass b * tableAverage F) <
      ∑ b : Table κ N, tableMass b * F b :=
    Finset.sum_lt_sum
      (fun b _ => mul_le_mul_of_nonneg_left (hn b).le (CodingTable.tableMassNonnegative κ N b))
      ⟨a, Finset.mem_univ _, mul_lt_mul_of_pos_left (hn a) ha⟩
  rw [← Finset.sum_mul, h, one_mul] at hlt
  exact (lt_irrefl (tableAverage F)) hlt

/-- Minimize the sum of the errors on the same table for all allowed triples. -/
theorem selected_of_individual (hi : individualStatement.{u}) : selectedStatement.{u} := by
  classical
  intro κ hk hk' B hB E hE Ω mΩ P length O L hcode
  obtain ⟨f, hAdm, hlim⟩ := hi κ hk hk' B hB E hE O L hcode
  let J := TestRow E × TestFamily
  let hd (r : TestRow E) : 0 < r.2.val :=
    (CodingTests.testDilatesValid E hE r.1).2 _ r.2.property
  let e (n : ℕ) (a : Table κ (length n).val) (j : J) :=
    if j.1.1 ≠ j.2 then predictionError (L n) O a B j.1 (hd j.1) j.2 (f n a) else 0
  have he (n : ℕ) (a : Table κ (length n).val) (j : J) : 0 ≤ e n a j := by
    unfold e
    split
    · exact predictionError_nonneg _ _ _ _ _ _ _ _
    · exact le_rfl
  let total (n : ℕ) (a : Table κ (length n).val) := ∑ j : J, e n a j
  have hAvg (j : J) :
      Tendsto (fun n => tableAverage fun a => e n a j) atTop (𝓝 0) := by
    by_cases hj : j.1.1 ≠ j.2
    · simpa only [e, ite_eq_left hj] using hlim j.1 (hd j.1) j.2 hj
    · simp [e, not_ne_iff.mp hj, tableAverage]
  have hTotal :
      Tendsto (fun n => tableAverage (total n)) atTop (𝓝 0) := by
    have hEq (n : ℕ) : tableAverage (total n) = ∑ j : J, tableAverage (fun a => e n a j) := by
      simp only [tableAverage, total, Finset.mul_sum]
      rw [Finset.sum_comm]
    simp_rw [hEq]
    simpa using tendsto_finsetSum Finset.univ (fun j _ => hAvg j)
  obtain ⟨n₀, hNorm⟩ := eventually_atTop.mp
    (hcode.2.2.1.1.eventually (CodingTable.tableLawEventuallyNormalized κ hk hk'))
  have hChoose (n : ℕ) (h : n₀ ≤ n) :
      ∃ a : Table κ (length n).val, total n a ≤ tableAverage (total n) :=
    exists_le_tableAverage (hNorm n h) (total n)
  let a (n : ℕ) (h : n₀ ≤ n) := (hChoose n h).choose
  refine ⟨n₀, a, fun n h => f n (a n h), fun n h => hAdm n (a n h), ?_⟩
  intro r hd' A' hne
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hTotal
  · exact Eventually.of_forall fun n => by
      split
      · exact predictionError_nonneg _ _ _ _ _ _ _ _
      · exact le_rfl
  · filter_upwards [eventually_ge_atTop n₀] with n hn
    rw [dite_eq_left hn]
    exact (show e n (a n hn) (r, A') ≤ total n (a n hn) from
      Finset.single_le_sum (fun j _ => he n (a n hn) j) (Finset.mem_univ (r, A'))).trans
      (hChoose n hn).choose_spec |>.trans_eq rfl
      |> fun h => by simpa only [e, Prod.fst, Prod.snd, ite_eq_left hne] using h
open CodingFamilySamplingSpec (rate RowStep samplingWeight supports)
open CodingSameSpec (RowChoice ExtraWeight positiveNat)
open private samplingWeight_eq completedMarginal integral_completion from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingPropagation

private theorem primeAvg_le (F : Finset Nat.Primes) (hF : F.Nonempty)
    {f : F → ℝ} {c : ℝ} (hf : ∀ v, f v ≤ c) :
    (∑ v : F, (F.card : ℝ)⁻¹ * f v) ≤ c := by
  have hcard : (F.card : ℝ) ≠ 0 := by exact_mod_cast hF.card_ne_zero
  calc
    _ ≤ ∑ _ : F, (F.card : ℝ)⁻¹ * c :=
      Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (hf v) (by positivity)
    _ = c := by simp [nsmul_eq_mul, hcard]

private theorem tableAvg_le {κ : ℝ} {N : ℕ} {f : Table κ N → ℝ} {c : ℝ}
    (hN : ∑ a : Table κ N, tableMass a = 1) (hf : ∀ a, f a ≤ c) :
    tableAverage f ≤ c := by
  calc
    _ ≤ ∑ a : Table κ N, tableMass a * c :=
      Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hf a) (CodingTable.tableMassNonnegative _ _ _)
    _ = c := by rw [← Finset.sum_mul, hN, one_mul]

private theorem testGap_nonneg {Ω : Type u} [MeasurableSpace Ω] {P : PrefixModel Ω}
    {N : ℕ+} (L : Block P N) (O : Observable P) {κ : ℝ} (a : Table κ N.val)
    (B : ℕ) (A : TestFamily) (d : ℕ+) (ν : ↥(testPrimes B (scale a) A) → Measure (Ω × Ω))
    (W : ProfiniteInt → ℝ) (hW : ∀ z, 0 ≤ W z) :
    0 ≤ CodingThirdSpec.testGap L O a B A d ν W := by
  unfold CodingThirdSpec.testGap
  refine Finset.sum_nonneg fun v _ => mul_nonneg (by positivity) (integral_nonneg fun x => ?_)
  unfold rowGap rowAverage delta
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ =>
    mul_nonneg (mul_nonneg (CodingCode.weight_nonneg _ _) (hW _)) (abs_nonneg _))

/-- Individual predictions under the frozen coupling construction and its
unweighted first/third bound. -/
theorem individual_conditional (hCouple : CodingThirdSpec.thirdCouplingStatement.{u})
    (hThird : CodingThirdSpec.firstThirdStatement.{u}) : individualStatement.{u} := by
  classical
  intro κ hk hk' B hB E hE Ω mΩ P length O L hcode
  choose ν hν using fun n (a : Table κ (length n).val) =>
    CodingPropagation.coupling O hk a (L n).T
  choose ξ hξ using fun n (a : Table κ (length n).val) (r : TestRow E)
    (v : ↥(testPrimes B (scale a) r.1)) => hCouple hk O a (L n).T (ν n a) (hν n a) v.val
  refine individual_of_weighted_gaps hk B E hE O L ν ξ hξ ?_
  intro r hd A' hne
  let d : ℕ+ := ⟨r.2.val, hd⟩
  let A := r.1
  let p (n : ℕ) (a : Table κ (length n).val) := rowScale a
  let TFr (n : ℕ) (a : Table κ (length n).val) := ↥(testPrimes B (scale a) A)
  let s (n : ℕ) (a : Table κ (length n).val) (v : TFr n a) : ℕ+ :=
    d * ⟨v.val.val, v.val.property.pos⟩
  let ρ (n : ℕ) (a : Table κ (length n).val) (v : TFr n a) :=
    (ξ n a r v).map (fun x => (x.1.1, x.2))
  let W (n : ℕ) (a : Table κ (length n).val) :=
    CodingAveragedWeightsSpec.weight (testPrimes B (scale a) A')
  let g (n : ℕ) := tableAverage fun a : Table κ (length n).val =>
    CodingThirdSpec.testGap (L n) O a B A d (ρ n a) (fun _ => 1)
  have hg : Tendsto g atTop (𝓝 0) :=
    (hThird κ hk hk' B hB E hE O L hcode ν hν A d r.2.property
      (fun n a v => ξ n a r v) (fun n a v => hξ n a r v)).2
  have hdMem : d.val ∈ insert 1 E := by
    have hsubset (t : TestFamily) : testDilates E t ⊆ insert 1 E := by
      cases t <;> simp [testDilates, Finset.subset_insert]
    exact hsubset A r.2.property
  let rChoice : RowChoice κ E := .test A d.val r.2.property
  let family : CodingFamiliesSpec.Family κ := .inr (.inr A')
  obtain ⟨c₁, hc₁, hBand⟩ := CodingFamilies.steps κ hk hk' B hB E hE
  obtain ⟨cS, hcS, hS⟩ := CodingFamilySampling.pairedSampling.{u,u} κ hk hk' B hB E hE
  obtain ⟨cE, hcE, hEw⟩ := CodingSame.allowedRows κ hk hk' B hB E hE
  let δ (n : ℕ) := absoluteError (L n) O
  let R n := 2 * g n + cS * rate κ (length n).val + cE * Real.sqrt (δ n) +
    3 * ((c₁ : ℝ) ^ 2 * δ n)
  have hN := hcode.2.2.1.1
  have hδ : Tendsto δ atTop (𝓝 0) := hcode.2.2.2.2
  have hRate := (CodingFamilySampling.rateTendsToZero κ hk).comp hN
  have hR : Tendsto R atTop (𝓝 0) := by
    simpa [R, Real.sqrt_zero] using
      (((hg.const_mul 2).add (hRate.const_mul cS)).add (hδ.sqrt.const_mul cE)).add
        ((hδ.const_mul ((c₁ : ℝ) ^ 2)).const_mul 3)
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [hN.eventually_ge_atTop d.val,
    hN.eventually (CodingFamilies.separation κ hk hk' B hB),
    hN.eventually hBand, hS O L hcode, hN.eventually hEw,
    CodingFamilySampling.coprime κ B hB E hE O L hcode,
    hN.eventually (CodingTable.tableLawEventuallyNormalized κ hk hk'),
    hN.eventually (phaseArrayAvg_eventually_bound O κ hk hk' B hB E hE (ε / 2) (by positivity)),
    hR.eventually_lt_const (show 0 < ε / 2 by positivity)]
    with n hnD hnSep hnBand hnS hnE hnCop hnNorm hnPhase hnR
  have hμ (a : Table κ (length n).val) : IsProbabilityMeasure (longMeasure (P := P) a (L n).T) :=
    P.probability _
  have hνr (a : Table κ (length n).val) (v : TFr n a) :
      ConditionalPair (longMeasure (P := P) a (L n).T)
        (information O a hk ⊔ MeasurableSpace.comap
          (samplePhase P.toPrefixData ⟨v.val.val, v.val.property.pos⟩) inferInstance) (ρ n a v) :=
    thirdPair (hξ n a r v)
  have hstep (a : Table κ (length n).val) (v : TFr n a) : RowStep a B E (s n a v) :=
    Or.inr ⟨A, d.val, r.2.property, v.val, v.property, rfl⟩
  have hband (a : Table κ (length n).val) (v : TFr n a) :
      scale a ≤ (s n a v).val ∧ (s n a v).val ≤ c₁ * scale a :=
    (hnBand a).2 A d.val r.2.property v.val v.property
  have hvLarge (K : TestFamily) (a : Table κ (length n).val) (v : Nat.Primes)
      (hv : v ∈ testPrimes B (scale a) K) : d.val < v.val := by
    have hp := (hnSep a).2 (.inr (.inr K)) v hv
    have hlen : (length n).val ≤ (2 * (length n).val)^3 := by
      exact (by omega : (length n).val ≤ 2 * (length n).val).trans
        (Nat.le_self_pow (by decide : (3 : ℕ) ≠ 0) _)
    exact hnD.trans_lt (hlen.trans_lt hp)
  have hdv (a : Table κ (length n).val) (v : TFr n a) : d.val.Coprime v.val.val :=
    (v.val.property.coprime_iff_not_dvd.mpr
      (Nat.not_dvd_of_pos_of_lt d.property (hvLarge A a v.val v.property))).symm
  have hSup (a : Table κ (length n).val) (v : TFr n a) (q : Nat.Primes)
      (hq : q ∈ testPrimes B (scale a) A') : q.val.Coprime (s n a v).val := by
    apply Nat.Coprime.mul_right
    · exact q.property.coprime_iff_not_dvd.mpr
        (Nat.not_dvd_of_pos_of_lt d.property (hvLarge A' a q hq))
    · refine (Nat.coprime_primes q.property v.val.property).mpr ?_
      intro he
      exact Finset.disjoint_left.mp (CodingTests.testPrimesDisjoint B (scale a) hB.2 A A' hne)
        v.property ((Subtype.ext he : q = v.val) ▸ hq)
  have hAvoid (a : Table κ (length n).val) (v : TFr n a) (q : Nat.Primes)
      (hq : q ∈ (L n).primes) : ¬q.val ∣ (s n a v).val :=
    q.property.coprime_iff_not_dvd.mp (hnCop a (s n a v) (hstep a v) q hq)
  have hPrime (a : Table κ (length n).val) :
      (testPrimes B (scale a) A).Nonempty :=
    CodingTests.testPrimesNonempty B (scale a) (by have := hB.2; omega) (rowScale a).property A
  have hsample (a : Table κ (length n).val) :
      sampleDeviationAvg (L n) O a B A d (W n a) (ρ n a) ≤ cS * rate κ (length n).val := by
    apply primeAvg_le _ (hPrime a)
    intro v
    let _ := hμ a
    obtain ⟨hf, hg', _⟩ := pair_event_sharing (hνr a v)
    have hρ : IsProbabilityMeasure (ρ n a v) := by
      refine ⟨?_⟩
      simpa only [Set.preimage_univ, measure_univ] using
        hf.measure_preimage (MeasurableSet.univ.nullMeasurableSet :
          NullMeasurableSet (Set.univ : Set Ω) (longMeasure (P := P) a (L n).T))
    have hshare := (refined_pair_row_sharing (L n) O hk a d
      ⟨v.val.val, v.val.property.pos⟩ hnD (hdv a v) (hνr a v)).1
    have hW := weight_measurable (testPrimes B (scale a) A')
    have hWb (z : ProfiniteInt) :
        ‖W n a z‖ ≤ ((testPrimes B (scale a) A').card : ℝ)⁻¹ *
          ∑ q ∈ testPrimes B (scale a) A', (q.val : ℝ) := by
      simpa [W, Real.norm_eq_abs, abs_of_nonneg (weight_nonneg_bound _ z).1] using
        (weight_nonneg_bound (testPrimes B (scale a) A') z).2
    have hI (w : ProfiniteInt → ℝ) (hw : Measurable w) (c : ℝ) (hb : ∀ z, ‖w z‖ ≤ c) :
        Integrable (rowFunctional (L n) (p n a) (s n a v) w (decodedDelta (L n) O (p n a) (s n a v))) (ρ n a v) :=
      rowFunctional_integrable (L n) (p n a) (s n a v) w hw c hb (ρ n a v) _
        (fun i => continuous_abs.measurable.comp_aemeasurable
          (((rowWord_aemeasurable (L n) O (p n a) (s n a v) (hband a v).1 i).comp_quasiMeasurePreserving
            hf.quasiMeasurePreserving).sub
          ((rowWord_aemeasurable (L n) O (p n a) (s n a v) (hband a v).1 i).comp_quasiMeasurePreserving
            hg'.quasiMeasurePreserving)))
        (fun x i => difference_bound (rowWord_bound (L n) O (p n a) (s n a v) x.1 i)
          (rowWord_bound (L n) O (p n a) (s n a v) x.2 i))
    have hdI := ((hI _ hW _ hWb).sub (hI (fun _ => 1) measurable_const 1 (by simp))).abs
    have hd' :
        AEStronglyMeasurable (deviation (L n) (p n a) (s n a v) (W n a) Prod.fst
          (decodedDifference (L n) O (p n a) (s n a v) Prod.fst Prod.snd)) (ρ n a v) :=
      hdI.aestronglyMeasurable.congr (ae_of_all _ fun x => (deviation_eq (L n) O (p n a)
        (s n a v) (hband a v).1 (W n a) x).symm)
    let mC : MeasurableSpace (Ω × Ω) :=
      inferInstanceAs (MeasurableSpace (NullMeasurableSpace (Ω × Ω) (ρ n a v)))
    let ρc : @Measure (Ω × Ω) mC := (ρ n a v).completion
    have hρc : IsProbabilityMeasure ρc := ⟨hρ.measure_univ⟩
    have hs := @hnS a (s n a v) (hstep a v) family none (by simp)
      (fun q hq => hSup a v q (by simpa [supports, family, CodingFamiliesSpec.primes] using hq))
      (Ω × Ω) mC ρc hρc Prod.fst Prod.snd
      (@completedMarginal Ω mΩ (Ω × Ω) (mΩ.prod mΩ) _ _ _ hf)
      (@completedMarginal Ω mΩ (Ω × Ω) (mΩ.prod mΩ) _ _ _ hg')
      (fun S hS => hshare S hS)
    rw [show samplingWeight B a family none = W n a from by
      unfold samplingWeight
      simp only [Option.map_none, Option.getD_none, mul_one]
      exact samplingWeight_eq _] at hs
    exact (@integral_completion (Ω × Ω) (mΩ.prod mΩ) (ρ n a v) _ hd').symm.trans_le hs
  have herr₀ (a : Table κ (length n).val) :
      sampleErrorAvg (L n) O a B A d (fun _ => 1) ≤ (c₁ : ℝ)^2 * δ n := by
    apply primeAvg_le _ (hPrime a)
    intro v
    exact CodingRowError.error (L n) (p n a) (s n a v) O c₁
      (hband a v).1 (by exact_mod_cast (hband a v).2) (hAvoid a v)
  have hweightedErr : tableAverage (fun a : Table κ (length n).val =>
      sampleErrorAvg (L n) O a B A d (W n a)) ≤ cE * Real.sqrt (δ n) := by
    have he := hnE (length n) rfl (L n) O (.single family) rChoice
      (fun a v q hq => hAvoid a v q hq)
      (fun a v q hq => q.property.coprime_iff_not_dvd.mp (hSup a v q hq))
    change tableAverage (fun a : Table κ (length n).val =>
      ∑ v : TFr n a, ((testPrimes B (scale a) A).card : ℝ)⁻¹ *
        (∫ y, rowWeightedError (L n) (positiveNat (scale a))
          (positiveNat (d.val * v.val.val)) O (W n a) y ∂
            P.M (scaleCutoff (positiveNat (scale a)) (L n).T))) ≤ _ at he
    have hp' (a : Table κ (length n).val) : positiveNat (scale a) = p n a :=
      Subtype.ext (max_eq_right (rowScale a).property)
    have hs' (a : Table κ (length n).val) (v : TFr n a) :
        positiveNat (d.val * v.val.val) = s n a v :=
      Subtype.ext (max_eq_right (s n a v).property)
    simp_rw [hp', hs'] at he
    exact he
  have htest (a : Table κ (length n).val) :=
    testGap_weight_insert (L n) O hk a B A A' d hnD (ρ n a)
      (fun v => (hband a v).1) (hdv a) (hνr a) (ε / 2)
      (fun F hF hFM => hnPhase (length n) rfl a (L n).T A A' hne d hdMem F hF
        (fun v y i => (hFM v y i).trans (mul_le_mul_of_nonneg_left (L n).M_le (by norm_num))))
  have hTable (f g : Table κ (length n).val → ℝ) (hfg : ∀ a, f a ≤ g a) :
      tableAverage f ≤ tableAverage g :=
    Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hfg a)
      (CodingTable.tableMassNonnegative _ _ _)
  have hUpper := hTable _ _ htest
  have tadd (f g' : Table κ (length n).val → ℝ) :
      tableAverage (fun a => f a + g' a) = tableAverage f + tableAverage g' := by
    simp only [tableAverage, mul_add, Finset.sum_add_distrib]
  have tmul (c : ℝ) (f : Table κ (length n).val → ℝ) :
      tableAverage (fun a => c * f a) = c * tableAverage f := by
    simp only [tableAverage, mul_left_comm _ c, ← Finset.mul_sum]
  have tconst (c : ℝ) : tableAverage (κ := κ) (N := (length n).val) (fun _ => c) = c := by
    rw [tableAverage, ← Finset.sum_mul, hnNorm, one_mul]
  rw [tadd, tadd, tadd, tadd, tmul, tmul, tconst] at hUpper
  have hSBound := tableAvg_le hnNorm hsample
  have hEBound := tableAvg_le hnNorm herr₀
  have hNonneg : 0 ≤ tableAverage (fun a : Table κ (length n).val =>
      CodingThirdSpec.testGap (L n) O a B A d (ρ n a) (fun z => 1 + W n a z)) :=
    Finset.sum_nonneg fun a _ => mul_nonneg (CodingTable.tableMassNonnegative _ _ _)
      (testGap_nonneg _ _ _ _ _ _ _ _ fun z => add_nonneg zero_le_one (weight_nonneg_bound _ z).1)
  change dist (tableAverage fun a : Table κ (length n).val =>
    CodingThirdSpec.testGap (L n) O a B A d (ρ n a) (fun z => 1 + W n a z)) 0 < ε
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hNonneg]
  change _ ≤ 2 * g n +
    tableAverage (fun a => sampleDeviationAvg (L n) O a B A d (W n a) (ρ n a)) +
    tableAverage (fun a => sampleErrorAvg (L n) O a B A d (W n a)) +
    3 * tableAverage (fun a => sampleErrorAvg (L n) O a B A d (fun _ => 1)) + ε / 2 at hUpper
  unfold R at hnR
  linarith only [hUpper, hSBound, hEBound, hweightedErr, hnR]

theorem selected_conditional (hCouple : CodingThirdSpec.thirdCouplingStatement.{u})
    (hThird : CodingThirdSpec.firstThirdStatement.{u}) : selectedStatement.{u} :=
  selected_of_individual (individual_conditional hCouple hThird)


end

end OrdinaryV89.CodingIndividual

universe v8_closure_20b743ffc0525297_u0
theorem _root_.«OrdinaryV89».«CodingIndividual».«individual» : _root_.«OrdinaryV89».«CodingIndividualSpec».«individualStatement».{v8_closure_20b743ffc0525297_u0} :=
  @_root_.«OrdinaryV89».«CodingIndividual».«individual_conditional».{v8_closure_20b743ffc0525297_u0} (@_root_.«OrdinaryV89».«CodingThird».«thirdCoupling».{v8_closure_20b743ffc0525297_u0}) (@_root_.«OrdinaryV89».«CodingThird».«firstThird».{v8_closure_20b743ffc0525297_u0})
theorem _root_.«OrdinaryV89».«CodingIndividual».«selected» : _root_.«OrdinaryV89».«CodingIndividualSpec».«selectedStatement».{v8_closure_20b743ffc0525297_u0} :=
  @_root_.«OrdinaryV89».«CodingIndividual».«selected_conditional».{v8_closure_20b743ffc0525297_u0} (@_root_.«OrdinaryV89».«CodingThird».«thirdCoupling».{v8_closure_20b743ffc0525297_u0}) (@_root_.«OrdinaryV89».«CodingThird».«firstThird».{v8_closure_20b743ffc0525297_u0})
