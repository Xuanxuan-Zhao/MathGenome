import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.SupportModule
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.UnitCocycle
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.DilationErgodic
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
import Mathlib.Probability.Kernel.MeasurableIntegral

open MeasureTheory ProbabilityTheory Set Filter
open InnerProductSpace

namespace ArithmeticShiftLaws.SupportModule

noncomputable section

abbrev supportModule := @SupportModuleSpec.supportModule
abbrev supportProjection := @SupportModuleSpec.supportProjection
abbrev actionAlgebra := @SupportModuleSpec.actionAlgebra

private theorem supportModule_le_iff {B E : Type*} [CommRing B] [Algebra ℂ B]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [Module B E] [IsScalarTower ℂ B E] [MeasurableSpace E] [BorelSpace E]
    (ρ : Measure E) (S : Submodule B E) :
    supportModule B ρ ≤ S ↔ ∀ᵐ x ∂ρ, x ∈ S := by
  change Submodule.span B ρ.support ≤ S ↔ _
  rw [Submodule.span_le]
  have hρ : ∀ᵐ x ∂ρ, x ∈ ρ.support := Measure.support_mem_ae
  exact ⟨fun h => hρ.mono h,
    Measure.support_subset_of_isClosed (S.restrictScalars ℂ).closed_of_finiteDimensional⟩

theorem supportModulePushLaw : SupportModuleSpec.supportModulePushLawStatement := by
  intro B E _ _ _ _ _ _ _ _ _ ρ a
  have h (S : Submodule B E) :
      supportModule B (UnitCocycleSpec.pushLaw ρ a) ≤ S ↔ supportModule B ρ ≤ S := by
    rw [supportModule_le_iff, supportModule_le_iff, UnitCocycleSpec.pushLaw]
    have hs : MeasurableSet (S : Set E) :=
      (S.restrictScalars ℂ).closed_of_finiteDimensional.measurableSet
    refine (ae_map_iff (μ := ρ) (UnitCocycle.measurableAction a).aemeasurable hs).trans ?_
    apply Filter.eventually_congr
    filter_upwards [] with x
    exact ⟨fun hx => by simpa [smul_smul] using S.smul_mem (↑a⁻¹ : B) hx,
      S.smul_mem (↑a : B)⟩
  exact le_antisymm ((h _).mpr le_rfl) ((h _).mp le_rfl)

theorem supportModuleBot : SupportModuleSpec.supportModuleBotStatement := by
  intro B E _ _ _ _ _ _ _ _ _ ρ _ h
  have hz : (fun x : E => x) =ᵐ[ρ] fun _ => (0 : E) :=
    ((supportModule_le_iff ρ (⊥ : Submodule B E)).mp h.le).mono fun _ hx => hx
  calc
    ρ = Measure.map (fun x : E => x) ρ := (Measure.map_id (μ := ρ)).symm
    _ = Measure.map (fun _ => (0 : E)) ρ := Measure.map_congr hz
    _ = Measure.dirac 0 := by simp

section Covariance

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [FiniteDimensional ℂ H]

private def weightedRankOne (v : H) : H →L[ℂ] H :=
  (1 + ‖v‖ ^ 2)⁻¹ • rankOne ℂ v v

omit [FiniteDimensional ℂ H] in
private theorem continuous_rankOne_self : Continuous (fun v : H => rankOne ℂ v v) :=
  show Continuous (fun v : H => (ContinuousLinearMap.smulRightL ℂ H H (innerSL ℂ v)) v) from
    ((ContinuousLinearMap.smulRightL ℂ H H).continuous.comp (innerSL ℂ).continuous).clm_apply
      continuous_id

omit [FiniteDimensional ℂ H] in
private theorem continuous_weightedRankOne : Continuous (weightedRankOne (H := H)) := by
  unfold weightedRankOne
  exact ((continuous_const.add (continuous_norm.pow 2)).inv₀
    (fun v : H => ne_of_gt (by positivity : 0 < 1 + ‖v‖ ^ 2))).smul continuous_rankOne_self

private theorem integrable_weightedRankOne (e : E ≃L[ℂ] H) (ρ : ProbabilityMeasure E) :
    Integrable (fun x => weightedRankOne (e x)) (ρ : Measure E) := by
  apply Integrable.mono' (integrable_const (1 : ℝ))
    (continuous_weightedRankOne.comp e.continuous).aestronglyMeasurable
  filter_upwards with x
  change ‖(1 + ‖e x‖ ^ 2)⁻¹ • rankOne ℂ (e x) (e x)‖ ≤ 1
  rw [norm_smul, norm_rankOne, Real.norm_eq_abs, abs_of_nonneg (by positivity),
    ← pow_two, inv_mul_eq_div, div_le_one (by positivity)]
  linarith

theorem covarianceRange : SupportModuleSpec.covarianceRangeStatement := by
  intro E H _ _ _ _ _ _ _ e ρ
  let : FiniteDimensional ℂ E := e.symm.toLinearEquiv.finiteDimensional
  let μ := (ρ : Measure E)
  let F := fun x => weightedRankOne (e x)
  let T := ∫ x, F x ∂μ
  let W := Submodule.span ℂ (e '' μ.support)
  change T.range = W
  have hF : Integrable F μ := integrable_weightedRankOne e ρ
  have hT (v : H) : T v = ∫ x, F x v ∂μ :=
    ((ContinuousLinearMap.apply ℂ H v).integral_comp_comm hF).symm
  have hle : T.range ≤ W := by
    rintro _ ⟨v, rfl⟩
    change T v ∈ W
    rw [hT]
    refine (W.restrictScalars ℝ).convex.integral_mem W.closed_of_finiteDimensional ?_
      ((ContinuousLinearMap.apply ℂ H v).integrable_comp hF)
    filter_upwards [Measure.support_mem_ae (μ := μ)] with x hx
    change (1 + ‖e x‖ ^ 2)⁻¹ • rankOne ℂ (e x) (e x) v ∈ W
    rw [rankOne_apply]
    exact (W.restrictScalars ℝ).smul_mem _ (W.smul_mem _ (Submodule.subset_span ⟨x, hx, rfl⟩))
  refine le_antisymm hle ?_
  rw [← T.range.orthogonal_orthogonal]
  apply ((Submodule.orthogonal_gc ℂ H) W T.rangeᗮ).mp
  intro v hv
  rw [Submodule.mem_orthogonal']
  intro w hw
  have hv' := (Submodule.mem_orthogonal' T.range v).mp hv _ ⟨v, rfl⟩
  let L : H →L[ℝ] ℝ := Complex.reCLM.comp ((innerSL ℂ v).restrictScalars ℝ)
  have hL (x : E) : L (F x v) = (1 + ‖e x‖ ^ 2)⁻¹ * ‖inner ℂ (e x) v‖ ^ 2 := by
    change L ((1 + ‖e x‖ ^ 2)⁻¹ • (inner ℂ (e x) v • e x)) = _
    rw [map_smul]
    change _ * (inner ℂ v (inner ℂ (e x) v • e x)).re = _
    rw [inner_smul_right, ← inner_conj_symm v (e x), Complex.mul_conj,
      Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  have hFv : Integrable (fun x => F x v) μ :=
    (ContinuousLinearMap.apply ℂ H v).integrable_comp hF
  have hLi : Integrable (fun x => L (F x v)) μ := L.integrable_comp hFv
  have hzero : ∫ x, L (F x v) ∂μ = 0 := by
    calc
      _ = L (∫ x, F x v ∂μ) := L.integral_comp_comm hFv
      _ = 0 := by
        rw [← hT]
        change (inner ℂ v (T v)).re = 0
        change inner ℂ v (T v) = 0 at hv'
        rw [hv', Complex.zero_re]
  have hae := (integral_eq_zero_iff_of_nonneg
    (fun x => by rw [hL]; positivity) hLi).mp hzero
  have hs : μ.support ⊆ {x | inner ℂ (e x) v = 0} := by
    apply Measure.support_subset_of_isClosed
      (isClosed_eq (e.continuous.inner continuous_const) continuous_const)
    filter_upwards [hae] with x hx
    change L (F x v) = 0 at hx
    rw [hL, mul_eq_zero, inv_eq_zero, pow_eq_zero_iff (by decide : 2 ≠ 0), norm_eq_zero] at hx
    exact hx.resolve_left (ne_of_gt (by positivity))
  have hw' : w ∈ LinearMap.ker (innerSL ℂ v).toLinearMap := by
    apply (Submodule.span_le.mpr ?_) hw
    rintro _ ⟨x, hx, rfl⟩
    change inner ℂ v (e x) = 0
    exact inner_eq_zero_symm.mp (hs hx)
  exact LinearMap.mem_ker.mp hw'

end Covariance

section Projection

open scoped InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]

private theorem measurable_singletonProjection :
    Measurable[borel H, borel (H →L[ℂ] H)]
      (fun v : H => (ℂ ∙ v).starProjection) := by
  borelize H
  borelize (H →L[ℂ] H)
  have he (v : H) :
      (ℂ ∙ v).starProjection = ((‖v‖ ^ 2 : ℝ) : ℂ)⁻¹ • rankOne ℂ v v := by
    ext w
    simp [Submodule.starProjection_singleton, div_eq_inv_mul, smul_smul]
  simp only [he]
  exact ((Complex.continuous_ofReal.comp (continuous_norm.pow 2)).measurable.inv).smul
    continuous_rankOne_self.measurable

private theorem measurable_spanProjection {X ι : Type*} [MeasurableSpace X]
    [Fintype ι] [LinearOrder ι] [LocallyFiniteOrderBot ι]
    [MeasurableSpace H] [BorelSpace H] [MeasurableSpace (H →L[ℂ] H)]
    [BorelSpace (H →L[ℂ] H)] (v : X → ι → H) (hv : ∀ j, Measurable (fun x => v x j)) :
    Measurable (fun x => (Submodule.span ℂ (Set.range (v x))).starProjection) := by
  classical
  let g (x : X) := gramSchmidt ℂ (v x)
  have hm (w : X → H) (hw : Measurable w) :
      Measurable (fun x => (ℂ ∙ w x).starProjection) := by
    rw [‹BorelSpace H›.measurable_eq] at hw
    rw [‹BorelSpace (H →L[ℂ] H)›.measurable_eq]
    exact measurable_singletonProjection.comp hw
  have happly {P : X → H →L[ℂ] H} {w : X → H}
      (hP : Measurable P) (hw : Measurable w) : Measurable (fun x => P x (w x)) :=
    (continuous_fst.clm_apply continuous_snd).measurable.comp (hP.prodMk hw)
  have hg (j : ι) : Measurable (fun x => g x j) := by
    refine (wellFounded_lt (α := ι)).induction
      (C := fun j => Measurable (fun x => g x j)) j ?_
    intro j ih
    simp only [g, gramSchmidt_def _ _ j]
    exact (hv j).sub (Finset.measurable_sum _ fun i hi =>
      happly (hm _ (ih i (Finset.mem_Iio.mp hi))) (hv j))
  have hproj (x : X) : (Submodule.span ℂ (Set.range (v x))).starProjection =
      ∑ j, (ℂ ∙ g x j).starProjection := by
    rw [← span_gramSchmidt]
    let V (j : ι) : Submodule ℂ H := ℂ ∙ g x j
    rw [Submodule.span_range_eq_iSup]
    change (iSup V).starProjection = ∑ j, (V j).starProjection
    have hV : OrthogonalFamily ℂ (fun j => V j) (fun j => (V j).subtypeₗᵢ) := by
      intro i j hij a b
      obtain ⟨s, hs⟩ := Submodule.mem_span_singleton.mp a.property
      obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp b.property
      change inner ℂ (a : H) (b : H) = 0
      rw [← hs, ← ht, inner_smul_left, inner_smul_right, gramSchmidt_orthogonal ℂ (v x) hij]
      simp
    ext y
    rw [_root_.sum_apply]
    have hsum := hV.sum_projection_of_mem_iSup _ ((iSup V).starProjection_apply_mem y)
    rw [← hsum]
    apply Finset.sum_congr rfl
    intro j _
    have hz : y - (iSup V).starProjection y ∈ (V j)ᗮ :=
      Submodule.orthogonal_le (le_iSup V j) ((iSup V).sub_starProjection_mem_orthogonal y)
    have he : (V j).starProjection (y - (iSup V).starProjection y) = 0 := by
      rw [Submodule.starProjection_apply, Submodule.orthogonalProjectionOnto_apply_of_mem_orthogonal hz]
      rfl
    rw [map_sub, sub_eq_zero] at he
    exact he.symm
  simp only [hproj]
  exact Finset.measurable_sum _ fun j _ => hm _ (hg j)

end Projection

section Generation

variable {B E : Type*} [CommRing B] [Algebra ℂ B] [AddCommGroup E]
  [Module B E] [Module ℂ E] [IsScalarTower ℂ B E]

/-- Applying a basis of the algebra to a spanning family generates the whole module. -/
private theorem span_basis_smul {ι κ : Type*} [Fintype ι]
    (b : Module.Basis ι ℂ B) (v : κ → E) :
    Submodule.span ℂ (range fun i : ι × κ => b i.1 • v i.2) =
      (Submodule.span B (range v)).restrictScalars ℂ := by
  classical
  let W := Submodule.span ℂ (range fun i : ι × κ => b i.1 • v i.2)
  have hm (a : B) (j : κ) : a • v j ∈ W := by
    rw [← b.sum_repr a, Finset.sum_smul]
    exact W.sum_mem fun i _ => by
      rw [smul_assoc]
      exact W.smul_mem _ (Submodule.subset_span ⟨(i, j), rfl⟩)
  have hW (a : B) {x : E} (hx : x ∈ W) : a • x ∈ W :=
    Submodule.span_induction
      (fun _ ⟨⟨i, j⟩, h⟩ => by rw [← h, smul_smul]; exact hm (a * b i) j)
      (by simp) (fun _ _ _ _ hu hv => by simpa [smul_add] using W.add_mem hu hv)
      (fun c y _ hy => by simpa [smul_comm a c y] using W.smul_mem c hy) hx
  let N : Submodule B E :=
    { carrier := W
      zero_mem' := W.zero_mem
      add_mem' := W.add_mem
      smul_mem' := fun a _ hx => hW a hx }
  have hN : Submodule.span B (range v) ≤ N := Submodule.span_le.mpr (by
    rintro _ ⟨j, rfl⟩
    change v j ∈ W
    simpa using hm 1 j)
  refine le_antisymm (Submodule.span_le.mpr ?_) (fun _ hx => hN hx)
  rintro _ ⟨⟨i, j⟩, rfl⟩
  exact (Submodule.span B (range v)).smul_mem _ (Submodule.subset_span ⟨j, rfl⟩)

end Generation

theorem measurableSupportProjection : SupportModuleSpec.measurableSupportProjectionStatement := by
  classical
  intro B E H _ _ _ _ _ _ _ _ _ _ _ _ _ _ e
  let : FiniteDimensional ℂ E := e.symm.toLinearEquiv.finiteDimensional
  borelize H
  let κ : Kernel (ProbabilityMeasure E) E := ⟨fun ρ => (ρ : Measure E), measurable_subtype_coe⟩
  let T (ρ : ProbabilityMeasure E) := ∫ x, weightedRankOne (e x) ∂(ρ : Measure E)
  have hT : Measurable T :=
    ((continuous_weightedRankOne.comp e.continuous).stronglyMeasurable.integral_kernel
      (κ := κ)).measurable
  let b := Module.finBasis ℂ B
  let h := Module.finBasis ℂ H
  let I := Fin (Module.finrank ℂ B) × Fin (Module.finrank ℂ H)
  let iEquiv : I ≃ Fin (Fintype.card I) := Fintype.equivFin I
  let v (ρ : ProbabilityMeasure E) (j : Fin (Module.finrank ℂ H)) :=
    e.symm (T ρ (h j))
  let f (ρ : ProbabilityMeasure E) (k : Fin (Fintype.card I)) :=
    e (b (iEquiv.symm k).1 • v ρ (iEquiv.symm k).2)
  have hf (k : Fin (Fintype.card I)) : Measurable (fun ρ => f ρ k) := by
    let i := iEquiv.symm k
    refine e.continuous.measurable.comp ?_
    refine ((Algebra.lsmul ℂ ℂ E (b i.1)).continuous_of_finiteDimensional.measurable).comp ?_
    exact e.symm.continuous.measurable.comp ((ContinuousLinearMap.apply ℂ H (h i.2)).continuous.measurable.comp hT)
  have hspan (ρ : ProbabilityMeasure E) :
      Submodule.span ℂ (range (v ρ)) = Submodule.span ℂ (ρ : Measure E).support := by
    let L := e.symm.toLinearEquiv.toLinearMap ∘ₗ (T ρ).toLinearMap
    change Submodule.span ℂ (range (L ∘ h)) = _
    rw [Set.range_comp, ← Submodule.map_span, h.span_eq, Submodule.map_top,
      LinearMap.range_comp]
    have hcov : (T ρ).range = Submodule.span ℂ (e '' (ρ : Measure E).support) :=
      covarianceRange e ρ
    rw [hcov, Submodule.map_span, Set.image_image]
    congr 1
    simp
  have he (ρ : ProbabilityMeasure E) :
      Submodule.span ℂ (range (f ρ)) =
        ((supportModule B (ρ : Measure E)).restrictScalars ℂ).map e.toLinearEquiv.toLinearMap := by
    have hr : range (f ρ) = e '' range (fun i : I => b i.1 • v ρ i.2) := by
      rw [← Set.range_comp, ← iEquiv.symm.surjective.range_comp]
      rfl
    rw [hr]
    change Submodule.span ℂ (e.toLinearEquiv.toLinearMap '' _) = _
    rw [← Submodule.map_span, span_basis_smul]
    apply congrArg (fun S : Submodule B E => (S.restrictScalars ℂ).map e.toLinearEquiv.toLinearMap)
    change Submodule.span B (range (v ρ)) = Submodule.span B (ρ : Measure E).support
    apply le_antisymm
    · have hv : range (v ρ) ⊆ Submodule.span ℂ (ρ : Measure E).support := by
        rw [← hspan]
        exact Submodule.subset_span
      exact Submodule.span_le.mpr (fun _ hx =>
        Submodule.span_le_restrictScalars ℂ B _ (hv hx))
    · have hs : (ρ : Measure E).support ⊆ Submodule.span ℂ (range (v ρ)) := by
        rw [hspan]
        exact Submodule.subset_span
      exact Submodule.span_le.mpr (fun _ hx =>
        Submodule.span_le_restrictScalars ℂ B _ (hs hx))
  have hp (ρ : ProbabilityMeasure E) :
      (Submodule.span ℂ (range (f ρ))).starProjection = supportProjection (B := B) e ρ := by
    exact congrArg (fun S : Submodule ℂ H => S.starProjection) (he ρ)
  have hmeas := measurable_spanProjection f hf
  simpa only [hp] using hmeas

set_option maxHeartbeats 400000 in
theorem fixedSupportModule : SupportModuleSpec.fixedSupportModuleStatement := by
  classical
  intro B E _ _ _ _ _ _ _ _ _ _ A ρ _ hρ
  let n := Module.finrank ℂ E
  let H := EuclideanSpace ℂ (Fin n)
  let e : E ≃L[ℂ] H := (Module.finBasis ℂ E).equivFunL.trans (EuclideanSpace.equiv _ _).symm
  let b := Module.finBasis ℂ H
  borelize (H →L[ℂ] H)
  let P (x : PartialDilationsSpec.Space) : H →L[ℂ] H :=
    supportProjection (B := B) e (ρ x)
  let F (x : PartialDilationsSpec.Space) : Fin (Module.finrank ℂ H) → Fin n → ℂ :=
    fun i j => P x (b i) j
  have hP : Measurable P := by
    let Q (x : PartialDilationsSpec.Space) : ProbabilityMeasure E :=
      ⟨ρ x, inferInstance⟩
    have hQ : Measurable Q := ρ.measurable.subtype_mk
    change Measurable ((fun q : ProbabilityMeasure E => supportProjection (B := B) e q) ∘ Q)
    exact (measurableSupportProjection (B := B) (E := E) (H := H) e).comp hQ
  have hF : Measurable F := by
    refine Measurable.of_eval fun i => Measurable.of_eval fun j => ?_
    exact ((PiLp.continuous_apply 2 _ j).comp (ContinuousLinearMap.apply ℂ H (b i)).continuous).measurable.comp hP
  have hI (c d : ℕ) [NeZero c] [NeZero d] (hc : c.Coprime d) :
      F =ᵐ[PartialDilationsSpec.ambientMeasure.restrict (PartialDilationsSpec.domain c d 1)]
        F ∘ PartialDilationsSpec.dilation c d := by
    filter_upwards [hρ c d hc] with x hx
    have hS : supportModule B (ρ (PartialDilationsSpec.dilation c d x)) =
        supportModule B (ρ x) := by
      rw [hx]
      exact supportModulePushLaw (ρ x) (UnitCocycleSpec.rescalingMultiplier A c d x.1)
    exact (congrArg (fun S : Submodule B E => fun i j =>
      ((S.restrictScalars ℂ).map e.toLinearEquiv.toLinearMap).starProjection (b i) j) hS).symm
  let μ := PartialDilationsSpec.ambientMeasure.restrict (univ ×ˢ Ioo (0 : ℝ) 1)
  have hμ : IsProbabilityMeasure μ := by
    constructor
    change (PartialDilationsSpec.ambientMeasure.restrict (univ ×ˢ Ioo (0 : ℝ) 1)) univ = 1
    rw [Measure.restrict_apply_univ, PartialDilationsSpec.ambientMeasure,
      Measure.prod_prod, measure_univ, Real.volume_Ioo, sub_zero, ENNReal.ofReal_one, one_mul]
  let : NeBot (ae μ) := ae_neBot.mpr (IsProbabilityMeasure.ne_zero μ)
  obtain ⟨G, hG⟩ := DilationErgodic.standardBorelErgodicity 1 one_pos F hF hI
  change F =ᵐ[μ] fun _ => G at hG
  obtain ⟨x₀, hx₀⟩ := hG.exists
  refine ⟨supportModule B (ρ x₀), ?_⟩
  filter_upwards [hG] with x hx
  have he : P x = P x₀ :=
    ContinuousLinearMap.coe_injective <| b.ext fun i =>
      PiLp.ext fun j => congrFun (congrFun (hx.trans hx₀.symm) i) j
  have hm := congrArg (fun L : H →L[ℂ] H => L.range) he
  change (((supportModule B (ρ x)).restrictScalars ℂ).map e.toLinearEquiv.toLinearMap).starProjection.range =
      (((supportModule B (ρ x₀)).restrictScalars ℂ).map e.toLinearEquiv.toLinearMap).starProjection.range at hm
  simp only [Submodule.range_starProjection] at hm
  exact SetLike.coe_injective <| congrArg (fun S : Submodule ℂ E => (S : Set E))
    (Submodule.map_injective_of_injective e.injective hm)

end

end ArithmeticShiftLaws.SupportModule
