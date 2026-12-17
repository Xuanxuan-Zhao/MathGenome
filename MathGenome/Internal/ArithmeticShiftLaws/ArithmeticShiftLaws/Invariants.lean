import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.Invariants
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.BlockProjection
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.BackgroundProjection
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.ModelSampling
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.ErgodicComponents
import Mathlib.MeasureTheory.Constructions.Projective
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
import Mathlib.Algebra.MvPolynomial.Eval
import Batteries.Tactic.OpenPrivate

open Filter Function MeasureTheory MeasurableSpace ProbabilityTheory Set ShiftLimits.ProcessSpec
open ComplexShiftLimits.EntropySpec
open ComplexShiftLimits.ErgodicComponents.Specs (GeneratesInvariant)
open OrdinaryV89.ApDisintegration.Specs (Disintegrates)
open scoped ENNReal NNReal Topology

namespace ArithmeticShiftLaws.Invariants

open InvariantsSpec (JointSpace Data jointShift jointData jointField)
open InvariantDataSpec (invariantField invariantDataField invariantData)
open private continuous_backgroundShift from MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.BackgroundProjection
open private invariant_background_event law_condExp bounded_integrable from
  MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.BlockProjection
open private circlePolish from MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.TaylorPaths

noncomputable section

variable {I E : Type*} [Countable I] [MeasurableSpace E]

private def expandJoint (x : JointSpace I E) : Path (BackgroundSpec.Site I × E) :=
  fun i => (BackgroundSpec.expandBackground x.1 i, x.2 i)

private def contractJoint (x : Path (BackgroundSpec.Site I × E)) : JointSpace I E :=
  (((x 0).1.1, (x 0).1.2.1, fun i => (x i).1.2.2), fun i => (x i).2)

omit [Countable I] in
private theorem measurable_expandJoint : Measurable (expandJoint (I := I) (E := E)) :=
  Measurable.of_eval fun i =>
    (((measurable_pi_apply i).comp measurableExpandBackground).comp measurable_fst).prodMk
      ((measurable_pi_apply i).comp measurable_snd)

omit [Countable I] in
private theorem measurable_contractJoint : Measurable (contractJoint (I := I) (E := E)) :=
  (((measurable_pi_apply (0 : ℤ)).fst.fst).prodMk
    (((measurable_pi_apply (0 : ℤ)).fst.snd.fst).prodMk
      (Measurable.of_eval fun i => (measurable_pi_apply i).fst.snd.snd))).prodMk
    (Measurable.of_eval fun i => (measurable_pi_apply i).snd)

omit [Countable I] [MeasurableSpace E] in
private theorem contract_expand (x : JointSpace I E) : contractJoint (expandJoint x) = x := by
  rcases x with ⟨⟨z, u, t⟩, y⟩
  change ((ResidueSpecs.translateValue 0 z, u, t), y) = ((z, u, t), y)
  simp [ResidueSpecs.translateValue, ResidueSpecs.diagonalValue]

omit [Countable I] [MeasurableSpace E] in
private theorem expand_shift :
    Semiconj (expandJoint (I := I) (E := E)) jointShift shift := by
  intro x
  funext i
  exact Prod.ext (congrFun (expandBackgroundShift x.1) i) rfl

private theorem joint_preserving [StandardBorelSpace E]
    (μ : BackgroundSpec.Law I) (k : BackgroundSpec.Site I → ProbabilityMeasure E)
    (joint : ModelSpec.JointLaw I E) (h : ModelSpec.isModelJoint μ k joint) :
    MeasurePreserving jointShift joint.toMeasure joint.toMeasure :=
  ⟨continuous_backgroundShift.measurable.prodMap ShiftLimits.measurable_shift,
    congrArg ProbabilityMeasure.toMeasure (ModelSampling.stationarity μ k joint h).1⟩

private theorem completed_invariants_inter {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {S : Ω → Ω} (hS : MeasurePreserving S P P) :
    completedField P (invariantField P S) ⊓ inferInstance = invariantField P S := by
  apply le_antisymm
  · rintro s ⟨⟨t, ht, hst⟩, hs⟩
    exact ⟨hs, (hS.quasiMeasurePreserving.ae_eq_comp hst).trans (ht.2.trans hst.symm)⟩
  · exact le_inf le_eventuallyMeasurableSpace ComplexShiftLimits.MeanProjection.invariantField_le

omit [Countable I] in
private theorem measurable_jointData (μ : BackgroundSpec.Law I) :
    Measurable (jointData (E := E) μ) :=
  (measurableInvariantData _).comp measurable_fst

private theorem ae_jointData_shift (μ : BackgroundSpec.Law I) (joint : ModelSpec.JointLaw I E)
    (h : joint.map Prod.fst = μ) :
    jointData (E := E) μ ∘ jointShift =ᵐ[joint.toMeasure] jointData μ := by
  have hp : MeasurePreserving Prod.fst joint.toMeasure μ.toMeasure :=
    ⟨measurable_fst, congrArg ProbabilityMeasure.toMeasure h⟩
  exact hp.quasiMeasurePreserving.ae_eq_comp (aeInvariantDataShift μ.toMeasure)

theorem jointInvariantInformation : InvariantsSpec.jointInvariantInformation := by
  intro I E _ _ _ μ k joint h P
  let Q := ModelSpec.expandedJointLaw joint
  let ν := firstProcessMarginal Q
  let K (x : Path (BackgroundSpec.Site I × E)) : Path (ProbabilityMeasure E) := fun i => k (x i).1
  have hF : MeasurePreserving expandJoint P Q.toMeasure := ⟨measurable_expandJoint, rfl⟩
  have hν : ν = BackgroundSpec.expandedBackgroundLaw μ :=
    (expandedJointMarginals joint).1.trans
      (congrArg BackgroundSpec.expandedBackgroundLaw h.2.2.1)
  have hA : MeasurePreserving BackgroundSpec.expandBackground μ.toMeasure ν.toMeasure :=
    ⟨measurableExpandBackground, (congrArg ProbabilityMeasure.toMeasure hν).symm⟩
  have hprod : BlockProjection.Specs.ProductSampling Q K := by
    have hr := ModelSampling.recovery μ k joint h
    exact ⟨hr.1, hr.2.2.2.2⟩
  have hp : MeasurePreserving Prod.fst P μ.toMeasure :=
    ⟨measurable_fst, congrArg ProbabilityMeasure.toMeasure h.2.2.1⟩
  have hJ := ArithmeticShiftLaws.backgroundInvariantField μ h.1
  have hv := ae_jointData_shift μ joint h.2.2.1
  apply le_antisymm
  · rintro s ⟨t, ⟨ht, htS⟩, hst⟩
    let a := contractJoint ⁻¹' t
    have ha : MeasurableSet a := ht.preimage measurable_contractJoint
    have heq : expandJoint ⁻¹' a = t := by ext x; simp [a, contract_expand]
    have haS : shift ⁻¹' a =ᵐ[Q.toMeasure] a := by
      rw [← hF.map_eq]
      change ∀ᵐ x ∂P.map expandJoint, (x ∈ shift ⁻¹' a) = (x ∈ a)
      rw [ae_map_iff hF.measurable.aemeasurable]
      · filter_upwards [htS] with x hx
        change (shift (expandJoint x) ∈ a) = (expandJoint x ∈ a)
        rw [← expand_shift x]
        change (jointShift x ∈ expandJoint ⁻¹' a) = (x ∈ expandJoint ⁻¹' a)
        rwa [heq]
      · simp only [eq_iff_iff]
        exact measurableSet_setOfPred.mpr
          ((ha.preimage ShiftLimits.measurable_shift).mem.iff ha.mem)
    obtain ⟨r, hr, hrS, har⟩ := invariant_background_event Q K hprod ha haS
    have har' : t =ᵐ[P] Prod.fst ⁻¹' (BackgroundSpec.expandBackground ⁻¹' r) := by
      rw [← heq]
      exact hF.quasiMeasurePreserving.ae_eq_comp har
    have hr' : MeasurableSet[invariantField μ.toMeasure BackgroundSpec.backgroundShift]
        (BackgroundSpec.expandBackground ⁻¹' r) :=
      ⟨hr.preimage measurableExpandBackground, by
        filter_upwards [hA.quasiMeasurePreserving.ae_eq_comp hrS] with x hx
        change (BackgroundSpec.expandBackground (BackgroundSpec.backgroundShift x) ∈ r) =
          (BackgroundSpec.expandBackground x ∈ r)
        rw [expandBackgroundShift]
        exact hx⟩
    have hdata : MeasurableSet[invariantDataField μ.toMeasure]
        (BackgroundSpec.expandBackground ⁻¹' r) := by
      rw [show invariantDataField μ.toMeasure = completedField μ.toMeasure
        (invariantField μ.toMeasure BackgroundSpec.backgroundShift) from hJ.symm]
      exact ⟨_, hr', EventuallyEq.rfl⟩
    obtain ⟨w, ⟨c, hc, rfl⟩, hrw⟩ := hdata
    exact ⟨jointData μ ⁻¹' c, ⟨c, hc, rfl⟩,
      hst.trans (har'.trans (hp.quasiMeasurePreserving.ae_eq_comp hrw))⟩
  · rintro s ⟨t, ⟨c, hc, rfl⟩, hst⟩
    refine ⟨jointData μ ⁻¹' c, ⟨measurable_jointData μ hc, ?_⟩, hst⟩
    exact hv.mono fun x hx => congrArg (fun y => y ∈ c) hx

theorem backgroundProjectionRule.{u} : InvariantsSpec.backgroundProjectionRule.{u} :=
  ArithmeticShiftLaws.backgroundConditionalExpectation.{u}

private theorem jointInvariantField [StandardBorelSpace E]
    (μ : BackgroundSpec.Law I) (k : BackgroundSpec.Site I → ProbabilityMeasure E)
    (joint : ModelSpec.JointLaw I E) (h : ModelSpec.isModelJoint μ k joint) :
    jointField μ joint.toMeasure ⊓ inferInstance = invariantField joint.toMeasure jointShift := by
  rw [← jointInvariantInformation μ k joint h, completed_invariants_inter (joint_preserving μ k joint h)]

theorem decomposition : InvariantsSpec.decomposition := by
  intro I E _ _ _ μ k joint h P v ρ X
  let : PolishSpace Circle := circlePolish
  let : Countable (InvariantDataSpec.InvariantMonomial μ.toMeasure) :=
    inferInstanceAs (Countable (InvariantMonomial μ.toMeasure))
  let : StandardBorelSpace (BackgroundSpec.Point I) := inferInstance
  let : StandardBorelSpace (Data μ) := inferInstance
  have hv : Measurable v := measurable_jointData μ
  have hvI : Measurable[invariantField P jointShift] v := by
    intro s hs
    refine ⟨hv hs, ?_⟩
    exact (ae_jointData_shift μ joint h.2.2.1).mono fun x hx => congrArg (fun y => y ∈ s) hx
  have hg : GeneratesInvariant P jointShift v := by
    refine ⟨hvI.mono le_eventuallyMeasurableSpace le_rfl, ?_⟩
    intro s hs
    have hJ : MeasurableSet[jointField μ P] s := by
      rw [← jointInvariantInformation μ k joint h]
      exact ⟨s, hs, EventuallyEq.rfl⟩
    obtain ⟨_, ⟨t, ht, rfl⟩, hst⟩ := hJ
    exact ⟨t, ht, hst⟩
  obtain ⟨C, hC, hdis, hE⟩ :=
    ComplexShiftLimits.ErgodicComponents.decompositionGiven P jointShift
      (joint_preserving μ k joint h) v hg
  let : IsMarkovKernel C := hC
  have hX : Measurable X := measurable_snd
  have hOut : Disintegrates P v X (C.map X) := by
    unfold Disintegrates at hdis ⊢
    rw [Measure.compProd_map hX, hdis,
      AEMeasurable.map_map_of_aemeasurable
        (measurable_id.prodMap hX).aemeasurable (hv.aemeasurable.prodMk measurable_id.aemeasurable)]
    rfl
  refine ⟨C, hC, hg, hdis, hE,
    ComplexShiftLimits.ConditionalLaws.fibreConcentration P v C hv hdis, hOut, ?_, ?_⟩
  · filter_upwards [hE] with d hd
    exact MeasurePreserving.ergodic_of_ergodic_semiconj
      ⟨hX, (Kernel.map_apply C hX d).symm⟩ hd ShiftLimits.measurable_shift (fun _ => rfl)
  · have e := congrArg Measure.snd hOut
    rw [Measure.snd_compProd, Measure.snd_map_prodMk₀ hv.aemeasurable hX.aemeasurable] at e
    exact e

private theorem projection_cylinder [StandardBorelSpace E]
    (μ : BackgroundSpec.Law I) (k : BackgroundSpec.Site I → ProbabilityMeasure E)
    (joint : ModelSpec.JointLaw I E) (h : ModelSpec.isModelJoint μ k joint)
    (J : Finset ℤ) (f : ℤ → E → ℂ) (hf : ∀ i ∈ J, Measurable (f i))
    (hb : ∀ i ∈ J, ∃ C : ℝ, ∀ y, ‖f i y‖ ≤ C) :
    let P := joint.toMeasure
    let H := invariantField P jointShift
    P[InvariantsSpec.cylinder J f ∘ Prod.snd | H] =ᵐ[P]
      P[InvariantsSpec.kernelCylinder k J f | H] := by
  classical
  intro P H
  let B := MeasurableSpace.comap (Prod.fst : JointSpace I E → BackgroundSpec.Point I) inferInstance
  let : MeasurableSpace (JointSpace I E) := Prod.instMeasurableSpace
  have hB : B ≤ (inferInstance : MeasurableSpace (JointSpace I E)) :=
    (measurable_fst : Measurable (Prod.fst : JointSpace I E → BackgroundSpec.Point I)).comap_le
  let F := InvariantsSpec.cylinder J f ∘ (Prod.snd : JointSpace I E → Path E)
  let G := InvariantsSpec.kernelCylinder k J f
  let g : (J → E) → ℂ := fun y => ∏ i : J, f i (y i)
  let Y : JointSpace I E → J → E := fun x i => x.2 i
  have hY : Measurable Y := Measurable.of_eval fun i => (measurable_pi_apply (i : ℤ)).comp measurable_snd
  have hg : Measurable g :=
    Finset.measurable_prod _ fun i _ => (hf i i.prop).comp (measurable_pi_apply i)
  choose C hC using hb
  have hbound (y : J → E) : ‖g y‖ ≤ ∏ i : J, max 0 (C i i.prop) := by
    rw [show g y = ∏ i : J, f i (y i) from rfl, norm_prod]
    exact Finset.prod_le_prod₀ (fun i _ => norm_nonneg _) (fun i _ =>
      (hC i i.prop (y i)).trans (le_max_right _ _))
  have hFg : F = g ∘ Y := funext fun x => (Finset.prod_attach J (fun i => f i (x.2 i))).symm
  have hFi : Integrable F P := hFg.symm ▸ (bounded_integrable (hg.comp hY) (fun x => hbound (Y x)))
  have hBG : P[F | B] =ᵐ[P] G := by
    rw [hFg]
    refine (law_condExp hB hY (h.2.2.2 J) g hg _ hbound).trans ?_
    apply Eventually.of_forall
    intro x
    change (∫ y, g y ∂Measure.pi (fun i : J => (ModelSpec.siteLaws k x.1 i).toMeasure)) = G x
    rw [show g = (fun y => ∏ i : J, f i (y i)) from rfl, integral_fintype_prod_eq_prod]
    exact Finset.prod_attach J (fun i => ∫ y, f i y ∂(ModelSpec.siteLaws k x.1 i).toMeasure)
  let : MeasurableSpace (JointSpace I E) := Prod.instMeasurableSpace
  have hH : H ≤ (inferInstance : MeasurableSpace (JointSpace I E)) :=
    show invariantField P (jointShift (I := I) (E := E)) ≤ Prod.instMeasurableSpace from
      ComplexShiftLimits.MeanProjection.invariantField_le
  have hGi : Integrable G P := integrable_condExp.congr hBG
  change P[F | H] =ᵐ[P] P[G | H]
  symm
  refine ae_eq_condExp_of_forall_setIntegral_eq hH hFi
    (fun _ _ _ => integrable_condExp.integrableOn) ?_
    stronglyMeasurable_condExp.aestronglyMeasurable
  intro s hs _
  rw [setIntegral_condExp hH hGi hs]
  have hsJ : MeasurableSet[jointField μ P] s := by
    rw [← jointInvariantInformation μ k joint h]
    exact ⟨s, hs, EventuallyEq.rfl⟩
  obtain ⟨t, ⟨a, ha, rfl⟩, hst⟩ := hsJ
  have htB : MeasurableSet[B] (jointData μ ⁻¹' a) :=
    ⟨_ , measurableInvariantData μ.toMeasure ha, rfl⟩
  calc
    (∫ x in s, G x ∂P) = ∫ x in jointData μ ⁻¹' a, G x ∂P := setIntegral_congr_set hst
    _ = ∫ x in jointData μ ⁻¹' a, P[F | B] x ∂P :=
      integral_congr_ae (ae_restrict_of_ae hBG.symm)
    _ = ∫ x in jointData μ ⁻¹' a, F x ∂P := setIntegral_condExp hB hFi htB
    _ = ∫ x in s, F x ∂P := setIntegral_congr_set hst.symm

theorem cylinderProjection : InvariantsSpec.cylinderProjection := by
  intro I E _ _ _ μ k joint h J f hf hb P
  rw [jointInvariantField μ k joint h]
  exact projection_cylinder μ k joint h J f hf hb

private theorem condExp_invariantData [StandardBorelSpace E]
    (μ : BackgroundSpec.Law I) (k : BackgroundSpec.Site I → ProbabilityMeasure E)
    (joint : ModelSpec.JointLaw I E) (h : ModelSpec.isModelJoint μ k joint)
    (F : JointSpace I E → ℂ) (hF : Integrable F joint.toMeasure) :
    let P := joint.toMeasure
    P[F | MeasurableSpace.comap (jointData μ) inferInstance] =ᵐ[P]
      P[F | invariantField P jointShift] := by
  intro P
  let H := invariantField P jointShift
  let m := MeasurableSpace.comap (jointData (E := E) μ) inferInstance
  let : MeasurableSpace (JointSpace I E) := Prod.instMeasurableSpace
  have hH : H ≤ (inferInstance : MeasurableSpace (JointSpace I E)) :=
    show invariantField P (jointShift (I := I) (E := E)) ≤ Prod.instMeasurableSpace from
      ComplexShiftLimits.MeanProjection.invariantField_le
  have hJ := jointInvariantInformation μ k joint h
  have hmH : m ≤ H := by
    change m ≤ invariantField joint.toMeasure jointShift
    rw [← jointInvariantField μ k joint h]
    exact le_inf le_eventuallyMeasurableSpace (measurable_jointData μ).comap_le
  refine ae_eq_condExp_of_forall_setIntegral_eq hH hF
    (fun _ _ _ => integrable_condExp.integrableOn) ?_
    (stronglyMeasurable_condExp.mono hmH).aestronglyMeasurable
  intro s hs _
  have hs' : MeasurableSet[jointField μ P] s := hJ ▸
    (show MeasurableSet[completedField P H] s from ⟨s, hs, EventuallyEq.rfl⟩)
  obtain ⟨t, ht, hst⟩ := hs'
  rw [setIntegral_congr_set hst, setIntegral_condExp (hmH.trans hH) hF ht,
    setIntegral_congr_set hst.symm]

private theorem ergodic_constant_test [StandardBorelSpace E]
    (μ : BackgroundSpec.Law I) (k : BackgroundSpec.Site I → ProbabilityMeasure E)
    (joint : ModelSpec.JointLaw I E) (h : ModelSpec.isModelJoint μ k joint)
    (hE : Ergodic shift (ModelSpec.observationLaw joint).toMeasure)
    (J : Finset ℤ) (f : ℤ → E → ℂ) (hf : ∀ i ∈ J, Measurable (f i))
    (hb : ∀ i ∈ J, ∃ C : ℝ, ∀ y, ‖f i y‖ ≤ C) :
    InvariantsSpec.ConstantKernelProjection μ k joint J f := by
  classical
  let g := InvariantsSpec.cylinder J f
  have hg : Measurable g :=
    Finset.measurable_prod _ fun i hi => (hf i hi).comp (measurable_pi_apply i)
  have hbKeep := hb
  choose C hC using hb
  have hgB (x : Path E) : ‖g x‖ ≤ ∏ i : J, max 0 (C i i.prop) := by
    change ‖∏ i ∈ J, f i (x i)‖ ≤ _
    rw [← Finset.prod_attach J (fun i => f i (x i)), norm_prod]
    exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i _ =>
      (hC i i.prop _).trans (le_max_right _ _))
  have hX : MeasurePreserving (Prod.snd : JointSpace I E → Path E) joint.toMeasure
      (ModelSpec.observationLaw joint).toMeasure := ⟨measurable_snd, rfl⟩
  have hLp : MemLp g 2 (ModelSpec.observationLaw joint).toMeasure :=
    MemLp.of_bound hg.aestronglyMeasurable _ (ae_of_all _ hgB)
  have he := MeanProjection.ergodicFactorConditionalExpectation
    (joint_preserving μ k joint h) hX (fun _ => rfl) hE g hLp
  dsimp only [InvariantsSpec.ConstantKernelProjection]
  rw [jointInvariantField μ k joint h]
  exact ⟨_, (projection_cylinder μ k joint h J f hf hbKeep).symm.trans he⟩

private theorem ergodic_of_countable_tests [StandardBorelSpace E]
    (μ : BackgroundSpec.Law I) (k : BackgroundSpec.Site I → ProbabilityMeasure E)
    (joint : ModelSpec.JointLaw I E) (h : ModelSpec.isModelJoint μ k joint)
    (A : Subalgebra ℚ (E → ℂ)) [Countable A]
    (ha : ∀ f : A, Measurable (f : E → ℂ) ∧ ∃ C : ℝ, ∀ y, ‖(f : E → ℂ) y‖ ≤ C)
    (hd : InvariantsSpec.DeterminesPaths A)
    (htest : ∀ (J : Finset ℤ) (f : ℤ → A),
      InvariantsSpec.ConstantKernelProjection μ k joint J (fun i => (f i : E → ℂ))) :
    Ergodic shift (ModelSpec.observationLaw joint).toMeasure := by
  classical
  let P := joint.toMeasure
  let v := jointData (E := E) μ
  let X : JointSpace I E → Path E := Prod.snd
  let ν := ModelSpec.observationLaw joint
  obtain ⟨C, hC, _, _, _, _, hdis, herg, _⟩ := decomposition μ k joint h
  let : IsMarkovKernel C := hC
  let η := C.map X
  let : IsMarkovKernel η := Kernel.IsMarkovKernel.map C measurable_snd
  have hv : Measurable v := measurable_jointData μ
  have hX : MeasurePreserving X P ν.toMeasure := ⟨measurable_snd, rfl⟩
  have htests (J : Finset ℤ) (f : J → A) :
      ∀ᵐ d ∂P.map v,
        (∫ x, ∏ i : J, (f i : E → ℂ) (x i) ∂η d) =
        ∫ x, ∏ i : J, (f i : E → ℂ) (x i) ∂ν.toMeasure := by
    let F (i : ℤ) : A := if hi : i ∈ J then f ⟨i, hi⟩ else 1
    let g := InvariantsSpec.cylinder J (fun i => (F i : E → ℂ))
    have hf : ∀ i ∈ J, Measurable (F i : E → ℂ) := fun i _ => (ha (F i)).1
    have hb : ∀ i ∈ J, ∃ c : ℝ, ∀ y, ‖(F i : E → ℂ) y‖ ≤ c := fun i _ => (ha (F i)).2
    have hg : Measurable g :=
      Finset.measurable_prod _ fun i hi => (hf i hi).comp (measurable_pi_apply i)
    have hgb : ∃ B : ℝ, ∀ x, ‖g x‖ ≤ B := by
      choose D hD using hb
      refine ⟨∏ i : J, max 0 (D i i.prop), fun x => ?_⟩
      change ‖∏ i ∈ J, (F i : E → ℂ) (x i)‖ ≤ _
      rw [← Finset.prod_attach, norm_prod]
      exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i _ =>
        (hD i i.prop _).trans (le_max_right _ _))
    obtain ⟨B, hB⟩ := hgb
    have hFi := bounded_integrable (μ := P) (hg.comp measurable_snd) (fun x => hB (X x))
    have hp := projection_cylinder μ k joint h J (fun i => (F i : E → ℂ)) hf hb
    obtain ⟨c, hc⟩ := htest J F
    have hc' : P[g ∘ X | invariantField P jointShift] =ᵐ[P] const _ c :=
      hp.trans (jointInvariantField μ k joint h ▸ hc)
    have hce := ComplexShiftLimits.ConditionalLaws.conditionalExpectation
      P v X η hv hX.measurable.aemeasurable hdis (fun p => g p.2) (hg.comp measurable_snd)
      ⟨B, fun p => hB p.2⟩
    have hi : (fun x => ∫ y, g y ∂η (v x)) =ᵐ[P] const _ c :=
      hce.trans ((condExp_invariantData μ k joint ‹_› _ hFi).trans hc')
    have hcval : c = ∫ x, g x ∂ν.toMeasure := by
      have hh := integral_congr_ae hc'
      simp only [const_apply] at hh
      rw [integral_condExp ComplexShiftLimits.MeanProjection.invariantField_le,
        integral_const, probReal_univ, one_smul] at hh
      exact hh.symm.trans (by
        rw [← hX.map_eq, integral_map hX.measurable.aemeasurable hg.aestronglyMeasurable]
        rfl)
    have hdc : ∀ᵐ d ∂P.map v, (∫ y, g y ∂η d) = c :=
      (ae_map_iff hv.aemeasurable (measurableSet_eq_fun (hg.stronglyMeasurable.integral_kernel (κ := η)).measurable
        measurable_const)).mpr hi
    have hconvert (x : Path E) : g x = ∏ i : J, (f i : E → ℂ) (x i) := by
      simp [g, InvariantsSpec.cylinder, ← Finset.prod_attach J (fun i => (F i : E → ℂ) (x i)),
        F]
    simpa only [← hconvert, hcval] using hdc
  have hall : ∀ᵐ d ∂P.map v, ∀ p : Σ J : Finset ℤ, J → A,
      (∫ x, ∏ i : p.1, (p.2 i : E → ℂ) (x i) ∂η d) =
        ∫ x, ∏ i : p.1, (p.2 i : E → ℂ) (x i) ∂ν.toMeasure :=
    ae_all_iff.mpr (fun p => htests p.1 p.2)
  have hν : ∀ᵐ d ∂P.map v, Ergodic shift ν.toMeasure := by
    filter_upwards [hall, herg] with d hd' he
    let νd : ProbabilityMeasure (Path E) := ⟨η d, inferInstance⟩
    have heq : νd = ν := hd νd ν (fun J f => by
      have hfun (x : Path E) : InvariantsSpec.cylinder J (fun i => (f i : E → ℂ)) x =
          ∏ i : J, (f i : E → ℂ) (x i) := (Finset.prod_attach J _).symm
      simp only [hfun]
      change (∫ x, ∏ i : J, (f i : E → ℂ) (x i) ∂η d) =
        ∫ x, ∏ i : J, (f i : E → ℂ) (x i) ∂ν.toMeasure
      exact hd' ⟨J, fun i => f i⟩)
    exact heq ▸ he
  let : IsProbabilityMeasure (P.map v) := (Measure.isProbabilityMeasure_map_iff hv.aemeasurable).2 inferInstance
  exact eventually_const.mp hν

private theorem path_measures_eq {E : Type*} [mE : MeasurableSpace E]
    (A : Subalgebra ℚ (E → ℂ)) (hm : ∀ f : A, Measurable (f : E → ℂ))
    (S : Set (Set E)) (hS : MeasurableSpace.generateFrom S = mE)
    (hπ : IsPiSystem S) (huniv : univ ∈ S)
    (ha : ∀ s ∈ S, ∃ a : ℕ → A,
      (∀ n y, ‖(a n : E → ℂ) y‖ ≤ 1) ∧
      ∀ y, Tendsto (fun n => (a n : E → ℂ) y) atTop (𝓝 (s.indicator (fun _ => 1) y))) :
    InvariantsSpec.DeterminesPaths A := by
  classical
  intro ν η h
  apply ProbabilityMeasure.toMeasure_injective
  let P (J : Finset ℤ) : Measure (J → E) := ν.toMeasure.map J.restrict
  let Q (J : Finset ℤ) : Measure (J → E) := η.toMeasure.map J.restrict
  have hr (J : Finset ℤ) : Measurable (J.restrict : Path E → J → E) :=
    Measurable.of_eval fun i => measurable_pi_apply (i : ℤ)
  let : ∀ J : Finset ℤ, IsProbabilityMeasure (P J) := fun J =>
    (Measure.isProbabilityMeasure_map_iff (hr J).aemeasurable).2 inferInstance
  let : ∀ J : Finset ℤ, IsProbabilityMeasure (Q J) := fun J =>
    (Measure.isProbabilityMeasure_map_iff (hr J).aemeasurable).2 inferInstance
  refine IsProjectiveLimit.unique (P := P) (fun _ => rfl) ?_
  intro J
  change Q J = P J
  have hgen : MeasurableSpace.generateFrom (Set.pi univ '' Set.pi (ι := J) univ (fun _ => S)) =
      (inferInstance : MeasurableSpace (J → E)) :=
    generateFrom_eq_pi (fun _ => hS) (fun _ => ⟨fun _ => univ, fun _ => huniv, iUnion_const _⟩)
  refine ext_of_generate_finite _ hgen.symm (IsPiSystem.pi fun _ => hπ) ?_ (by simp)
  rintro _ ⟨s, hs, rfl⟩
  have hsm (i : J) : MeasurableSet (s i) := by
    rw [← hS]
    exact measurableSet_generateFrom (hs i (mem_univ i))
  choose a hab hal using fun i : J => ha (s i) (hs i (mem_univ i))
  let F (n : ℕ) (y : J → E) : ℂ := ∏ i : J, (a i n : E → ℂ) (y i)
  have hF (n : ℕ) : Measurable (F n) :=
    Finset.measurable_prod _ fun i _ => (hm (a i n)).comp (measurable_pi_apply i)
  have hlim (R : Measure (J → E)) [IsProbabilityMeasure R] :
      Tendsto (fun n => ∫ y, F n y ∂R) atTop (𝓝 (R.real (Set.pi univ s) : ℂ)) := by
    let G : (J → E) → ℂ := (Set.pi univ s).indicator (fun _ => 1)
    have hG : MeasurableSet (Set.pi univ s) := MeasurableSet.pi (to_countable _) fun i _ => hsm i
    rw [← show (∫ y, G y ∂R) = (R.real (Set.pi univ s) : ℂ) by
      rw [show G = (Set.pi univ s).indicator (fun _ => (1 : ℂ)) from rfl,
        integral_indicator_const 1 hG, Complex.real_smul, mul_one]]
    refine tendsto_integral_of_dominated_convergence (fun _ => 1)
      (fun n => (hF n).aestronglyMeasurable) (integrable_const _) ?_ ?_
    · intro n
      exact ae_of_all _ fun y => by
        rw [show F n y = ∏ i : J, (a i n : E → ℂ) (y i) from rfl, norm_prod]
        calc
          (∏ i : J, ‖(a i n : E → ℂ) (y i)‖) ≤ ∏ _i : J, (1 : ℝ) :=
            Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i _ => hab i n (y i))
          _ = 1 := by simp
    · apply ae_of_all
      intro y
      have ht := tendsto_finsetProd Finset.univ (fun i _ => hal i (y i))
      have he : (∏ i : J, (s i).indicator (fun _ => (1 : ℂ)) (y i)) = G y := by
        by_cases hy : y ∈ Set.pi univ s
        · simp [G, hy, fun i => hy i (mem_univ i)]
        · obtain ⟨i, hi⟩ : ∃ i, y i ∉ s i := by simpa only [mem_univ_pi, not_forall] using hy
          rw [show G y = 0 by simp [G, hy]]
          apply Finset.prod_eq_zero (Finset.mem_univ i)
          simp [hi]
      exact he ▸ ht
  have heq (n : ℕ) : (∫ y, F n y ∂Q J) = ∫ y, F n y ∂P J := by
    let b (i : ℤ) : A := if hi : i ∈ J then a ⟨i, hi⟩ n else 1
    have hb : F n ∘ (J.restrict : Path E → J → E) =
        InvariantsSpec.cylinder J (fun i => (b i : E → ℂ)) := by
      funext x
      unfold InvariantsSpec.cylinder
      rw [← Finset.prod_attach J (fun i => (b i : E → ℂ) (x i))]
      simp [F, b]
    rw [show Q J = η.toMeasure.map J.restrict from rfl,
      show P J = ν.toMeasure.map J.restrict from rfl,
      integral_map (hr J).aemeasurable (hF n).aestronglyMeasurable,
      integral_map (hr J).aemeasurable (hF n).aestronglyMeasurable]
    change (∫ x, (F n ∘ J.restrict) x ∂η.toMeasure) = ∫ x, (F n ∘ J.restrict) x ∂ν.toMeasure
    rw [hb]
    exact (h J b).symm
  have hval : ((Q J).real (Set.pi univ s) : ℂ) = ((P J).real (Set.pi univ s) : ℂ) :=
    tendsto_nhds_unique (hlim (Q J)) ((funext heq).symm ▸ hlim (P J))
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
    (Complex.ofReal_injective hval)

private theorem determining_algebra {E : Type*}
    [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] [TopologicalSpace.PseudoMetrizableSpace E] :
    ∃ A : Subalgebra ℚ (E → ℂ), Countable A ∧
      (∀ f : A, Continuous (f : E → ℂ) ∧ ∃ C : ℝ, ∀ y, ‖(f : E → ℂ) y‖ ≤ C) ∧
      InvariantsSpec.DeterminesPaths A := by
  classical
  let B := TopologicalSpace.countableBasis E
  let S : Set (Set E) := insert univ (compl '' B)
  have hu : univ ∈ S := mem_insert _ _
  have hSc : S.Countable :=
    ((TopologicalSpace.countable_countableBasis E).image compl).insert _
  have hclosed (s : S) : IsClosed s.val := by
    rcases s.property with hs | ⟨u, hu, he⟩
    · rw [hs]; exact isClosed_univ
    · rw [← he]
      exact ((TopologicalSpace.isBasis_countableBasis E).isOpen hu).isClosed_compl
  have hgen : MeasurableSpace.generateFrom S = (inferInstance : MeasurableSpace E) := by
    apply le_antisymm
    · exact MeasurableSpace.generateFrom_le fun s hs => (hclosed ⟨s, hs⟩).measurableSet
    · rw [BorelSpace.measurable_eq (α := E), (TopologicalSpace.isBasis_countableBasis E).borel_eq_generateFrom]
      apply MeasurableSpace.generateFrom_le
      intro s hs
      have hsc : sᶜ ∈ S := mem_insert_of_mem _ (mem_image_of_mem compl hs)
      exact (MeasurableSpace.measurableSet_generateFrom hsc).of_compl
  let c (p : S × ℕ) (y : E) : ℂ := ((hclosed p.1).apprSeq p.2 y : ℝ)
  have hc (p : S × ℕ) : Continuous (c p) :=
    Complex.continuous_ofReal.comp (NNReal.continuous_coe.comp ((hclosed p.1).apprSeq p.2).continuous)
  have hc₁ (p : S × ℕ) (y : E) : ‖c p y‖ ≤ 1 := by
    change ‖((((hclosed p.1).apprSeq p.2 y : ℝ≥0) : ℝ) : ℂ)‖ ≤ 1
    rw [Complex.norm_real, Real.norm_of_nonneg (NNReal.coe_nonneg _)]
    exact_mod_cast HasOuterApproxClosed.apprSeq_apply_le_one (hclosed p.1) p.2 y
  let A := Algebra.adjoin ℚ (Set.range c)
  have hA : Countable A := by
    rw [show A = (MvPolynomial.aeval c).range from Algebra.adjoin_range_eq_range_aeval ℚ c]
    let : Countable S := hSc.to_subtype
    have : Countable (MvPolynomial (S × ℕ) ℚ) :=
      AddMonoidAlgebra.coeff_injective.countable
    exact Set.Countable.to_subtype (Set.countable_range (MvPolynomial.aeval c))
  have hcont (f : A) : Continuous (f : E → ℂ) ∧ ∃ C : ℝ, ∀ y, ‖(f : E → ℂ) y‖ ≤ C := by
    refine Algebra.adjoin_induction (p := fun f _ => Continuous f ∧ ∃ C : ℝ, ∀ y, ‖f y‖ ≤ C)
      ?_ ?_ ?_ ?_ f.property
    · rintro _ ⟨p, rfl⟩
      exact ⟨hc p, 1, hc₁ p⟩
    · intro r
      exact ⟨continuous_const, ‖(algebraMap ℚ ℂ r)‖, fun _ => le_rfl⟩
    · rintro f g _ _ ⟨hf, Cf, hCf⟩ ⟨hg, Cg, hCg⟩
      exact ⟨hf.add hg, Cf + Cg, fun y => (norm_add_le _ _).trans (add_le_add (hCf y) (hCg y))⟩
    · rintro f g _ _ ⟨hf, Cf, hCf⟩ ⟨hg, Cg, hCg⟩
      refine ⟨hf.mul hg, max 0 Cf * max 0 Cg, fun y => ?_⟩
      change ‖f y * g y‖ ≤ _
      rw [norm_mul]
      exact mul_le_mul (le_trans (hCf y) (le_max_right _ _))
        (le_trans (hCg y) (le_max_right _ _)) (norm_nonneg _) (le_max_left _ _)
  refine ⟨A, hA, hcont, path_measures_eq A (fun f => (hcont f).1.measurable)
    (generatePiSystem S) (generateFrom_generatePiSystem_eq.trans hgen)
    (isPiSystem_generatePiSystem S) (subset_generatePiSystem_self S hu) ?_⟩
  intro s hs
  induction hs using generatePiSystem_induction with
  | base s hs =>
      let f (n : ℕ) : A := ⟨c (⟨s, hs⟩, n), Algebra.subset_adjoin ⟨_, rfl⟩⟩
      refine ⟨f, fun n y => hc₁ (⟨s, hs⟩, n) y, fun y => ?_⟩
      have ht := (tendsto_pi_nhds.mp (HasOuterApproxClosed.tendsto_apprSeq (hclosed ⟨s, hs⟩))) y
      have he := (Complex.continuous_ofReal.comp NNReal.continuous_coe).continuousAt.tendsto.comp ht
      by_cases hy : y ∈ s <;> simpa [f, c, Function.comp_def, hy] using he
  | inter s t hs ht _ ihs iht =>
      obtain ⟨f, hf, hfl⟩ := ihs
      obtain ⟨g, hg, hgl⟩ := iht
      refine ⟨fun n => f n * g n, fun n y => ?_, fun y => ?_⟩
      · change ‖(f n : E → ℂ) y * (g n : E → ℂ) y‖ ≤ 1
        rw [norm_mul]
        calc
          _ ≤ ‖(g n : E → ℂ) y‖ := by
            simpa only [one_mul] using mul_le_mul_of_nonneg_right (hf n y) (norm_nonneg _)
          _ ≤ 1 := hg n y
      · have he := (hfl y).mul (hgl y)
        by_cases hy : y ∈ s <;> by_cases hz : y ∈ t <;>
          simpa [indicator, hy, hz] using he

theorem countableCriterion : InvariantsSpec.countableCriterion := by
  intro E _ _ _ _ _ _
  obtain ⟨A, hAc, hA, hd⟩ := determining_algebra (E := E)
  let : Countable A := hAc
  refine ⟨A, hAc, hA, hd, ?_⟩
  intro I _ μ k joint h
  constructor
  · intro he J f
    exact ergodic_constant_test μ k joint h he J _
      (fun i _ => (hA (f i)).1.measurable) (fun i _ => (hA (f i)).2)
  · exact ergodic_of_countable_tests μ k joint h A
      (fun f => ⟨(hA f).1.measurable, (hA f).2⟩) hd

theorem ergodicityCriterion : InvariantsSpec.ergodicityCriterion := by
  intro I E _ _ _ _ _ _ _ μ k joint h
  constructor
  · intro he J f hf hb
    exact ergodic_constant_test μ k joint h he J f (fun i hi => (hf i hi).measurable) hb
  · intro ht
    obtain ⟨A, _, hA, _, he⟩ := countableCriterion (E := E)
    exact (he μ k joint h).2 fun J f =>
      ht J (fun i => (f i : E → ℂ)) (fun i _ => (hA (f i)).1) (fun i _ => (hA (f i)).2)

end

end ArithmeticShiftLaws.Invariants
