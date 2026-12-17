import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.ComplexAsMask
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.AbstractMask
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.ComplexModel
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.TopLaw
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.LocalSeries
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.RadialSeries
import Batteries.Tactic.OpenPrivate

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology

namespace ComplexShiftLimits

noncomputable section

set_option maxHeartbeats 900000

open ComplexAsMaskSpec
open ShiftSpec (Path)
open ShiftLimits.ProcessSpec (circleHaar iid)
open ShiftLimits.LiftingSpec (rootSection uniformRoots)
open TopLawSpec (PhaseModel)
open private sampleKernel measurable_maskedSite measurable_scaleMasked from
  MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.AbstractMask
open private sampleKernel_apply scaleMasked_eq_zero from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.AbstractMask
open private translatePreserving from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.LocalSeries
open private measurable_sampleTop measurable_modelCoordinates measurable_modelPath_eval
  map_prod_keep_base top_seed_law from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.TopLaw

private theorem radialAmplitude_pos (B : Set Nat.Primes) (a : RadialLogWeights B)
    (ℓ : ℝ) (z : ProfiniteInt) :
    0 < radialAmplitude B a ℓ z ↔ z ∈ radialLiveSet B := by
  rw [radialAmplitude, mul_pos_iff_of_pos_left (Real.exp_pos ℓ)]
  exact radialRadiusPosIff B a z

theorem complexMask : complexMaskStatement := by
  intro B a ℓ D ha hD
  let R := fun z => Real.toNNReal (radialAmplitude B a ℓ z)
  have hR z : (R z : ℝ) = radialAmplitude B a ℓ z := by
    apply Real.coe_toNNReal
    exact mul_nonneg (Real.exp_pos ℓ).le
      (mul_nonneg (Set.indicator_nonneg (fun _ _ => zero_le_one) _)
        (unmaskedRadiusPos B a z).le)
  have hLive : {z | 0 < R z} = radialLiveSet B := by
    ext z
    change (0 < (R z : ℝ)) ↔ _
    rw [hR, radialAmplitude_pos]
  have hμ : 0 < residueHaar {z | 0 < R z} := by
    rw [hLive]
    have h := RadialSeries.liveDensity B ha.1
    have hp : 0 < residueHaar.real (radialLiveSet B) := by rw [h.1]; exact h.2
    exact (ENNReal.toReal_pos_iff.mp hp).1
  let M : ResidueMask :=
    ⟨R, measurable_real_toNNReal.comp (measurable_const.mul (measurableRadialRadius B a)),
      hμ, fun z => D z.val, hD.comp measurable_subtype_coe⟩
  exact ⟨M, hR, fun _ _ => rfl⟩

theorem liveMask : liveMaskStatement := by
  intro M B a ℓ D ha hM
  have hLive (z : ProfiniteInt) : 0 < M.radius z ↔ z ∈ radialLiveSet B := by
    change (0 < (M.radius z : ℝ)) ↔ _
    rw [hM.1, radialAmplitude_pos]
  have hSet : {z | 0 < M.radius z} = radialLiveSet B := Set.ext hLive
  rw [hSet]
  exact ⟨(RadialSeries.liveDensity B ha.1).1, (RadialSeries.liveDensity B ha.1).2, fun z y h =>
    (complexWordNeZeroIff B a ℓ z y h).trans (hLive (translate h z)).symm⟩

private theorem measurable_localFactor (χ : ModelCharacter) (w : Phase) :
    Measurable (localFactor χ w) :=
  (measurableLocalCharacter χ).mul
    (Circle.exp.continuous.measurable.comp (measurableCentredSeries (principalAngle w)))

theorem phaseMask : phaseMaskStatement := by
  classical
  let a : RadialLogWeights ∅ := fun _ => 0
  have ha : AdmissibleRadial ∅ a := by
    constructor
    · exact (hasSum_fintype _).summable
    · simp [a]
  have hs : smallRadialWeight ∅ a = 0 := by
    funext p
    simp [smallRadialWeight, RadialSpec.smallRadialWeight, a]
  have hl : largeRadialWeight ∅ a = 0 := by
    funext p
    simp [largeRadialWeight, RadialSpec.largeRadialWeight, a]
  have hN : ∀ N, centredPrimeSum (smallRadialWeight ∅ a) N = fun _ => 0 := by
    intro N
    funext z
    simp [hs, centredPrimeSum, ResidueSpec.centredPrimeSum]
  have hc : TendstoInMeasure residueHaar (fun _ : ℕ => fun _ : ProfiniteInt => (0 : ℝ))
      Filter.atTop (fun _ => 0) := by
    intro ε he
    simp [he.not_ge]
  have hn : TendstoInMeasure residueHaar (centredPrimeSum (smallRadialWeight ∅ a))
      Filter.atTop (fun _ => 0) := by
    convert hc using 1
    exact funext hN
  have hex : ∃ f : ProfiniteInt → ℝ, Measurable f ∧
      TendstoInMeasure residueHaar (centredPrimeSum (smallRadialWeight ∅ a)) Filter.atTop f :=
    ⟨_, measurable_const, hn⟩
  have hz : centredSeries (smallRadialWeight ∅ a) =ᵐ[residueHaar] fun _ => 0 := by
    change ResidueSpec.centredSeries _ =ᵐ[_] _
    rw [ResidueSpec.centredSeries, dite_eq_left hex]
    exact tendstoInMeasure_ae_unique hex.choose_spec.2 hn
  have hr : ∀ᵐ z ∂residueHaar, radialAmplitude ∅ a 0 z = 1 := by
    filter_upwards [hz] with z hz
    have hu : z ∈ radialLiveSet ∅ := by
      intro p
      exact p.property.elim
    change centredSeries (smallRadialWeight ∅ a) z = 0 at hz
    simp [radialAmplitude, RadialSpec.radialRadius, RadialSpec.radialMask,
      RadialSpec.unmaskedRadius, RadialSpec.largeRadialSeries, hl, hz, hu]
  obtain ⟨M, hM⟩ := complexMask ∅ a 0 (fun _ => 1) ha measurable_const
  refine ⟨a, M, fun _ => rfl, ha, hM, ?_, ?_⟩
  · have hshift (h : ℤ) : ∀ᵐ z ∂residueHaar, radialAmplitude ∅ a 0 (translate h z) = 1 :=
      (translatePreserving h).quasiMeasurePreserving.ae hr
    filter_upwards [ae_all_iff.mpr hshift] with z hz
    intro y
    funext h
    change (↑(radialAmplitude ∅ a 0 (translate h z)) : ℂ) * (y h : ℂ) = _
    simp [hz h]
  · intro χ w
    obtain ⟨M', hM'⟩ := complexMask ∅ a 0 _ ha (measurable_localFactor χ w)
    refine ⟨M', hM', ?_⟩
    filter_upwards [hr] with z hz
    exact NNReal.eq (by simpa using (hM'.1 z).trans hz)

theorem fixedNoise : fixedNoiseStatement := by
  ext v
  change (ShiftLimits.ProcessSpec.rotateLaw v ComplexAsMaskSpec.fixedNoise =
    ComplexAsMaskSpec.fixedNoise) ↔ v = 1
  rw [← ProbabilityMeasure.toMeasure_injective.eq_iff]
  change (Measure.dirac (1 : Circle)).map (fun z => v * z) = Measure.dirac 1 ↔ v = 1
  have hv : Measurable (fun z : Circle => v * z) := measurable_const.mul measurable_id
  rw [Measure.map_dirac' hv, mul_one,
    dirac_eq_dirac_iff]

private theorem measurable_complexWord (B : Set Nat.Primes) (a : RadialLogWeights B) (ℓ : ℝ) :
    Measurable (fun x : ProfiniteInt × Path Circle => complexWord B a ℓ x.1 x.2) :=
  measurable_snd.snd.comp
    ((measurableComplexMarkedWord B a ℓ).comp
      (measurable_fst.prodMk ((measurable_const (a := (0 : ℝ))).prodMk measurable_snd)))

private theorem measurable_radialLiftWord (B : Set Nat.Primes) (a : RadialLogWeights B) (ℓ : ℝ)
    (χ : ModelCharacter) (w : Phase) (r : Positive) :
    Measurable (fun p : MaskBackground × Path (Circle × Circle) =>
      radialLiftWord B a ℓ χ w r p.1 p.2) := by
  change Measurable ((fun x : ProfiniteInt × Path Circle => complexWord B a ℓ x.1 x.2) ∘
    fun p : MaskBackground × Path (Circle × Circle) => (p.1.1, fun h =>
      rootSection r (localFactorPath χ w p.1.1 h * p.1.2 h * (p.2 h).1) * (p.2 h).2))
  refine (measurable_complexWord B a ℓ).comp ?_
  refine measurable_fst.fst.prodMk (Measurable.of_eval fun h => ?_)
  have hD := ((measurable_pi_apply h).comp (measurableLocalFactorPath χ w)).comp
    (measurable_fst.fst : Measurable (fun p : MaskBackground × Path (Circle × Circle) => p.1.1))
  have hP := (measurable_pi_apply h).comp
    (measurable_fst.snd : Measurable (fun p : MaskBackground × Path (Circle × Circle) => p.1.2))
  have hv := (measurable_pi_apply h).comp
    (measurable_snd : Measurable (Prod.snd : MaskBackground × Path (Circle × Circle) → _))
  exact ((ShiftLimits.LiftingSpec.measurable_rootSection r).comp ((hD.mul hP).mul hv.fst)).mul hv.snd

private theorem scaleMasked_eq_complexWord {M : ResidueMask} {B a ℓ D}
    (hM : RepresentsRadialMask M B a ℓ D) (z : ProfiniteInt) (y : Path Circle) (h : ℤ) :
    scaleMasked M h z (y h) = complexWord B a ℓ z y h := by
  change (↑(M.radius (translate h z) : ℝ) : ℂ) * (y h : ℂ) = _
  rw [hM.1]
  rfl

theorem radialLiftKernel : radialLiftKernelStatement := by
  intro M B a ℓ χ w r ρ hM
  unfold ComplexAsMaskSpec.radialLiftKernel AbstractMaskSpec.maskPathKernel
  apply congrArg (fun f => (Kernel.id ×ₖ Kernel.const MaskBackground
    (iid (maskInnovation r ρ) : Measure (Path (Circle × Circle)))).map f)
  funext p h
  have he := scaleMasked_eq_complexWord hM p.1.1
    (fun j => rootSection r (localFactorPath χ w p.1.1 j * p.1.2 j * (p.2 j).1) *
      (p.2 j).2) h
  change _ = AbstractMaskSpec.maskedSite M r h p.1 (p.2 h).1 (p.2 h).2
  change complexWord B a ℓ p.1.1 (fun j =>
    rootSection r (localFactorPath χ w p.1.1 j * p.1.2 j * (p.2 j).1) * (p.2 j).2) h = _
  rw [← he]
  unfold AbstractMaskSpec.maskedSite
  by_cases hp : 0 < M.radius (translate h p.1.1)
  · have hd : AbstractMaskSpec.maskPhase M (ResidueSpec.translate h p.1.1) = localFactorPath χ w p.1.1 h := by
      change AbstractMaskSpec.maskPhase M (translate h p.1.1) = _
      rw [AbstractMaskSpec.maskPhase, dite_eq_left hp, hM.2]
      rfl
    rw [hd]
  · have hz : M.radius (translate h p.1.1) = 0 := le_antisymm (le_of_not_gt hp) bot_le
    simp only [scaleMasked, scaleMasked_eq_zero M h p.1.1 hz]

private theorem map_compProd_sample {A V X : Type*}
    [MeasurableSpace A] [MeasurableSpace V] [MeasurableSpace X]
    (μ : Measure A) [SFinite μ] (ν : ProbabilityMeasure V)
    (f : A × V → X) (hf : Measurable f) :
    μ ⊗ₘ sampleKernel ν f = (μ.prod (ν : Measure V)).map (fun p => (p.1, f p)) := by
  have : IsMarkovKernel (sampleKernel ν f) := Kernel.IsMarkovKernel.map _ hf
  ext s hs
  rw [Measure.compProd_apply hs, Measure.map_apply (measurable_fst.prodMk hf) hs,
    Measure.prod_apply (measurable_fst.prodMk hf hs)]
  refine lintegral_congr fun a => ?_
  have hfa : Measurable (fun v => f (a, v)) := hf.comp measurable_prodMk_left
  rw [sampleKernel_apply ν hf a, Measure.map_apply hfa (measurable_prodMk_left hs)]
  rfl

theorem haarMaskIntegration : haarMaskIntegrationStatement := by
  intro M B a ℓ D hM
  have hh : Measurable (fun p : ProfiniteInt × Path Circle => fun h =>
      scaleMasked M h p.1 (p.2 h)) := Measurable.of_eval fun h =>
    (measurable_scaleMasked M h).comp
      (measurable_fst.prodMk ((measurable_pi_apply h).comp measurable_snd))
  refine ⟨?_, ?_⟩
  · apply Subtype.ext
    change (ComplexAsMaskSpec.radialHaarJointLaw B a ℓ : Measure _) =
      residueHaar ⊗ₘ AbstractMaskSpec.haarMaskPathKernel M
    rw [AbstractMaskSpec.haarMaskPathKernel, map_compProd_sample _ _ _ hh]
    change (residueHaar.prod (iid circleHaar : Measure (Path Circle))).map
      (fun p => (p.1, complexWord B a ℓ p.1 p.2)) = _
    congr 1
    funext x
    congr 1
    funext h
    exact (scaleMasked_eq_complexWord hM x.1 x.2 h).symm
  · apply Subtype.ext
    let ν : Measure (Path Circle) := iid circleHaar
    let μ : Measure (ProfiniteInt × Path Circle) := residueHaar.prod ν
    let base : Measure (ProfiniteInt × ℝ × Path Circle) :=
      residueHaar.prod ((PolynomialSpec.unitIntervalUniform : Measure ℝ).prod ν)
    let drop : ProfiniteInt × ℝ × Path Circle → ProfiniteInt × Path Circle :=
      fun x => (x.1, x.2.2)
    have hdrop : Measurable drop := measurable_fst.prodMk measurable_snd.snd
    have hm : base.map drop = μ := by
      change base.map (Prod.map id Prod.snd) = _
      rw [← Measure.map_prod_map _ _ measurable_id measurable_snd, Measure.map_id,
        Measure.map_snd_prod, measure_univ, one_smul]
    change (μ.map (fun x => (x.1, complexWord B a ℓ x.1 x.2))).map Prod.snd =
      (base.map (ComplexModelSpec.complexMarkedWord B a ℓ)).map (fun x => x.2.2)
    rw [Measure.map_map measurable_snd (measurable_fst.prodMk (measurable_complexWord B a ℓ)),
      Measure.map_map measurable_snd.snd (measurableComplexMarkedWord B a ℓ),
      ← hm]
    change (base.map drop).map (fun x => complexWord B a ℓ x.1 x.2) = _
    rw [Measure.map_map (measurable_complexWord B a ℓ) hdrop]
    rfl


private theorem sourceCoefficientLaw (m : PhaseModel) :
    ((PolynomialSpec.unitIntervalUniform : Measure ℝ).prod m.angleMeasure).map
      (fun x => m.coordinates x.1 x.2) =
      (complexTopLaw m : Measure Circle).prod m.lowerMeasure := by
  let u : Measure ℝ := PolynomialSpec.unitIntervalUniform
  let f := fun x : ℝ × (Fin m.angleCount → ℝ) => m.coordinates x.1 x.2
  let g := fun x : ℝ × (Circle × (Fin m.degree → Circle)) =>
    (m.sampleTop x.1 x.2.1, x.2.2)
  let top := fun x : ℝ × Circle => m.sampleTop x.1 x.2
  have : IsProbabilityMeasure m.angleMeasure :=
    inferInstanceAs (IsProbabilityMeasure (Measure.pi _))
  have : IsProbabilityMeasure m.lowerMeasure :=
    inferInstanceAs (IsProbabilityMeasure (Measure.pi _))
  have hf : Measurable f := measurable_modelCoordinates m
  have hg : Measurable g := ((measurable_sampleTop m).comp
    (measurable_fst.prodMk measurable_snd.fst)).prodMk measurable_snd.snd
  have h := map_prod_keep_base u m.angleMeasure (TopLawSpec.haar.prod m.lowerMeasure)
    f g hf hg (top_seed_law m)
  have h' := congrArg (fun μ : Measure (ℝ × (Circle × (Fin m.degree → Circle))) =>
    μ.map Prod.snd) h
  rw [Measure.map_map measurable_snd (measurable_fst.prodMk hf),
    Measure.map_map measurable_snd (measurable_fst.prodMk hg)] at h'
  change (u.prod m.angleMeasure).map f = (u.prod (TopLawSpec.haar.prod m.lowerMeasure)).map g at h'
  change (u.prod m.angleMeasure).map f = ((u.prod TopLawSpec.haar).map top).prod m.lowerMeasure
  have ht : Measurable top := measurable_sampleTop m
  have hprod := Measure.map_prod_map (u.prod TopLawSpec.haar) m.lowerMeasure ht
    (measurable_id : Measurable (id : (Fin m.degree → Circle) → _))
  rw [Measure.map_id] at hprod
  rw [h', hprod, ← Measure.prodAssoc_prod, Measure.map_map hg (MeasurableEquiv.measurable _)]
  rfl

theorem sourceBackground : sourceBackgroundStatement := by
  intro m
  let g := fun x : ℝ × (Fin m.angleCount → ℝ) => m.coordinates x.1 x.2
  let v := fun x : (Circle × (Fin m.degree → Circle)) × ProfiniteInt =>
    (x.1.1, x.2, maskedPolynomial x.1.1 x.1.2)
  let v' := fun x : Circle × ((Fin m.degree → Circle) × ProfiniteInt) =>
    (x.1, x.2.2, maskedPolynomial x.1 x.2.1)
  let ν := (PolynomialSpec.unitIntervalUniform : Measure ℝ).prod m.angleMeasure
  let τ : Measure Circle := complexTopLaw m
  have : IsProbabilityMeasure m.angleMeasure :=
    inferInstanceAs (IsProbabilityMeasure (Measure.pi _))
  have : IsProbabilityMeasure m.lowerMeasure :=
    inferInstanceAs (IsProbabilityMeasure (Measure.pi _))
  have hg : Measurable g := measurable_modelCoordinates m
  have hv : Measurable v := measurable_fst.fst.prodMk
    (measurable_snd.prodMk ((measurable_maskedPolynomial m.degree).comp measurable_fst))
  have hv' : Measurable v' := measurable_fst.prodMk
    (measurable_snd.snd.prodMk ((measurable_maskedPolynomial m.degree).comp
      (measurable_fst.prodMk measurable_snd.fst)))
  change (ν.prod residueHaar).map
    (fun x => ((g x.1).1, x.2, m.path x.1.1 x.1.2)) =
      τ ⊗ₘ maskBackgroundKernel m.degree
  have hm : (fun x : (ℝ × (Fin m.angleCount → ℝ)) × ProfiniteInt =>
    ((g x.1).1, x.2, m.path x.1.1 x.1.2)) = v ∘ Prod.map g id := by
    funext x
    have h := (phaseModelDegree m x.1.1 x.1.2).1
    exact congrArg (fun P => ((g x.1).1, x.2, P)) h
  rw [hm, ← Measure.map_map hv (hg.prodMap measurable_id),
    ← Measure.map_prod_map _ _ hg measurable_id, Measure.map_id, sourceCoefficientLaw]
  change ((τ.prod m.lowerMeasure).prod residueHaar).map
    (v' ∘ MeasurableEquiv.prodAssoc) = _
  rw [← Measure.map_map hv' (MeasurableEquiv.measurable _), Measure.prodAssoc_prod]
  ext s hs
  rw [Measure.map_apply hv' hs, Measure.prod_apply (hv' hs), Measure.compProd_apply hs]
  refine lintegral_congr fun t => ?_
  have hpoly : Measurable (fun p : ProfiniteInt × (Fin m.degree → Circle) =>
      (p.1, AbstractMaskSpec.maskedPolynomial t p.2)) :=
    measurable_fst.prodMk ((measurable_maskedPolynomial m.degree).comp
      (measurable_const.prodMk measurable_snd))
  rw [maskBackgroundKernelApply, Measure.map_apply hpoly (measurable_prodMk_left hs)]
  have he := congrArg (fun μ : Measure (ProfiniteInt × (Fin m.degree → Circle)) =>
    μ ((fun p => (t, p.1, maskedPolynomial t p.2)) ⁻¹' s))
    (Measure.prod_swap (μ := m.lowerMeasure) (ν := residueHaar))
  have hset : MeasurableSet ((fun p : ProfiniteInt × (Fin m.degree → Circle) =>
      (t, p.1, maskedPolynomial t p.2)) ⁻¹' s) := (measurable_const.prodMk hpoly) hs
  rw [Measure.map_apply measurable_swap hset] at he
  exact he

theorem radialLiftMaskIntegration : radialLiftMaskIntegrationStatement := by
  intro M B a ℓ χ w r ρ hM
  have h := radialLiftKernel M B a ℓ χ w r ρ hM
  constructor
  · intro m
    rw [radialLiftJoint, h, sourceBackground]
    change (((complexTopLaw m : Measure Circle) ⊗ₘ maskBackgroundKernel m.degree) ⊗ₘ
      (maskPathKernel M r ρ).prodMkLeft Circle).map MeasurableEquiv.prodAssoc =
      (complexTopLaw m : Measure Circle) ⊗ₘ frozenMaskJointKernel M r ρ m.degree
    rw [Measure.compProd_assoc', Kernel.compProd_prodMkLeft_eq_comp]
    rfl
  · intro k t
    rw [radialLiftFrozenJoint, h, ← maskBackgroundKernelApply]
    change (maskBackgroundKernel k t) ⊗ₘ maskPathKernel M r ρ =
      ((Kernel.id ×ₖ maskPathKernel M r ρ) ∘ₖ maskBackgroundKernel k) t
    rw [← Kernel.compProd_prodMkLeft_eq_comp, Kernel.compProd_apply_eq_compProd_sectR]
    rfl


private def joinInnovations (x : Path Circle × Path Circle) : Path (Circle × Circle) :=
  fun h => (x.1 h, x.2 h)

private theorem measurable_joinInnovations : Measurable joinInnovations :=
  Measurable.of_eval fun h => ((measurable_pi_apply h).comp measurable_fst).prodMk
    ((measurable_pi_apply h).comp measurable_snd)

private theorem iid_joinInnovations (ρ σ : ProbabilityMeasure Circle) :
    ((iid ρ : Measure (Path Circle)).prod (iid σ : Measure (Path Circle))).map
      joinInnovations =
      (iid (⟨(ρ : Measure Circle).prod (σ : Measure Circle), inferInstance⟩ :
        ProbabilityMeasure (Circle × Circle)) : Measure (Path (Circle × Circle))) := by
  change _ = Measure.infinitePi (fun _ : ℤ => (ρ : Measure Circle).prod (σ : Measure Circle))
  symm
  apply (Measure.isProjectiveLimit_infinitePi _).unique
  intro s
  let e := MeasurableEquiv.arrowProdEquivProdArrow Circle Circle s
  have hm : s.restrict ∘ joinInnovations =
      e.symm ∘ Prod.map s.restrict s.restrict := rfl
  rw [Measure.map_map (Finset.measurable_restrict _) measurable_joinInnovations, hm,
    ← Measure.map_map e.symm.measurable
      ((Finset.measurable_restrict _).prodMap (Finset.measurable_restrict _)),
    ← Measure.map_prod_map _ _ (Finset.measurable_restrict _) (Finset.measurable_restrict _)]
  change (((Measure.infinitePi (fun _ : ℤ => (ρ : Measure Circle))).map s.restrict).prod
    ((Measure.infinitePi (fun _ : ℤ => (σ : Measure Circle))).map s.restrict)).map e.symm = _
  rw [Measure.infinitePi_map_restrict, Measure.infinitePi_map_restrict,
    ← (measurePreserving_arrowProdEquivProdArrow Circle Circle s
      (fun _ => (ρ : Measure Circle)) (fun _ => (σ : Measure Circle))).map_eq,
    Measure.map_map e.symm.measurable e.measurable]
  simp

open PhaseModelSpec (MarkedPhaseSample)
open private markedRootProduct measurableMarkReassoc measurableMarks measurableObserved
  from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.PhaseModel

private def selectRoots (r : Positive) (p : Path Circle × Path Circle) : Path Circle :=
  fun h => rootSection r (p.1 h) * p.2 h

private theorem measurable_selectRoots (r : Positive) : Measurable (selectRoots r) :=
  Measurable.of_eval fun h =>
    ((ShiftLimits.LiftingSpec.measurable_rootSection r).comp
      ((measurable_pi_apply h).comp measurable_fst)).mul
    ((measurable_pi_apply h).comp measurable_snd)

private def selectMarkedRoots (r : Positive) (p : MarkedPhaseSample × Path Circle) :
    MarkedPhaseSample :=
  (p.1.1, p.1.2.1, selectRoots r (p.1.2.2, p.2))

private theorem measurable_selectMarkedRoots (r : Positive) : Measurable (selectMarkedRoots r) :=
  measurable_fst.fst.prodMk (measurable_fst.snd.fst.prodMk
    ((measurable_selectRoots r).comp (measurable_fst.snd.snd.prodMk measurable_snd)))

private theorem liftMarkedPhase_as_sample (r : Positive) (μ : MarkedLaw Circle) :
    (liftMarkedPhase r μ : Measure MarkedPhaseSample) =
      ((μ : Measure MarkedPhaseSample).prod (iid (uniformRoots r) : Measure (Path Circle))).map
        (selectMarkedRoots r) := by
  change (markedRootProduct r).map (fun x => (x.1.1, x.1.2, x.2)) ∘ₘ
    (μ : Measure MarkedPhaseSample) = _
  ext s hs
  rw [Measure.bind_apply hs (Kernel.aemeasurable _),
    Measure.map_apply (measurable_selectMarkedRoots r) hs,
    Measure.prod_apply (measurable_selectMarkedRoots r hs)]
  refine lintegral_congr fun p => ?_
  rw [Kernel.map_apply' _ measurableMarkReassoc _ hs, markedRootProduct,
    Kernel.deterministic_prod_apply' _ _ _ (measurableMarkReassoc hs), Kernel.comap_apply]
  have hr : NoiseSpec.rootProcessKernel r p.2.2 =
      (iid (uniformRoots r) : Measure (Path Circle)).map
        (fun ε => selectRoots r (p.2.2, ε)) :=
    sampleKernel_apply (iid (uniformRoots r)) (measurable_selectRoots r) p.2.2
  have hh : Measurable (fun ε => selectRoots r (p.2.2, ε)) :=
    (measurable_selectRoots r).comp measurable_prodMk_left
  rw [hr, Measure.map_apply hh (measurable_prodMk_left (measurableMarkReassoc hs))]
  rfl

private def positionPathLaw (m : PhaseModel) : ProbabilityMeasure (ℝ × Path Circle) :=
  letI : IsProbabilityMeasure m.angleMeasure :=
    inferInstanceAs (IsProbabilityMeasure (Measure.pi _))
  let ν : ProbabilityMeasure (ℝ × (Fin m.angleCount → ℝ)) :=
    ⟨(PolynomialSpec.unitIntervalUniform : Measure ℝ).prod m.angleMeasure, inferInstance⟩
  ν.map (fun x => (x.1, m.path x.1 x.2))

private theorem measurable_positionPath (m : PhaseModel) :
    Measurable (fun x : ℝ × (Fin m.angleCount → ℝ) => m.path x.1 x.2) :=
  Measurable.of_eval (measurable_modelPath_eval m)

private theorem sourceBackground_marginal (m : PhaseModel) :
    (ComplexAsMaskSpec.sourceBackground m : Measure (Circle × MaskBackground)).map Prod.snd =
      residueHaar.prod ((positionPathLaw m : Measure (ℝ × Path Circle)).map Prod.snd) := by
  let f := fun x : ℝ × (Fin m.angleCount → ℝ) => m.path x.1 x.2
  let μ := (PolynomialSpec.unitIntervalUniform : Measure ℝ).prod m.angleMeasure
  have : IsProbabilityMeasure m.angleMeasure :=
    inferInstanceAs (IsProbabilityMeasure (Measure.pi _))
  have hf : Measurable f := measurable_positionPath m
  have hsrc : Measurable (fun x : (ℝ × (Fin m.angleCount → ℝ)) × ProfiniteInt =>
      ((m.coordinates x.1.1 x.1.2).1, x.2, m.path x.1.1 x.1.2)) :=
    ((measurable_modelCoordinates m).comp measurable_fst).fst.prodMk
      (measurable_snd.prodMk (hf.comp measurable_fst))
  change ((μ.prod residueHaar).map _).map Prod.snd = residueHaar.prod
    ((μ.map (fun x => (x.1, f x))).map Prod.snd)
  rw [Measure.map_map measurable_snd hsrc,
    Measure.map_map measurable_snd (measurable_fst.prodMk hf)]
  change (μ.prod residueHaar).map (Prod.swap ∘ Prod.map f id) = residueHaar.prod (μ.map f)
  rw [← Measure.map_map measurable_swap (hf.prodMap measurable_id),
    ← Measure.map_prod_map _ _ hf measurable_id, Measure.map_id, Measure.prod_swap]

private theorem positionPathLaw_fixed (t : ℝ) (η : Circle) :
    positionPathLaw (.fixed t η) = PolynomialSpec.fixedPhasePositionLaw t η := by
  apply ProbabilityMeasure.toMeasure_injective
  let u : Measure ℝ := PolynomialSpec.unitIntervalUniform
  let ν := (PhaseModel.fixed t η).angleMeasure
  have : IsProbabilityMeasure ν :=
    inferInstanceAs (IsProbabilityMeasure (Measure.pi _))
  let f := fun u : ℝ => (u, PolynomialSpec.fixedPhasePath t η u)
  have hf : Measurable f := measurable_id.prodMk (measurable_fixedPhasePath t η)
  change (u.prod ν).map (f ∘ Prod.fst) = u.map f
  rw [← Measure.map_map hf measurable_fst, Measure.map_fst_prod, measure_univ, one_smul]

private theorem positionPathLaw_moving (d : Positive) (β : ℝ) :
    positionPathLaw (.moving d β) = PolynomialSpec.polynomialPhasePositionLaw d β := rfl

private theorem sourceObservationAsSample (B : Set Nat.Primes) (a : RadialLogWeights B) (ℓ : ℝ)
    (χ : ModelCharacter) (w : Phase) (r : Positive) (ρ : ProbabilityMeasure Circle)
    (m : PhaseModel) :
    (radialLiftJoint B a ℓ χ w r ρ m).map (fun x : Circle × MaskBackground × Path ℂ => x.2.2) =
      (((residueHaar.prod ((positionPathLaw m : Measure (ℝ × Path Circle)).map Prod.snd)).prod
        (iid ρ : Measure (Path Circle))).prod (iid (uniformRoots r) : Measure (Path Circle))).map
        (fun x => radialLiftWord B a ℓ χ w r x.1.1 (joinInnovations (x.1.2, x.2))) := by
  let μ : Measure (Circle × MaskBackground) := ComplexAsMaskSpec.sourceBackground m
  let ν : ProbabilityMeasure (Path (Circle × Circle)) :=
    iid ⟨(ρ : Measure Circle).prod (uniformRoots r : Measure Circle), inferInstance⟩
  let f := fun p : MaskBackground × Path (Circle × Circle) =>
    radialLiftWord B a ℓ χ w r p.1 p.2
  let g := fun p : (Circle × MaskBackground) × Path (Circle × Circle) => f (p.1.2, p.2)
  have hf : Measurable f := measurable_radialLiftWord B a ℓ χ w r
  have hg : Measurable g := hf.comp (measurable_fst.snd.prodMk measurable_snd)
  have hk : (ComplexAsMaskSpec.radialLiftKernel B a ℓ χ w r ρ).comap Prod.snd measurable_snd =
      sampleKernel ν g := by
    ext p s hs
    change sampleKernel ν f p.2 s = sampleKernel ν g p s
    rw [sampleKernel_apply ν hf, sampleKernel_apply ν hg]
  change ((μ ⊗ₘ ((ComplexAsMaskSpec.radialLiftKernel B a ℓ χ w r ρ).comap
    Prod.snd measurable_snd)).map (MeasurableEquiv.prodAssoc : (Circle × MaskBackground) × Path ℂ ≃ᵐ _)).map
    (fun x : Circle × MaskBackground × Path ℂ => x.2.2) = _
  rw [hk, Measure.map_map measurable_snd.snd (MeasurableEquiv.measurable _),
    map_compProd_sample _ _ _ hg]
  change (((μ.prod (ν : Measure _)).map (fun p => (p.1, g p))).map Prod.snd) = _
  rw [Measure.map_map measurable_snd (measurable_fst.prodMk hg)]
  change (μ.prod (ν : Measure _)).map (f ∘ Prod.map Prod.snd id) = _
  have hp := Measure.map_prod_map μ (ν : Measure _) measurable_snd
    (measurable_id : Measurable (id : Path (Circle × Circle) → _))
  rw [Measure.map_id] at hp
  rw [← Measure.map_map hf (measurable_snd.prodMap measurable_id), ← hp,
    sourceBackground_marginal]
  let ξ := residueHaar.prod ((positionPathLaw m : Measure (ℝ × Path Circle)).map Prod.snd)
  let G : Measure (Path Circle) := iid ρ
  let E : Measure (Path Circle) := iid (uniformRoots r)
  change (ξ.prod (ν : Measure _)).map f = _
  have hpair := Measure.map_prod_map ξ (G.prod E)
    (measurable_id : Measurable (id : MaskBackground → _)) measurable_joinInnovations
  rw [Measure.map_id, iid_joinInnovations ρ (uniformRoots r)] at hpair
  rw [hpair, Measure.map_map hf (measurable_id.prodMap measurable_joinInnovations),
    ← Measure.prodAssoc_prod, Measure.map_map
      (hf.comp (measurable_id.prodMap measurable_joinInnovations))
      (MeasurableEquiv.measurable _)]
  rfl


private theorem observedRadialLiftAsSample (B : Set Nat.Primes) (a : RadialLogWeights B) (ℓ : ℝ)
    (χ : ModelCharacter) (w : Phase) (r : Positive) (ρ : ProbabilityMeasure Circle)
    (ν : ProbabilityMeasure (ℝ × Path Circle)) :
    ((radialPhaseMarkedLaw B a ℓ (liftMarkedPhase r (poweredPhaseMarkedLaw χ w ν ρ))).map
      (fun x => x.2.2) : Measure (Path ℂ)) =
      (((residueHaar.prod ((ν : Measure (ℝ × Path Circle)).map Prod.snd)).prod
        (iid ρ : Measure (Path Circle))).prod (iid (uniformRoots r) : Measure (Path Circle))).map
        (fun x => radialLiftWord B a ℓ χ w r x.1.1 (joinInnovations (x.1.2, x.2))) := by
  let G : Measure (Path Circle) := iid ρ
  let E : Measure (Path Circle) := iid (uniformRoots r)
  let base := residueHaar.prod ((ν : Measure (ℝ × Path Circle)).prod G)
  let power := fun x : ProfiniteInt × ((ℝ × Path Circle) × Path Circle) =>
    (x.1, x.2.1.1, poweredPhaseWord χ w x.1 x.2.1.2 x.2.2)
  let forget := fun x : ProfiniteInt × ((ℝ × Path Circle) × Path Circle) =>
    ((x.1, x.2.1.2), x.2.2)
  let observe := fun x : (MaskBackground × Path Circle) × Path Circle =>
    radialLiftWord B a ℓ χ w r x.1.1 (joinInnovations (x.1.2, x.2))
  have hp : Measurable power := measurablePoweredPhaseSample χ w
  have hforget : Measurable forget :=
    (measurable_fst.prodMk measurable_snd.fst.snd).prodMk measurable_snd.snd
  have ho : Measurable observe := by
    let split : (MaskBackground × Path Circle) × Path Circle →
        MaskBackground × Path (Circle × Circle) :=
      fun x => (x.1.1, joinInnovations (x.1.2, x.2))
    have hh : Measurable split :=
      measurable_fst.fst.prodMk (measurable_joinInnovations.comp
        (measurable_fst.snd.prodMk measurable_snd))
    change Measurable ((fun p : MaskBackground × Path (Circle × Circle) =>
      radialLiftWord B a ℓ χ w r p.1 p.2) ∘ split)
    exact (measurable_radialLiftWord B a ℓ χ w r).comp hh
  have hforgetLaw : base.map forget =
      (residueHaar.prod ((ν : Measure (ℝ × Path Circle)).map Prod.snd)).prod G := by
    let forgetPosition := Prod.map (id : ProfiniteInt → ProfiniteInt)
      (Prod.map (Prod.snd : ℝ × Path Circle → Path Circle) (id : Path Circle → Path Circle))
    have hPos : Measurable forgetPosition :=
      measurable_id.prodMap (measurable_snd.prodMap measurable_id)
    change base.map (MeasurableEquiv.prodAssoc.symm ∘ forgetPosition) = _
    rw [← Measure.map_map (MeasurableEquiv.measurable _) hPos]
    have hG := Measure.map_prod_map (ν : Measure (ℝ × Path Circle)) G measurable_snd
      (measurable_id : Measurable (id : Path Circle → _))
    rw [Measure.map_id] at hG
    have hZ := Measure.map_prod_map residueHaar ((ν : Measure (ℝ × Path Circle)).prod G)
      measurable_id (measurable_snd.prodMap
        (measurable_id : Measurable (id : Path Circle → _)))
    rw [Measure.map_id, ← hG] at hZ
    rw [show base.map forgetPosition = (residueHaar.prod
      (((ν : Measure (ℝ × Path Circle)).map Prod.snd).prod G)) from hZ.symm]
    rw [← Measure.prodAssoc_prod, Measure.map_map (MeasurableEquiv.measurable _)
      (MeasurableEquiv.measurable _)]
    simp
  change (((liftMarkedPhase r (poweredPhaseMarkedLaw χ w ν ρ) : Measure MarkedPhaseSample).map
    (ComplexModelSpec.complexMarkedWord B a ℓ)).map (fun x => x.2.2)) = _
  rw [Measure.map_map measurable_snd.snd (measurableComplexMarkedWord B a ℓ),
    liftMarkedPhase_as_sample]
  change (((base.map power).prod E).map (selectMarkedRoots r)).map
    ((fun x => x.2.2) ∘ ComplexModelSpec.complexMarkedWord B a ℓ) = _
  have hpE := Measure.map_prod_map base E hp
    (measurable_id : Measurable (id : Path Circle → _))
  rw [Measure.map_id] at hpE
  have hobs := Measure.map_prod_map base E hforget
    (measurable_id : Measurable (id : Path Circle → _))
  rw [Measure.map_id] at hobs
  rw [hpE, Measure.map_map (measurable_snd.snd.comp (measurableComplexMarkedWord B a ℓ))
    (measurable_selectMarkedRoots r), Measure.map_map
    ((measurable_snd.snd.comp (measurableComplexMarkedWord B a ℓ)).comp
      (measurable_selectMarkedRoots r)) (hp.prodMap measurable_id),
    ← hforgetLaw, hobs, Measure.map_map ho (hforget.prodMap measurable_id)]
  rfl

theorem complexMaskObservation : complexMaskObservationStatement := by
  intro B a ℓ χ w r
  constructor
  · intro t η
    rw [sourceObservationAsSample, positionPathLaw_fixed]
    exact (observedRadialLiftAsSample B a ℓ χ w r _ _).symm
  · intro d β ρ
    rw [sourceObservationAsSample, positionPathLaw_moving]
    exact (observedRadialLiftAsSample B a ℓ χ w r _ _).symm


theorem complexModelUsesMask : complexModelUsesMaskStatement := by
  intro B a ℓ p hp
  have ha : AdmissibleRadial B a := hp.1
  cases p with
  | haar =>
    obtain ⟨M, hM⟩ := complexMask B a ℓ (fun _ => 1) ha measurable_const
    refine ⟨M, hM, ProbabilityMeasure.toMeasure_injective ?_⟩
    obtain ⟨hjoint, hobs⟩ := haarMaskIntegration M B a ℓ (fun _ => 1) hM
    rw [← hobs, hjoint]
    exact haarMaskJointLaw_observed M
  | fixed r χ w t η =>
    obtain ⟨M, hM⟩ := complexMask B a ℓ _ ha (measurable_localFactor χ w)
    let ρ : MaskNoise := ⟨ComplexAsMaskSpec.fixedNoise, fixedNoise⟩
    refine ⟨M, ρ, hM, rfl, ProbabilityMeasure.toMeasure_injective ?_⟩
    have hobs := (complexMaskObservation B a ℓ χ w r).1 t η
    change _ = (maskLaw M r ρ (PhaseModel.degree (.fixed t η)) _ : Measure (Path ℂ))
    rw [← hobs]
    change (radialLiftJoint B a ℓ χ w r ρ.val (.fixed t η)).map _ = _
    rw [(radialLiftMaskIntegration M B a ℓ χ w r ρ hM).1]
    change Measure.map (Prod.snd ∘ Prod.snd)
      (_ : Measure (Circle × MaskBackground × Path ℂ)) = _
    rw [← Measure.map_map measurable_snd measurable_snd]
    exact maskJointLaw_observed M r ρ _ _
  | moving r χ w d β ρ =>
    have hρ : NoiseSpec.stabilizer ρ = {1} := hp.2.1.2.2
    obtain ⟨M, hM⟩ := complexMask B a ℓ _ ha (measurable_localFactor χ w)
    let σ : MaskNoise := ⟨ρ, hρ⟩
    refine ⟨M, σ, hM, rfl, ProbabilityMeasure.toMeasure_injective ?_⟩
    have hobs := (complexMaskObservation B a ℓ χ w r).2 d β ρ
    rw [← hobs]
    change (radialLiftJoint B a ℓ χ w r σ.val (.moving d β)).map _ = _
    rw [(radialLiftMaskIntegration M B a ℓ χ w r σ hM).1]
    change Measure.map (Prod.snd ∘ Prod.snd)
      (_ : Measure (Circle × MaskBackground × Path ℂ)) = _
    rw [← Measure.map_map measurable_snd measurable_snd]
    exact maskJointLaw_observed M r σ _ _


private theorem poweredPhaseResidue (χ : ModelCharacter) (w : Phase)
    (ν : ProbabilityMeasure (ℝ × Path Circle)) (ρ : ProbabilityMeasure Circle) :
    (poweredPhaseMarkedLaw χ w ν ρ : Measure MarkedPhaseSample).map Prod.fst = residueHaar := by
  let base := residueHaar.prod ((ν : Measure (ℝ × Path Circle)).prod
    (iid ρ : Measure (Path Circle)))
  let power := fun x : ProfiniteInt × ((ℝ × Path Circle) × Path Circle) =>
    (x.1, x.2.1.1, poweredPhaseWord χ w x.1 x.2.1.2 x.2.2)
  have hp : Measurable power := measurablePoweredPhaseSample χ w
  change (base.map power).map Prod.fst = _
  rw [Measure.map_map measurable_fst hp]
  change base.map Prod.fst = _
  dsimp only [base]
  rw [Measure.map_fst_prod, measure_univ, one_smul]

private theorem liftMarkedPhaseResidue (r : Positive) (μ : MarkedLaw Circle) :
    (liftMarkedPhase r μ : Measure MarkedPhaseSample).map Prod.fst =
      (μ : Measure MarkedPhaseSample).map Prod.fst := by
  let marks := fun x : MarkedPhaseSample => (x.1, x.2.1)
  have h : (liftMarkedPhase r μ : Measure MarkedPhaseSample).map marks =
      (μ : Measure MarkedPhaseSample).map marks := by
    change ((liftMarkedPhase r μ).map marks : Measure (ProfiniteInt × ℝ)) =
      (μ.map marks : Measure (ProfiniteInt × ℝ))
    exact congrArg (fun ν : ProbabilityMeasure (ProfiniteInt × ℝ) =>
      (ν : Measure (ProfiniteInt × ℝ))) (liftMarkedPhaseMarks r μ)
  have he := congrArg (fun ν : Measure (ProfiniteInt × ℝ) => ν.map Prod.fst) h
  have hm : Measurable marks := measurableMarks
  simp only [Measure.map_map measurable_fst hm] at he
  exact he

private theorem phaseModelResidue (p : PhaseModelData) :
    (phaseModelMarkedLaw p : Measure MarkedPhaseSample).map Prod.fst = residueHaar := by
  cases p with
  | haar =>
    change (residueHaar.prod ((PolynomialSpec.unitIntervalUniform : Measure ℝ).prod
      (iid circleHaar : Measure (Path Circle)))).map Prod.fst = _
    rw [Measure.map_fst_prod, measure_univ, one_smul]
  | fixed r χ w t η =>
    exact (liftMarkedPhaseResidue r _).trans (poweredPhaseResidue χ w _ _)
  | moving r χ w d β ρ =>
    exact (liftMarkedPhaseResidue r _).trans (poweredPhaseResidue χ w _ _)

theorem complexModelLiveDensity : complexModelLiveDensityStatement := by
  intro B a ℓ p hp h
  let read := fun x : MarkedPhaseSample => complexWord B a ℓ x.1 x.2.2
  let μ : Measure MarkedPhaseSample := phaseModelMarkedLaw p
  have hr : Measurable read := by
    change Measurable ((fun x : ProfiniteInt × Path Circle => complexWord B a ℓ x.1 x.2) ∘
      fun x : MarkedPhaseSample => (x.1, x.2.2))
    exact (measurable_complexWord B a ℓ).comp (measurable_fst.prodMk measurable_snd.snd)
  have he : MeasurableSet {x : Path ℂ | x h ≠ 0} := by
    have ev : Measurable (fun x : Path ℂ => x h) := measurable_pi_apply h
    change MeasurableSet (((fun x : Path ℂ => x h) ⁻¹' ({0} : Set ℂ))ᶜ)
    exact (ev (measurableSet_singleton _)).compl
  have hs : read ⁻¹' {x : Path ℂ | x h ≠ 0} =
      Prod.fst ⁻¹' (translate h ⁻¹' radialLiveSet B) := by
    ext x
    exact complexWordNeZeroIff B a ℓ x.1 x.2.2 h
  have hz := (translatePreserving h).measurable (measurableRadialLiveSet B)
  change ((μ.map (ComplexModelSpec.complexMarkedWord B a ℓ)).map
    (fun x => x.2.2)).real _ = _
  rw [Measure.map_map measurable_snd.snd (measurableComplexMarkedWord B a ℓ)]
  change (μ.map read).real _ = _
  rw [Measure.real_def, Measure.map_apply hr he, hs, ← Measure.map_apply measurable_fst hz,
    phaseModelResidue, ← Measure.map_apply (translatePreserving h).measurable
    (measurableRadialLiveSet B), (translatePreserving h).map_eq]
  exact (RadialSeries.liveDensity B hp.1.1).1

theorem phaseModelEmptyMask : phaseModelEmptyMaskStatement := by
  intro p
  obtain ⟨a, M, ha, _, _, hword, _⟩ := phaseMask
  have ha' : a = fun _ => 0 := funext ha
  subst a
  apply ProbabilityMeasure.toMeasure_injective
  let μ : Measure MarkedPhaseSample := phaseModelMarkedLaw p
  let obs : MarkedPhaseSample → Path Circle := fun x => x.2.2
  let coePath : Path Circle → Path ℂ := fun y h => (y h : ℂ)
  have hc : Measurable coePath := Measurable.of_eval fun h =>
    measurable_subtype_coe.comp (measurable_pi_apply h)
  change ((μ.map (ComplexModelSpec.complexMarkedWord ∅ (fun _ => 0) 0)).map
    (fun x => x.2.2)) = (μ.map obs).map coePath
  rw [Measure.map_map measurable_snd.snd (measurableComplexMarkedWord _ _ _),
    Measure.map_map hc measurableObserved]
  apply Measure.map_congr
  have hpres : MeasurePreserving (Prod.fst : MarkedPhaseSample → ProfiniteInt) μ residueHaar :=
    ⟨measurable_fst, phaseModelResidue p⟩
  filter_upwards [hpres.quasiMeasurePreserving.ae hword] with x hx
  exact hx x.2.2

end
end ComplexShiftLimits
