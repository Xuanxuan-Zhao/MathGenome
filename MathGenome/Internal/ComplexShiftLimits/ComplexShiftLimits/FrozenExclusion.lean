import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.FrozenExclusion
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.FrozenData
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.Atoms
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.LocalComparison
import Batteries.Tactic.OpenPrivate

open Filter Function MeasureTheory ProbabilityTheory

namespace ComplexShiftLimits.FrozenExclusion

open ShiftSpec (Path ProcessLaw shift Positive Phase)
open ResidueSpec RadialSpec ComplexModelSpec AbstractMaskSpec
open FrozenExclusionSpec ComplexAsMaskSpec TopCoordinatesSpec
open LeadingErgodicSpec (modelTopLaw)
open LiveKernelSpec (Branch)
open ShiftLimits.ProcessSpec (circleHaar iid)
open ShiftLimits.LiftingSpec (uniformRoots)

noncomputable section

open private sampleKernel from MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.AbstractMask
open private observedRadialLiftAsSample map_compProd_sample measurable_radialLiftWord
  iid_joinInnovations measurable_joinInnovations joinInnovations measurable_localFactor
  from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.ComplexAsMask

/-- The source sampling rule and the frozen mask kernel give the same observed law. -/
private theorem frozenLaw_eq_mask (M : ResidueMask) (B : Set Nat.Primes)
    (a : RadialLogWeights B) (ℓ : ℝ) (r : Positive) (χ : ModelCharacter) (w : Phase)
    (ρ : MaskNoise) (k : ℕ) (τ : Circle)
    (hM : RepresentsRadialMask M B a ℓ (localFactor χ w)) :
    FrozenDataSpec.frozenComplexLaw B a ℓ r χ w k τ ρ.val = frozenMaskLaw M r ρ k τ := by
  apply ProbabilityMeasure.toMeasure_injective
  have hmask := (radialLiftMaskIntegration M B a ℓ χ w r ρ hM).2 k τ
  have hObs : (frozenMaskJointKernel M r ρ k τ).map Prod.snd =
      (frozenMaskLaw M r ρ k τ : Measure (Path ℂ)) := by
    exact congrArg (fun κ : Kernel Circle (Path ℂ) => κ τ)
      (frozenMaskJointKernel_snd M r ρ k)
  rw [← hObs, ← hmask]
  unfold FrozenDataSpec.frozenComplexLaw
  rw [observedRadialLiftAsSample]
  let G : Measure (Path Circle) := iid ρ.val
  let E : Measure (Path Circle) := iid (uniformRoots r)
  let I : ProbabilityMeasure (Path (Circle × Circle)) :=
    iid ⟨(ρ.val : Measure Circle).prod (uniformRoots r : Measure Circle), inferInstance⟩
  let P : (Fin k → Circle) → Path Circle := maskedPolynomial τ
  have hP : Measurable P := (measurable_maskedPolynomial k).comp
    (measurable_const.prodMk measurable_id)
  let A : Measure (Fin k → Circle) := Measure.pi fun _ => (circleHaar : Measure Circle)
  have hpos : (FrozenDataSpec.frozenPhaseInputLaw k τ : Measure (ℝ × Path Circle)).map Prod.snd = A.map P := by
    change (A.map (fun x => ((0 : ℝ), P x))).map Prod.snd = _
    rw [Measure.map_map measurable_snd (measurable_const.prodMk hP)]
    rfl
  rw [hpos]
  let ξ := residueHaar.prod (A.map P)
  have hbase : (residueHaar.prod A).map (Prod.map id P) = ξ := by
    change _ = residueHaar.prod (A.map P)
    rw [← Measure.map_prod_map _ _ measurable_id hP, Measure.map_id]
  change (((ξ.prod G).prod E).map _) =
    ((residueHaar.prod A).map (Prod.map id P) ⊗ₘ
      sampleKernel I (fun x => radialLiftWord B a ℓ χ w r x.1 x.2)).map Prod.snd
  rw [hbase, map_compProd_sample _ _ _ (measurable_radialLiftWord B a ℓ χ w r),
    Measure.map_map measurable_snd (measurable_fst.prodMk
      (measurable_radialLiftWord B a ℓ χ w r))]
  change _ = (ξ.prod (I : Measure (Path (Circle × Circle)))).map
    (fun p => radialLiftWord B a ℓ χ w r p.1 p.2)
  have hpair := Measure.map_prod_map ξ (G.prod E)
    (measurable_id : Measurable (id : MaskBackground → _)) measurable_joinInnovations
  rw [Measure.map_id, iid_joinInnovations ρ.val (uniformRoots r)] at hpair
  rw [hpair, Measure.map_map (measurable_radialLiftWord B a ℓ χ w r)
    (measurable_id.prodMap measurable_joinInnovations), ← Measure.prodAssoc_prod,
    Measure.map_map ((measurable_radialLiftWord B a ℓ χ w r).comp
      (measurable_id.prodMap measurable_joinInnovations)) (MeasurableEquiv.measurable _)]
  rfl

theorem frozenErgodic : frozenErgodicStatement := by
  intro B a ℓ r χ w k τ ρ ha _ hρ hτ
  obtain ⟨M, hM⟩ := complexMask B a ℓ (localFactor χ w) ha (measurable_localFactor χ w)
  let σ : MaskNoise := ⟨ρ, hρ⟩
  change Ergodic shift (FrozenDataSpec.frozenComplexLaw B a ℓ r χ w k τ σ.val : Measure (Path ℂ))
  rw [frozenLaw_eq_mask M B a ℓ r χ w σ k τ hM]
  exact (LeadingErgodic.frozenErgodic M r σ k τ hτ).2


open private measurable_observe measurable_residue observe_law residue_law rotate_mul
  rotate_one translate_zero from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.LiveKernel
open private radius_live radius_mask_eq branch_radial_comparison positive_top_null
  polynomial_mono leading_of_lower_degree
  from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.FiniteTestNecessity
open private measurable_phasePolynomial background_phasePolynomial from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.MaskStationary
open private fixed_source_top from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.Quotient
open private ae_infiniteOrder from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.LeadingErgodic

private theorem frozenMask_ne_zero (M : ResidueMask)
    (r : Positive) (ρ : MaskNoise) (k : ℕ) (τ : Circle) :
    frozenMaskLaw M r ρ k τ ≠ zeroComplexLaw := by
  let C := Branch.frozen r ρ k τ
  intro he
  have hobs : (C.joint M : Measure C.Sample).map C.observe = Measure.dirac (0 : Path ℂ) :=
    (observe_law C M).trans (congrArg ProbabilityMeasure.toMeasure he)
  have hz' : ∀ᵐ y ∂(C.joint M : Measure C.Sample).map C.observe, y = 0 := by
    rw [hobs]
    simp [ae_dirac_eq]
  have hz := ae_of_ae_map (measurable_observe C).aemeasurable hz'
  have hr : ∀ᵐ x ∂(C.joint M : Measure C.Sample), ¬ 0 < M.radius (C.residue x) := by
    filter_upwards [hz, (LiveKernel.recovery C M).1] with x hx hnorm
    intro h
    have hh := (hnorm 0).1
    rw [hx, Pi.zero_apply, norm_zero, translate_zero] at hh
    exact (NNReal.coe_pos.mpr h).ne' hh.symm
  have hs : MeasurableSet {z | ¬ 0 < M.radius z} :=
    (measurableSet_lt measurable_const M.measurable_radius).compl
  have hd := (ae_map_iff (measurable_residue C).aemeasurable hs).2 hr
  rw [residue_law C M] at hd
  exact M.live_pos.ne' (by simpa only [ae_iff, not_not] using hd)

private theorem rotate_point (v w : Circle) :
    NoiseSpec.rotateLaw v (FrozenDataSpec.pointNoise w) = FrozenDataSpec.pointNoise (v * w) := by
  apply ProbabilityMeasure.toMeasure_injective
  exact Measure.map_dirac' (measurable_const.mul measurable_id) w

private theorem fixedMask_eq_frozen (M : ResidueMask) (r : Positive) (ρ : MaskNoise) (η : Circle) :
    maskLaw M r ρ 0 (complexTopLaw (.fixed 0 η)) = frozenMaskLaw M r ρ 0 η := by
  apply ProbabilityMeasure.toMeasure_injective
  change (frozenMaskKernel M r ρ 0 ∘ₘ (complexTopLaw (.fixed 0 η) : Measure Circle)) = _
  rw [fixed_source_top, fixedTopZero η, Measure.dirac_bind (Kernel.measurable _)]
  rfl

private theorem frozenPolynomial (M : ResidueMask) (r : Positive) (ρ : MaskNoise)
    (k : ℕ) (τ : Circle) :
    ∀ᵐ x ∂(frozenMaskJointKernel M r ρ k τ),
      IsPhasePolynomial k x.1.2 ∧ leadingDifference k x.1.2 = τ := by
  have hd := (maskDisintegration M r ρ k).1 τ
  refine (Eventually.and ?_ hd.2)
  rw [hd.1]
  exact Measure.ae_compProd_of_ae_fst _ (measurable_snd
    (measurable_phasePolynomial k))
    (background_phasePolynomial k τ)

private theorem frozenSignal {M : ResidueMask} {B a ℓ χ w}
    (hM : RepresentsRadialMask M B a ℓ (localFactor χ w))
    (r : Positive) (ρ : MaskNoise) (k : ℕ) (τ : Circle)
    (x : (Branch.frozen r ρ k τ).Sample) (h : ℤ) (hl : translate h x.1.1 ∈ radialLiveSet B) :
    (Branch.frozen r ρ k τ).signal M x h =
      Sum.inr (localFactorPath χ w x.1.1 h * x.1.2 h) := by
  have hp := (radius_live hM _).2 hl
  change (if 0 < M.radius (translate h x.1.1) then Sum.inr (LiveKernelSpec.liveSignal M x.1 h)
    else Sum.inl ()) = _
  rw [ite_eq_left hp]
  simp [LiveKernelSpec.liveSignal, AbstractMaskSpec.maskPhase, hp, hM.2 _ hp, ResidueSpec.localFactorPath]

private theorem frozenLeadingPower (B : Set Nat.Primes) (a b : RadialLogWeights B)
    (ℓ s : ℝ) (χ ψ : ModelCharacter) (w u : Phase) (M N : ResidueMask)
    (r : Positive) (ρ : MaskNoise) (k : ℕ) (τ η : Circle)
    (ha : AdmissibleRadial B a) (hw : AdmissiblePhase w) (hu : AdmissiblePhase u)
    (hM : RepresentsRadialMask M B a ℓ (localFactor χ w))
    (hN : RepresentsRadialMask N B b s (localFactor ψ u))
    (he : frozenMaskLaw M r ρ k τ = frozenMaskLaw N r ρ 0 η) (hk : 0 < k) :
    τ ^ ((CosetTestSpec.comparisonModulus B k χ ψ).val ^ k) = 1 := by
  let C₁ := Branch.frozen r ρ k τ
  let C₂ := Branch.frozen r ρ 0 η
  obtain ⟨κ, ξ, _, _, hprod, hstat, hsites, _, _, hsignal⟩ :=
    LiveKernel.comparison C₁ C₂ M N he
  let μ := StationaryCoupling.Specs.relativeProduct
    ((C₁.joint M : Measure C₁.Sample).map C₁.observe) κ ξ
  obtain ⟨hμ, hfst, hsnd, _, _⟩ := hprod
  let : IsProbabilityMeasure μ := hμ
  let S := Prod.map C₁.step C₂.step
  let Z₁ : C₁.Sample × C₂.Sample → ProfiniteInt := fun x => x.1.1.1
  let Z₂ : C₁.Sample × C₂.Sample → ProfiniteInt := fun x => x.2.1.1
  let P₁ : C₁.Sample × C₂.Sample → Path Circle := fun x => x.1.1.2
  let P₂ : C₁.Sample × C₂.Sample → Path Circle := fun x => x.2.1.2
  have hP₁ : ∀ᵐ x ∂μ, IsPhasePolynomial k (P₁ x) ∧ leadingDifference k (P₁ x) = τ := by
    have hp : ∀ᵐ x ∂(C₁.joint M : Measure C₁.Sample),
        IsPhasePolynomial k x.1.2 ∧ leadingDifference k x.1.2 = τ :=
      frozenPolynomial M r ρ k τ
    rw [← hfst] at hp
    exact ae_of_ae_map measurable_fst.aemeasurable hp
  have hP₂ : ∀ᵐ x ∂μ, IsPhasePolynomial 0 (P₂ x) ∧ leadingDifference 0 (P₂ x) = η := by
    have hp : ∀ᵐ x ∂(C₂.joint N : Measure C₂.Sample),
        IsPhasePolynomial 0 x.1.2 ∧ leadingDifference 0 x.1.2 = η :=
      frozenPolynomial N r ρ 0 η
    rw [← hsnd] at hp
    exact ae_of_ae_map measurable_snd.aemeasurable hp
  have hmask : ∀ᵐ x ∂μ, ∀ h, radialMask B (translate h (Z₁ x)) =
      radialMask B (translate h (Z₂ x)) :=
    hsites.mono fun x hx h => radius_mask_eq hM hN (hx h).1
  have hsig : ∀ᵐ x ∂μ, ∀ h, translate h (Z₁ x) ∈ radialLiveSet B →
      localFactorPath χ w (Z₁ x) h * P₁ x h = localFactorPath ψ u (Z₂ x) h * P₂ x h := by
    filter_upwards [hsites, hsignal rfl] with x hxs hx
    intro h hl
    have hr : translate h (Z₂ x) ∈ radialLiveSet B :=
      (radius_live hN _).1 ((hxs h).1 ▸ (radius_live hM _).2 hl)
    have hh := hx h
    rw [frozenSignal hM _ _ _ _ _ _ hl, frozenSignal hN _ _ _ _ _ _ hr] at hh
    exact Sum.inr.inj hh
  have hZ₁ : Measurable Z₁ := measurable_fst.fst.fst
  have hZ₂ : Measurable Z₂ := measurable_snd.fst.fst
  have hh := localComparison μ S Z₁ Z₂ B χ ψ w u k P₁ P₂ hstat hZ₁.aemeasurable
    hZ₂.aemeasurable (ae_of_all _ fun _ => rfl) (ae_of_all _ fun _ => rfl) ha.1 hw hu
    ((hP₁.and hP₂).mono fun x hx => ⟨hx.1.1, polynomial_mono hx.2.1 (Nat.zero_le _)⟩) hmask hsig
  obtain ⟨x, hx, hy, hxy⟩ := (hP₁.and (hP₂.and hh)).exists
  simpa only [hx.2, leading_of_lower_degree hy.1 hk, one_pow] using hxy.2.2.2.2.1 hk

theorem frozenListComparison : frozenListComparisonStatement := by
  intro B a ℓ r χ w k τ ρ c ha hw hρ hτ hc he
  obtain ⟨M, hM⟩ := complexMask B a ℓ (localFactor χ w) ha (measurable_localFactor χ w)
  let σ : MaskNoise := ⟨ρ, hρ⟩
  have hmask := frozenLaw_eq_mask M B a ℓ r χ w σ k τ hM
  have he' : frozenMaskLaw M r σ k τ = complexModelLaw c := hmask.symm.trans he
  have hE := frozenErgodic B a ℓ r χ w k τ ρ ha hw hρ hτ
  rw [he] at hE
  have hbranch := (Atoms.atoms c hc).2.1.mp hE
  cases c with
  | zero => exact (frozenMask_ne_zero M r σ k τ he').elim
  | nonzero B' b s p =>
    cases p with
    | haar =>
      obtain ⟨N, _, hn⟩ := complexModelUsesMask B' b s .haar hc
      have hc' : (Branch.frozen r σ k τ).observedLaw M = Branch.haar.observedLaw N :=
        he'.trans hn
      obtain ⟨_, _, _, _, _, _, _, hp, _, _⟩ :=
        LiveKernel.comparison (.frozen r σ k τ) .haar M N hc'
      exact (r.ne_zero hp).elim
    | moving => exact hbranch.elim
    | fixed r' ψ u t η =>
      change t = 0 at hbranch
      subst t
      obtain ⟨N, σ', hN, hσ', hn⟩ := complexModelUsesMask B' b s (.fixed r' ψ u 0 η) hc
      have hn' := hn.trans (fixedMask_eq_frozen N r' σ' η)
      have hjoin : (Branch.frozen r σ k τ).observedLaw M =
          (Branch.frozen r' σ' 0 η).observedLaw N := he'.trans hn'
      obtain ⟨⟨hB, _, _⟩, hr, horbit⟩ := branch_radial_comparison
        (.frozen r σ k τ) (.frozen r' σ' 0 η) M N B B' a b ℓ s _ _ ha hc.1 hM hN hjoin
      subst B'
      have hr' : r = r' := Subtype.ext hr
      subst r'
      obtain ⟨v, hv⟩ := horbit r.pos
      change σ'.val = NoiseSpec.rotateLaw v σ.val at hv
      rw [hσ'] at hv
      have hp : ρ = FrozenDataSpec.pointNoise v⁻¹ := by
        calc
          ρ = NoiseSpec.rotateLaw 1 ρ := (rotate_one ρ).symm
          _ = NoiseSpec.rotateLaw (v⁻¹ * v) ρ :=
            congrArg (fun t => NoiseSpec.rotateLaw t ρ) (inv_mul_cancel v).symm
          _ = NoiseSpec.rotateLaw v⁻¹ (NoiseSpec.rotateLaw v ρ) := (rotate_mul v⁻¹ v ρ).symm
          _ = NoiseSpec.rotateLaw v⁻¹ (FrozenDataSpec.pointNoise 1) :=
            congrArg (NoiseSpec.rotateLaw v⁻¹) hv.symm
          _ = FrozenDataSpec.pointNoise v⁻¹ :=
            (rotate_point v⁻¹ 1).trans (congrArg FrozenDataSpec.pointNoise (mul_one _))
      refine ⟨b, s, ψ, u, η, rfl, ⟨v⁻¹, hp⟩, fun hk => ?_⟩
      obtain ⟨hv', hpos, _, _, _⟩ := LiveKernel.absorption M r σ v
      have hσeq : σ' = LiveKernelSpec.rotateNoise v σ hv' := Subtype.ext (hσ'.trans hv)
      obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
      have hnew : frozenMaskLaw M r σ' (j + 1) τ = frozenMaskLaw N r σ' 0 η :=
        ((congrArg (fun q => frozenMaskLaw M r q (j + 1) τ) hσeq).trans (hpos j τ)).trans hjoin
      exact frozenLeadingPower B a b ℓ s χ ψ w u M N r σ' (j + 1) τ η
        ha hw hc.2.1 hM hN hnew hk

theorem positiveDegreeExclusion : positiveDegreeExclusionStatement := by
  intro B a ℓ r χ w m ρ ha hw hρ hk
  have ht : ∀ᵐ τ ∂modelTopLaw m, ¬ IsOfFinOrder τ := by
    have hm : modelTopLaw m = (complexTopLaw m : Measure Circle) := rfl
    rw [hm]
    let : NullSingletonClass (complexTopLaw m : Measure Circle) := by
      simpa only [pow_one, Measure.map_id'] using positive_top_null m hk 1 Nat.one_pos
    exact ae_infiniteOrder _
  filter_upwards [ht] with τ hτ c hc he
  obtain ⟨b, s, ψ, u, η, _, _, hp⟩ :=
    frozenListComparison B a ℓ r χ w m.degree τ ρ c ha hw hρ (Or.inr hτ) hc he
  apply hτ
  exact isOfFinOrder_iff_pow_eq_one.mpr
    ⟨_, pow_pos (CosetTestSpec.comparisonModulus B m.degree χ ψ).pos _, hp hk⟩

theorem nonpointExclusion : nonpointExclusionStatement := by
  intro B a ℓ r χ w ρ ha hw hρ hn τ c hc he
  obtain ⟨_, _, _, _, _, _, ⟨v, hv⟩, _⟩ :=
    frozenListComparison B a ℓ r χ w 0 τ ρ c ha hw hρ (Or.inl rfl) hc he
  exact hn v hv

end
end ComplexShiftLimits.FrozenExclusion
