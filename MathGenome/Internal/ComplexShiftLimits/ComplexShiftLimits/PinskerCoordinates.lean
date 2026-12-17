import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.PinskerCoordinates
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.CoordinateClasses
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.FiniteTestNecessity
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.LeadingErgodic
import Batteries.Tactic.OpenPrivate

open MeasureTheory ProbabilityTheory Function Filter
open scoped ENNReal

namespace ComplexShiftLimits.PinskerCoordinates

open PinskerCoordinatesSpec
open ShiftSpec (Path ProcessLaw shift)
open AbstractMaskSpec ComplexAsMaskSpec ComplexModelSpec
open EntropySpec MaskStationarySpec PhaseModelSpec
open RadialSpec ResidueSpec
open TopCoordinatesSpec (leadingDifference binomialPhase)
open LiveKernelSpec (Branch)
open CoordinateClassesSpec (coordinateTop CoordinateObservationFactors phaseCoordinateMeasurableSpace)
open RawCoordinatesSpec (RawCoordinates RawPhaseCoordinates SameBadPrimeResidues)
open StationaryCoupling.Specs (relativeProduct)

noncomputable section

attribute [local instance] phaseCoordinateMeasurableSpace
set_option maxHeartbeats 800000

open private badProjection_reduce measurable_leadingDifference
  from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.CoordinateClasses
open private fullField from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.RecoverPinsker
open private measurable_residue residue_law branch_stationary rootedPath_site haarPath_site
  from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.LiveKernel

private theorem noErasurePhase (k : ℕ) (χ : ModelCharacter) (w : Phase)
    {z z' : RawCoordinatesSpec.BadResidueCoordinates ∅ χ.level}
    {A A' : Fin (k + 1) → Circle}
    (h : phaseCoordinatesRelated k χ w z z' (binomialPhase A) (binomialPhase A')) :
    A = A' := by
  classical
  have he : LiveModulusSpec.liveModulusPrimes ∅ k (χ.level.lcm χ.level) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro p hp
    exact (memLiveModulusPrimes ∅ k (χ.level.lcm χ.level) p).mp hp |>.1
  have hL : (CosetTestSpec.comparisonModulus ∅ k χ χ : ℕ) = 1 :=
    congrArg PNat.val (liveModulusEmpty k (χ.level.lcm χ.level))
  have : Subsingleton (ZMod (CosetTestSpec.comparisonModulus ∅ k χ χ : ℕ)) :=
    hL.symm ▸ (inferInstance : Subsingleton (ZMod 1))
  have hu (x : ZMod (CosetTestSpec.comparisonModulus ∅ k χ χ : ℕ)) : IsUnit x :=
    ⟨1, Subsingleton.elim _ _⟩
  have hp : binomialPhase A' = binomialPhase A := by
    funext j
    have hj := h.2 j (hu _)
    simp only [CosetTestSpec.comparisonRatio, he, Finset.prod_empty, mul_one,
      CosetTestSpec.comparisonCentre, sub_self, zero_div, Finset.sum_const_zero, neg_zero,
      Circle.exp_zero] at hj
    exact div_eq_one.mp hj
  funext j
  rw [← (binomialPhaseCoordinates k A).2 j, ← (binomialPhaseCoordinates k A').2 j, hp]

theorem noErasure : NoErasure := by
  intro a phase c c'
  refine ⟨?_, fun h => h ▸ (CoordinateClasses.coordinateRelation ∅ a phase).1.refl c⟩
  cases phase with
  | haar => exact id
  | fixed r χ w t η =>
    intro h
    exact Prod.ext (Prod.ext h.1 (Subsingleton.elim _ _)) (noErasurePhase 0 χ w h.2)
  | moving r χ w d β ρ =>
    intro h
    exact Prod.ext (Prod.ext h.1 (Subsingleton.elim _ _)) (noErasurePhase _ χ w h.2)

open private measurableSet_top from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.CoordinateClasses

private theorem measurableTopFibre {B : Set Nat.Primes} (a : RadialLogWeights B)
    (phase : PhaseModelData) (t : Circle) :
    MeasurableSet {c : RawCoordinates a phase | coordinateTop phase c.2 = some t} := by
  cases phase with
  | haar =>
    have he : {c : RawCoordinates a .haar | coordinateTop .haar c.2 = some t} = ∅ := by
      ext c
      simp [coordinateTop]
    rw [he]
    exact MeasurableSet.empty
  | fixed => exact measurableSet_top (some t)
  | moving => exact measurableSet_top (some t)

private theorem classRepresentative {B : Set Nat.Primes} (a : RadialLogWeights B)
    (phase : PhaseModelData) (t : Option Circle) :
    ∃ code : RawCoordinates a phase → RawCoordinates a phase,
      Measurable code ∧
      (∀ c, InFibre t c → rawCoordinateRelation a phase c (code c) ∧ InFibre t (code c)) ∧
      ∀ c c', InFibre t c → InFibre t c' →
        (code c = code c' ↔ rawCoordinateRelation a phase c c') := by
  classical
  cases t with
  | none =>
    obtain ⟨code, hm, hr, he⟩ := (CoordinateClasses.coordinateClassCode B a phase none).1
    exact ⟨code, hm, fun c _ => ⟨hr c, by simp [InFibre]⟩, fun c c' _ _ => he c c'⟩
  | some t =>
    let s : Set (RawCoordinates a phase) := {c | coordinateTop phase c.2 = some t}
    have hs : MeasurableSet s := measurableTopFibre a phase t
    obtain ⟨g, hg, hr, he⟩ := (CoordinateClasses.coordinateClassCode B a phase (some t)).2
    let emb : s → RawCoordinates a phase := Subtype.val
    let code := Function.extend emb (emb ∘ g) id
    have hg' : Measurable (emb ∘ g) := measurable_subtype_coe.comp hg
    have happly (c : RawCoordinates a phase) (hc : InFibre (some t) c) :
        code c = (g ⟨c, hc t rfl⟩).val :=
      (Subtype.val_injective.extend_apply (emb ∘ g) id ⟨c, hc t rfl⟩)
    refine ⟨code, (MeasurableEmbedding.subtype_coe hs).measurable_extend hg' measurable_id,
      ?_, ?_⟩
    · intro c hc
      rw [happly c hc]
      exact ⟨hr ⟨c, hc t rfl⟩, fun u hu => by
        cases hu
        exact (g ⟨c, hc t rfl⟩).prop⟩
    · intro c c' hc₁ hc₂
      rw [happly c hc₁, happly c' hc₂, ← Subtype.ext_iff]
      exact he ⟨c, hc₁ t rfl⟩ ⟨c', hc₂ t rfl⟩

private theorem completedField_le_of_factor {Ω U V : Type*}
    [MeasurableSpace Ω] [MeasurableSpace U] [MeasurableSpace V]
    (μ : Measure Ω) (X : Ω → U) (Y : Ω → V) {g : V → U}
    (hg : Measurable g) (he : X =ᵐ[μ] g ∘ Y) :
    completedField μ (MeasurableSpace.comap X inferInstance) ≤
      completedField μ (MeasurableSpace.comap Y inferInstance) := by
  rintro s ⟨_, ⟨u, hu, rfl⟩, hs⟩
  refine ⟨Y ⁻¹' (g ⁻¹' u), ⟨_, hg hu, rfl⟩, hs.trans ?_⟩
  filter_upwards [he] with x hx
  simp only [Set.mem_preimage, Function.comp_apply] at hx ⊢
  rw [hx]

open MeasurableSpace (countableGeneratingSet)

/-- Evaluations on finite intersections of a countable generator distinguish site laws. -/
private abbrev KernelTests := Finset (countableGeneratingSet ℂ)

private instance : Countable (countableGeneratingSet ℂ) :=
  (MeasurableSpace.countable_countableGeneratingSet (α := ℂ)).to_subtype

private def testSet (I : KernelTests) : Set ℂ := ⋂ s ∈ I, (s : Set ℂ)

private theorem measurableTestSet (I : KernelTests) : MeasurableSet (testSet I) := by
  exact MeasurableSet.biInter I.countable_toSet fun s _ => MeasurableSpace.measurableSet_countableGeneratingSet s.prop

private def siteTests (ν : ProbabilityMeasure ℂ) : KernelTests → ℝ≥0∞ :=
  fun I => (ν : Measure ℂ) (testSet I)

private theorem measurableSiteTests : Measurable siteTests :=
  Measurable.of_eval fun I => (Measure.measurable_coe (measurableTestSet I)).comp measurable_subtype_coe

private theorem siteTestsInjective : Injective siteTests := by
  classical
  let G := Set.range testSet
  have hgen : MeasurableSpace.generateFrom G = (inferInstance : MeasurableSpace ℂ) := by
    refine le_antisymm (MeasurableSpace.generateFrom_le ?_) ?_
    · rintro _ ⟨I, rfl⟩
      exact measurableTestSet I
    · rw [← MeasurableSpace.generateFrom_countableGeneratingSet (α := ℂ)]
      apply MeasurableSpace.generateFrom_mono
      intro s hs
      exact ⟨{⟨s, hs⟩}, by simp [testSet]⟩
  have hpi : IsPiSystem G := by
    rintro _ ⟨I, rfl⟩ _ ⟨J, rfl⟩ _
    refine ⟨I ∪ J, ?_⟩
    ext x
    simp only [testSet, Set.mem_iInter, Set.mem_inter_iff, Finset.mem_union]
    constructor
    · intro h
      exact ⟨fun s hs => h s (Or.inl hs), fun s hs => h s (Or.inr hs)⟩
    · rintro ⟨h, h'⟩ s (hs | hs)
      · exact h s hs
      · exact h' s hs
  intro μ ν h
  apply ProbabilityMeasure.toMeasure_injective
  apply ext_of_generate_finite G hgen.symm hpi _ (by simp)
  rintro _ ⟨I, rfl⟩
  exact congrFun h I

/-- Equality in a relatively independent pair makes the observable a function of the common path. -/
private theorem factorThroughKernel {Ω Y V : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    [MeasurableSpace Y] [StandardBorelSpace Y] [MeasurableSpace V] [StandardBorelSpace V] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (S : Ω → Ω) (K : Ω → Path V) (Y₀ : Ω → Y)
    (hS : MeasurePreserving S μ μ) (hK : Measurable K)
    (hY : Measurable Y₀) (hKe : K ∘ S = shift ∘ K)
    (hcompare : ∀ (π : Measure (Ω × Ω)) [IsProbabilityMeasure π],
      MeasurePreserving (Prod.map S S) π π → π.map Prod.fst = μ → π.map Prod.snd = μ →
      (∀ᵐ p ∂π, K p.1 = K p.2) → ∀ᵐ p ∂π, Y₀ p.1 = Y₀ p.2) :
    ∃ g : Path V → Y, Measurable g ∧ Y₀ =ᵐ[μ] g ∘ K := by
  let S_inv (y : Path V) : Path V := fun h => y (h - 1)
  have hi : Measurable S_inv := Measurable.of_eval fun i => measurable_pi_apply (i - 1)
  have his : S_inv ∘ shift =ᵐ[μ.map K] id :=
    ae_of_all _ fun x => funext fun h => congrArg x (sub_add_cancel h 1)
  have hSk := (hK.measurePreserving μ).of_semiconj hS (fun x => congrFun hKe x)
    ShiftLimits.measurable_shift
  have hKe' : K ∘ S =ᵐ[μ] shift ∘ K := ae_of_all _ (congrFun hKe)
  obtain ⟨κ, η, hκ, hη, hdκ, hdη, hπ, hπS⟩ := StationaryCoupling.stationaryCoupling
    μ μ K K S S shift S_inv hK.aemeasurable hK.aemeasurable rfl hS hS hSk hi his hKe' hKe'
  let : IsMarkovKernel κ := hκ
  let : IsMarkovKernel η := hη
  have he : κ =ᵐ[μ.map K] η := by
    exact ConditionalLaws.uniqueness μ K id κ η hK.aemeasurable measurable_id.aemeasurable hdκ hdη
  have heπ : relativeProduct (μ.map K) κ η = relativeProduct (μ.map K) κ κ := by
    apply Measure.comp_congr
    filter_upwards [he] with b hb
    rw [Kernel.prod_apply, Kernel.prod_apply, hb]
  obtain ⟨hprob, hf, hs, hmatch, _⟩ := hπ
  let : IsProbabilityMeasure (relativeProduct (μ.map K) κ η) := hprob
  have hdiag := hcompare _ hπS hf hs hmatch
  rw [heπ] at hdiag
  exact StationaryCoupling.observableFactorization μ K Y₀ κ hK.aemeasurable hY.aemeasurable hdκ hdiag

private theorem measurableInFibre {B : Set Nat.Primes} (a : RadialLogWeights B)
    (phase : PhaseModelData) (t : Option Circle) :
    MeasurableSet {c : RawCoordinates a phase | InFibre t c} := by
  cases t with
  | none => simp [InFibre]
  | some t =>
    have he : {c : RawCoordinates a phase | InFibre (some t) c} =
        {c : RawCoordinates a phase | coordinateTop phase c.2 = some t} := by
      ext c
      simp [InFibre]
    rw [he]
    exact measurableTopFibre a phase t

private theorem classPinskerOfCoupling {A Ω : Type*}
    [MeasurableSpace A] [MeasurableSpace Ω] [StandardBorelSpace Ω]
    {B : Set Nat.Primes} (a : RadialLogWeights B) (phase : PhaseModelData)
    [StandardBorelSpace (RawCoordinates a phase)]
    (μ : ProbabilityMeasure Ω) (S : Ω → Ω) (W : Ω → Path (A × ℂ))
    (C : Path (A × ℂ) → RawCoordinates a phase) (t : Option Circle)
    (K : Path (A × ℂ) → Path (ProbabilityMeasure ℂ)) (ν : ProcessLaw ℂ)
    (hW : Measurable W) (hC : Measurable C) (hK : Measurable K)
    (hS : MeasurePreserving S (μ : Measure Ω) μ)
    (hKe : (K ∘ W) ∘ S = shift ∘ (K ∘ W))
    (hp : MaskPredictionSpec.Conclusions (μ.map W) K ν)
    (ht : ∀ᵐ x ∂(μ : Measure Ω), InFibre t (C (W x)))
    (F : RawCoordinates a phase → Path (ProbabilityMeasure ℂ))
    (hF : Measurable F)
    (hFe : ∀ c c', rawCoordinateRelation a phase c c' → F c = F c')
    (hKf : ∀ᵐ x ∂(μ : Measure Ω), K (W x) = F (C (W x)))
    (hcompare : ∀ (π : Measure (Ω × Ω)) [IsProbabilityMeasure π],
      MeasurePreserving (Prod.map S S) π π →
      π.map Prod.fst = (μ : Measure Ω) → π.map Prod.snd = (μ : Measure Ω) →
      (∀ᵐ p ∂π, K (W p.1) = K (W p.2)) →
      ∀ᵐ p ∂π, rawCoordinateRelation a phase (C (W p.1)) (C (W p.2))) :
    ClassPinsker a phase (μ.map W) ν C t := by
  obtain ⟨code, hc, hcc, hident⟩ := classRepresentative a phase t
  let E (v : Path (ProbabilityMeasure ℂ)) := fun h => siteTests (v h)
  have hmE : Measurable E := Measurable.of_eval fun h => measurableSiteTests.comp (measurable_pi_apply h)
  have heE : Injective E := fun x y he => funext fun h => siteTestsInjective (congrFun he h)
  have hEq : (E ∘ K ∘ W) ∘ S = shift ∘ (E ∘ K ∘ W) := by
    funext x h
    exact congrArg siteTests (congrFun (congrFun hKe x) h)
  obtain ⟨g, hg, hcg⟩ := factorThroughKernel (μ : Measure Ω) S (E ∘ K ∘ W) (code ∘ C ∘ W)
    hS (hmE.comp (hK.comp hW)) (hc.comp (hC.comp hW)) hEq (by
      intro π _ hπ hf hs he
      filter_upwards [hcompare π hπ hf hs (he.mono fun _ h => heE h),
        ae_of_ae_map measurable_fst.aemeasurable (hf.symm ▸ ht),
        ae_of_ae_map measurable_snd.aemeasurable (hs.symm ▸ ht)] with p hr ht₁ ht₂
      exact (hident _ _ ht₁ ht₂).2 hr)
  let P : Measure (Path (A × ℂ)) := μ.map W
  have hP : P = (μ : Measure Ω).map W := rfl
  have ht' : ∀ᵐ x ∂P, InFibre t (C x) := by
    rw [hP]
    exact (ae_map_iff hW.aemeasurable (hC (measurableInFibre a phase t))).2 ht
  have h₁ : code ∘ C =ᵐ[P] (g ∘ E) ∘ K := by
    rw [hP]
    exact (ae_map_iff hW.aemeasurable (measurableSet_eq_fun (hc.comp hC)
      (hg.comp (hmE.comp hK)))).2 hcg
  have h₂ : K =ᵐ[P] F ∘ (code ∘ C) := by
    rw [hP]
    have hmeas := measurableSet_eq_fun (hmE.comp hK) (hmE.comp (hF.comp (hc.comp hC)))
    have h : ∀ᵐ x ∂(μ : Measure Ω), E (K (W x)) = E (F (code (C (W x)))) := by
      filter_upwards [ht, hKf] with x hx hk
      exact congrArg E (hk.trans (hFe _ _ (hcc _ hx).1))
    exact ((ae_map_iff hW.aemeasurable hmeas).2 h).mono fun _ hx => heE hx
  have he : completedField P (MeasurableSpace.comap (code ∘ C) inferInstance) =
      kernelField P K :=
    (le_antisymm (completedField_le_of_factor P _ _ (hg.comp hmE) h₁)
      (completedField_le_of_factor P _ _ hF h₂)).trans (fullField P K).symm
  refine ⟨hp.1, ht', code, hc, hcc, hident, ?_⟩
  change IsPinskerField (μ.map W) _ (completedField P (MeasurableSpace.comap (code ∘ C) inferInstance))
  rw [he]
  exact hp.2.2.2.2.1

private theorem measurableResidueProjection {B : Set Nat.Primes} (a : RadialLogWeights B)
    (phase : PhaseModelData) : Measurable (rawResidueProjection a phase) := by
  refine (Measurable.of_eval fun p => measurable_pi_apply p.val.val).prodMk
    (Measurable.of_eval fun p => ?_)
  let e := badPrimeExponent (coordinateConductor phase) p.val
  let : NeZero (p.val.val ^ e) := ⟨pow_ne_zero _ p.val.prop.ne_zero⟩
  change Measurable (fun z : ProfiniteInt => LocalUniformity.Compatible.residue p.val.val e (z p.val))
  simp_rw [← OrdinaryV89.ProfiniteInt.residue_at_prime_power]
  exact (OrdinaryV89.ProfiniteInt.continuous_residue (p.val.val ^ e)).measurable

private theorem measurablePhaseProjection (phase : PhaseModelData) :
    Measurable (rawPhaseProjection phase) := by
  cases phase with
  | haar => exact measurable_const
  | fixed => exact Measurable.of_eval fun j => measurable_leadingDifference j.val
  | moving => exact Measurable.of_eval fun j => measurable_leadingDifference j.val

private theorem measurableRootedCoordinates {B : Set Nat.Primes} (a : RadialLogWeights B)
    (phase : PhaseModelData) : Measurable (rootedCoordinates a phase) :=
  ((measurableResidueProjection a phase).comp (measurable_pi_apply 0).fst.fst).prodMk
    ((measurablePhaseProjection phase).comp (Measurable.of_eval fun h => (measurable_pi_apply h).fst.snd))

private theorem measurableHaarCoordinates {B : Set Nat.Primes} (a : RadialLogWeights B) :
    Measurable (haarCoordinates a) :=
  ((measurableResidueProjection a .haar).comp (measurable_pi_apply 0).fst).prodMk measurable_const

private theorem measurableRootedK (M : ResidueMask) (r : ℕ+) (ρ : MaskNoise) :
    Measurable (MaskPredictionSpec.rootedK M r ρ) :=
  Measurable.of_eval fun h =>
    ((maskSiteKernel M r ρ h).measurable.comp
      ((measurable_pi_apply 0).fst.fst.prodMk
        (Measurable.of_eval fun i => (measurable_pi_apply i).fst.snd))).subtype_mk

private theorem measurableHaarK (M : ResidueMask) : Measurable (MaskPredictionSpec.haarK M) :=
  Measurable.of_eval fun h =>
    ((haarMaskSiteKernel M h).measurable.comp (measurable_pi_apply 0).fst).subtype_mk

private theorem measurableRootedPath : Measurable MaskPredictionSpec.rootedPath :=
  Measurable.of_eval fun h => (((continuous_id.add continuous_const).measurable.comp
    measurable_fst.fst).prodMk ((measurable_pi_apply h).comp measurable_fst.snd)).prodMk
    ((measurable_pi_apply h).comp measurable_snd)

private theorem measurableHaarPath : Measurable MaskPredictionSpec.haarPath :=
  Measurable.of_eval fun h => ((continuous_id.add continuous_const).measurable.comp
    measurable_fst).prodMk ((measurable_pi_apply h).comp measurable_snd)

private theorem compareRadiusCoordinates {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (S : Ω → Ω) (Z₁ Z₂ : Ω → ProfiniteInt)
    {B : Set Nat.Primes} {a : RadialLogWeights B} {ℓ : ℝ} {M : ResidueMask}
    {D : ProfiniteInt → Circle} (hB : AdmissibleRadial B a)
    (hM : RepresentsRadialMask M B a ℓ D)
    (hS : MeasurePreserving S μ μ) (hZ₁ : AEMeasurable Z₁ μ) (hZ₂ : AEMeasurable Z₂ μ)
    (hstep₁ : ∀ᵐ x ∂μ, Z₁ (S x) = translate 1 (Z₁ x))
    (hstep₂ : ∀ᵐ x ∂μ, Z₂ (S x) = translate 1 (Z₂ x))
    (hrad : ∀ᵐ x ∂μ, ∀ h : ℤ, M.radius (translate h (Z₁ x)) = M.radius (translate h (Z₂ x))) :
    ∀ᵐ x ∂μ, (∀ p : B, residue p.val.val (Z₁ x) = residue p.val.val (Z₂ x)) ∧
      (∀ p : {p : Nat.Primes // p ∉ B}, a p ≠ 0 → Z₁ x p.val = Z₂ x p.val) := by
  obtain ⟨_, _, _, h⟩ := RadialComparison.compareRadii μ S Z₁ Z₂ B B a a ℓ ℓ hB hB
    hS hZ₁ hZ₂ hstep₁ hstep₂ (hrad.mono fun x hx h => by
      simpa only [hM.1, radialAmplitude, RadialSpec.radialRadiusPath] using
        congrArg (fun r : NNReal => (r : ℝ)) (hx h))
  filter_upwards [h] with x hx
  refine ⟨fun p => ?_, fun p hp => ?_⟩
  · exact (sub_eq_zero.mp (by simpa only [map_sub] using hx.1 p)).symm
  · exact (sub_eq_zero.mp (hx.2 p hp)).symm

open private badProjection badProjection_reduce' selfComparison_projection
  from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.CoordinateClasses
open private site_norm radius_live radius_mask_eq
  from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.FiniteTestNecessity
open private normalized_rooted rotate_injective norm_scale
  from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.LiveKernel
open private measurable_scaleMasked from MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.AbstractMask

/-- Recover the good residues and extend the live-site relation to every unit class. -/
private theorem compareRootedCoordinates {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (S : Ω → Ω) (Z₁ Z₂ : Ω → ProfiniteInt)
    {B : Set Nat.Primes} {a : RadialLogWeights B} {ℓ : ℝ} {M : ResidueMask}
    (χ : ModelCharacter) (w : Phase) (r : ℕ+) (ρ : MaskNoise) (k : ℕ)
    (P₁ P₂ : Ω → Path Circle) (hB : AdmissibleRadial B a)
    (hw : AdmissiblePhase w) (hn : ∀ p ∈ B, w p.val = 1)
    (hM : RepresentsRadialMask M B a ℓ (localFactor χ w))
    (hS : MeasurePreserving S μ μ) (hZ₁ : AEMeasurable Z₁ μ) (hZ₂ : AEMeasurable Z₂ μ)
    (hstep₁ : ∀ᵐ x ∂μ, Z₁ (S x) = translate 1 (Z₁ x))
    (hstep₂ : ∀ᵐ x ∂μ, Z₂ (S x) = translate 1 (Z₂ x))
    (hP : ∀ᵐ x ∂μ, IsPhasePolynomial k (P₁ x) ∧ IsPhasePolynomial k (P₂ x))
    (hs : ∀ᵐ x ∂μ, ∀ h : ℤ,
      maskSiteKernel M r ρ h (Z₁ x, P₁ x) = maskSiteKernel M r ρ h (Z₂ x, P₂ x)) :
    ∀ᵐ x ∂μ,
      (∀ p : {p : Nat.Primes // p ∉ B},
        a p ≠ 0 ∨ LocalPairsSpec.localPhasePair χ w p.val ≠ (1, 1) → Z₁ x p.val = Z₂ x p.val) ∧
      phaseCoordinatesRelated k χ w (badProjection B χ.level (Z₁ x))
        (badProjection B χ.level (Z₂ x)) (P₁ x) (P₂ x) := by
  have hrad : ∀ᵐ x ∂μ, ∀ h : ℤ, M.radius (translate h (Z₁ x)) = M.radius (translate h (Z₂ x)) := by
    filter_upwards [hs] with x hx
    intro h
    have hh := congrArg (Measure.map norm) (hx h)
    rw [site_norm, site_norm] at hh
    exact NNReal.coe_injective (MeasureTheory.injective_dirac hh)
  have hmask : ∀ᵐ x ∂μ, ∀ h : ℤ,
      radialMask B (translate h (Z₁ x)) = radialMask B (translate h (Z₂ x)) :=
    hrad.mono fun _ hx h => radius_mask_eq hM hM (hx h)
  have hsignal : ∀ᵐ x ∂μ, ∀ h : ℤ, translate h (Z₁ x) ∈ radialLiveSet B →
      localFactorPath χ w (Z₁ x) h * P₁ x h = localFactorPath χ w (Z₂ x) h * P₂ x h := by
    filter_upwards [hs, hrad] with x hx hr
    intro h hl
    have hp₁ := (radius_live hM _).2 hl
    have hp₂ := (hr h) ▸ hp₁
    have hh : (⟨maskSiteKernel M r ρ h (Z₁ x, P₁ x), inferInstance⟩ : ProbabilityMeasure ℂ) =
        ⟨maskSiteKernel M r ρ h (Z₂ x, P₂ x), inferInstance⟩ :=
      ProbabilityMeasure.toMeasure_injective (hx h)
    have he := congrArg (fun ν => (LiveKernelSpec.normalized ν).map (fun t => t ^ r.val)) hh
    rw [normalized_rooted _ _ _ _ _ hp₁, normalized_rooted _ _ _ _ _ hp₂,
      ShiftLimits.map_power_liftLaw, ShiftLimits.map_power_liftLaw] at he
    simpa [LiveKernelSpec.liveSignal, AbstractMaskSpec.maskPhase, hp₁, hp₂,
      hM.2 _ hp₁, hM.2 _ hp₂, ResidueSpec.localFactorPath] using rotate_injective ρ he
  obtain ⟨_, hc, _⟩ := FiniteTestNecessity.congruence μ S Z₁ Z₂ B χ χ w w k P₁ P₂
    hS hZ₁ hZ₂ hstep₁ hstep₂ hB.1 hw hw (fun p hp => ⟨hn p hp, hn p hp⟩) hP hmask hsignal
  have hl := localComparison μ S Z₁ Z₂ B χ χ w w k P₁ P₂ hS hZ₁ hZ₂
    hstep₁ hstep₂ hB.1 hw hw hP hmask hsignal
  have hr := compareRadiusCoordinates μ S Z₁ Z₂ hB hM hS hZ₁ hZ₂ hstep₁ hstep₂ hrad
  let L := CosetTestSpec.comparisonModulus B k χ χ
  let : NeZero (L : ℕ) := ⟨L.ne_zero⟩
  filter_upwards [hc, hl, hr] with x hx hc hr
  refine ⟨fun p hp => hp.elim (hr.2 p) (fun h => ?_), ?_⟩
  · exact (sub_eq_zero.mp (hc.2.2.1 p.val ⟨p.prop, h⟩)).symm
  · obtain ⟨n, hn⟩ := ZMod.intCast_surjective (residue L.val (Z₁ x))
    have he : (n : ZMod (L : ℕ)) =
        selfComparisonResidue k χ (badProjection B χ.level (Z₁ x)) :=
      hn.trans (selfComparison_projection k χ _).symm
    apply (CoordinateClasses.representatives B k χ w _ _ _ _ n he).2
    refine ⟨fun p => ?_, fun h hh => ?_⟩
    · simpa only [badProjection_reduce'] using hr.1 p
    · have hh' := (hx n hn).2.2 (n + h) hh
      dsimp only at hh'
      rw [show n + h - n = h by abel] at hh'
      simpa only [selfComparison_projection, map_sub] using hh'

private theorem haarSiteNorm (M : ResidueMask) (h : ℤ) (z : ProfiniteInt) :
    (haarMaskSiteKernel M h z).map norm =
      Measure.dirac (M.radius (translate h z) : ℝ) := by
  rw [haarMaskSiteKernelApply]
  have hscale : Measurable (scaleMasked M h z) :=
    (measurable_scaleMasked M h).comp (measurable_const.prodMk measurable_id)
  rw [Measure.map_map continuous_norm.measurable hscale]
  simp only [Function.comp_def, norm_scale, Measure.map_const, measure_univ, one_smul]

private theorem compareHaarCoordinates {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (S : Ω → Ω) (Z₁ Z₂ : Ω → ProfiniteInt)
    {B : Set Nat.Primes} {a : RadialLogWeights B} {ℓ : ℝ} {M : ResidueMask}
    (hB : AdmissibleRadial B a) (hM : RepresentsRadialMask M B a ℓ (fun _ => 1))
    (hS : MeasurePreserving S μ μ) (hZ₁ : AEMeasurable Z₁ μ) (hZ₂ : AEMeasurable Z₂ μ)
    (hstep₁ : ∀ᵐ x ∂μ, Z₁ (S x) = translate 1 (Z₁ x))
    (hstep₂ : ∀ᵐ x ∂μ, Z₂ (S x) = translate 1 (Z₂ x))
    (hs : ∀ᵐ x ∂μ, ∀ h : ℤ, haarMaskSiteKernel M h (Z₁ x) = haarMaskSiteKernel M h (Z₂ x)) :
    ∀ᵐ x ∂μ, rawCoordinates a .haar (Z₁ x) () = rawCoordinates a .haar (Z₂ x) () := by
  have hrad : ∀ᵐ x ∂μ, ∀ h : ℤ, M.radius (translate h (Z₁ x)) = M.radius (translate h (Z₂ x)) := by
    filter_upwards [hs] with x hx
    intro h
    have hh := congrArg (Measure.map norm) (hx h)
    rw [haarSiteNorm, haarSiteNorm] at hh
    exact NNReal.coe_injective (MeasureTheory.injective_dirac hh)
  filter_upwards [compareRadiusCoordinates μ S Z₁ Z₂ hB hM hS hZ₁ hZ₂ hstep₁ hstep₂ hrad] with x hx
  refine Prod.ext (Prod.ext (funext fun p => ?_) (funext fun p => ?_)) rfl
  · exact hx.2 p.val (p.prop.elim id False.elim)
  · have he : badPrimeExponent 1 p.val = 1 := by simp [RawCoordinatesSpec.badPrimeExponent]
    let : NeZero (p.val.val ^ badPrimeExponent 1 p.val) := ⟨pow_ne_zero _ p.val.prop.ne_zero⟩
    have hcast : Injective (ZMod.cast : ZMod (p.val.val ^ badPrimeExponent 1 p.val) → ZMod p.val.val) :=
      ZMod.cast_injective_of_le (by rw [he, pow_one])
    apply hcast
    change (ZMod.cast (badProjection B 1 (Z₁ x) p) : ZMod p.val.val) =
      ZMod.cast (badProjection B 1 (Z₂ x) p)
    rw [badProjection_reduce', badProjection_reduce']
    exact hx.1 p

private def rootedParameters : PhaseModelData → Option (ModelCharacter × Phase)
  | .haar => none
  | .fixed _ χ w .. | .moving _ χ w .. => some (χ, w)

private theorem readPolynomial (phase : PhaseModelData)
    (P : Path Circle) (hP : IsPhasePolynomial (coordinateDegree phase) P) :
    ∃ A : Fin (coordinateDegree phase + 1) → Circle,
      P = binomialPhase A ∧
      (∀ j, leadingDifference j.val P = A j) := by
  obtain ⟨A, hA, _⟩ := (phasePolynomialExpansion _ P).mp hP
  exact ⟨A, hA, fun j => hA ▸ (binomialPhaseCoordinates _ A).2 j⟩

private def polynomialFromCoordinates : (phase : PhaseModelData) → RawPhaseCoordinates phase → Path Circle
  | .haar, _ => fun _ => 1
  | .fixed .., A | .moving .., A => binomialPhase A

private theorem recoverPolynomial (phase : PhaseModelData) {χ w}
    (hphase : rootedParameters phase = some (χ, w))
    {P : Path Circle} (hP : IsPhasePolynomial (coordinateDegree phase) P) :
    polynomialFromCoordinates phase (rawPhaseProjection phase P) = P := by
  obtain ⟨A, hA, he⟩ := readPolynomial phase P hP
  cases phase with
  | haar => cases hphase
  | fixed =>
    change binomialPhase (fun j => leadingDifference j.val P) = P
    rw [funext he, ← hA]
  | moving =>
    change binomialPhase (fun j => leadingDifference j.val P) = P
    rw [funext he, ← hA]

private theorem topFromPolynomial (phase : PhaseModelData) {χ w}
    (hphase : rootedParameters phase = some (χ, w)) (P : Path Circle) :
    coordinateTop phase (rawPhaseProjection phase P) = some (leadingDifference (coordinateDegree phase) P) := by
  cases phase <;> first | rfl | cases hphase

private theorem relationFromComparison {B : Set Nat.Primes} (a : RadialLogWeights B)
    (phase : PhaseModelData) {χ w} (hphase : rootedParameters phase = some (χ, w))
    (z z' : ProfiniteInt) (P P' : Path Circle)
    (hP : IsPhasePolynomial (coordinateDegree phase) P)
    (hP' : IsPhasePolynomial (coordinateDegree phase) P')
    (hg : ∀ p : {p : Nat.Primes // p ∉ B},
      a p ≠ 0 ∨ LocalPairsSpec.localPhasePair χ w p.val ≠ (1, 1) → z p.val = z' p.val)
    (hr : phaseCoordinatesRelated (coordinateDegree phase) χ w
      (badProjection B χ.level z) (badProjection B χ.level z') P P') :
    rawCoordinateRelation a phase (rawCoordinates a phase z (rawPhaseProjection phase P))
      (rawCoordinates a phase z' (rawPhaseProjection phase P')) := by
  have e := recoverPolynomial phase hphase hP
  have e' := recoverPolynomial phase hphase hP'
  cases phase with
  | haar => cases hphase
  | fixed r χ' w' t η =>
    have hp : (χ', w') = (χ, w) := Option.some.inj hphase
    cases hp
    refine ⟨funext fun p => hg p.val p.prop, ?_⟩
    change phaseCoordinatesRelated 0 χ w (badProjection B χ.level z) (badProjection B χ.level z')
      (polynomialFromCoordinates (.fixed r χ w t η) (rawPhaseProjection (.fixed r χ w t η) P))
      (polynomialFromCoordinates (.fixed r χ w t η) (rawPhaseProjection (.fixed r χ w t η) P'))
    rw [e, e']
    exact hr
  | moving r χ' w' d β ρ =>
    have hp : (χ', w') = (χ, w) := Option.some.inj hphase
    cases hp
    refine ⟨funext fun p => hg p.val p.prop, ?_⟩
    change phaseCoordinatesRelated (coordinateDegree (.moving r χ w d β ρ)) χ w (badProjection B χ.level z) (badProjection B χ.level z')
      (polynomialFromCoordinates (.moving r χ w d β ρ) (rawPhaseProjection (.moving r χ w d β ρ) P))
      (polynomialFromCoordinates (.moving r χ w d β ρ) (rawPhaseProjection (.moving r χ w d β ρ) P'))
    rw [e, e']
    exact hr

private abbrev rootedBranch (r : ℕ+) (ρ : MaskNoise) (k : ℕ)
    (τ : ProbabilityMeasure Circle) : Option Circle → Branch
  | none => .rooted r ρ k τ
  | some t => .frozen r ρ k t

private def rootedSample (r : ℕ+) (ρ : MaskNoise) (k : ℕ) (τ : ProbabilityMeasure Circle) :
    (t : Option Circle) → (rootedBranch r ρ k τ t).Sample → MaskBackground × Path ℂ
  | none => Prod.snd
  | some _ => id

open private ae_rooted_polynomial from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.FiniteTestNecessity
open private measurable_phasePolynomial background_phasePolynomial
  from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.MaskStationary
open private translate_zero from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.MaskPrediction

private theorem frozenPolynomial (M : ResidueMask) (r : ℕ+) (ρ : MaskNoise) (k : ℕ) (t : Circle) :
    ∀ᵐ x ∂(frozenMaskJointKernel M r ρ k t), IsPhasePolynomial k x.1.2 := by
  rw [((maskDisintegration M r ρ k).1 t).1]
  exact Measure.ae_compProd_of_ae_fst _ (measurable_snd (measurable_phasePolynomial k))
    (background_phasePolynomial k t)

private theorem rootedSamplePolynomial (M : ResidueMask) (r : ℕ+) (ρ : MaskNoise)
    (k : ℕ) (τ : ProbabilityMeasure Circle) (t : Option Circle) :
    let D := rootedBranch r ρ k τ t
    ∀ᵐ x ∂(D.joint M : Measure D.Sample),
      IsPhasePolynomial k (rootedSample r ρ k τ t x).1.2 := by
  cases t with
  | none => exact (ae_rooted_polynomial M r ρ k τ).mono fun _ h => h.1
  | some t => exact frozenPolynomial M r ρ k t

private theorem rootedSampleTop (M : ResidueMask) (r : ℕ+) (ρ : MaskNoise)
    (k : ℕ) (τ : ProbabilityMeasure Circle) (t : Option Circle) :
    let D := rootedBranch r ρ k τ t
    ∀ᵐ x ∂(D.joint M : Measure D.Sample),
      ∀ u, t = some u → leadingDifference k (rootedSample r ρ k τ t x).1.2 = u := by
  cases t with
  | none => exact ae_of_all _ fun _ _ h => by cases h
  | some t =>
    exact (((maskDisintegration M r ρ k).1 t).2).mono fun _ hx _ hu => by
      cases hu
      exact hx

private theorem rootedSamplePrediction (M : ResidueMask) (r : ℕ+) (ρ : MaskNoise)
    (k : ℕ) (τ : ProbabilityMeasure Circle) (t : Option Circle) :
    let D := rootedBranch r ρ k τ t
    let W := MaskPredictionSpec.rootedPath ∘ rootedSample r ρ k τ t
    MaskPredictionSpec.Conclusions ((D.joint M).map W) (MaskPredictionSpec.rootedK M r ρ)
      (D.observedLaw M) := by
  cases t with
  | none => exact (MaskPrediction.rooted M r ρ k τ).1
  | some t => exact (MaskPrediction.frozen M r ρ k t).1

private theorem rootedSampleRead (r : ℕ+) (ρ : MaskNoise)
    (k : ℕ) (τ : ProbabilityMeasure Circle) (t : Option Circle) :
    let D := rootedBranch r ρ k τ t
    let Q := rootedSample r ρ k τ t
    Measurable Q ∧ (∀ x, (Q x).1.1 = D.residue x) ∧
      (∀ x, (Q (D.step x)).1 = backgroundStep (Q x).1) := by
  cases t with
  | none => exact ⟨measurable_snd, fun _ => rfl, fun _ => rfl⟩
  | some t => exact ⟨measurable_id, fun _ => rfl, fun _ => rfl⟩

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1700000 in
private theorem rootedClass {B : Set Nat.Primes} (a : RadialLogWeights B) (ℓ : ℝ)
    (phase : PhaseModelData) [StandardBorelSpace (RawCoordinates a phase)]
    (χ : ModelCharacter) (w : Phase) (hphase : rootedParameters phase = some (χ, w))
    (M : ResidueMask) (r : ℕ+) (ρ : MaskNoise) (τ : ProbabilityMeasure Circle)
    (t : Option Circle) (hB : AdmissibleRadial B a) (hw : AdmissiblePhase w)
    (hn : ∀ p ∈ B, w p.val = 1) (hM : RepresentsRadialMask M B a ℓ (localFactor χ w))
    (hF₀ : CoordinateObservationFactors a phase M
      (fun z A => CoordinateClassesSpec.liveSignal M χ w z (polynomialFromCoordinates phase A))
      (fun z A => CoordinateClassesSpec.phaseSiteLaw M r ρ z (polynomialFromCoordinates phase A))) :
    let D := rootedBranch r ρ (coordinateDegree phase) τ t
    let W := MaskPredictionSpec.rootedPath ∘ rootedSample r ρ (coordinateDegree phase) τ t
    ClassPinsker a phase ((D.joint M).map W) (D.observedLaw M) (rootedCoordinates a phase) t := by
  intro D W
  let k := coordinateDegree phase
  let Q := rootedSample r ρ k τ t
  let μ := D.joint M
  let P : D.Sample → Path Circle := fun x => (Q x).1.2
  let K := MaskPredictionSpec.rootedK M r ρ
  let C := rootedCoordinates a phase
  let : StandardBorelSpace D.Sample := by dsimp [D]; cases t <;> infer_instance
  obtain ⟨hQ, hQz, hQs⟩ := rootedSampleRead r ρ k τ t
  have hW : Measurable W := measurableRootedPath.comp hQ
  have hZ : Measurable D.residue := measurable_residue D
  have hP : ∀ᵐ x ∂(μ : Measure D.Sample), IsPhasePolynomial k (P x) :=
    rootedSamplePolynomial M r ρ k τ t
  have hCread (x : D.Sample) :
      C (W x) = rawCoordinates a phase (D.residue x) (rawPhaseProjection phase (P x)) := by
    change rawCoordinates a phase (translate 0 (Q x).1.1) (rawPhaseProjection phase (P x)) = _
    rw [translate_zero, hQz]
  have hKread (x : D.Sample) (h : ℤ) :
      K (W x) h = CoordinateClassesSpec.phaseSiteLaw M r ρ (D.residue x) (P x) h := by
    rw [← hQz x]
    exact rootedPath_site M r ρ (Q x) h
  have hstep (x : D.Sample) : D.residue (D.step x) = translate 1 (D.residue x) := by
    rw [← hQz (D.step x), hQs, ← hQz x]
    rfl
  have hKe : (K ∘ W) ∘ D.step = shift ∘ (K ∘ W) := by
    funext x h
    change K (W (D.step x)) h = K (W x) (h + 1)
    rw [hKread, hKread, ← hQz (D.step x), ← hQz x]
    apply ProbabilityMeasure.toMeasure_injective
    change maskSiteKernel M r ρ h (Q (D.step x)).1 = maskSiteKernel M r ρ (h + 1) (Q x).1
    rw [hQs]
    exact (maskKernelEquivariance M r ρ).1 h (Q x).1
  have hp : MaskPredictionSpec.Conclusions (μ.map W) K (D.observedLaw M) :=
    rootedSamplePrediction M r ρ k τ t
  have ht : ∀ᵐ x ∂(μ : Measure D.Sample), InFibre t (C (W x)) := by
    filter_upwards [rootedSampleTop M r ρ k τ t] with x hx
    rw [hCread, InFibre]
    intro u hu
    exact (topFromPolynomial phase hphase (P x)).trans (congrArg some (hx u hu))
  obtain ⟨F₀, hF₀m, hF₀e, hF₀ae⟩ := hF₀
  let F (c : RawCoordinates a phase) (h : ℤ) := (F₀ c h).2.2
  have hF : Measurable F := Measurable.of_eval fun h => ((measurable_pi_apply h).comp hF₀m).snd.snd
  have hFae : ∀ᵐ x ∂(μ : Measure D.Sample), K (W x) = F (C (W x)) := by
    have ha := ae_of_ae_map hZ.aemeasurable ((residue_law D M).symm ▸ hF₀ae)
    filter_upwards [ha, hP] with x hx hPx
    funext h
    rw [hKread, hCread]
    have he := congrArg (fun p : ℝ × (Circle ⊕ Unit) × ProbabilityMeasure ℂ => p.2.2)
      (hx (rawPhaseProjection phase (P x)) h)
    rw [recoverPolynomial phase hphase hPx] at he
    exact he.symm
  refine classPinskerOfCoupling a phase μ D.step W C t K (D.observedLaw M)
    hW (measurableRootedCoordinates a phase) (measurableRootedK M r ρ)
    (branch_stationary D M) hKe hp ht F hF
    (fun c c' he => congrArg (fun f h => (f h).2.2) (hF₀e c c' he)) hFae ?_
  intro π _ hπ hf hs he
  let Z₁ : D.Sample × D.Sample → ProfiniteInt := D.residue ∘ Prod.fst
  let Z₂ : D.Sample × D.Sample → ProfiniteInt := D.residue ∘ Prod.snd
  have hP₁ := ae_of_ae_map measurable_fst.aemeasurable (hf.symm ▸ hP)
  have hP₂ := ae_of_ae_map measurable_snd.aemeasurable (hs.symm ▸ hP)
  have hsite : ∀ᵐ x ∂π, ∀ h : ℤ, maskSiteKernel M r ρ h (Z₁ x, P x.1) =
      maskSiteKernel M r ρ h (Z₂ x, P x.2) := by
    filter_upwards [he] with x hx
    intro h
    have hh := congrFun hx h
    rw [hKread, hKread] at hh
    exact congrArg ProbabilityMeasure.toMeasure hh
  have hc := compareRootedCoordinates π (Prod.map D.step D.step) Z₁ Z₂ χ w r ρ k
    (P ∘ Prod.fst) (P ∘ Prod.snd) hB hw hn hM hπ (hZ.comp measurable_fst).aemeasurable
    (hZ.comp measurable_snd).aemeasurable (ae_of_all _ fun p => hstep p.1)
    (ae_of_all _ fun p => hstep p.2) (hP₁.and hP₂) hsite
  filter_upwards [hc, hP₁, hP₂] with x hx hp₁ hp₂
  rw [hCread, hCread]
  exact relationFromComparison a phase hphase _ _ _ _ hp₁ hp₂ hx.1 hx.2

private theorem haarClass {B : Set Nat.Primes} (a : RadialLogWeights B) (ℓ : ℝ)
    (M : ResidueMask) (hB : AdmissibleRadial B a)
    (hM : RepresentsRadialMask M B a ℓ (fun _ => 1)) :
    ClassPinsker a .haar ((haarMaskJointLaw M).map MaskPredictionSpec.haarPath) (haarMaskLaw M)
      (haarCoordinates a) none := by
  let μ := haarMaskJointLaw M
  let W := MaskPredictionSpec.haarPath
  let C := haarCoordinates a
  let K := MaskPredictionSpec.haarK M
  have hCread (x : ProfiniteInt × Path ℂ) : C (W x) = rawCoordinates a .haar x.1 () := by
    change rawCoordinates a .haar (translate 0 x.1) () = _
    rw [translate_zero]
  have hKread (x : ProfiniteInt × Path ℂ) (h : ℤ) :
      K (W x) h = CoordinateClassesSpec.haarSiteLaw M x.1 h := haarPath_site M x h
  have hKe : (K ∘ W) ∘ haarJointStep = shift ∘ (K ∘ W) := by
    funext x h
    change K (W (haarJointStep x)) h = K (W x) (h + 1)
    rw [hKread, hKread]
    exact ProbabilityMeasure.toMeasure_injective ((haarMaskKernelEquivariance M).1 h x.1)
  obtain ⟨F₀, hF₀m, hF₀e, hF₀ae⟩ := CoordinateClasses.coordinateObservation B a ℓ .haar hB M hM
  let F (c : RawCoordinates a .haar) (h : ℤ) := (F₀ c h).2.2
  have hF : Measurable F := Measurable.of_eval fun h => ((measurable_pi_apply h).comp hF₀m).snd.snd
  have hFae : ∀ᵐ x ∂(μ : Measure (ProfiniteInt × Path ℂ)), K (W x) = F (C (W x)) := by
    have ha := ae_of_ae_map measurable_fst.aemeasurable ((residue_law .haar M).symm ▸ hF₀ae)
    filter_upwards [ha] with x hx
    funext h
    rw [hCread, hKread]
    exact (congrArg (fun p : ℝ × (Circle ⊕ Unit) × ProbabilityMeasure ℂ => p.2.2) (hx () h)).symm
  refine classPinskerOfCoupling a .haar μ haarJointStep W C none K (haarMaskLaw M)
    measurableHaarPath (measurableHaarCoordinates a) (measurableHaarK M)
    (haarMaskStationary M).1 hKe (MaskPrediction.haar M).1
    (ae_of_all _ fun _ => by simp [InFibre])
    F hF (fun c c' he => congrArg (fun f h => (f h).2.2) (hF₀e c c' he)) hFae ?_
  intro π _ hπ _ _ he
  let Z₁ : (ProfiniteInt × Path ℂ) × (ProfiniteInt × Path ℂ) → ProfiniteInt := fun x => x.1.1
  let Z₂ : (ProfiniteInt × Path ℂ) × (ProfiniteInt × Path ℂ) → ProfiniteInt := fun x => x.2.1
  have hsite : ∀ᵐ x ∂π, ∀ h : ℤ, haarMaskSiteKernel M h (Z₁ x) =
      haarMaskSiteKernel M h (Z₂ x) := by
    filter_upwards [he] with x hx
    intro h
    have hh := congrFun hx h
    rw [hKread, hKread] at hh
    exact congrArg ProbabilityMeasure.toMeasure hh
  filter_upwards [compareHaarCoordinates π (Prod.map haarJointStep haarJointStep) Z₁ Z₂
    hB hM hπ measurable_fst.fst.aemeasurable measurable_snd.fst.aemeasurable
    (ae_of_all _ fun _ => rfl) (ae_of_all _ fun _ => rfl) hsite] with x hx
  rw [hCread, hCread]
  exact hx

private theorem rootedConclusion {B : Set Nat.Primes} (a : RadialLogWeights B) (ℓ : ℝ)
    (phase : PhaseModelData) [StandardBorelSpace (RawCoordinates a phase)]
    (χ : ModelCharacter) (w : Phase) (hphase : rootedParameters phase = some (χ, w))
    (M : ResidueMask) (r : ℕ+) (ρ : MaskNoise) (m : TopLawSpec.PhaseModel)
    (hdegree : m.degree = coordinateDegree phase)
    (hB : AdmissibleRadial B a) (hw : AdmissiblePhase w)
    (hn : ∀ p ∈ B, w p.val = 1) (hM : RepresentsRadialMask M B a ℓ (localFactor χ w))
    (hF : CoordinateObservationFactors a phase M
      (fun z A => CoordinateClassesSpec.liveSignal M χ w z (polynomialFromCoordinates phase A))
      (fun z A => CoordinateClassesSpec.phaseSiteLaw M r ρ z (polynomialFromCoordinates phase A))) :
    RootedConclusion a phase (maskLaw M r ρ m.degree (complexTopLaw m)) M r ρ m := by
  let τ := complexTopLaw m
  let k := m.degree
  have hr t := rootedClass a ℓ phase χ w hphase M r ρ τ t hB hw hn hM hF
  have hτ : (τ : Measure Circle) = LeadingErgodicSpec.modelTopLaw m := rfl
  refine ⟨?_, ?_, fun t => ⟨fun ht => (LeadingErgodic.frozenErgodic M r ρ k t ht).2, ?_, ?_⟩⟩
  · change ClassPinsker a phase
      ((maskJointLaw M r ρ k τ).map (MaskPredictionSpec.rootedPath ∘ Prod.snd))
      (maskLaw M r ρ k τ) (rootedCoordinates a phase) none
    rw [show k = coordinateDegree phase from hdegree]
    exact hr none
  · rw [hτ]
    exact (LeadingErgodic.modelErgodic m M r ρ).mono fun _ h => h.2
  · change ClassPinsker a phase
      (ProbabilityMeasure.map
        (⟨frozenMaskJointKernel M r ρ k t, inferInstance⟩ : ProbabilityMeasure (MaskBackground × Path ℂ))
        MaskPredictionSpec.rootedPath)
      (frozenMaskLaw M r ρ k t) (rootedCoordinates a phase) (some t)
    rw [show k = coordinateDegree phase from hdegree]
    exact hr (some t)
  · exact ((MaskPrediction.frozen M r ρ k t).2.1).trans (MaskPrediction.rooted M r ρ k τ).2.1.symm

theorem coordinates : Coordinates := by
  intro B a ℓ phase m ν hm
  have hmask := complexModelUsesMask B a ℓ phase hm
  have hB := hm.1
  dsimp only [ν, m] at ⊢
  cases phase with
  | haar =>
    obtain ⟨M, hM, he⟩ := hmask
    exact ⟨M, hM, he.symm ▸ haarClass a ℓ M hB hM⟩
  | fixed r χ w t η =>
    obtain ⟨M, ρ, hM, hρ, he⟩ := hmask
    have hw := hm.2.1
    have hn := hm.2.2.2
    have hF := CoordinateClasses.coordinateObservation B a ℓ (.fixed r χ w t η) hB hw hn M ρ hM hρ
    have h := rootedConclusion a ℓ (.fixed r χ w t η) χ w rfl M r ρ (.fixed t η)
      rfl hB hw hn hM hF
    exact ⟨M, ρ, hM, hρ, he.symm ▸ h⟩
  | moving r χ w d β ρ =>
    obtain ⟨M, σ, hM, hσ, he⟩ := hmask
    have hw := hm.2.1.1
    have hn := hm.2.2.2
    have hF := CoordinateClasses.coordinateObservation B a ℓ (.moving r χ w d β ρ) hB hw hn M σ hM hσ
    have h := rootedConclusion a ℓ (.moving r χ w d β ρ) χ w rfl M r σ (.moving d β)
      rfl hB hw hn hM hF
    exact ⟨M, σ, hM, hσ, he.symm ▸ h⟩

end
end ComplexShiftLimits.PinskerCoordinates
