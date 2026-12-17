import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.VectorEquivalence
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.VectorAmbiguity
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.MaskedKernel
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.TopLaw
import Batteries.Tactic.OpenPrivate

open Filter MeasureTheory
open scoped ENNReal

namespace ComplexShiftLimits.VectorEquivalence

noncomputable section

open ShiftSpec (Path)
open ResidueSpec (ProfiniteInt residueHaar translate)
open JointMaskedSpec
open NoiseSpec (Torus torusCharacter torusFourierMoment)
open LatticeSpec (ExponentVector latticeRowMap)
open LatticeKernelSpec (torusSection)
open VectorAmbiguitySpec (degrees localFactors active signal ambiguity)
open ApproximateSelectorSpec (LowerCoefficients fixedTopPaths)
open MaskedKernelSpec (BackgroundLetter siteObservation siteLaw SupportedOn)
open VectorEquivalenceSpec (lowerLaw frozenSignal frozenLawEqStatement)
open ShiftLimits.ProcessSpec (iid)

open private measurable_observation character_mul character_lift character_of_agree
  integral_off_lattice from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.MaskedKernel
open private measurable_localFactors binomial_mul from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.VectorAmbiguity
open private character_continuous from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.TorusFibre

variable {s b l : ℕ}

set_option maxHeartbeats 800000

attribute [local irreducible] JointMaskedSpec.jointMaskedMultiplier

local notation "maskRadius" => JointMaskedSpec.jointMaskedRadius
local notation "maskLive" => JointMaskedSpec.jointMaskedLive
local notation "maskPhase" => JointMaskedSpec.jointMaskedPhase
local notation "unitPhase" => JointMaskedSpec.unitPart
local notation "siteNoiseLaw" => JointMaskedSpec.jointMaskedSiteNoiseLaw
local notation "fourierMoment" => NoiseSpec.torusFourierMoment

private local instance : TopLawSpec.haar.IsHaarMeasure := by
  change OrdinaryV89.AffineRecords.circleLaw.IsHaarMeasure
  unfold OrdinaryV89.AffineRecords.circleLaw
  infer_instance

private instance (d : JointMaskedModelData s b l) : IsProbabilityMeasure (lowerLaw d) := by
  unfold lowerLaw
  infer_instance

abbrev frozenLaw := @VectorEquivalenceSpec.frozenLaw

private theorem observation_measurable (d : JointMaskedModelData s b l)
    (a : BackgroundLetter b l) : Measurable (siteObservation d a) := by
  let f : BackgroundLetter b l × JointMaskedSpec.JointMaskedSiteNoise d → Fin s → ℂ :=
    fun p => siteObservation d p.1 p.2
  have hf : Measurable f := measurable_observation d
  let g : JointMaskedSpec.JointMaskedSiteNoise d →
      BackgroundLetter b l × JointMaskedSpec.JointMaskedSiteNoise d := Prod.mk a
  have hg : Measurable g := measurable_prodMk_left
  simpa only [f, g, Function.comp_def] using hf.comp hg

private theorem site_radii (d : JointMaskedModelData s b l) (a : BackgroundLetter b l) :
    ∀ᵐ w ∂(siteLaw d a : Measure (Fin s → ℂ)), ∀ j, ‖w j‖ = maskRadius d a.1 j := by
  rw [siteLaw, ProbabilityMeasure.toMeasure_map]
  have hm : MeasurableSet {w : Fin s → ℂ | ∀ j, ‖w j‖ = maskRadius d a.1 j} := by
    rw [show {w : Fin s → ℂ | ∀ j, ‖w j‖ = maskRadius d a.1 j} =
      ⋂ j, {w : Fin s → ℂ | ‖w j‖ = maskRadius d a.1 j} by ext w; simp]
    exact MeasurableSet.iInter fun j =>
      measurableSet_eq_fun (measurable_pi_apply (X := fun _ : Fin s => ℂ) j).norm measurable_const
  exact ((ae_map_iff (observation_measurable d a).aemeasurable hm).2
    (Eventually.of_forall fun g j => ComplexShiftLimits.jointMaskedLetterRadius d _ _ j))

private theorem site_moments (d : JointMaskedModelData s b l) (a : BackgroundLetter b l)
    (v : ExponentVector s) (hv : SupportedOn (maskLive d a.1) v) :
    (∀ u : ExponentVector (b + l), latticeRowMap d.phase.basis u = v →
      fourierMoment ((siteLaw d a).map (fun w j => unitPhase (w j))) v =
        (torusCharacter v (maskPhase d a.1) : ℂ) *
        (torusCharacter u a.2.2 : ℂ) *
        fourierMoment (JointModelSpec.jointNoiseLaw d.phase) u) ∧
    (v ∉ d.phase.lattice →
      fourierMoment ((siteLaw d a).map (fun w j => unitPhase (w j))) v = 0) := by
  classical
  let phase (w : Fin s → ℂ) : Torus s := fun j => unitPhase (w j)
  let Y (g : JointMaskedSiteNoise d) : Torus s :=
    torusSection d.phase.basis (a.2.2 * g.1) * (g.2 : Torus s)
  have hphase : Measurable phase :=
    Measurable.of_eval fun j => ComplexShiftLimits.unitPartMeasurable.comp (measurable_pi_apply j)
  have hc : Measurable (fun y : Torus s => (torusCharacter v y : ℂ)) :=
    (continuous_subtype_val.comp (character_continuous v)).measurable
  have hp (g : JointMaskedSiteNoise d) :
      torusCharacter v (phase (siteObservation d a g)) =
        torusCharacter v (maskPhase d a.1 * Y g) := by
    apply character_of_agree
    intro j
    by_cases hj : j ∈ maskLive d a.1
    · exact Or.inr ⟨rfl, (ComplexShiftLimits.jointMaskedLetterPhase d a.1 (Y g) j).trans
        (ite_eq_left hj)⟩
    · exact Or.inl ⟨hv j hj, hv j hj⟩
  have he :
      fourierMoment ((siteLaw d a).map phase) v =
        (torusCharacter v (maskPhase d a.1) : ℂ) *
          ∫ g, (torusCharacter v (Y g) : ℂ) ∂(siteNoiseLaw d : Measure _) := by
    unfold NoiseSpec.torusFourierMoment
    rw [ProbabilityMeasure.toMeasure_map,
      integral_map hphase.aemeasurable hc.aestronglyMeasurable, siteLaw,
      ProbabilityMeasure.toMeasure_map]
    have hmc : Measurable (fun w : Fin s → ℂ => (torusCharacter v (phase w) : ℂ)) :=
      hc.comp hphase
    rw [integral_map (observation_measurable d a).aemeasurable hmc.aestronglyMeasurable]
    simp only [hp, character_mul, Circle.coe_mul, integral_const_mul]
  change (∀ u, latticeRowMap d.phase.basis u = v →
    fourierMoment ((siteLaw d a).map phase) v = _) ∧
    (v ∉ d.phase.lattice → fourierMoment ((siteLaw d a).map phase) v = 0)
  constructor
  · intro u hu
    rw [he, ← hu]
    simp_rw [Y, character_lift, character_mul u, Circle.coe_mul, integral_const_mul, mul_assoc]
    have hf : MeasurePreserving (Prod.fst : JointMaskedSiteNoise d → Torus (b + l))
        (siteNoiseLaw d : Measure _) (JointModelSpec.jointNoiseLaw d.phase : Measure _) :=
      measurePreserving_fst
        (μ := (JointModelSpec.jointNoiseLaw d.phase : Measure (Torus (b + l))))
        (ν := (LatticeKernelSpec.torusKernelHaar d.phase.basis :
          Measure (LatticeSpec.torusKernel d.phase.basis)))
    have hm : Measurable (fun y : Torus (b + l) => (torusCharacter u y : ℂ)) :=
      (continuous_subtype_val.comp (character_continuous u)).measurable
    have hi := integral_map hf.measurable.aemeasurable hm.aestronglyMeasurable
      (μ := (siteNoiseLaw d : Measure _))
    rw [hf.map_eq] at hi
    simp only [NoiseSpec.torusFourierMoment]
    rw [hi]
  · intro hn
    rw [he, integral_off_lattice d v hn a.2.2, mul_zero]

private theorem site_eq (d : JointMaskedModelData s b l) (z z' : ProfiniteInt)
    (P R : Torus (b + l))
    (hr : ∀ j, maskRadius d z j = maskRadius d z' j)
    (hs : ∀ u, active d z u →
      signal d u z = signal d u z' * torusCharacter u R) :
    siteLaw d (z, 0, localFactors d z * P) =
      siteLaw d (z', 0, localFactors d z' * (P * R)) := by
  let a : BackgroundLetter b l := (z, 0, localFactors d z * P)
  let a' : BackgroundLetter b l := (z', 0, localFactors d z' * (P * R))
  change siteLaw d a = siteLaw d a'
  have hr' : ∀ᵐ w ∂(siteLaw d a' : Measure (Fin s → ℂ)),
      ∀ j, ‖w j‖ = maskRadius d z j :=
    (site_radii d a').mono fun w hw j => (hw j).trans (hr j).symm
  apply MaskedKernel.determinedByLiveFourier (maskRadius d z)
    (siteLaw d a) (siteLaw d a') (site_radii d a) hr'
  intro v hv
  have hv' : SupportedOn (maskLive d z') v := by
    intro j hj
    apply hv j
    change ¬ 0 < maskRadius d z' j at hj
    change ¬ 0 < maskRadius d z j
    rwa [hr j]
  have h₁ := site_moments d a v hv
  have h₂ := site_moments d a' v hv'
  by_cases hl : v ∈ d.phase.lattice
  · have hmem : v ∈ LinearMap.range (latticeRowMap d.phase.basis) :=
      (latticeRowMap_range d.phase.basis).symm ▸ hl
    obtain ⟨u, hu⟩ := hmem
    rw [h₁.1 u hu, h₂.1 u hu]
    by_cases hν : fourierMoment (JointModelSpec.jointNoiseLaw d.phase) u = 0
    · simp [hν]
    have ha : active d z u := ⟨hν, fun j hj => by
      by_contra hj'
      exact hj (congrFun hu j |>.trans (hv j hj'))⟩
    have hsignal := congrArg (fun x : Circle => (x : ℂ)) (hs u ha)
    change (torusCharacter v (maskPhase d z) : ℂ) *
      (torusCharacter u (localFactors d z * P) : ℂ) * _ =
        (torusCharacter v (maskPhase d z') : ℂ) *
          (torusCharacter u (localFactors d z' * (P * R)) : ℂ) * _
    simp only [character_mul, Circle.coe_mul]
    simp only [signal, Circle.coe_mul] at hsignal
    change (torusCharacter (latticeRowMap d.phase.basis u) (maskPhase d z) : ℂ) *
      (torusCharacter u (localFactors d z) : ℂ) =
        ((torusCharacter (latticeRowMap d.phase.basis u) (maskPhase d z') : ℂ) *
          (torusCharacter u (localFactors d z') : ℂ)) * (torusCharacter u R : ℂ) at hsignal
    rw [hu] at hsignal
    calc
      _ = ((torusCharacter v (maskPhase d z) : ℂ) *
          (torusCharacter u (localFactors d z) : ℂ)) *
            (torusCharacter u P : ℂ) *
            fourierMoment (JointModelSpec.jointNoiseLaw d.phase) u := by ring
      _ = _ := by rw [hsignal]; ring
  · rw [h₁.2 hl, h₂.2 hl]

private theorem paths_mul (k : Fin (b + l) → ℕ) (T t : Torus (b + l))
    (q r : LowerCoefficients k) (h : ℤ) :
    (fun i => fixedTopPaths (T * t) (q * r) i h) =
      (fun i => fixedTopPaths T q i h) * (fun i => fixedTopPaths t r i h) := by
  funext i
  change TopCoordinatesSpec.binomialPhase (Fin.lastCases ((T * t) i) ((q * r) i)) h =
    TopCoordinatesSpec.binomialPhase (Fin.lastCases (T i) (q i)) h *
      TopCoordinatesSpec.binomialPhase (Fin.lastCases (t i) (r i)) h
  rw [← Pi.mul_apply, ← binomial_mul]
  congr 2
  funext j
  induction j using Fin.lastCases <;> simp

private theorem lower_mul_preserving (d : JointMaskedModelData s b l)
    (r : LowerCoefficients (degrees d)) :
    MeasurePreserving (fun q : LowerCoefficients (degrees d) => q * r) (lowerLaw d) (lowerLaw d) :=
  measurePreserving_pi _ _ fun i =>
    measurePreserving_pi _ _ fun j => measurePreserving_mul_right TopLawSpec.haar (r i j)

private abbrev Lower (d : JointMaskedModelData s b l) := LowerCoefficients (degrees d)
private abbrev NoisePath (d : JointMaskedModelData s b l) := Path (JointMaskedSiteNoise d)

private def noiseLaw (d : JointMaskedModelData s b l) : Measure (NoisePath d) :=
  iid (siteNoiseLaw d)

private instance (d : JointMaskedModelData s b l) : IsProbabilityMeasure (noiseLaw d) := by
  unfold noiseLaw
  infer_instance

private def frozenSample (d : JointMaskedModelData s b l) (T : Torus (b + l))
    (x : ProfiniteInt × Lower d × NoisePath d) : Path (Fin s → ℂ) :=
  fun h => siteObservation d (translate h x.1, 0, frozenSignal d T x.1 x.2.1 h) (x.2.2 h)

private theorem frozenSample_measurable (d : JointMaskedModelData s b l) (T : Torus (b + l)) :
    Measurable (frozenSample d T) := by
  apply Measurable.of_eval
  intro h
  let Ω := ProfiniteInt × Lower d × NoisePath d
  have hz : Measurable (fun x : Ω => translate h x.1) :=
    ((continuous_id.add continuous_const).measurable : Measurable (translate h)).comp
      measurable_fst
  have hpath : Measurable (fixedTopPaths (k := degrees d) T) :=
    (ComplexShiftLimits.continuousFixedTopPaths (degrees d) T).measurable
  have hphase : Measurable (fun q : Lower d => fun i => fixedTopPaths T q i h) := by
    apply Measurable.of_eval
    intro i
    exact (measurable_pi_apply h).comp ((measurable_pi_apply i).comp hpath)
  have hq : Measurable (fun x : Ω => fun i => fixedTopPaths T x.2.1 i h) :=
    hphase.comp (measurable_fst.comp measurable_snd)
  have hs : Measurable (fun x : Ω => frozenSignal d T x.1 x.2.1 h) :=
    ((measurable_localFactors d).comp hz).mul hq
  have ha : Measurable (fun x : Ω => (translate h x.1, (0 : ℝ), frozenSignal d T x.1 x.2.1 h)) :=
    hz.prodMk (measurable_const.prodMk hs)
  have hg : Measurable (fun x : Ω => x.2.2 h) :=
    (measurable_pi_apply h).comp (measurable_snd.comp measurable_snd)
  let f : BackgroundLetter b l × JointMaskedSpec.JointMaskedSiteNoise d → Fin s → ℂ :=
    fun p => siteObservation d p.1 p.2
  have hf : Measurable f := measurable_observation d
  unfold frozenSample
  simpa only [f, Function.comp_def] using hf.comp (ha.prodMk hg)

private theorem noise_map (d : JointMaskedModelData s b l) (T : Torus (b + l))
    (z : ProfiniteInt) (q : Lower d) :
    (noiseLaw d).map (fun g => frozenSample d T (z, q, g)) =
      Measure.infinitePi (fun h : ℤ =>
        (siteLaw d (translate h z, 0, frozenSignal d T z q h) : Measure (Fin s → ℂ))) :=
  Measure.infinitePi_map_pi _ (fun h => observation_measurable d (translate h z, 0, frozenSignal d T z q h))

private theorem fiber_eq (d : JointMaskedModelData s b l) (T₁ T₂ : Torus (b + l))
    (z z' : ProfiniteInt) (r : Lower d)
    (hr : ∀ h j, maskRadius d (translate h z) j = maskRadius d (translate h z') j)
    (hs : ∀ h u, active d (translate h z) u →
      signal d u (translate h z) =
        signal d u (translate h z') * torusCharacter u (fun i => fixedTopPaths (T₂ / T₁) r i h))
    (A : Set (Path (Fin s → ℂ))) (hA : MeasurableSet A) :
    ((lowerLaw d).prod (noiseLaw d)) (Prod.mk z ⁻¹' (frozenSample d T₁ ⁻¹' A)) =
      ((lowerLaw d).prod (noiseLaw d)) (Prod.mk z' ⁻¹' (frozenSample d T₂ ⁻¹' A)) := by
  let F (T : Torus (b + l)) (w : ProfiniteInt) (q : Lower d) :=
    noiseLaw d ((fun g => frozenSample d T (w, q, g)) ⁻¹' A)
  have hf (T : Torus (b + l)) (w : ProfiniteInt) : Measurable (F T w) :=
    measurable_measure_prodMk_left
      (((frozenSample_measurable d T).comp measurable_prodMk_left) hA)
  have he (q : Lower d) : F T₁ z q = F T₂ z' (q * r) := by
    have hm (T : Torus (b + l)) (w : ProfiniteInt) (x : Lower d) :
        Measurable (fun g => frozenSample d T (w, x, g)) :=
      ((frozenSample_measurable d T).comp measurable_prodMk_left).comp measurable_prodMk_left
    simp only [F, ← Measure.map_apply (hm _ _ _) hA, noise_map]
    apply congrArg (fun μ : Measure (Path (Fin s → ℂ)) => μ A)
    apply congrArg Measure.infinitePi
    funext h
    apply congrArg ProbabilityMeasure.toMeasure
    have hp : T₁ * (T₂ / T₁) = T₂ := by rw [mul_comm, div_mul_cancel]
    unfold frozenSignal
    rw [← hp, paths_mul]
    exact site_eq d _ _ _ _ (hr h) (hs h)
  rw [Measure.prod_apply (measurable_prodMk_left (x := z) (frozenSample_measurable d T₁ hA)),
    Measure.prod_apply (measurable_prodMk_left (x := z') (frozenSample_measurable d T₂ hA))]
  change (∫⁻ q, F T₁ z q ∂lowerLaw d) = ∫⁻ q, F T₂ z' q ∂lowerLaw d
  simp_rw [he]
  exact (lower_mul_preserving d r).lintegral_comp (hf T₂ z')

/-- Once the residue is fixed, one exact polynomial witness translates the
lower Haar coefficients. The resulting equality of residue-conditioned laws
can then be integrated without choosing the witnesses measurably. -/
theorem frozenLawEq : frozenLawEqStatement := by
  intro s b l d T₁ T₂ hT
  obtain ⟨p, hp, ht⟩ := hT
  change VectorAmbiguitySpec.admissible d p at hp
  change p.2 = T₂ / T₁ at ht
  let a := p.1.toAdd
  have hr : ∀ᵐ z ∂residueHaar, ∀ h j,
      maskRadius d (translate h z) j = maskRadius d (translate h (z + a)) j := by
    apply ae_all_iff.2
    intro h
    have hshift : MeasurePreserving (translate h) residueHaar residueHaar :=
      measurePreserving_add_right residueHaar (ResidueSpec.diagonal h)
    refine (hshift.quasiMeasurePreserving.ae hp.1).mono fun z hz j => ?_
    have he : translate h (z + a) = translate h z + a := by
      change (z + a) + ResidueSpec.diagonal h = (z + ResidueSpec.diagonal h) + a
      exact add_right_comm _ _ _
    rw [he]
    exact hz j
  apply ProbabilityMeasure.toMeasure_injective
  ext A hA
  change ((residueHaar.prod ((lowerLaw d).prod (noiseLaw d))).map (frozenSample d T₁)) A =
    ((residueHaar.prod ((lowerLaw d).prod (noiseLaw d))).map (frozenSample d T₂)) A
  let H (T : Torus (b + l)) (z : ProfiniteInt) :=
    ((lowerLaw d).prod (noiseLaw d)) (Prod.mk z ⁻¹' (frozenSample d T ⁻¹' A))
  have hm (T : Torus (b + l)) : Measurable (H T) :=
    measurable_measure_prodMk_left (frozenSample_measurable d T hA)
  rw [Measure.map_apply (frozenSample_measurable d T₁) hA,
    Measure.map_apply (frozenSample_measurable d T₂) hA,
    Measure.prod_apply (frozenSample_measurable d T₁ hA),
    Measure.prod_apply (frozenSample_measurable d T₂ hA)]
  change (∫⁻ z, H T₁ z ∂residueHaar) = ∫⁻ z, H T₂ z ∂residueHaar
  refine (lintegral_congr_ae ?_).trans
    ((measurePreserving_add_right residueHaar a).lintegral_comp (hm T₂))
  filter_upwards [hr, hp.2] with z hz hQ
  obtain ⟨Q, hQ, htest⟩ := hQ
  obtain ⟨r, re⟩ := (ComplexShiftLimits.fixedTopPathsRange (degrees d) p.2 Q).2 hQ
  rw [← re, ht] at htest
  exact fiber_eq d T₁ T₂ z (z + a) r hz htest A hA

end

end ComplexShiftLimits.VectorEquivalence
