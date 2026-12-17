import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.MaskedKernel
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.JointMasked
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.LatticeLift
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.AtomicEntropy
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.Recovery
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.ZeroBackground
import Batteries.Tactic.OpenPrivate

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace ComplexShiftLimits.MaskedKernel

noncomputable section

open MaskedKernelSpec
open ShiftSpec (Path ProcessLaw)
open LatticeKernelSpec (torusSection)
open private measurableSiteSample measurableLetterPhase measurableLetter
  measurableMultiplier measurableTranslate measurableSampleLaw from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.JointMasked
open private character_sum character_smul character_continuous torusLaw_eq_of_fourier
  from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.TorusFibre

variable {s b l : ℕ}

set_option maxHeartbeats 800000

private theorem character_mul (v : ExponentVector s) (x y : Torus s) :
    torusCharacter v (x * y) = torusCharacter v x * torusCharacter v y := by
  simp [torusCharacter, NoiseSpec.torusCharacter, mul_zpow, Finset.prod_mul_distrib]

private theorem character_of_agree (v w : ExponentVector s) (x y : Torus s)
    (h : ∀ j, v j = 0 ∧ w j = 0 ∨ v j = w j ∧ x j = y j) :
    torusCharacter v x = torusCharacter w y := by
  apply Finset.prod_congr rfl
  intro j _
  rcases h j with ⟨hv, hw⟩ | ⟨hv, hw⟩ <;> simp [hv, hw]

private theorem character_lift (d : JointMaskedModelData s b l)
    (u : ExponentVector (b + l)) (y : Torus (b + l)) (e : torusKernel d.phase.basis) :
    torusCharacter (latticeRowMap d.phase.basis u)
      (torusSection d.phase.basis y * (e : Torus s)) = torusCharacter u y := by
  rw [latticeRowMap_apply, character_sum]
  simp only [character_smul]
  have he : torusProjection d.phase.basis (e : Torus s) = 1 := e.property
  have hp : torusProjection d.phase.basis
      (torusSection d.phase.basis y * (e : Torus s)) = y := by
    rw [map_mul, (canonicalTorusSection d.phase.basis).2 y, he, mul_one]
  exact Finset.prod_congr rfl (fun i _ => congrArg (fun z : Torus (b+l) => z i ^ u i) hp)

private theorem integral_off_lattice (d : JointMaskedModelData s b l)
    (v : ExponentVector s) (hv : v ∉ d.phase.lattice) (S : Torus (b + l)) :
    (∫ g : JointMaskedSiteNoise d,
      (torusCharacter v (torusSection d.phase.basis (S * g.1) * (g.2 : Torus s)) : ℂ)
      ∂(jointMaskedSiteNoiseLaw d : Measure _)) = 0 := by
  obtain ⟨z, hz, hn⟩ : ∃ z ∈ torusKernel d.phase.basis, torusCharacter v z ≠ 1 := by
    by_contra! ha
    exact hv ((torusKernelAnnihilator d.phase.basis v).mp ha)
  let e : torusKernel d.phase.basis := ⟨z, hz⟩
  let T : JointMaskedSiteNoise d → JointMaskedSiteNoise d := Prod.map id (fun a => e * a)
  let f : JointMaskedSiteNoise d → ℂ :=
    fun g => (torusCharacter v (torusSection d.phase.basis (S * g.1) * (g.2 : Torus s)) : ℂ)
  have hT : MeasurePreserving T (jointMaskedSiteNoiseLaw d : Measure _)
      (jointMaskedSiteNoiseLaw d : Measure _) :=
    (MeasurePreserving.id _).prod (measurePreserving_mul_left _ e)
  have hc : Continuous (fun y : Torus s => (torusCharacter v y : ℂ)) :=
    continuous_subtype_val.comp (character_continuous v)
  have hf : Measurable f := hc.measurable.comp
    (((LatticeKernelSpec.measurable_torusSection _).comp
      (measurable_const.mul measurable_fst)).mul (measurable_subtype_coe.comp measurable_snd))
  have heq (g) : f (T g) = (torusCharacter v z : ℂ) * f g := by
    change (torusCharacter v (torusSection d.phase.basis (S * g.1) *
      (z * (g.2 : Torus s))) : ℂ) = _
    rw [show torusSection d.phase.basis (S * g.1) * (z * (g.2 : Torus s)) =
      z * (torusSection d.phase.basis (S * g.1) * (g.2 : Torus s)) by ac_rfl,
      character_mul, Circle.coe_mul]
  change (∫ g, f g ∂(jointMaskedSiteNoiseLaw d : Measure _)) = 0
  have hh := integral_map hT.measurable.aemeasurable hf.aestronglyMeasurable
    (μ := (jointMaskedSiteNoiseLaw d : Measure _))
  rw [hT.map_eq] at hh
  simp_rw [heq, integral_const_mul] at hh
  by_contra h
  exact hn (Subtype.ext (mul_right_cancel₀ h (hh.symm.trans (one_mul _).symm)))

theorem liveFourier : liveFourierStatement := by
  classical
  intro s b l d h x v z hv
  let S := jointMaskedSignal d x h
  let Y (g : JointMaskedSiteNoise d) :=
    torusSection d.phase.basis (S * g.1) * (g.2 : Torus s)
  have hY : Measurable Y := ((LatticeKernelSpec.measurable_torusSection _).comp
    (measurable_const.mul measurable_fst)).mul (measurable_subtype_coe.comp measurable_snd)
  have hchar : Continuous (fun y : Torus s => (torusCharacter v y : ℂ)) :=
    continuous_subtype_val.comp (character_continuous v)
  have hsample := (measurableSiteSample d h).comp (measurable_prodMk_left (x := x))
  have hphase (g : JointMaskedSiteNoise d) :
      torusCharacter v (fun j => unitPart (jointMaskedSiteSample d h x g j)) =
        torusCharacter v (jointMaskedPhase d z * Y g) := by
    apply character_of_agree
    intro j
    by_cases hj : j ∈ jointMaskedLive d z
    · exact Or.inr ⟨rfl, by
        change unitPart (jointMaskedLetter d z (Y g) j) = jointMaskedPhase d z j * Y g j
        exact (jointMaskedLetterPhase d z (Y g) j).trans (ite_eq_left hj)⟩
    · exact Or.inl ⟨hv j hj, hv j hj⟩
  have hmoment : torusFourierMoment (jointMaskedPhaseSiteLaw d h x) v =
      (torusCharacter v (jointMaskedPhase d z) : ℂ) *
        ∫ g, (torusCharacter v (Y g) : ℂ) ∂(jointMaskedSiteNoiseLaw d : Measure _) := by
    change (∫ w, (torusCharacter v w : ℂ) ∂(jointMaskedPhaseSiteLaw d h x : Measure _)) = _
    have hsam : Measurable (jointMaskedSiteSample d h x) := hsample
    change (∫ w, (torusCharacter v w : ℂ) ∂
      ((jointMaskedSiteNoiseLaw d : Measure (JointMaskedSiteNoise d)).map
        (jointMaskedSiteSample d h x)).map (fun w j => unitPart (w j))) = _
    rw [integral_map (measurableLetterPhase (s := s)).aemeasurable hchar.aestronglyMeasurable]
    have hmc : Measurable (fun w : Fin s → ℂ =>
        (torusCharacter v (fun j => unitPart (w j)) : ℂ)) :=
      hchar.measurable.comp measurableLetterPhase
    rw [integral_map hsam.aemeasurable hmc.aestronglyMeasurable]
    simp only [hphase, character_mul, Circle.coe_mul, integral_const_mul]
  constructor
  · intro u hu
    have hm : Continuous (fun y : Torus (b+l) => (torusCharacter u y : ℂ)) :=
      continuous_subtype_val.comp (character_continuous u)
    change torusFourierMoment (jointMaskedPhaseSiteLaw d h x) v = _
    rw [hmoment, ← hu]
    simp_rw [Y, character_lift, character_mul u, Circle.coe_mul, integral_const_mul]
    have hfst : MeasurePreserving (Prod.fst : JointMaskedSiteNoise d → Torus (b+l))
        (jointMaskedSiteNoiseLaw d : Measure (JointMaskedSiteNoise d))
        (JointModelSpec.jointNoiseLaw d.phase : Measure (Torus (b+l))) :=
      measurePreserving_fst
        (μ := (JointModelSpec.jointNoiseLaw d.phase : Measure (Torus (b+l))))
        (ν := (LatticeKernelSpec.torusKernelHaar d.phase.basis : Measure (torusKernel d.phase.basis)))
    have he := integral_map hfst.measurable.aemeasurable hm.aestronglyMeasurable
      (μ := (jointMaskedSiteNoiseLaw d : Measure _))
    rw [hfst.map_eq] at he
    rw [← he, mul_assoc]
    rfl
  · intro h
    change torusFourierMoment (jointMaskedPhaseSiteLaw d _ x) v = 0
    rw [hmoment, integral_off_lattice d v h S, mul_zero]

private theorem map_comp {A B C : Type*} [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace C] (μ : ProbabilityMeasure A) {f : A → B} {g : B → C}
    (hf : Measurable f) (hg : Measurable g) : (μ.map f).map g = μ.map (g ∘ f) := by
  apply ProbabilityMeasure.toMeasure_injective
  simpa only [ProbabilityMeasure.toMeasure_map] using
    Measure.map_map hg hf (μ := (μ : Measure A))

theorem determinedByLiveFourier : determinedByLiveFourierStatement := by
  classical
  intro s A μ ν hμ hν h
  let phase (w : Fin s → ℂ) : Torus s := fun j => unitPart (w j)
  let restore (y : Torus s) (j : Fin s) : ℂ := (A j : ℂ) * (y j : ℂ)
  have hp : Measurable phase := measurableLetterPhase
  have hr : Measurable restore := Measurable.of_eval fun j =>
    measurable_const.mul (measurable_subtype_coe.comp (measurable_pi_apply j))
  have hrestore (w : Fin s → ℂ) (hw : ∀ j, ‖w j‖ = A j) : restore (phase w) = w := by
    funext j
    change (A j : ℂ) * (unitPart (w j) : ℂ) = w j
    rw [← hw j, unitPartDecomposition]
  have hrμ : (μ.map phase).map restore = μ := by
    apply ProbabilityMeasure.toMeasure_injective
    simp only [ProbabilityMeasure.toMeasure_map, Measure.map_map hr hp]
    rw [Measure.map_congr (show restore ∘ phase =ᵐ[(μ : Measure _)] id from hμ.mono hrestore), Measure.map_id]
  have hrν : (ν.map phase).map restore = ν := by
    apply ProbabilityMeasure.toMeasure_injective
    simp only [ProbabilityMeasure.toMeasure_map, Measure.map_map hr hp]
    rw [Measure.map_congr (show restore ∘ phase =ᵐ[(ν : Measure _)] id from hν.mono hrestore), Measure.map_id]
  suffices he : μ.map phase = ν.map phase by rw [← hrν, ← he, hrμ]
  apply torusLaw_eq_of_fourier
  intro v
  let w : ExponentVector s := fun j => if 0 < A j then v j else 0
  have hw : SupportedOn {j | 0 < A j} w := fun j hj => ite_eq_right hj
  have hcut (y : Fin s → ℂ) (hy : ∀ j, ‖y j‖ = A j) :
      torusCharacter v (phase y) = torusCharacter w (phase y) := by
    apply Finset.prod_congr rfl
    intro j _
    by_cases hj : 0 < A j
    · simp [w, hj]
    · have hz : y j = 0 := by
        by_contra hh
        exact hj (hy j ▸ norm_pos_iff.mpr hh)
      simp [w, hj, phase, hz, JointMaskedSpec.unitPart]
  have hmoment (ξ : ProbabilityMeasure (Fin s → ℂ))
      (hξ : ∀ᵐ y ∂(ξ : Measure (Fin s → ℂ)), ∀ j, ‖y j‖ = A j) :
      torusFourierMoment (ξ.map phase) v =
        torusFourierMoment (ξ.map phase) w := by
    have hc (v : ExponentVector s) : Continuous (fun y : Torus s => (torusCharacter v y : ℂ)) :=
      continuous_subtype_val.comp (character_continuous v)
    unfold torusFourierMoment NoiseSpec.torusFourierMoment
    rw [ProbabilityMeasure.toMeasure_map, integral_map hp.aemeasurable
      (hc v).aestronglyMeasurable,
      integral_map hp.aemeasurable
      (hc w).aestronglyMeasurable]
    exact integral_congr_ae (hξ.mono fun y hy => congrArg Subtype.val (hcut y hy))
  rw [hmoment _ hμ, hmoment _ hν]
  exact h w hw

/-- All coordinates of a site kernel have the radii fixed by the residue. -/
theorem siteLawRadii (d : JointMaskedModelData s b l) (h : ℤ) (x : JointMaskedBackground d) :
    ∀ᵐ w ∂(jointMaskedSiteLaw d h x : Measure (Fin s → ℂ)),
      ∀ j, ‖w j‖ = jointMaskedRadius d (ResidueSpec.translate h x.1) j := by
  have hm := (measurableSiteSample d h).comp
    (measurable_prodMk_left (β := JointMaskedSiteNoise d) (x := x))
  have hs : Measurable (jointMaskedSiteSample d h x) := hm
  change ∀ᵐ w ∂((jointMaskedSiteNoiseLaw d : Measure (JointMaskedSiteNoise d)).map
    (jointMaskedSiteSample d h x)), _
  apply (ae_map_iff hs.aemeasurable ?_).2
  · exact Filter.Eventually.of_forall fun g j => jointMaskedLetterRadius d _ _ j
  · have hmeas (j : Fin s) : MeasurableSet {w : Fin s → ℂ |
        ‖w j‖ = jointMaskedRadius d (ResidueSpec.translate h x.1) j} :=
      measurableSet_eq_fun (measurable_pi_apply (X := fun _ : Fin s => ℂ) j).norm measurable_const
    have he : {w : Fin s → ℂ | ∀ j, ‖w j‖ = jointMaskedRadius d (ResidueSpec.translate h x.1) j} =
        ⋂ j : Fin s, {w : Fin s → ℂ | ‖w j‖ = jointMaskedRadius d (ResidueSpec.translate h x.1) j} := by
      ext w
      simp
    rw [he]
    exact MeasurableSet.iInter hmeas

/-- The radii and live phase moments specify the complex kernel at each site. -/
theorem siteLawDetermined (d : JointMaskedModelData s b l) (h : ℤ)
    (x : JointMaskedBackground d) (ν : ProbabilityMeasure (Fin s → ℂ))
    (hr : ∀ᵐ w ∂(ν : Measure (Fin s → ℂ)), ∀ j,
      ‖w j‖ = jointMaskedRadius d (ResidueSpec.translate h x.1) j)
    (hm : ∀ v, SupportedOn (jointMaskedLive d (ResidueSpec.translate h x.1)) v →
      torusFourierMoment (ν.map (fun w j => unitPart (w j))) v =
        torusFourierMoment (jointMaskedPhaseSiteLaw d h x) v) :
    ν = jointMaskedSiteLaw d h x :=
  determinedByLiveFourier _ _ _ hr (siteLawRadii d h x) hm

attribute [local irreducible] JointMaskedSpec.jointMaskedMultiplier

private theorem siteEntropyAt (d : JointMaskedModelData s b l) (a : BackgroundLetter b l) :
    EntropySpec.atomicEntropy (siteLaw d a) =
      EntropySpec.atomicEntropy (liveNoiseLaw d (jointMaskedLive d a.1)) := by
  let I := jointMaskedLive d a.1
  let B := d.phase.basis
  let r := torusSection B a.2.2
  let k (g : Torus (b + l)) : torusKernel B :=
    ⟨(torusSection B (a.2.2 * g))⁻¹ * (r * torusSection B g), by
      change torusProjection B ((torusSection B (a.2.2 * g))⁻¹ *
        (r * torusSection B g)) = 1
      rw [map_mul, map_inv, map_mul]
      unfold r
      simp_rw [show ∀ y, torusProjection B (torusSection B y) = y from (canonicalTorusSection B).2]
      exact inv_mul_cancel _⟩
  have hk : Measurable k := (((LatticeKernelSpec.measurable_torusSection B).comp
    (measurable_const.mul measurable_id)).inv.mul
      (measurable_const.mul (LatticeKernelSpec.measurable_torusSection B))).subtype_mk
  let T (g : JointMaskedSiteNoise d) : JointMaskedSiteNoise d := (g.1, k g.1 * g.2)
  have hT : MeasurePreserving T (jointMaskedSiteNoiseLaw d : Measure _)
      (jointMaskedSiteNoiseLaw d : Measure _) :=
    (MeasurePreserving.id _).skew_product
      ((hk.comp measurable_fst).mul measurable_snd)
      (Filter.Eventually.of_forall fun g => (measurePreserving_mul_left _ (k g)).map_eq)
  classical
  let F (y : I → Circle) (j : Fin s) : ℂ :=
    if hj : j ∈ I then jointMaskedMultiplier d a.1 j * (r j : ℂ) * (y ⟨j, hj⟩ : ℂ)
    else 0
  have hF : Measurable F := Measurable.of_eval fun j => by
    by_cases hj : j ∈ I
    · rw [show (fun (c : I → Circle) => F c j) = fun c =>
          jointMaskedMultiplier d a.1 j * (r j : ℂ) * (c ⟨j, hj⟩ : ℂ) from
        funext fun c => dite_eq_left hj]
      exact (measurable_subtype_coe.comp (measurable_pi_apply (⟨j, hj⟩ : I))).const_mul _
    · simp [F, hj]
  have hFi : Function.Injective F := by
    intro y w hw
    funext j
    have hA : jointMaskedMultiplier d a.1 j ≠ 0 := norm_pos_iff.mp j.property
    have hr : (r j : ℂ) ≠ 0 := by
      intro he
      simpa using congrArg norm he
    have hcoord := congrFun hw j.val
    simp only [F, dite_eq_left j.property, Subtype.coe_eta] at hcoord
    exact Subtype.ext (mul_left_cancel₀ (mul_ne_zero hA hr) hcoord)
  let proj (g : JointMaskedSiteNoise d) : I → Circle := fun j =>
    (torusSection B g.1 * (g.2 : Torus s)) j.val
  have hproj : Measurable proj := Measurable.of_eval fun j =>
    (measurable_pi_apply j.val).comp
      (((LatticeKernelSpec.measurable_torusSection B).comp measurable_fst).mul
        (measurable_subtype_coe.comp measurable_snd))
  have hcomp : siteObservation d a ∘ T = F ∘ proj := by
    funext g j
    have hy : torusSection B (a.2.2 * g.1) * ((k g.1 * g.2 : torusKernel B) : Torus s) =
        r * (torusSection B g.1 * (g.2 : Torus s)) := by
      rw [Subgroup.coe_mul]
      change torusSection B (a.2.2 * g.1) *
        (((torusSection B (a.2.2 * g.1))⁻¹ * (r * torusSection B g.1)) * (g.2 : Torus s)) = _
      rw [← mul_assoc, mul_inv_cancel_left, mul_assoc]
    change jointMaskedLetter d a.1 (torusSection B (a.2.2 * g.1) *
      ((k g.1 * g.2 : torusKernel B) : Torus s)) j = F (proj g) j
    rw [hy]
    by_cases hj : j ∈ I
    · simp [F, proj, hj, JointMaskedSpec.jointMaskedLetter, Circle.coe_mul, mul_assoc]
    · have hz : jointMaskedMultiplier d a.1 j = 0 := by
        by_contra hn
        exact hj (norm_pos_iff.mpr hn)
      simp [F, hj, JointMaskedSpec.jointMaskedLetter, hz]
  have hobs : Measurable (siteObservation d a) :=
    (measurableLetter d).comp (measurable_const.prodMk
      (((LatticeKernelSpec.measurable_torusSection B).comp
        (measurable_const.mul measurable_fst)).mul
        (measurable_subtype_coe.comp measurable_snd)))
  have hlaw : siteLaw d a = (liveNoiseLaw d I).map F := by
    apply ProbabilityMeasure.toMeasure_injective
    simp only [siteLaw, liveNoiseLaw, ProbabilityMeasure.toMeasure_map]
    rw [Measure.map_map hF hproj, ← hcomp, ← Measure.map_map hobs hT.measurable, hT.map_eq]
  rw [hlaw]
  exact AtomicEntropy.embeddingInvariant _ (hF.measurableEmbedding hFi)

theorem siteEntropy : siteEntropyStatement := by
  intro s b l d h x
  exact siteEntropyAt d (ResidueSpec.translate h x.1, x.2.1, jointMaskedSignal d x h)

private abbrev baseLaw (d : JointMaskedModelData s b l) :
    ProbabilityMeasure (JointMaskedBackground d) :=
  ⟨ResidueSpec.residueHaar.prod ((PolynomialSpec.unitIntervalUniform : Measure ℝ).prod
    (JointModelSpec.jointLowerAngleLaw d.phase : Measure _)), inferInstance⟩

private def rawBackground (d : JointMaskedModelData s b l) (x : JointMaskedBackground d) :
    Path (BackgroundLetter b l) :=
  fun h => (ResidueSpec.translate h x.1, x.2.1, JointModelSpec.jointPhaseWord d.phase x.2.1 x.2.2 h)

open private lowerAnglesExp measurable_evaluateLowerPhases productHaar from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.PolynomialStationary
open private residueTranslationPreserving from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.ZeroBackground

open PolynomialStationarySpec (lowerPhaseHaar translateLowerPhases evaluateLowerPhases)
open ShiftLimits.ProcessSpec (Stationary)
open ShiftLimits (stationary_iff_measurePreserving measurable_shift)

private abbrev LowerPhases (d : JointMaskedModelData s b l) :=
  (i : Fin l) → Fin (d.phase.degree i : ℕ) → Circle

private instance (k : ShiftSpec.Positive) :
    IsProbabilityMeasure (lowerPhaseHaar k) :=
  inferInstanceAs (IsProbabilityMeasure (productHaar (k : ℕ)))

private def phaseInputLaw (d : JointMaskedModelData s b l) : Measure (LowerPhases d) :=
  Measure.pi fun i => productHaar (d.phase.degree i : ℕ)

private instance (d : JointMaskedModelData s b l) :
    IsProbabilityMeasure (phaseInputLaw d) := by unfold phaseInputLaw; infer_instance

private def phaseBackground (d : JointMaskedModelData s b l)
    (x : ProfiniteInt × ℝ × LowerPhases d) : Path (BackgroundLetter b l) :=
  fun h => (ResidueSpec.translate h x.1, x.2.1, Fin.append
    (fun i => PolynomialSpec.fixedPhasePath (d.phase.t i) (d.phase.η i) x.2.1 h)
    (fun i => evaluateLowerPhases (d.phase.degree i) (d.phase.β i) x.2.1 (x.2.2 i) h))

private theorem measurable_phaseBackground (d : JointMaskedModelData s b l) :
    Measurable (phaseBackground d) := by
  apply Measurable.of_eval
  intro h
  refine ((measurableTranslate h).comp measurable_fst).prodMk
    ((measurable_fst.comp measurable_snd).prodMk ?_)
  apply Measurable.of_eval
  intro i
  refine Fin.addCases ?_ ?_ i
  · intro j
    simp only [Fin.append_left]
    exact measurable_const.mul (Circle.exp.continuous.measurable.comp
      (measurable_const.mul (Real.measurable_log.comp (measurable_fst.comp measurable_snd))))
  · intro j
    simp only [Fin.append_right]
    exact (measurable_pi_apply h).comp ((measurable_evaluateLowerPhases _ _).comp
      ((measurable_fst.comp measurable_snd).prodMk
        ((measurable_pi_apply j).comp (measurable_snd.comp measurable_snd))))

private theorem backgroundAngles (d : JointMaskedModelData s b l) :
    MeasurePreserving (fun x : JointMaskedBackground d =>
      (x.1, x.2.1, fun i j => Circle.exp (x.2.2 i j))) (baseLaw d : Measure _)
      (ResidueSpec.residueHaar.prod ((PolynomialSpec.unitIntervalUniform : Measure ℝ).prod
        (phaseInputLaw d))) :=
  (MeasurePreserving.id _).prod ((MeasurePreserving.id _).prod
    (measurePreserving_pi _ _ fun i => lowerAnglesExp (d.phase.degree i)))

private theorem rawBackground_eq (d : JointMaskedModelData s b l) :
    rawBackground d = fun x => phaseBackground d (x.1, x.2.1, fun i j => Circle.exp (x.2.2 i j)) := by
  funext x h
  unfold rawBackground phaseBackground
  refine Prod.ext rfl (Prod.ext rfl ?_)
  funext i
  refine Fin.addCases ?_ ?_ i
  · intro j
    simp [JointModelSpec.jointPhaseWord]
  · intro j
    simp only [JointModelSpec.jointPhaseWord, Fin.append_right]
    exact (evaluateLowerPhasesExp _ _ _ _ _).symm

private theorem measurable_rawBackground (d : JointMaskedModelData s b l) :
    Measurable (rawBackground d) := by
  rw [rawBackground_eq]
  exact (measurable_phaseBackground d).comp (backgroundAngles d).measurable

private theorem phaseShift (d : JointMaskedModelData s b l) :
    MeasurePreserving (fun x : ℝ × LowerPhases d =>
      (x.1, fun i => translateLowerPhases (d.phase.degree i) (d.phase.β i) x.1 1 (x.2 i)))
      ((PolynomialSpec.unitIntervalUniform : Measure ℝ).prod (phaseInputLaw d))
      ((PolynomialSpec.unitIntervalUniform : Measure ℝ).prod (phaseInputLaw d)) := by
  refine (MeasurePreserving.id _).skew_product (g := fun (u : ℝ) (z : LowerPhases d) i =>
    translateLowerPhases (d.phase.degree i) (d.phase.β i) u 1 (z i)) ?_ ?_
  · apply Measurable.of_eval
    intro i
    apply Measurable.of_eval
    intro j
    change Measurable (fun x : ℝ × LowerPhases d =>
      translateLowerPhases (d.phase.degree i) (d.phase.β i) x.1 1 (x.2 i) j)
    simp only [translateLowerPhases]
    apply Measurable.mul
    · apply Circle.exp.continuous.measurable.comp
      unfold PolynomialSpec.leadingPhaseCoefficient
      exact measurable_const.mul
        (measurable_const.div (measurable_const.mul (measurable_fst.pow_const _)))
    · have hcoord (k : Fin (d.phase.degree i : ℕ)) :
          Measurable (fun x : ℝ × LowerPhases d => x.2 i k) :=
        (measurable_pi_apply k).comp ((measurable_pi_apply i).comp measurable_snd)
      exact (hcoord j).mul (Finset.measurable_prod _ fun k _ => (hcoord k).pow_const _)
  · exact Filter.Eventually.of_forall fun u =>
      (measurePreserving_pi _ _ fun i => translateLowerPhasesPreserving
        (d.phase.degree i) (d.phase.β i) u 1).map_eq

private theorem translate_translate (h : ℤ) (z : ProfiniteInt) :
    ResidueSpec.translate h (ResidueSpec.translate 1 z) = ResidueSpec.translate (h + 1) z := by
  ext p
  simp [ResidueSpec.translate, ResidueSpec.diagonal, add_comm, add_left_comm]

private theorem rawBackground_stationary (d : JointMaskedModelData s b l) :
    Stationary ((baseLaw d).map (rawBackground d)) := by
  apply (stationary_iff_measurePreserving _).2
  have hc := Measure.map_map (μ := (baseLaw d : Measure (JointMaskedBackground d)))
    (measurable_phaseBackground d) (backgroundAngles d).measurable
  have hmap : (baseLaw d : Measure (JointMaskedBackground d)).map (rawBackground d) =
      (ResidueSpec.residueHaar.prod ((PolynomialSpec.unitIntervalUniform : Measure ℝ).prod
        (phaseInputLaw d))).map (phaseBackground d) := by
    rw [← (backgroundAngles d).map_eq, hc, rawBackground_eq]
    rfl
  rw [ProbabilityMeasure.toMeasure_map, hmap]
  refine ((measurable_phaseBackground d).measurePreserving _).of_semiconj
    ((residueTranslationPreserving).prod (phaseShift d)) ?_ measurable_shift
  intro x
  funext h
  simp only [phaseBackground, ShiftLimits.shift, ShiftLimits.ProcessSpec.shift, Prod.map]
  refine Prod.ext (translate_translate h x.1) (Prod.ext rfl ?_)
  funext i
  refine Fin.addCases ?_ ?_ i
  · intro j
    simp [PolynomialSpec.fixedPhasePath]
  · intro j
    simpa [phaseBackground, ShiftSpec.shift, ShiftLimits.ProcessSpec.shift] using
      evaluateTranslateLowerPhases (d.phase.degree j) (d.phase.β j) x.2.1 1 (x.2.2 j) h

private def applySignal (d : JointMaskedModelData s b l) (w : Path (BackgroundLetter b l)) :
    Path (BackgroundLetter b l) :=
  fun h => ((w h).1, (w h).2.1, fun i =>
    ResidueSpec.localFactor (d.phase.χ i) (d.phase.w i) (w h).1 * (w h).2.2 i)

private theorem measurable_applySignal (d : JointMaskedModelData s b l) :
    Measurable (applySignal d) := by
  apply Measurable.of_eval
  intro h
  exact (measurable_fst.prodMk (measurable_fst.comp measurable_snd |>.prodMk
    (Measurable.of_eval fun i =>
      (((measurableLocalCharacter (d.phase.χ i)).mul
        (Circle.exp.continuous.measurable.comp (measurableCentredSeries _))).comp measurable_fst).mul
        ((measurable_pi_apply i).comp (measurable_snd.comp measurable_snd))))).comp
    (measurable_pi_apply (X := fun _ : ℤ => BackgroundLetter b l) h)

private theorem backgroundLaw_eq (d : JointMaskedModelData s b l) :
    backgroundLaw d = ((baseLaw d).map (rawBackground d)).map (applySignal d) :=
  (map_comp _ (measurable_rawBackground d) (measurable_applySignal d)).symm

private theorem background_stationary (d : JointMaskedModelData s b l) :
    Stationary (backgroundLaw d) := by
  rw [backgroundLaw_eq]
  apply (stationary_iff_measurePreserving _).2
  exact ((measurable_applySignal d).measurePreserving _).of_semiconj
    ((stationary_iff_measurePreserving _).1 (rawBackground_stationary d)) (fun _ => rfl)
    measurable_shift

private theorem stationary_siteMap {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (μ : ProcessLaw A) (hμ : Stationary μ) {f : A → B} (hf : Measurable f) :
    Stationary (μ.map (fun x h => f (x h))) :=
  (stationary_iff_measurePreserving _).2
    ((Measurable.of_eval fun h : ℤ => hf.comp (measurable_pi_apply h)).measurePreserving _ |>.of_semiconj
      ((stationary_iff_measurePreserving _).1 hμ) (fun _ => rfl) measurable_shift)

private theorem rawBackground_zero (d : JointMaskedModelData s b l) :
    EntropySpec.processEntropy ((baseLaw d).map (rawBackground d)) = 0 := by
  let μ := (baseLaw d).map (rawBackground d)
  have hs : Stationary μ := rawBackground_stationary d
  apply processEntropyPairZero μ hs
  · have hm : Measurable (fun (x : Path (BackgroundLetter b l)) h => (x h).1) :=
      Measurable.of_eval fun h => measurable_fst.comp (measurable_pi_apply h)
    change EntropySpec.processEntropy (μ.map _) = 0
    rw [map_comp _ (measurable_rawBackground d) hm]
    have hmap : (baseLaw d).map (Prod.fst : JointMaskedBackground d → ProfiniteInt) =
        (⟨ResidueSpec.residueHaar, inferInstance⟩ : ProbabilityMeasure ProfiniteInt) := by
      apply ProbabilityMeasure.toMeasure_injective
      exact (measurePreserving_fst (μ := ResidueSpec.residueHaar)
        (ν := (PolynomialSpec.unitIntervalUniform : Measure ℝ).prod
          (JointModelSpec.jointLowerAngleLaw d.phase : Measure (JointModelSpec.JointLowerAngles d.phase)))).map_eq
    change EntropySpec.processEntropy ((baseLaw d).map
      (ZeroBackgroundSpec.profiniteResiduePath ∘ Prod.fst)) = _
    rw [← map_comp _ measurable_fst (by
      exact Measurable.of_eval fun h => measurableTranslate h), hmap]
    exact profiniteResidueEntropyZero
  · let ν := ShiftLimits.ProcessSpec.secondProcessMarginal μ
    have hm : Measurable (fun (x : Path (BackgroundLetter b l)) h => (x h).2) :=
      Measurable.of_eval fun h => measurable_snd.comp (measurable_pi_apply h)
    have hν : Stationary ν := stationary_siteMap μ hs measurable_snd
    apply processEntropyPairZero ν hν
    · let υ := (baseLaw d).map (fun x => x.2.1)
      have hυ : Measurable (fun (x : JointMaskedBackground d) => x.2.1) :=
        measurable_fst.comp measurable_snd
      have hm' : Measurable (fun (x : Path (ℝ × Torus (b + l))) h => (x h).1) :=
        Measurable.of_eval fun h => measurable_fst.comp (measurable_pi_apply h)
      change EntropySpec.processEntropy ((μ.map _).map _) = 0
      rw [map_comp _ hm hm', map_comp _ (measurable_rawBackground d) (hm'.comp hm)]
      change EntropySpec.processEntropy ((baseLaw d).map
        ((fun u : ℝ => fun _ : ℤ => u) ∘ (fun x => x.2.1))) = 0
      rw [← map_comp (baseLaw d) hυ (show Measurable (fun u : ℝ => fun _ : ℤ => u) from
        Measurable.of_eval fun _ => measurable_id)]
      exact constantPathEntropyZero υ
    · let ξ := ShiftLimits.ProcessSpec.secondProcessMarginal ν
      have hξ : Stationary ξ := stationary_siteMap ν hν measurable_snd
      apply processEntropyJoiningZero ξ hξ
      have hζmap (i : Fin (b+l)) : ShiftLimits.ProcessSpec.processMarginal i ξ =
          (baseLaw d).map (fun x h => JointModelSpec.jointPhaseWord d.phase x.2.1 x.2.2 h i) := by
        have hread : Measurable (fun (x : Path (BackgroundLetter b l)) h => (x h).2.2 i) :=
          Measurable.of_eval fun h => (measurable_pi_apply i).comp
            (measurable_snd.comp (measurable_snd.comp (measurable_pi_apply h)))
        let f (x : Path (BackgroundLetter b l)) : Path (ℝ × Torus (b+l)) := fun h => (x h).2
        let g (x : Path (ℝ × Torus (b+l))) : Path (Torus (b+l)) := fun h => (x h).2
        let k (x : Path (Torus (b+l))) : Path Circle := fun h => x h i
        have hg : Measurable g := Measurable.of_eval fun h => measurable_snd.comp
          (measurable_pi_apply (X := fun _ : ℤ => ℝ × Torus (b+l)) h)
        have hk : Measurable k := Measurable.of_eval fun h => (measurable_pi_apply i).comp
          (measurable_pi_apply (X := fun _ : ℤ => Torus (b+l)) h)
        change (((baseLaw d).map (rawBackground d)).map f |>.map g |>.map k) = _
        have hfm : Measurable f := hm
        rw [map_comp _ hg hk, map_comp _ hfm (hk.comp hg),
          map_comp _ (measurable_rawBackground d) ((hk.comp hg).comp hfm)]
        rfl
      intro i
      refine Fin.addCases (motive := fun i => EntropySpec.processEntropy
        (ShiftLimits.ProcessSpec.processMarginal i ξ) = 0) ?_ ?_ i
      · intro j
        rw [hζmap (Fin.castAdd l j)]
        simp only [JointModelSpec.jointPhaseWord, Fin.append_left]
        have hu : MeasurePreserving (fun x : JointMaskedBackground d => x.2.1)
            (baseLaw d : Measure _) (PolynomialSpec.unitIntervalUniform : Measure _) :=
          measurePreserving_fst.comp measurePreserving_snd
        have hf : Measurable (PolynomialSpec.fixedPhasePath (d.phase.t j) (d.phase.η j)) :=
          Measurable.of_eval fun _ => measurable_const.mul (Circle.exp.continuous.measurable.comp
            (measurable_const.mul Real.measurable_log))
        change EntropySpec.processEntropy ((baseLaw d).map
          (PolynomialSpec.fixedPhasePath (d.phase.t j) (d.phase.η j) ∘ fun x => x.2.1)) = 0
        rw [← map_comp _ hu.measurable hf]
        have heq : (baseLaw d).map (fun x => x.2.1) = PolynomialSpec.unitIntervalUniform :=
          ProbabilityMeasure.toMeasure_injective hu.map_eq
        rw [heq]
        exact fixedPhaseEntropyZero _ _
      · intro j
        rw [hζmap (Fin.natAdd b j)]
        simp only [JointModelSpec.jointPhaseWord, Fin.append_right]
        have hu : MeasurePreserving (fun x : JointMaskedBackground d => (x.2.1, x.2.2 j))
            (baseLaw d : Measure _) (PolynomialSpec.polynomialInputLaw (d.phase.degree j) : Measure _)  := by
          let ν (i : Fin l) : Measure (Fin (d.phase.degree i : ℕ) → ℝ) :=
            PolynomialSpec.lowerAngleLaw (d.phase.degree i)
          have hh : MeasurePreserving (Function.eval j) (Measure.pi ν) (ν j) :=
            measurePreserving_eval ν j
          exact ((MeasurePreserving.id (PolynomialSpec.unitIntervalUniform : Measure ℝ)).prod hh).comp
            (measurePreserving_snd (μ := ResidueSpec.residueHaar)
              (ν := (PolynomialSpec.unitIntervalUniform : Measure ℝ).prod (Measure.pi ν)))
        have hf : Measurable (fun (x : ℝ × (Fin (d.phase.degree j : ℕ) → ℝ)) =>
          PolynomialSpec.polynomialPhasePath (d.phase.degree j) (d.phase.β j) x.1 x.2) := by
          apply Measurable.of_eval
          intro h
          unfold PolynomialSpec.polynomialPhasePath PolynomialSpec.leadingPhaseCoefficient
          exact Circle.exp.continuous.measurable.comp
            ((Finset.measurable_sum _ fun i _ =>
              ((measurable_pi_apply i).comp measurable_snd).mul_const _).add
              ((measurable_const.div (measurable_const.mul (measurable_fst.pow_const _))).mul_const _))
        change EntropySpec.processEntropy ((baseLaw d).map
          ((fun (p : ℝ × (Fin (d.phase.degree j : ℕ) → ℝ)) =>
            PolynomialSpec.polynomialPhasePath (d.phase.degree j) (d.phase.β j) p.1 p.2) ∘
            (fun x => (x.2.1, x.2.2 j)))) = 0
        rw [← map_comp _ hu.measurable hf]
        have heq : (baseLaw d).map (fun x => (x.2.1, x.2.2 j)) =
            PolynomialSpec.polynomialInputLaw (d.phase.degree j) :=
          ProbabilityMeasure.toMeasure_injective hu.map_eq
        rw [heq]
        exact polynomialPhaseEntropyZero _ _

private theorem background_zero (d : JointMaskedModelData s b l) :
    EntropySpec.processEntropy (backgroundLaw d) = 0 := by
  rw [backgroundLaw_eq]
  exact le_antisymm ((processEntropyFactorLe _ (rawBackground_stationary d)
    (applySignal d) (measurable_applySignal d) (Filter.Eventually.of_forall fun _ => rfl)).trans
      (rawBackground_zero d).le) bot_le

open ShiftLimits.ProcessSpec (iid firstProcessMarginal secondProcessMarginal)
open EntropySpec (observedField completedField finiteKernelProduct IsConditionalLaw)
open private map_completion from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.ConditionOnKernel
open private measurable_site from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.RecoverPast
open private measurable_infiniteProduct from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.ConditionOnKernel

private theorem measurable_observation (d : JointMaskedModelData s b l) :
    Measurable (fun p : BackgroundLetter b l × JointMaskedSiteNoise d =>
      siteObservation d p.1 p.2) := by
  let B := d.phase.basis
  refine (measurableLetter d).comp ((measurable_fst.comp measurable_fst).prodMk ?_)
  refine (((LatticeKernelSpec.measurable_torusSection B).comp ?_).mul
    (measurable_subtype_coe.comp (measurable_snd.comp measurable_snd)))
  exact ((measurable_snd.comp measurable_snd).comp measurable_fst).mul
    (measurable_fst.comp measurable_snd)

private abbrev jointInput (d : JointMaskedModelData s b l) :
    ProbabilityMeasure (Path (BackgroundLetter b l) × Path (JointMaskedSiteNoise d)) :=
  ⟨(backgroundLaw d : Measure _).prod (iid (jointMaskedSiteNoiseLaw d) : Measure _), inferInstance⟩

private def observe (d : JointMaskedModelData s b l)
    (p : Path (BackgroundLetter b l) × Path (JointMaskedSiteNoise d)) :
    Path (BackgroundLetter b l × (Fin s → ℂ)) :=
  fun h => (p.1 h, siteObservation d (p.1 h) (p.2 h))

private theorem measurable_observe (d : JointMaskedModelData s b l) : Measurable (observe d) := by
  apply Measurable.of_eval
  intro h
  have ha : Measurable (fun p : Path (BackgroundLetter b l) × Path (JointMaskedSiteNoise d) =>
      p.1 h) := (measurable_pi_apply h).comp measurable_fst
  have he : Measurable (fun p : Path (BackgroundLetter b l) × Path (JointMaskedSiteNoise d) =>
      p.2 h) := (measurable_pi_apply h).comp measurable_snd
  exact ha.prodMk ((measurable_observation d).comp (ha.prodMk he))

private theorem joint_stationary (d : JointMaskedModelData s b l) : Stationary (jointLaw d) := by
  apply (stationary_iff_measurePreserving _).2
  exact ((measurable_observe d).measurePreserving (jointInput d : Measure _)).of_semiconj
    (((stationary_iff_measurePreserving _).1 (background_stationary d)).prod
      ((stationary_iff_measurePreserving _).1 (ShiftLimits.stationary_iid _)))
    (fun _ => rfl) measurable_shift

private theorem firstMarginal (d : JointMaskedModelData s b l) :
    firstProcessMarginal (jointLaw d) = backgroundLaw d := by
  have hm : Measurable (fun (x : Path (BackgroundLetter b l × (Fin s → ℂ))) h => (x h).1) :=
    Measurable.of_eval fun h => measurable_fst.comp (measurable_pi_apply h)
  change ((jointInput d).map (observe d)).map _ = _
  rw [map_comp _ (measurable_observe d) hm]
  apply ProbabilityMeasure.toMeasure_injective
  exact (measurePreserving_fst (μ := (backgroundLaw d : Measure (Path (BackgroundLetter b l))))
    (ν := (iid (jointMaskedSiteNoiseLaw d) : Measure (Path (JointMaskedSiteNoise d))))).map_eq

private theorem measurable_siteLaw (d : JointMaskedModelData s b l) : Measurable (siteLaw d) := by
  exact
    (measurableSampleLaw _ _ (measurable_observation d)).subtype_mk

private theorem measurable_kernelPath (d : JointMaskedModelData s b l) :
    Measurable[observedField (jointLaw d : Measure (Path (BackgroundLetter b l × (Fin s → ℂ))))
      (fun x h => (x h).1) Set.univ] (kernelPath d) := by
  let Ω := Path (BackgroundLetter b l × (Fin s → ℂ))
  let P : Measure Ω := jointLaw d
  let G := observedField P (fun x h => (x h).1) Set.univ
  apply @Measurable.of_eval Ω ℤ (fun _ => ProbabilityMeasure (Fin s → ℂ)) G _ _
  intro h
  have hm : Measurable[G] (fun x : Ω => (x h).1) :=
    @measurable_site Ω (BackgroundLetter b l) MeasurableSpace.pi inferInstance P (fun x k => (x k).1) Set.univ h (Set.mem_univ h)
  exact (measurable_siteLaw d).comp hm

private theorem block_map (d : JointMaskedModelData s b l) (J : Finset ℤ)
    (a : Path (BackgroundLetter b l)) :
    (iid (jointMaskedSiteNoiseLaw d) : Measure (Path (JointMaskedSiteNoise d))).map
      (fun g (j : J) => siteObservation d (a j) (g j)) =
        Measure.pi (fun j : J => (siteLaw d (a j) : Measure (Fin s → ℂ))) := by
  have hf (j : J) : Measurable (siteObservation d (a j)) :=
    (measurable_observation d).comp measurable_prodMk_left
  let F (g : J → JointMaskedSiteNoise d) (j : J) := siteObservation d (a j) (g j)
  have hm : Measurable F := Measurable.of_eval fun j => (hf j).comp (measurable_pi_apply j)
  have hr : Measurable (J.restrict : Path (JointMaskedSiteNoise d) → J → JointMaskedSiteNoise d) :=
    Finset.measurable_restrict J
  change (Measure.infinitePi (fun _ : ℤ => (jointMaskedSiteNoiseLaw d : Measure
    (JointMaskedSiteNoise d)))).map (F ∘ J.restrict) = _
  rw [← Measure.map_map hm hr, Measure.infinitePi_map_restrict]
  unfold F
  rw [Measure.pi_map_pi]
  · rfl
  · exact fun j => (hf j).aemeasurable

private theorem lintegral_complete {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {f : Ω → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ x, f x ∂P.completion) = ∫⁻ x, f x ∂P := by
  have hi : @Measurable (NullMeasurableSpace Ω P) Ω _ _ id :=
    fun _ hs => hs.nullMeasurableSet
  calc
    _ = ∫⁻ y, f y ∂(@Measure.map (NullMeasurableSpace Ω P) Ω _ _ id P.completion) :=
      (lintegral_map hf hi).symm
    _ = _ := congrArg (fun m : Measure Ω => ∫⁻ y, f y ∂m)
      ((map_completion P (measurable_id (α := Ω))).trans Measure.map_id)

private theorem conditional_block (d : JointMaskedModelData s b l) (J : Finset ℤ) :
    let P : Measure (Path (BackgroundLetter b l × (Fin s → ℂ))) := jointLaw d
    IsConditionalLaw P (observedField P (fun x h => (x h).1) Set.univ)
      (fun x (j : J) => (x j).2) (finiteKernelProduct (kernelPath d) J) := by
  let Ω := Path (BackgroundLetter b l × (Fin s → ℂ))
  let P : Measure Ω := jointLaw d
  let Y (x : Ω) (j : J) := (x j).2
  let A (x : Ω) (h : (Set.univ : Set ℤ)) := (x h).1
  let Q := finiteKernelProduct (kernelPath d) J
  have hY : Measurable Y := Measurable.of_eval fun _ => measurable_snd.comp (measurable_pi_apply _)
  have hA : Measurable A := Measurable.of_eval fun _ => measurable_fst.comp (measurable_pi_apply _)
  have hm : Measurable[observedField P (fun x h => (x h).1) Set.univ] Q := by
    have he (x : Ω) : ConditionOnKernel.Specs.subfamilyProduct (kernelPath d) (↑J : Set ℤ) x =
        Q x := ProbabilityMeasure.toMeasure_injective (Measure.infinitePi_eq_pi _)
    rw [← funext he]
    exact @measurable_infiniteProduct Ω (↑J : Set ℤ) (fun _ => Fin s → ℂ)
      (observedField P (fun x h => (x h).1) Set.univ) _ _
      (fun j => (measurable_pi_apply (j : ℤ)).comp (measurable_kernelPath d))
  refine ⟨hm, ?_⟩
  intro S hS t ht
  obtain ⟨_, ⟨U, hU, rfl⟩, htU⟩ := ht
  have htmeas := hA hU
  let f (x : Ω) := (Q x : Measure (J → Fin s → ℂ)) S
  have hf : Measurable f := by
    have hK : Measurable (kernelPath d) := Measurable.of_eval fun h =>
      (measurable_siteLaw d).comp (measurable_fst.comp (measurable_pi_apply h))
    have hQ : Measurable Q := by
      have he (x : Ω) : ConditionOnKernel.Specs.subfamilyProduct (kernelPath d) (↑J : Set ℤ) x =
          Q x := ProbabilityMeasure.toMeasure_injective (Measure.infinitePi_eq_pi _)
      rw [← funext he]
      exact measurable_infiniteProduct fun j => (measurable_pi_apply (j : ℤ)).comp hK
    exact (Measure.measurable_coe hS).comp (measurable_subtype_coe.comp hQ)
  change (∫⁻ x in t, f x ∂P.completion) = P.completion (t ∩ Y ⁻¹' S)
  have htUc : t =ᵐ[P.completion] A ⁻¹' U := htU
  have hL : (∫⁻ x in A ⁻¹' U, f x ∂P.completion) =
      ∫⁻ x, (A ⁻¹' U).indicator f x ∂P := by
    have hs : @MeasurableSet (NullMeasurableSpace Ω P) _ (A ⁻¹' U) :=
      htmeas.nullMeasurableSet
    exact (lintegral_indicator hs f).symm.trans (lintegral_complete P (hf.indicator htmeas))
  rw [Measure.restrict_congr_set htUc, measure_congr (htUc.inter Filter.EventuallyEq.rfl),
    hL]
  change (∫⁻ x, (A ⁻¹' U).indicator f x ∂P) = P (A ⁻¹' U ∩ Y ⁻¹' S)
  have hP : P = (jointInput d : Measure _).map (observe d) := rfl
  rw [hP, lintegral_map (hf.indicator htmeas) (measurable_observe d),
    Measure.map_apply (measurable_observe d) (htmeas.inter (hY hS))]
  let W (a : Path (BackgroundLetter b l)) (h : (Set.univ : Set ℤ)) := a h
  have hW (a : Path (BackgroundLetter b l)) (g) : A (observe d (a, g)) = W a := rfl
  have hmW : Measurable W := Measurable.of_eval fun j => measurable_pi_apply j.val
  let F := (A ⁻¹' U).indicator f ∘ observe d
  have hF : Measurable F := (hf.indicator htmeas).comp (measurable_observe d)
  let μ : Measure (Path (BackgroundLetter b l)) := backgroundLaw d
  let ν : Measure (Path (JointMaskedSiteNoise d)) := iid (jointMaskedSiteNoiseLaw d)
  change (∫⁻ p, F p ∂μ.prod ν) = (μ.prod ν) (observe d ⁻¹' (A ⁻¹' U ∩ Y ⁻¹' S))
  rw [lintegral_prod F hF.aemeasurable, Measure.prod_apply
    (measurable_observe d (htmeas.inter (hY hS)))]
  simp only [F, Function.comp_apply]
  apply lintegral_congr
  intro a
  classical
  by_cases ha : W a ∈ U
  · have hconst (g : Path (JointMaskedSiteNoise d)) :
        (A ⁻¹' U).indicator f (observe d (a, g)) =
          (Measure.pi (fun j : J => (siteLaw d (a j) : Measure (Fin s → ℂ)))) S := by
      rw [Set.indicator_of_mem (show observe d (a, g) ∈ A ⁻¹' U from ha)]
      rfl
    simp_rw [hconst, lintegral_const, measure_univ, mul_one]
    have hB : Measurable (fun (g : Path (JointMaskedSiteNoise d)) (j : J) =>
        siteObservation d (a j) (g j)) := Measurable.of_eval fun j =>
      ((measurable_observation d).comp (measurable_prodMk_left (x := a j))).comp
        (measurable_pi_apply (X := fun _ : ℤ => JointMaskedSiteNoise d) j.val)
    rw [← block_map d J a, Measure.map_apply hB hS]
    congr 1
    ext g
    simp [Y, observe, ha, hW]
  · have hz (g : Path (JointMaskedSiteNoise d)) :
        (A ⁻¹' U).indicator f (observe d (a, g)) = 0 :=
      Set.indicator_of_notMem (show observe d (a, g) ∉ A ⁻¹' U from ha) _
    simp_rw [hz, lintegral_zero]
    rw [show Prod.mk a ⁻¹' (observe d ⁻¹' (A ⁻¹' U ∩ Y ⁻¹' S)) = ∅ from by
      ext g
      simp [ha, hW], measure_empty]

theorem recoveryHypotheses : recoveryHypothesesStatement := by
  intro s b l d _
  exact ⟨joint_stationary d, firstMarginal d ▸ background_zero d,
    measurable_kernelPath d, Filter.Eventually.of_forall (fun _ => rfl), conditional_block d⟩

theorem recovery : recoveryStatement := by
  intro s b l d hd
  obtain ⟨hp, hf, ht, hk, ho, hs, _⟩ :=
    Recovery.recovery (jointLaw d) (kernelPath d) (recoveryHypotheses d hd)
  exact ⟨hp, hf, ht, hk, ho, hs⟩

theorem conditionalPath : conditionalPathStatement := by
  intro s b l d hd
  exact ConditionOnKernel.conditionalPath (jointLaw d) (kernelPath d) (recoveryHypotheses d hd)

open private samplingMarks measurableSamplingMarks attachWord measurableAttachWord
  from MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.JointModel
open private liftKernel_eq_map measurable_sampleWord from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.LatticeLift
open private measurableJointWord from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.JointModel

private def pairNoise {A B : Type*} (p : Path A × Path B) : Path (A × B) :=
  fun h => (p.1 h, p.2 h)

private theorem measurable_pairNoise {A B : Type*} [MeasurableSpace A] [MeasurableSpace B] :
    Measurable (pairNoise (A := A) (B := B)) :=
  Measurable.of_eval fun h =>
    ((measurable_pi_apply h).comp measurable_fst).prodMk ((measurable_pi_apply h).comp measurable_snd)

private theorem iid_pairNoise {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (ν : ProbabilityMeasure A) (η : ProbabilityMeasure B) :
    ((iid ν : Measure (Path A)).prod (iid η : Measure (Path B))).map pairNoise =
      (iid (⟨(ν : Measure A).prod (η : Measure B), inferInstance⟩ :
        ProbabilityMeasure (A × B)) : Measure (Path (A × B))) := by
  change _ = Measure.infinitePi (fun _ : ℤ => (ν : Measure A).prod (η : Measure B))
  refine (Measure.isProjectiveLimit_infinitePi _).unique ?_ |>.symm
  intro J
  let e := (MeasurableEquiv.arrowProdEquivProdArrow A B J).symm
  have he := (measurePreserving_arrowProdEquivProdArrow A B J
    (fun _ => (ν : Measure A)) (fun _ => (η : Measure B))).symm
      (MeasurableEquiv.arrowProdEquivProdArrow A B J)
  have ha : Measurable (J.restrict : Path A → J → A) := Finset.measurable_restrict J
  have hb : Measurable (J.restrict : Path B → J → B) := Finset.measurable_restrict J
  rw [Measure.map_map (Finset.measurable_restrict J) measurable_pairNoise]
  change (((iid ν : Measure (Path A)).prod (iid η : Measure (Path B))).map
    (e ∘ Prod.map (J.restrict : Path A → J → A) (J.restrict : Path B → J → B))) = _
  rw [← Measure.map_map e.measurable (ha.prodMap hb), ← Measure.map_prod_map _ _ ha hb]
  change (((Measure.infinitePi fun _ : ℤ => (ν : Measure A)).map J.restrict).prod
    ((Measure.infinitePi fun _ : ℤ => (η : Measure B)).map J.restrict)).map e = _
  rw [Measure.infinitePi_map_restrict, Measure.infinitePi_map_restrict]
  exact he.map_eq

private theorem lift_marked_map {s m : ℕ} {Λ : Submodule ℤ (ExponentVector s)}
    (B : Module.Basis (Fin m) ℤ Λ)
    (μ : ShiftSpec.MarkedLaw (Torus m)) :
    (JointModelSpec.liftJointMarked B μ : Measure _) =
      ((μ : Measure (ProfiniteInt × ℝ × Path (Torus m))).prod
        (iid (LatticeKernelSpec.torusKernelHaar B) : Measure (Path (torusKernel B)))).map
        (fun p => (p.1.1, p.1.2.1, fun h =>
          torusSection B (p.1.2.2 h) * (p.2 h : Torus s))) := by
  let F (p : (ProfiniteInt × ℝ × Path (Torus m)) × Path (torusKernel B)) :=
    (p.1.1, p.1.2.1, fun h => torusSection B (p.1.2.2 h) * (p.2 h : Torus s))
  have hF : Measurable F := by
    refine (measurable_fst.comp measurable_fst).prodMk
      ((measurable_fst.comp (measurable_snd.comp measurable_fst)).prodMk ?_)
    apply Measurable.of_eval
    intro h
    refine ((LatticeKernelSpec.measurable_torusSection B).comp ?_).mul
      (measurable_subtype_coe.comp ((measurable_pi_apply h).comp measurable_snd))
    exact (measurable_pi_apply h).comp (measurable_snd.comp (measurable_snd.comp measurable_fst))
  let κ := (LatticeKernelSpec.torusLiftKernel B).comap
    (fun x : ProfiniteInt × ℝ × Path (Torus m) => x.2.2) measurableJointWord
  let K := (Kernel.deterministic (@samplingMarks m) measurableSamplingMarks ×ₖ κ).map (@attachWord s)
  change K ∘ₘ (μ : Measure _) = ((μ : Measure _).prod
    (iid (LatticeKernelSpec.torusKernelHaar B) : Measure _)).map F
  ext U hU
  rw [Measure.bind_apply hU K.aemeasurable, Measure.map_apply hF hU, Measure.prod_apply (hF hU)]
  apply lintegral_congr
  intro x
  rw [Kernel.map_apply' _ measurableAttachWord _ hU,
    Kernel.deterministic_prod_apply' _ _ _ (measurableAttachWord hU)]
  change LatticeKernelSpec.torusLiftKernel B x.2.2 _ = _
  rw [liftKernel_eq_map B x.2.2, Measure.map_apply (measurable_sampleWord B _ _)
    (measurable_prodMk_left (measurableAttachWord hU))]
  rfl

private theorem translate_zero (z : ProfiniteInt) : ResidueSpec.translate 0 z = z := by
  simp [ResidueSpec.translate, ResidueSpec.diagonal]

theorem markedMarginal : markedMarginalStatement := by
  intro s b l d
  let B := d.phase.basis
  let F (x : JointMaskedBackground d) : Path (BackgroundLetter b l) :=
    fun h => (ResidueSpec.translate h x.1, x.2.1, jointMaskedSignal d x h)
  have hF : Measurable F := (measurable_applySignal d).comp (measurable_rawBackground d)
  let marks (x : Path (BackgroundLetter b l × (Fin s → ℂ))) :
      ProfiniteInt × ℝ × Path (Fin s → ℂ) :=
    ((x 0).1.1, (x 0).1.2.1, fun h => (x h).2)
  have hmarks : Measurable marks :=
    (measurable_fst.comp (measurable_fst.comp (measurable_pi_apply 0))).prodMk
      ((measurable_fst.comp (measurable_snd.comp (measurable_fst.comp
        (measurable_pi_apply 0)))).prodMk
        (Measurable.of_eval fun h => measurable_snd.comp (measurable_pi_apply h)))
  let μ : Measure (JointMaskedBackground d) := baseLaw d
  let g : Measure (Path (Torus (b+l))) := iid (JointModelSpec.jointNoiseLaw d.phase)
  let e : Measure (Path (torusKernel B)) := iid (LatticeKernelSpec.torusKernelHaar B)
  let F₁ := Prod.map F (pairNoise (A := Torus (b+l)) (B := torusKernel B))
  have hF₁ : Measurable F₁ := hF.prodMap measurable_pairNoise
  have hsplit : (μ.prod (g.prod e)).map F₁ = (jointInput d : Measure _) := by
    unfold F₁
    rw [← Measure.map_prod_map _ _ hF measurable_pairNoise]
    rw [show (g.prod e).map pairNoise = (iid (jointMaskedSiteNoiseLaw d) :
      Measure (Path (JointMaskedSiteNoise d))) from iid_pairNoise _ _]
    rfl
  apply ProbabilityMeasure.toMeasure_injective
  change Measure.map marks ((jointInput d).map (observe d) : Measure _) =
    Measure.map (jointMaskedSample d) (JointModelSpec.jointModelMarkedLaw d.phase : Measure _)
  simp only [ProbabilityMeasure.toMeasure_map]
  rw [← hsplit, Measure.map_map (measurable_observe d) hF₁,
    Measure.map_map hmarks ((measurable_observe d).comp hF₁)]
  unfold JointModelSpec.jointModelMarkedLaw
  rw [lift_marked_map]
  let P := JointModelSpec.jointProjectedSample d.phase
  let L (p : (ProfiniteInt × ℝ × Path (Torus (b+l))) × Path (torusKernel B)) :=
    (p.1.1, p.1.2.1, fun h => torusSection B (p.1.2.2 h) * (p.2 h : Torus s))
  have hP : Measurable P := measurableJointProjectedSample d.phase
  have hL : Measurable L := by
    refine (measurable_fst.comp measurable_fst).prodMk
      ((measurable_fst.comp (measurable_snd.comp measurable_fst)).prodMk ?_)
    apply Measurable.of_eval
    intro h
    exact ((LatticeKernelSpec.measurable_torusSection B).comp
      ((measurable_pi_apply h).comp (measurable_snd.comp (measurable_snd.comp measurable_fst)))).mul
      (measurable_subtype_coe.comp ((measurable_pi_apply h).comp measurable_snd))
  let E : (JointMaskedBackground d × Path (Torus (b+l))) ≃ᵐ JointModelSample d.phase :=
    MeasurableEquiv.prodAssoc
  have hE : (μ.prod g).map E = (JointModelSpec.jointModelInputLaw d.phase : Measure _) :=
    Measure.prodAssoc_prod
  have hproj : (JointModelSpec.jointProjectedMarkedLaw d.phase :
      Measure (ProfiniteInt × ℝ × Path (Torus (b+l)))) = ((μ.prod g).map E).map P := by
    rw [hE]
    rfl
  rw [hproj]
  change _ = (((((μ.prod g).map E).map P).prod e).map L).map (jointMaskedSample d)
  have hProd := Measure.map_prod_map (μ.prod g) e (hP.comp E.measurable)
    (measurable_id (α := Path (torusKernel B)))
  rw [Measure.map_id] at hProd
  rw [Measure.map_map hP E.measurable, hProd,
    Measure.map_map hL ((hP.comp E.measurable).prodMap measurable_id),
    Measure.map_map (jointMaskedSampleMeasurable d) (hL.comp ((hP.comp E.measurable).prodMap measurable_id))]
  let E' : ((JointMaskedBackground d × Path (Torus (b+l))) × Path (torusKernel B)) ≃ᵐ
      JointMaskedBackground d × (Path (Torus (b+l)) × Path (torusKernel B)) := MeasurableEquiv.prodAssoc
  rw [← show ((μ.prod g).prod e).map E' = μ.prod (g.prod e) from Measure.prodAssoc_prod,
    Measure.map_map (hmarks.comp ((measurable_observe d).comp hF₁)) E'.measurable]
  congr 1
  funext x
  simp only [Function.comp_def, marks, observe, F₁, F, pairNoise, E, E', Prod.map,
    L, P, JointModelSpec.jointProjectedSample, JointMaskedSpec.jointMaskedSample,
    siteObservation, translate_zero]
  rfl

private theorem measurable_live (d : JointMaskedModelData s b l) (I : Set (Fin s)) :
    MeasurableSet {z | jointMaskedLive d z = I} := by
  classical
  have hset : {z | jointMaskedLive d z = I} = ⋂ j : Fin s,
      if j ∈ I then {z | 0 < jointMaskedRadius d z j} else {z | 0 < jointMaskedRadius d z j}ᶜ := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.ext_iff]
    apply forall_congr'
    intro j
    by_cases hj : j ∈ I <;> simp [hj, JointMaskedSpec.jointMaskedLive]
  rw [hset]
  refine MeasurableSet.iInter fun j => ?_
  have h : MeasurableSet {z | 0 < jointMaskedRadius d z j} :=
    measurableSet_lt measurable_const (measurableMultiplier d j).norm
  split_ifs <;> first | exact h | exact h.compl

private theorem entropy_live_integral (d : JointMaskedModelData s b l) :
    (∫⁻ z, EntropySpec.atomicEntropy (liveNoiseLaw d (jointMaskedLive d z))
      ∂ResidueSpec.residueHaar) =
      ∑ I : Set (Fin s), ResidueSpec.residueHaar {z | jointMaskedLive d z = I} *
        EntropySpec.atomicEntropy (liveNoiseLaw d I) := by
  classical
  have hsum (z : ProfiniteInt) :
      EntropySpec.atomicEntropy (liveNoiseLaw d (jointMaskedLive d z)) =
        ∑ I : Set (Fin s), ({z | jointMaskedLive d z = I} : Set ProfiniteInt).indicator
          (fun _ => EntropySpec.atomicEntropy (liveNoiseLaw d I)) z := by
    rw [Finset.sum_eq_single (jointMaskedLive d z)]
    · simp
    · intro I _ hI
      simp [Ne.symm hI]
    · simp
  simp_rw [hsum]
  rw [lintegral_finsetSum]
  · exact Finset.sum_congr rfl fun I _ => by
      rw [lintegral_indicator_const (measurable_live d I), mul_comm]
  · intro I _
    exact measurable_const.indicator (measurable_live d I)

theorem entropy : entropyStatement := by
  intro s b l d hd
  let Ω := Path (BackgroundLetter b l × (Fin s → ℂ))
  let P : Measure Ω := jointLaw d
  let Z (x : Ω) := (x 0).1.1
  let A (x : Ω) (h : ℤ) := (x h).1
  have hZ : Measurable Z :=
    measurable_fst.comp (measurable_fst.comp (measurable_pi_apply 0))
  have hA : Measurable A := Measurable.of_eval fun h => measurable_fst.comp (measurable_pi_apply h)
  have hz : P.map Z = ResidueSpec.residueHaar := by
    let z (x : Path (BackgroundLetter b l)) := (x 0).1
    have hm : Measurable z := measurable_fst.comp (measurable_pi_apply 0)
    change P.map (z ∘ A) = _
    rw [← Measure.map_map hm hA]
    have ha : P.map A = (backgroundLaw d : Measure (Path (BackgroundLetter b l))) :=
      (ProbabilityMeasure.toMeasure_map _).symm.trans
        (congrArg ProbabilityMeasure.toMeasure (firstMarginal d))
    rw [ha]
    let G (x : JointMaskedBackground d) (h : ℤ) :=
      (ResidueSpec.translate h x.1, x.2.1, jointMaskedSignal d x h)
    have hG : Measurable G := (measurable_applySignal d).comp (measurable_rawBackground d)
    change Measure.map z ((baseLaw d : Measure (JointMaskedBackground d)).map G) = _
    rw [Measure.map_map hm hG, show z ∘ G = Prod.fst from
      funext fun x => translate_zero x.1]
    exact (measurePreserving_fst
      (μ := ResidueSpec.residueHaar)
      (ν := (PolynomialSpec.unitIntervalUniform : Measure ℝ).prod
        (JointModelSpec.jointLowerAngleLaw d.phase : Measure (JointModelSpec.JointLowerAngles d.phase)))).map_eq
  have ho : secondProcessMarginal (jointLaw d) = jointMaskedLaw d := by
    let f (x : ProfiniteInt × ℝ × Path (Fin s → ℂ)) := x.2.2
    let m (x : Ω) := ((x 0).1.1, (x 0).1.2.1, fun h => (x h).2)
    have hm : Measurable m := hZ.prodMk
      ((measurable_fst.comp (measurable_snd.comp (measurable_fst.comp
        (measurable_pi_apply 0)))).prodMk
        (Measurable.of_eval fun h => measurable_snd.comp (measurable_pi_apply h)))
    change (jointLaw d).map (f ∘ m) = (jointMaskedMarkedLaw d).map f
    have hf : Measurable f := measurable_snd.comp measurable_snd
    rw [← map_comp _ hm hf]
    exact congrArg (fun q : ShiftSpec.MarkedLaw (Fin s → ℂ) => q.map f) (markedMarginal d)
  have he := (Recovery.recovery (jointLaw d) (kernelPath d) (recoveryHypotheses d hd)).2.2.2.2.2.2
  change EntropySpec.processEntropy (jointMaskedLaw d) = _
  rw [← ho, he]
  let k (x : Ω) := EntropySpec.atomicEntropy (kernelPath d x 0)
  have hk : Measurable k := AtomicEntropy.measurableInLaw.comp
    ((measurable_siteLaw d).comp (measurable_fst.comp (measurable_pi_apply 0)))
  change (∫⁻ x, k x ∂P.completion) = _
  rw [lintegral_complete P hk]
  let f (z : ProfiniteInt) := EntropySpec.atomicEntropy (liveNoiseLaw d (jointMaskedLive d z))
  have hf : Measurable f := by
    classical
    have hs : f = fun z => ∑ I : Set (Fin s),
        ({z | jointMaskedLive d z = I} : Set ProfiniteInt).indicator
          (fun _ => EntropySpec.atomicEntropy (liveNoiseLaw d I)) z := by
      funext z
      rw [Finset.sum_eq_single (jointMaskedLive d z)]
      · simp [f]
      · intro I _ hI
        simp [Ne.symm hI]
      · simp
    rw [hs]
    exact Finset.measurable_sum _ fun I _ => measurable_const.indicator (measurable_live d I)
  rw [show k = f ∘ Z from funext fun x => siteEntropyAt d (x 0).1]
  calc
    _ = ∫⁻ z, f z ∂P.map Z := (lintegral_map hf hZ).symm
    _ = _ := hz ▸ entropy_live_integral d

end
end ComplexShiftLimits.MaskedKernel
