import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C06.WeylIntegration
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C06.RegularCoverIntegration
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C06.RegularConjugation
import Batteries.Tactic.OpenPrivate

open Function MeasureTheory Module Set
open scoped BigOperators ContDiff Manifold

namespace GeoEleven.WeylIntegration

open Specs.GeoEleven.WeylIntegration
open Specs.GeoEleven.DensityDefs Specs.GeoEleven.DensityMeasure
open Specs.GeoEleven.RegularConjugationFibers (regularValues)
open Specs.GeoEleven.ConjugationDifferential (conjugationMapValue)
open Specs.GeoEleven.CharacterDefs
open Specs.GeoEleven.WeylDefs (WeylGroupValue)
open private productDensity productDensity_smooth_positive from MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C06.WeilIntegration
open private invertible_of_injective from MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C06.RegularCoverIntegration

local instance (priority := 10000) {X : Type*} [TopologicalSpace X] : MeasurableSpace X :=
  borel X
local instance (priority := 10000) {X : Type*} [TopologicalSpace X] : BorelSpace X := ⟨rfl⟩

set_option linter.style.haveILetI false

private theorem conjugationMap_surjective {E G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
    [ChartedSpace E G] [IsManifold 𝓘(ℝ, E) ∞ G] [LieGroup 𝓘(ℝ, E) ∞ G]
    [CompactSpace G] [ConnectedSpace G] (T : Subgroup G)
    (hT : Specs.GeoEleven.TorusDefs.IsMaximalTorusValue T) :
    Surjective (conjugationMapValue T hT) := by
  intro x
  obtain ⟨t, ht⟩ := C05.conjugateIntoMaximalTorus (E := E) T hT x
  obtain ⟨a, ha⟩ := isConj_iff.mp ht.symm
  exact ⟨(QuotientGroup.mk a, t), ha⟩

set_option maxHeartbeats 1000000 in
theorem weylIntegration : weylIntegrationType := by
  classical
  intro E G _ _ _ _ _ _ _ _ _ _ _ _ T hT
  let I := 𝓘(ℝ, E)
  letI := topologicalGroup_of_lieGroup (G := G) I ∞
  letI : LocallyCompactSpace G := ChartedSpace.locallyCompactSpace E G
  have hclosed : IsClosed (T : Set G) := hT.1.1.isClosed
  letI : LocallyCompactSpace T := hclosed.locallyCompactSpace
  obtain ⟨ht2, hsc, A, B, _, cT, cQ, mT, lT, mQ, hi, hp, hq, hdim, ρ, _, hρ,
    _, hAdir, _, hreg, hfiber, F, cR, lR, hEmb, σ, hσ, R, hR, hopp, hpair, hproduct⟩ :=
    RegularConjugation.regularConjugation (E := E) T hT
  let m := Nat.card (WeylGroupValue T)
  letI := C05.weylGroup_finite (E := E) hT
  have hm : 0 < m := Nat.card_pos
  refine ⟨hm, A, F, cR, lR, hEmb, hAdir, ρ, σ, hρ, hσ, R, hR, hopp, hpair, ?_⟩
  intro P hP hpairs
  obtain ⟨hdet, hmeasure⟩ := hproduct P hP hpairs
  refine ⟨hdet, ?_⟩
  intro μG μT hG hTμ hG1 hT1 f hf
  let Q := G ⧸ T
  let π : G → Q := QuotientGroup.mk
  let q := conjugationMapValue T hT
  let J (t : T) : ℝ := ∏ χ ∈ P, ‖1 - (characterHomValue χ t : ℂ)‖ ^ 2
  letI := ht2
  letI := hsc
  letI := cT
  letI := cQ
  letI := mT
  letI := lT
  letI := mQ
  letI : CompactSpace T := isCompact_iff_compactSpace.mp hT.1.1
  letI : SecondCountableTopology T := hi.2.secondCountableTopology
  letI : ChartedSpace (B × A) (Q × T) :=
    inferInstanceAs (ChartedSpace (ModelProd B A) (Q × T))
  letI : IsManifold 𝓘(ℝ, B × A) ∞ (Q × T) := by
    rw [modelWithCornersSelf_prod]
    exact IsManifold.prod (I := 𝓘(ℝ, B)) (I' := 𝓘(ℝ, A)) Q T
  letI : MeasurableSpace (B × A) := Prod.instMeasurableSpace
  letI : BorelSpace (B × A) := Prod.borelSpace
  letI : MeasurableSpace (Q × T) := Prod.instMeasurableSpace
  letI : BorelSpace (Q × T) := Prod.borelSpace
  let K := 𝓘(ℝ, B × A)
  have hmodel : K = (𝓘(ℝ, B)).prod (𝓘(ℝ, A)) := modelWithCornersSelf_prod
  have hqs : ContMDiff K I ∞ q := hmodel.symm ▸ hq
  have hπ : Measurable π := hp.1.continuous.measurable
  let ν := μG.map π
  letI : IsProbabilityMeasure μT := ⟨hT1⟩
  letI : IsProbabilityMeasure ν := ⟨by rw [Measure.map_apply hπ MeasurableSet.univ,
    preimage_univ, hG1]⟩
  obtain ⟨dG, dT, dQ, dP, hGs, hGp, hGμ, hTs, hTp, hTμ', hQs, hQp, hQμ,
    hprod, hJ, hnull⟩ := hmeasure μG μT hG hTμ hG1 hT1
  have hdP : dP = productDensity T dQ dT := by
    funext z
    apply Subtype.ext
    exact funext fun ι => funext fun _ => funext fun b => hprod z b
  obtain ⟨hPs, hPp⟩ := productDensity_smooth_positive T dQ dT hQs hTs hQp hTp
  rw [← hdP] at hPs hPp
  have hPμ : IsDensityMeasure dP (ν.prod μT) :=
    densityMeasure_prod dQ dT dP ν μT hQs hQp hTs hTp hQμ hTμ'
      (fun z => funext fun ι => funext fun _ => funext fun b => hprod z b)
  rw [← hmodel] at hreg hJ hnull
  have hinv (z : Q × T) : (mfderiv K I q z).IsInvertible ↔
      q z ∈ regularValues (E := E) T := by
    refine Iff.trans ?_ (hreg z)
    refine ⟨?_, invertible_of_injective hdim q z⟩
    rintro ⟨e, he⟩
    rw [← he]
    exact e.injective
  let critical := q '' {z | ¬ (mfderiv K I q z).IsInvertible}
  have hcritical : critical = (regularValues (E := E) T)ᶜ := by
    ext x
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact mt (hinv z).mpr hz
    · intro hx
      obtain ⟨z, rfl⟩ := conjugationMap_surjective (E := E) T hT x
      exact ⟨z, mt (hinv z).mp hx, rfl⟩
  have hcount (x : G) (hx : x ∉ critical) : Nonempty (↥(q ⁻¹' {x}) ≃ Fin m) := by
    have hx' : x ∈ regularValues (E := E) T := by simpa [hcritical] using hx
    obtain ⟨hfin, hcard⟩ := hfiber x hx'
    letI := hfin
    letI := Fintype.ofFinite {z // q z = x}
    have e := Fintype.equivFinOfCardEq (by rwa [← Nat.card_eq_fintype_card] :
      Fintype.card {z // q z = x} = m)
    exact ⟨e⟩
  have hsing (z : Q × T) (hz : q z ∈ critical) : ¬ (mfderiv K I q z).IsInvertible :=
    mt (hinv z).mp (by rwa [hcritical] at hz)
  have hnull' : μG critical = 0 := by
    simpa only [critical, hinv, hreg] using hnull
  have hInt := GeoEleven.regularCoverIntegration hdim q dP dG (ν.prod μT) μG m
    hqs hPs hGs hPp hGp hPμ hGμ hm hcount hsing hnull' f hf
  let integrand (z : Q × T) := f (q z) * (J z.2 : ℂ)
  have hweight (z : Q × T) :
      f (q z) * (absJacobianValue K I hdim q dP dG z : ℂ) = integrand z :=
    congrArg (fun b : ℝ => f (q z) * (b : ℂ)) (hJ z)
  have hF : Continuous integrand := by
    have hJac := continuousOn_univ.mp <| absJacobian_continuousOn hdim q univ dP dG
      isOpen_univ hqs.contMDiffOn hPs hGs hPp hGp
    have hContinuous : Continuous
        (fun z => f (q z) * (absJacobianValue K I hdim q dP dG z : ℂ)) :=
      (hf.comp hqs.continuous).mul (Complex.continuous_ofReal.comp hJac)
    exact hContinuous.congr hweight
  have hIntegrable : Integrable integrand (ν.prod μT) :=
    hF.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hIterated :
      (∫ y, (∫ t, integrand (y, t) ∂μT) ∂ν) = (m : ℂ) * ∫ x, f x ∂μG :=
    (integral_prod integrand hIntegrable).symm.trans
      ((integral_congr_ae (Filter.Eventually.of_forall hweight)).symm.trans hInt)
  have hm' : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hformula : (∫ x, f x ∂μG) =
      (m : ℂ)⁻¹ * ∫ y, (∫ t, f (q (y, t)) * (J t : ℂ) ∂μT) ∂ν := by
    change _ = (m : ℂ)⁻¹ * ∫ y, (∫ t, integrand (y, t) ∂μT) ∂ν
    rw [hIterated, inv_mul_cancel_left₀ hm']
  refine ⟨hformula, ?_⟩
  intro hclass
  have heq (y : Q) (t : T) : f (q (y, t)) = f (t : G) := by
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective y
    exact hclass g t
  rw [hformula]
  simp only [heq, integral_const, probReal_univ, one_smul, m, J]

end GeoEleven.WeylIntegration
