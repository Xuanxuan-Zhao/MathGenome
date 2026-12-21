import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D03.CharacterProjection
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D03.BochnerTranslations
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D03.FixedProjection
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D03.UnitarySchur
import Batteries.Tactic.OpenPrivate

namespace GeoEleven.D03.CharacterProjection

open AN06.Groups (UnitaryRepresentation)
open AN06.Groups.Haar (compactHaar)
open MeasureTheory
open BochnerTranslations
open Specs.GeoEleven.D03.CharacterProjection
open Specs.GeoEleven.D03.ComplexActions
open scoped ENNReal InnerProductSpace

open private pullbackRepresentation pullback_ae from MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D03.BochnerTranslations

noncomputable section

abbrev IsConjugationRepresentation :=
  @Specs.GeoEleven.D03.CharacterProjection.IsConjugationRepresentation

abbrev coefficient := @Specs.GeoEleven.D03.CharacterProjection.coefficient

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [SecondCountableTopology G]

local notation "μ" => compactHaar G

private def conjugationMap (a : G) : C(G, G) :=
  ⟨fun g => a⁻¹ * g * a, (continuous_const.mul continuous_id).mul continuous_const⟩

omit [T2Space G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [SecondCountableTopology G] in
private theorem continuous_conjugationMap : Continuous (conjugationMap (G := G)) :=
  ContinuousMap.continuous_of_continuous_uncurry _
    ((continuous_fst.inv.mul continuous_snd).mul continuous_fst)

omit [SecondCountableTopology G] in
private theorem conjugationMap_preserving (a : G) : MeasurePreserving (conjugationMap a) μ μ :=
  (C06.HaarProbability.compactHaar_measurePreserving_mul_right G a).comp
    (C06.HaarProbability.compactHaar_measurePreserving_mul_left G a⁻¹)

/-- Conjugation pullback on scalar Haar L². -/
def conjugationRepresentation : UnitaryRepresentation G (HaarL2 G ℂ) :=
  pullbackRepresentation conjugationMap continuous_conjugationMap conjugationMap_preserving
    (funext fun g => by simp [conjugationMap])
    (fun a b => funext fun g => by simp [conjugationMap, mul_assoc])

theorem conjugationRepresentation_ae :
    IsConjugationRepresentation (conjugationRepresentation (G := G)) := by
  intro a f
  exact pullback_ae (conjugationMap a) (conjugationMap_preserving a) f

theorem conjugationRepresentationExists :
    Specs.GeoEleven.D03.CharacterProjection.conjugationRepresentationExists := by
  intro G _ _ _ _ _ _ _ _
  exact ⟨conjugationRepresentation, conjugationRepresentation_ae⟩

omit [SecondCountableTopology G] in
theorem mem_classFunctions : Specs.GeoEleven.D03.CharacterProjection.mem_classFunctions := by
  intro G _ _ _ _ _ _ _ U hU f
  rw [show Specs.GeoEleven.D03.FixedProjection.fixedSubmodule U = fixedSubmodule U from rfl,
    mem_fixedSubmodule]
  constructor
  · intro hf a
    exact (hU a f).symm.trans (by rw [hf a])
  · intro hf a
    exact Lp.ext ((hU a f).trans (hf a))

omit [SecondCountableTopology G] in
theorem conjugationProjection_apply :
    Specs.GeoEleven.D03.CharacterProjection.conjugationProjection_apply := by
  intro G _ _ _ _ _ _ _ U _ f
  exact fixedProjection_apply U f

private theorem conjugation_continuousToL2 (U : UnitaryRepresentation G (HaarL2 G ℂ))
    (hU : IsConjugationRepresentation U) (a : G) (f : C(G, ℂ)) :
    U a (continuousToL2 G ℂ f) = continuousToL2 G ℂ (f.comp (conjugationMap a)) := by
  apply Lp.ext
  exact (hU a _).trans
    (((conjugationMap_preserving a).quasiMeasurePreserving.ae_eq_comp
      (ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) μ f)).trans
        (ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) μ (f.comp (conjugationMap a))).symm)

theorem conjugationProjection_continuous :
    Specs.GeoEleven.D03.CharacterProjection.conjugationProjection_continuous := by
  intro G _ _ _ _ _ _ _ _ U hU f
  let orbit (a : G) : C(G, ℂ) := f.comp (conjugationMap a)
  have hcontinuous : Continuous orbit :=
    (ContinuousMap.continuous_postcomp f).comp continuous_conjugationMap
  have hint : Integrable orbit (compactHaar G) :=
    hcontinuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  refine ⟨∫ a, orbit a ∂compactHaar G, fun g => ?_, ?_⟩
  · exact ((ContinuousMap.evalCLM ℂ g).integral_comp_comm hint).symm
  · change fixedProjection U (continuousToL2 G ℂ f) = _
    rw [fixedProjection_apply, ← (continuousToL2 G ℂ).integral_comp_comm hint]
    exact integral_congr_ae (Filter.Eventually.of_forall fun a => conjugation_continuousToL2 U hU a f)

section Coefficients

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [FiniteDimensional ℂ V]

open Classical in
omit [SecondCountableTopology G] in
private theorem coefficient_average {ι : Type*} [Fintype ι]
    (ρ : UnitaryRepresentation G V) (hρ : ρ.IsIrreducible)
    (b : OrthonormalBasis ι ℂ V) (i j : ι) (g : G) :
    (∫ a, coefficient ρ b i j (a⁻¹ * g * a) ∂μ) =
      if i = j then character (unitaryToRepresentation ρ) g / (Module.finrank ℂ V : ℂ)
      else 0 := by
  classical
  let : CompleteSpace V := FiniteDimensional.complete ℂ V
  let : Nontrivial V := hρ.1
  let R := unitaryToRepresentation ρ
  let D (a : G) : V →L[ℂ] V := (ρ (a⁻¹ * g * a)).toLinearIsometry.toContinuousLinearMap
  have hD : Continuous D := continuous_clm_apply.mpr fun v =>
    (ρ.continuous_orbit v).comp ((continuous_inv.mul continuous_const).mul continuous_id)
  have hInt : Integrable D μ :=
    hD.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  let A := ∫ a, D a ∂μ
  have happly (v : V) : A v = ∫ a, ρ (a⁻¹ * g * a) v ∂μ :=
    ((ContinuousLinearMap.apply ℂ V v).integral_comp_comm hInt).symm
  have hcomm (k : G) (v : V) : A (R k v) = R k (A v) := by
    let shift := MeasurableEquiv.mulRight k
    have hs : MeasurePreserving shift μ μ :=
      C06.HaarProbability.compactHaar_measurePreserving_mul_right G k
    rw [happly, happly]
    calc
      _ = ∫ a, ρ k (ρ ((shift a)⁻¹ * g * shift a) v) ∂μ := by
        apply integral_congr_ae
        filter_upwards with a
        change R (a⁻¹ * g * a) (R k v) = R k (R ((a * k)⁻¹ * g * (a * k)) v)
        rw [← Module.End.mul_apply, ← map_mul, ← Module.End.mul_apply, ← map_mul]
        simp [mul_assoc]
      _ = ∫ a, ρ k (ρ (a⁻¹ * g * a) v) ∂μ :=
        hs.integral_comp' (fun a => ρ k (ρ (a⁻¹ * g * a) v))
      _ = _ := ((ρ k).toLinearIsometry.integral_comp_comm _)
  let T := A.toLinearMap.intertwiningMap_of_isIntertwiningMap R R hcomm
  let : Representation.IsIrreducible R := (unitaryIrreducibleIff ρ).mp hρ
  obtain ⟨c, hc⟩ := intertwinerScalar R T
  have hscalar : A.toLinearMap = c • (1 : Module.End ℂ V) :=
    LinearMap.ext hc
  let trace : (V →L[ℂ] V) →L[ℂ] ℂ :=
    LinearMap.toContinuousLinearMap
      ((LinearMap.trace ℂ V).comp (Module.End.toContinuousLinearMap V).symm.toLinearMap)
  have htrace (a : G) : trace (D a) = character R g := by
    change LinearMap.trace ℂ V (R (a⁻¹ * g * a)) = LinearMap.trace ℂ V (R g)
    simp only [map_mul]
    rw [LinearMap.trace_mul_comm]
    simp [← mul_assoc, ← map_mul]
  have htraceA : trace A = character R g := by
    rw [show trace A = ∫ a, trace (D a) ∂μ from (trace.integral_comp_comm hInt).symm]
    simp only [htrace, integral_const, probReal_univ, one_smul]
  change LinearMap.trace ℂ V A.toLinearMap = character R g at htraceA
  rw [hscalar, map_smul, LinearMap.trace_one, smul_eq_mul] at htraceA
  have hdim : (Module.finrank ℂ V : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Module.finrank_pos (R := ℂ) (M := V)).ne'
  have hc' : c = character R g / (Module.finrank ℂ V : ℂ) :=
    (eq_div_iff hdim).2 htraceA
  let coord := (innerSL ℂ (b i)).comp (ContinuousLinearMap.apply ℂ V (b j))
  change (∫ a, coord (D a) ∂μ) = _
  rw [coord.integral_comp_comm hInt]
  change ⟪b i, A (b j)⟫_ℂ = _
  change ∀ v, A v = c • v at hc
  rw [hc, inner_smul_right, orthonormal_iff_ite.mp b.orthonormal i j, hc']
  by_cases hij : i = j <;> simp [hij, R]

theorem conjugationProjection_coefficient :
    Specs.GeoEleven.D03.CharacterProjection.conjugationProjection_coefficient := by
  intro G _ _ _ _ _ _ _ _ V _ _ _ ι _ U hU ρ hρ b i j
  obtain ⟨F, hF, hproj⟩ := conjugationProjection_continuous U hU (coefficient ρ b i j)
  exact ⟨F, fun g => (hF g).trans (coefficient_average ρ hρ b i j g), hproj⟩

end Coefficients

end

end GeoEleven.D03.CharacterProjection
