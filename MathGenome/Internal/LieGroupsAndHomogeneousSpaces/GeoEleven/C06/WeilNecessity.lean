import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C06.WeilNecessity
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C06.WeilLift
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real

open MeasureTheory CompactlySupportedContinuousMap
open scoped CompactlySupported

namespace GeoEleven.C06.WeilNecessity

open Specs.GeoEleven.C06.WeilNecessity
open Specs.GeoEleven.C06.WeilTest (IsFiberAverage)
open Specs.D11.Ch21.HaarDefinition (leftHaarValue)
open Specs.D11.Ch21.ModularFunction (modularFunction_value)

local instance (priority := 2000) {X : Type*} [TopologicalSpace X] :
    MeasurableSpace X := borel X
local instance {X : Type*} [TopologicalSpace X] : BorelSpace X := ⟨rfl⟩

noncomputable section

theorem eq_of_equalLifts : eq_of_equalLiftsType := by
  intro G _ _ _ _ _ _ H hH μH hμH T hT ν₁ ν₂ hν₁ hν₂ heq
  let : IsClosed (H : Set G) := hH
  let : LocallyCompactSpace H := hH.locallyCompactSpace
  let : SecondCountableTopology H :=
    hH.isClosedEmbedding_subtypeVal.isEmbedding.secondCountableTopology
  let : μH.IsHaarMeasure := (HaarProbability.isLeftHaarMeasure_iff_isHaarMeasure μH).mp hμH
  let : ν₁.Regular := (D11.Ch18.isRadon_iff_regular ν₁).mp hν₁
  let : ν₂.Regular := (D11.Ch18.isRadon_iff_regular ν₂).mp hν₂
  apply Measure.ext_of_integral_eq_on_compactlySupported
  intro φ
  obtain ⟨f, rfl, _⟩ := WeilLift.weilTest_positiveLifts H μH hH T hT φ
  exact heq f

theorem existsHaarLift : existsHaarLiftType := by
  intro G _ _ _ _ _ _ H hH μG μH hμG hμH T hT ν hν_ne hν
  let : IsClosed (H : Set G) := hH
  let : LocallyCompactSpace H := hH.locallyCompactSpace
  let : ν.Regular := (D11.Ch18.isRadon_iff_regular ν).mp hν.1
  let Λ : C_c(G, ℝ) →ₚ[ℝ] ℝ :=
    PositiveLinearMap.mk₀ ((integralPositiveLinearMap ν).toLinearMap.comp T) (by
      intro f hf
      apply integral_nonneg
      intro x
      induction x using QuotientGroup.induction_on with
      | _ g =>
        rw [hT.1]
        exact integral_nonneg fun h => le_def.mp hf (g * (h : G)))
  let ρ := RealRMK.rieszMeasure Λ
  have hρ_int (f : C_c(G, ℝ)) : (∫ g, f g ∂ρ) = ∫ x, T f x ∂ν :=
    RealRMK.integral_rieszMeasure Λ f
  let : ρ.Regular := RealRMK.regular_rieszMeasure Λ
  have hρ_ne : ρ ≠ 0 := by
    intro hzero
    apply hν_ne
    refine eq_of_equalLifts H hH μH hμH T hT ν 0 hν.1
      ((D11.Ch18.isRadon_iff_regular 0).mpr inferInstance) ?_
    intro f
    rw [← hρ_int, hzero, integral_zero_measure, integral_zero_measure]
  have hρ_map (a : G) : ρ.map (fun x => a * x) = ρ := by
    let e := Homeomorph.mulLeft a
    let : (ρ.map (fun x => a * x)).Regular := Measure.Regular.map e
    apply Measure.ext_of_integral_eq_on_compactlySupported
    intro f
    let fa := f.comp e.toCocompactMap
    have hfa (x : G ⧸ H) : T fa x = T f (a • x) := by
      have h := hT.2.2 a⁻¹ f fa (by intro g; simp [fa, e]) x
      simpa only [inv_inv] using h
    calc
      (∫ g, f g ∂ρ.map (fun x => a * x)) = ∫ g, fa g ∂ρ :=
        integral_map_equiv e.toMeasurableEquiv f
      _ = ∫ x, T fa x ∂ν := hρ_int fa
      _ = ∫ x, T f (a • x) ∂ν := integral_congr_ae (Filter.Eventually.of_forall hfa)
      _ = ∫ x, T f x ∂ν := by
        let ea : (G ⧸ H) ≃ₜ (G ⧸ H) := Homeomorph.smul a
        calc
          _ = ∫ x, T f x ∂ν.map (fun x : G ⧸ H => a • x) :=
            (integral_map_equiv ea.toMeasurableEquiv (T f)).symm
          _ = _ := by rw [hν.2 a]
      _ = ∫ g, f g ∂ρ := (hρ_int f).symm
  have hρ : leftHaarValue ρ := by
    refine ⟨hρ_ne, (D11.Ch18.isRadon_iff_regular ρ).mpr inferInstance, ?_⟩
    intro a E hE
    let e := Homeomorph.mulLeft a
    change ρ (e.toEquiv '' E) = ρ E
    rw [e.toEquiv.image_eq_preimage_symm E]
    calc
      _ = (ρ.map (fun x => a⁻¹ * x)) E :=
        (Measure.map_apply (μ := ρ) e.symm.measurable hE).symm
      _ = _ := congrArg (fun μ : Measure G => μ E) (hρ_map a⁻¹)
  obtain ⟨c, ⟨hc, hscale⟩, _⟩ := AN06.Groups.Haar.haar_unique μG ρ hμG hρ
  refine ⟨ρ, hρ, hρ_int, c, hc, hscale, ?_⟩
  intro f
  rw [← hρ_int, hscale, integral_smul_measure, ENNReal.toReal_ofReal hc.le, smul_eq_mul]

/-- Using the inverse right translation realizes the right-image factor
directly in a pushforward. -/
private theorem integral_mul_right_inv {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G]
    (μ : @Measure G (borel G)) (hμ : leftHaarValue μ) (a : G) (f : G → ℝ) :
    (∫ x, f (x * a⁻¹) ∂μ) = modularFunction_value μ a * ∫ x, f x ∂μ := by
  change _ = AN06.Groups.Haar.modularFunction μ a * _
  have hf := (AN06.Groups.Haar.modularFunction_spec μ hμ a).1
  have hmap : μ.map (fun x => x * a⁻¹) = ENNReal.ofReal (AN06.Groups.Haar.modularFunction μ a) • μ :=
    ((D11.Ch21.ModularFunction.factor_iff_measure_eq μ a _).mp hf).2
  let e := Homeomorph.mulRight a⁻¹
  calc
    _ = ∫ x, f x ∂μ.map (fun x => x * a⁻¹) :=
      (integral_map_equiv e.toMeasurableEquiv f).symm
    _ = _ := by rw [hmap, integral_smul_measure, ENNReal.toReal_ofReal hf.1.le, smul_eq_mul]

theorem modular_eq_of_invariantRadon : modular_eq_of_invariantRadonType := by
  intro G _ _ _ _ _ _ H hH μG μH hμG hμH ν hν_ne hν a
  let : IsClosed (H : Set G) := hH
  let : LocallyCompactSpace H := hH.locallyCompactSpace
  let : SecondCountableTopology H :=
    hH.isClosedEmbedding_subtypeVal.isEmbedding.secondCountableTopology
  let : μG.IsHaarMeasure := (HaarProbability.isLeftHaarMeasure_iff_isHaarMeasure μG).mp hμG
  let : μH.IsHaarMeasure := (HaarProbability.isLeftHaarMeasure_iff_isHaarMeasure μH).mp hμH
  let T : C_c(G, ℝ) →ₗ[ℝ] C_c(G ⧸ H, ℝ) := WeilTest.weilTest μH hH
  have hT : IsFiberAverage μH T := WeilTest.isFiberAverage_weilTest μH hH
  obtain ⟨_, _, _, c, hc, _, hscale⟩ := existsHaarLift H hH μG μH hμG hμH T hT ν hν_ne hν
  obtain ⟨u, hu, hn, hp⟩ := exists_continuous_nonneg_pos (1 : G)
  let f : C_c(G, ℝ) := ⟨u, hu⟩
  have hint : 0 < ∫ g, f g ∂μG :=
    u.continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero hu hn hp
  let fa := f.comp (Homeomorph.mulRight (a : G)⁻¹).toCocompactMap
  have hTf (x : G ⧸ H) : T fa x = modularFunction_value μH a * T f x := by
    induction x using QuotientGroup.induction_on with
    | _ g =>
      rw [hT.1, hT.1]
      change (∫ h : H, f ((g * (h : G)) * (a : G)⁻¹) ∂μH) =
        modularFunction_value μH a * ∫ h : H, f (g * (h : G)) ∂μH
      simpa only [Subgroup.coe_mul, Subgroup.coe_inv, mul_assoc] using
        (integral_mul_right_inv μH hμH a (fun h : H => f (g * (h : G))))
  have hcompare : c * (modularFunction_value μG (a : G) * ∫ g, f g ∂μG) =
      modularFunction_value μH a * (c * ∫ g, f g ∂μG) := by
    calc
      _ = c * ∫ g, fa g ∂μG := congrArg (c * ·) (integral_mul_right_inv μG hμG (a : G) f).symm
      _ = ∫ x, T fa x ∂ν := (hscale fa).symm
      _ = ∫ x, modularFunction_value μH a * T f x ∂ν :=
        integral_congr_ae (Filter.Eventually.of_forall hTf)
      _ = _ := by rw [integral_const_mul, hscale]
  apply mul_right_cancel₀ (mul_pos hc hint).ne'
  simpa only [mul_left_comm c] using hcompare

theorem invariantRadon_unique : invariantRadon_uniqueType := by
  intro G _ _ _ _ _ _ H hH ν₁ ν₂ h₁ hν₁ h₂ hν₂
  let : IsClosed (H : Set G) := hH
  let : LocallyCompactSpace H := hH.locallyCompactSpace
  let : SecondCountableTopology H :=
    hH.isClosedEmbedding_subtypeVal.isEmbedding.secondCountableTopology
  obtain ⟨μG, hμG⟩ := AN06.Groups.Haar.haar_exists G
  obtain ⟨μH, hμH⟩ := AN06.Groups.Haar.haar_exists H
  let : μH.IsHaarMeasure := (HaarProbability.isLeftHaarMeasure_iff_isHaarMeasure μH).mp hμH
  let T : C_c(G, ℝ) →ₗ[ℝ] C_c(G ⧸ H, ℝ) := WeilTest.weilTest μH hH
  have hT : IsFiberAverage μH T := WeilTest.isFiberAverage_weilTest μH hH
  obtain ⟨_, _, _, c₁, hc₁, _, hs₁⟩ := existsHaarLift H hH μG μH hμG hμH T hT ν₁ h₁ hν₁
  obtain ⟨_, _, _, c₂, hc₂, _, hs₂⟩ := existsHaarLift H hH μG μH hμG hμH T hT ν₂ h₂ hν₂
  let : ν₁.Regular := (D11.Ch18.isRadon_iff_regular ν₁).mp hν₁.1
  have hc : 0 < c₂ / c₁ := div_pos hc₂ hc₁
  refine ⟨c₂ / c₁, hc, eq_of_equalLifts H hH μH hμH T hT ν₂ _ hν₂.1 ?_ ?_⟩
  · exact (D11.Ch18.isRadon_iff_regular _).mpr (Measure.Regular.smul ENNReal.ofReal_ne_top)
  · intro f
    rw [integral_smul_measure, ENNReal.toReal_ofReal hc.le, smul_eq_mul, hs₁, hs₂,
      ← mul_assoc, div_mul_cancel₀ _ hc₁.ne']

end
end GeoEleven.C06.WeilNecessity
