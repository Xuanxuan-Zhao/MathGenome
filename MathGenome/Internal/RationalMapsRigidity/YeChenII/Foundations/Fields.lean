import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Foundations.Fields
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Coefficient
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Dyn

open MeasureTheory Filter

noncomputable section

namespace YeChenII

open DiskSpec (sphericalArea S)

@[inherit_doc FieldsSpec.JuliaField]
abbrev JuliaField := @FieldsSpec.JuliaField

@[inherit_doc FieldsSpec.NormalizedJuliaField]
abbrev NormalizedJuliaField := @FieldsSpec.NormalizedJuliaField

theorem normalizedJuliaField_iff : FieldsSpec.normalizedJuliaField_iff_type := by
  intro d hd f ν
  constructor
  · rintro ⟨⟨_, hinv, hFatou⟩, hnorm⟩
    exact ⟨hnorm, hinv, hFatou⟩
  · rintro ⟨hnorm, hinv, hFatou⟩
    refine ⟨⟨⟨1, ?_⟩, hinv, hFatou⟩, hnorm⟩
    have hmod : ∀ᵐ z ∂sphericalArea, ‖ν z‖ = 0 ∨ ‖ν z‖ = 1 := by
      simpa only [CoefficientSpec.CoefficientNormalized, Measure.restrict_univ] using hnorm
    filter_upwards [hmod] with z hz
    rcases hz with hz | hz <;> simp [hz]

private theorem zeroCoefficient_ae :
    ∀ᵐ z ∂sphericalArea, (0 : SphereCoefficient (Set.univ : Set S)) z = 0 := by
  have hmeasure : sphericalArea ≤ sphericalArea.restrict Set.univ := by
    rw [Measure.restrict_univ]
  exact ae_mono hmeasure
    (AEEqFun.coeFn_zero (α := S) (β := ℂ) (μ := sphericalArea.restrict Set.univ))

private theorem zeroCoefficient_invariant (f : S → S) :
    sphereCoefficientInvariant f (0 : SphereCoefficient Set.univ) := by
  change sphereBeltramiPull f (0 : SphereCoefficient Set.univ) =ᵐ[_]
    ((0 : SphereCoefficient (Set.univ : Set S)) : S → ℂ)
  by_cases h : sphericalArea.restrict (Set.univ : Set S) = 0
  · simp [h, Filter.EventuallyEq]
  · let : NeZero (sphericalArea.restrict (Set.univ : Set S)) := ⟨h⟩
    exact Eventually.of_forall (fun z => by simp [CoefficientSpec.sphereBeltramiPull])

theorem juliaField_zero : FieldsSpec.juliaField_zero_type := by
  intro d hd f
  refine ⟨⟨0, ?_⟩, zeroCoefficient_invariant f.val, ae_restrict_of_ae zeroCoefficient_ae⟩
  filter_upwards [zeroCoefficient_ae] with z hz
  simp [hz]

theorem normalizedJuliaField_zero : FieldsSpec.normalizedJuliaField_zero_type := by
  intro d hd f
  refine ⟨juliaField_zero hd f, ?_⟩
  change ∀ᵐ z ∂sphericalArea.restrict Set.univ,
    ‖(0 : SphereCoefficient (Set.univ : Set S)) z‖ = 0 ∨
      ‖(0 : SphereCoefficient (Set.univ : Set S)) z‖ = 1
  refine ae_restrict_of_ae ?_
  filter_upwards [zeroCoefficient_ae] with z hz
  simp [hz]

end YeChenII
