import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.CountableFactors
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.ApFactor

open Filter Function MeasureTheory MeasurableSpace Set TopologicalSpace

namespace ComplexShiftLimits.CountableFactors

theorem standardBorelL2Separable : Specs.StandardBorelL2Separable :=
  @OrdinaryV89.ApFactor.standardBorelL2Separable

theorem countablyGeneratedModuloNull : Specs.CountablyGeneratedModuloNull := by
  intro Ω mΩ hBorel μ hμ m hm
  exact @OrdinaryV89.ApFactor.countablyGeneratedModuloNull
    (@NullMeasurableSpace Ω mΩ μ) inferInstance (@Measure.completion Ω mΩ μ)
    ⟨@measure_univ Ω mΩ μ hμ⟩ (@standardBorelL2Separable Ω mΩ hBorel μ hμ).2 m hm

theorem measurableVersion : Specs.MeasurableVersion := by
  classical
  intro Ω Z _ _ _ μ hμ m f
  refine ⟨?_, ?_⟩
  · intro hf
    let : Nonempty Ω := nonempty_of_isProbabilityMeasure μ
    let : Nonempty Z := Nonempty.map f inferInstance
    let code := mapNatBool Z
    have hcode : MeasurableEmbedding code :=
      (measurable_mapNatBool Z).measurableEmbedding (injective_mapNatBool Z)
    have hcoord (n : ℕ) : EventuallyMeasurable m (ae μ) (fun x => code (f x) n) :=
      ((measurable_pi_apply n).comp hcode.measurable).comp_eventuallyMeasurable hf
    have hrep (n : ℕ) :
        ∃ A : Set Ω, MeasurableSet[m] A ∧
          ((fun x => code (f x) n) ⁻¹' {true}) =ᵐ[μ] A :=
      hcoord n (measurableSet_singleton true)
    choose A hA hEq using hrep
    let b (x : Ω) (n : ℕ) : Bool := decide (x ∈ A n)
    have hb : Measurable[m] b := measurable_pi_iff.mpr fun n ↦
      measurable_to_bool (by simpa [b, preimage] using hA n)
    have hAgreement : ∀ᵐ x ∂μ, ∀ n, code (f x) n = true ↔ x ∈ A n :=
      ae_all_iff.mpr fun n ↦ (hEq n).mono fun x hx ↦ by
        simpa using iff_of_eq hx
    refine ⟨hcode.invFun ∘ b, hcode.measurable_invFun.comp hb, ?_⟩
    filter_upwards [hAgreement] with x hx
    have he : code (f x) = b x := by
      funext n
      exact Bool.eq_iff_iff.mpr (by simpa [b] using hx n)
    change f x = hcode.invFun (b x)
    rw [← he, hcode.leftInverse_invFun (f x)]
  · rintro ⟨F, hF, h⟩
    exact hF.eventuallyMeasurable_of_eventuallyEq h

theorem borelVersions : Specs.BorelVersions := by
  intro Ω ι _ μ _ Z _ _ f hf
  have hrep (i : ι) : ∃ F : Ω → Z i, Measurable F ∧ f i =ᵐ[μ] F :=
    (hf i).aemeasurable
  choose F hF hEq using hrep
  exact ⟨F, hF, ae_all_iff.mpr hEq⟩

theorem factorization : Specs.Factorization := by
  intro Ω V Z _ _ _ _ μ hμ v f
  let : Nonempty Ω := nonempty_of_isProbabilityMeasure μ
  let : Nonempty Z := Nonempty.map f inferInstance
  constructor
  · intro hf
    obtain ⟨F, hF, hEq⟩ := (measurableVersion μ _ f).mp hf
    obtain ⟨g, hg, rfl⟩ := hF.exists_eq_measurable_comp
    exact ⟨g, hg, hEq⟩
  · rintro ⟨g, hg, hEq⟩
    have hv : Measurable[MeasurableSpace.comap v inferInstance] v :=
      Measurable.of_comap_le le_rfl
    exact (hg.comp hv).eventuallyMeasurable_of_eventuallyEq hEq

theorem borelFactorizations : Specs.BorelFactorizations := by
  intro Ω V ι _ _ _ μ _ _ Z _ _ v f hv hf
  obtain ⟨v₀, hv₀, hvEq⟩ := hv.aemeasurable
  choose g hg hEq using fun i ↦ (factorization μ v (f i)).mp (hf i)
  refine ⟨v₀, g, hv₀, hg, ?_⟩
  filter_upwards [hvEq, ae_all_iff.mpr hEq] with x hx hfx
  exact ⟨hx, fun i ↦ (hfx i).trans (congrArg (g i) hx)⟩

end ComplexShiftLimits.CountableFactors
