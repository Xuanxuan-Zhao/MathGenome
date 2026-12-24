import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Rigidity.Line
import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Rigidity.MainRigidity
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Field
import Batteries.Tactic.OpenPrivate

import MathGenome.Internal.RationalMapsRigidity.YeChenII.Rigidity.MainRigidity
open Set MeasureTheory Filter

noncomputable section

namespace YeChenII

open CoefficientSpec (CoefficientNormalized)
open LineSpec (HasInvariantJuliaLineField)
open FieldsSpec (NormalizedJuliaField)
open private rat_coefficient_context from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Field

private theorem line_pull_congr {d : ℕ} (f : RatdefsSpec.Rat d) {v w : S → ℂ}
    (hvw : v =ᵐ[sphericalArea] w) :
    CoefficientSpec.sphereBeltramiPull f.val v =ᵐ[sphericalArea]
      CoefficientSpec.sphereBeltramiPull f.val w := by
  have h := rat_coefficient_context f
  have h' := coefficientPull_ae (M := .sphere) (N := .sphere)
    h.1 h.2 isOpen_univ (mapsTo_univ _ _)
    (show v =ᵐ[sphericalArea.restrict univ] w by simpa only [Measure.restrict_univ])
  simpa only [coefficientPull_coordinates.2.2, ChangeSpec.area, Measure.restrict_univ] using h'

private theorem line_of_normalized {d : ℕ} {hd : 2 ≤ d} {f : RatdefsSpec.Rat d}
    {v : SphereCoefficient univ} (hv : NormalizedJuliaField hd f v) (hvne : v ≠ 0) :
    HasInvariantJuliaLineField f := by
  obtain ⟨A, θ, hA, hθ, hJ, hpos, hrep⟩ := normalizedJuliaField_angle hd f v hv hvne
  refine ⟨A, θ, hA, hθ, hJ, hpos, ?_⟩
  have hinv : CoefficientSpec.sphereBeltramiPull f.val v =ᵐ[sphericalArea] (v : S → ℂ) := by
    simpa only [CoefficientSpec.sphereCoefficientInvariant, Measure.restrict_univ] using hv.1.2.1
  exact (line_pull_congr f hrep).symm.trans (hinv.trans hrep)

theorem hasInvariantJuliaLineField_iff_nonzero_conditional :
    LineSpec.hasInvariantJuliaLineField_iff_nonzero_type := by
  intro d hd f
  constructor
  · rintro ⟨A, θ, hA, hθ, hJ, hpos, hinv⟩
    let μ : S → ℂ := A.indicator (fun z => (Circle.exp (2 * θ z) : ℂ))
    have hμ : Measurable μ :=
      ((continuous_subtype_val.comp Circle.exp.continuous).measurable.comp
        (measurable_const.mul hθ)).indicator hA
    let v : SphereCoefficient univ := AEEqFun.mk μ hμ.aestronglyMeasurable
    have hrep : (v : S → ℂ) =ᵐ[sphericalArea] μ := by
      simpa only [Measure.restrict_univ] using
        (AEEqFun.coeFn_mk μ (μ := sphericalArea.restrict univ) hμ.aestronglyMeasurable)
    have hμA (z : S) : μ z ≠ 0 ↔ z ∈ A := by
      classical
      by_cases hz : z ∈ A
      · dsimp only [μ]
        rw [Set.indicator_of_mem hz]
        exact iff_of_true (Circle.coe_ne_zero _) hz
      · simp [μ, hz]
    refine ⟨v, ⟨⟨1, ?_⟩, ?_, ?_⟩, ?_⟩
    · filter_upwards [hrep] with z hz
      classical
      rw [hz]
      dsimp only [μ]
      by_cases hzA : z ∈ A
      · rw [Set.indicator_of_mem hzA, Circle.norm_coe]
      · rw [Set.indicator_of_notMem hzA, norm_zero]
        exact zero_le_one
    · change CoefficientSpec.sphereBeltramiPull f.val v =ᵐ[sphericalArea.restrict univ] (v : S → ℂ)
      exact ae_restrict_of_ae ((line_pull_congr f hrep).trans (hinv.trans hrep.symm))
    · have hF : IsOpen (DynSpec.fatouSet f) := isOpen_sUnion fun U hU => hU.1
      filter_upwards [hrep.restrict, ae_restrict_mem hF.measurableSet] with z hz hzF
      rw [hz]
      exact not_ne_iff.mp fun hn => hJ ((hμA z).mp hn) hzF
    · apply (sphereCoefficient_ne_zero_iff v).mpr
      have hset : {z | v z ≠ 0} =ᵐ[sphericalArea] A := by
        filter_upwards [hrep] with z hz
        exact propext (hz ▸ hμA z)
      rwa [measure_congr hset]
  · rintro ⟨v, hv, hvne⟩
    refine line_of_normalized (normalizeJuliaField hd f v hv) ?_
    apply (sphereCoefficient_ne_zero_iff _).mpr
    have hset : {z | normalizeSphereCoefficient v z ≠ 0} =ᵐ[sphericalArea] {z | v z ≠ 0} := by
      filter_upwards [normalizeSphereCoefficient_ae v] with z hz
      exact propext (not_congr hz.1)
    rw [measure_congr hset]
    exact (sphereCoefficient_ne_zero_iff v).mp hvne

private theorem unit_descent_norm {d : ℕ} {f : RatdefsSpec.Rat d}
    (p : ClLattesSpec.FlexiblePresentation f) {v : S → ℂ}
    (h : CoefficientSpec.planeSphereBeltramiPull
      (p.projection ∘ ClFlatSpec.flatProjection p.lattice) v =ᵐ[planeArea] fun _ => 1) :
    ∀ᵐ y ∂sphericalArea, ‖v y‖ = 1 := by
  let H := p.projection ∘ ClFlatSpec.flatProjection p.lattice
  have hsurj : Function.Surjective H := p.signQuotient.surjective.comp QuotientAddGroup.mk_surjective
  have hhol : GermSpec.Holomorphic (M := .plane) (N := .sphere) univ H := by
    simpa only [GermSpec.Holomorphic, ClFlatSpec.FlatSphereHolomorphicOn, preimage_univ] using
      p.signQuotient.holomorphic
  have hnon : GermSpec.ComponentwiseNonconstant univ H := by
    intro z _ hz
    have hc (w : ℂ) : H w = H z := hz (by simp [connectedComponentIn_univ])
    obtain ⟨a, ha⟩ := hsurj (DiskSpec.sphereFinite 0)
    obtain ⟨b, hb⟩ := hsurj DiskSpec.sphereInfty
    have he : DiskSpec.sphereFinite 0 = DiskSpec.sphereInfty :=
      ha.symm.trans ((hc a).trans ((hc b).symm.trans hb))
    simp [DiskSpec.sphereFinite, DiskSpec.sphereInfty, D12Complex.sphereFinite,
      D12Complex.sphereInfty] at he
  have hn := (coefficientPull_norm (M := .plane) (N := .sphere) v
    hhol hnon isOpen_univ (mapsTo_univ _ _)).1
  have hnorm : ∀ᵐ z ∂planeArea, ‖v (H z)‖ = 1 := by
    rw [coefficientPull_coordinates.2.1, Measure.restrict_univ] at hn
    filter_upwards [hn, h] with z hzn hz
    exact hzn.symm.trans (by rw [hz, norm_one])
  rw [ae_iff] at hnorm ⊢
  have himage := Null.image_null (M := .plane) (N := .sphere) hhol hnon
    (subset_univ (H ⁻¹' {y | ¬ ‖v y‖ = 1})) hnorm
  rwa [hsurj.image_preimage] at himage

theorem hasInvariantJuliaLineField_iff_flexibleLattes_conditional :
    MainRigiditySpec.main_rigidity_type → LineSpec.hasInvariantJuliaLineField_iff_flexibleLattes_type := by
  intro rigidity d hd f
  obtain ⟨hvanish, _, hpresentation⟩ := rigidity hd f
  constructor
  · intro hline
    by_contra hflex
    obtain ⟨v, hv, hvne⟩ :=
      (hasInvariantJuliaLineField_iff_nonzero_conditional hd f).mp hline
    obtain ⟨w, hw, hwv⟩ := (juliaField_iff_exists_mem_subspace hd f v).mp hv
    rw [hvanish hflex, Submodule.mem_bot] at hw
    exact hvne (hwv.symm.trans (by rw [hw]; rfl))
  · rintro ⟨p⟩
    obtain ⟨_, _, e, he⟩ := hpresentation p
    let w := e 1
    have hfield := (mem_juliaFieldSubspace hd f w.val).mp w.property
    have hpull := (he 1 w.val).mpr rfl
    have hunit : ∀ᵐ y ∂sphericalArea, ‖w.val y‖ = 1 := unit_descent_norm p hpull
    have hnormalized : CoefficientNormalized w.val.val := by
      apply ae_restrict_of_ae
      exact hunit.mono fun _ h => Or.inr h
    have hne : w.val.val ≠ 0 := by
      intro hz
      have hwzero : w = 0 := Subtype.ext (Subtype.ext hz)
      have hone : (1 : ℂ) = 0 := e.injective (hwzero.trans e.map_zero.symm)
      exact one_ne_zero hone
    exact line_of_normalized ⟨hfield, hnormalized⟩ hne

end YeChenII

theorem _root_.«YeChenII».«hasInvariantJuliaLineField_iff_flexibleLattes» : _root_.«YeChenII».«LineSpec».«hasInvariantJuliaLineField_iff_flexibleLattes_type» :=
  @_root_.«YeChenII».«hasInvariantJuliaLineField_iff_flexibleLattes_conditional» (@_root_.«YeChenII».«main_rigidity»)
theorem _root_.«YeChenII».«hasInvariantJuliaLineField_iff_nonzero» : _root_.«YeChenII».«LineSpec».«hasInvariantJuliaLineField_iff_nonzero_type» :=
  @_root_.«YeChenII».«hasInvariantJuliaLineField_iff_nonzero_conditional»
