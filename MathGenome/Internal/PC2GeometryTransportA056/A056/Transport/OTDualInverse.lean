import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.OTDualInverse
import MathGenome.Internal.PC2GeometryTransportA056.A056.Transport.OTTransportData
import MathGenome.Internal.PC2GeometryTransportA056.A056.Transport.OTFenchel
import MathGenome.Internal.PC2GeometryTransportA056.A056.Transport.AN20_C03_05
import MathGenome.Internal.PC2GeometryTransportA056.A056.Transport.OTDensityVersions

open MeasureTheory Set
namespace A056.OTTransportData
open OTPotential

theorem dual_inverse : Spec.dual_inverse := by
  intro n μ ν f g Λ u T h hu _ hT hgrad
  obtain ⟨_, hg, _, hν, _, _, ho, _, _, hpos, _⟩ := h
  let φ : E n → EReal := fun x => u x
  let ψ := conjugate φ
  have hall : finiteDomain φ = univ := by
    ext x
    simp [finiteDomain, φ]
  have hp : ProperConvex φ := by
    refine ⟨fun x => EReal.coe_ne_bot _, ⟨0, by rw [hall]; trivial⟩, ?_⟩
    simpa [epigraph, φ] using hu.convex_epigraph
  have hr : realPart φ = u := by ext; simp [OTPotential.realPart, φ]
  have hs : ∀ᵐ x ∂(μ : Measure (E n)), T x ∈ subdifferential φ x := by
    filter_upwards [hgrad] with x hx
    have hd : OTPotential.DifferentiableAt φ x :=
      ⟨by simp [hall], by rw [hr]; exact hx.hasFDerivAt.differentiableAt⟩
    rw [subdifferential_eq_singleton hp hd, mem_singleton_iff, OTPotential.gradient, hr]
    exact hx.gradient.symm
  obtain ⟨a, ha⟩ := hs.exists
  have hψ : ProperConvex ψ := conjugate_proper hp ha
  have hc : ∀ᵐ x ∂(μ : Measure (E n)), x ∈ subdifferential ψ (T x) :=
    hs.mono fun x hx => dual_contact hp ((fenchel_eq_iff hp x (T x)).mpr hx)
  have hm : Measurable ψ := (conjugate_lsc φ).measurable
  have hfin : ∀ᵐ y ∂(ν : Measure (E n)), y ∈ finiteDomain ψ := by
    rw [← hT.2]
    apply (ae_map_iff hT.1.aemeasurable ?_).mpr
    · exact hc.mono fun x hx => hx.1
    · exact (measurableSet_eq_fun hm (measurable_const (a := ⊥))).compl.inter
        (measurableSet_eq_fun hm (measurable_const (a := ⊤))).compl
  have hac : (ν : Measure (E n)) ≪ euclideanVolume n := by
    rw [hν]
    exact withDensity_absolutelyContinuous _ _
  obtain ⟨hd, S, hS, he, _, _⟩ := convex_gradient hac hψ (conjugate_lsc φ) hfin
  have transfer (p : E n → Prop) (h : ∀ᵐ y ∂(ν : Measure (E n)), p y) :
      ∀ᵐ y ∂(euclideanVolume n).restrict Λ, p y := by
    have ht := (OT.density_ae hg.aemeasurable hν.symm p).mp h
    filter_upwards [hpos, ae_restrict_of_ae ht] with y hy hy'
    exact hy' hy
  have hcl : Λ ⊆ closure (finiteDomain ψ) := by
    have hz := ae_imp_of_ae_restrict (transfer _ hfin)
    rw [ae_iff] at hz
    intro y hy
    by_contra hn
    have hpositive := (ho.inter isClosed_closure.isOpen_compl).measure_pos
      (euclideanVolume n) ⟨y, hy, hn⟩
    apply hpositive.ne'
    refine measure_mono_null ?_ hz
    intro z hz' h
    exact hz'.2 (subset_closure (h hz'.1))
  obtain ⟨y, hy⟩ := hd.exists
  have hi : Λ ⊆ interior (finiteDomain ψ) := by
    rw [← hψ.convexOn_realPart.1.interior_closure_eq_interior_of_nonempty_interior
      ⟨y, hy.1.1⟩]
    exact interior_maximal hcl ho
  refine ⟨hi.trans interior_subset, (locallyLipschitzOn_realPart hψ).mono hi, S, hS, ?_, ?_⟩
  · apply transfer
    filter_upwards [hd] with z hz
    rw [he z hz.1]
    exact ⟨hz.1.1, hz.1.2.hasGradientAt⟩
  · rw [← hT.2] at hd
    filter_upwards [hc, ae_of_ae_map hT.1.aemeasurable hd] with x hx hx'
    rw [hx'.2, mem_singleton_iff] at hx
    exact (he _ hx'.1).trans hx.symm

end A056.OTTransportData
