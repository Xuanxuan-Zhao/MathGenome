import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.OTBrenierGraph
import MathGenome.Internal.PC2GeometryTransportA056.A056.Transport.AN20_C01_02
import MathGenome.Internal.PC2GeometryTransportA056.A056.Transport.AN20_C03_01
import MathGenome.Internal.PC2GeometryTransportA056.A056.Transport.AN20_C03_03
import MathGenome.Internal.PC2GeometryTransportA056.A056.Transport.AN20_C03_05
import MathGenome.Internal.PC2GeometryTransportA056.A056.Transport.OTMoments

open MeasureTheory
namespace A056.OT
open OTPotential

theorem brenierGraph : Spec.brenierGraph := by
  intro d μ ν π hμ hν hac hopt
  let c : E d × E d → ℝ := fun z => ‖z.1 - z.2‖ ^ 2 / 2
  have hc : Continuous c :=
    (((continuous_fst.sub continuous_snd).norm).pow 2).div_const 2
  have hi : Integrable c (π : Measure (E d × E d)) := by
    have h := euclideanCouplingMoment (by norm_num : (1 : ℝ) ≤ 2) hμ hν hopt.1
    simp only [Real.rpow_two] at h
    exact h.div_const 2
  have hf : planCost (fun z => (c z : EReal)) π ≠ ⊤ := by
    rw [planCost, integral_real hi]
    exact EReal.coe_ne_top _
  have hcy := optimalSupportCycles μ ν π hc
    (fun z => div_nonneg (sq_nonneg _) (by norm_num : (0 : ℝ) ≤ 2)) hopt hf
  have hs : ∀ᵐ z ∂(π : Measure (E d × E d)), z ∈ (π : Measure (E d × E d)).support :=
    Measure.support_mem_ae
  obtain ⟨p, hp⟩ := hs.exists
  obtain ⟨φ, hφ, hl, hsub⟩ := (Rockafellar.characterization ⟨p, hp⟩).mp
    ((quadraticCycleEquivalence _).mp hcy)
  have ha := hs.mono hsub
  have hfst := (mem_couplings_iff.mp hopt.1).1
  have hm : MeasurableSet (finiteDomain φ) :=
    (measurableSet_eq_fun hl.measurable (measurable_const (a := ⊥))).compl.inter
      (measurableSet_eq_fun hl.measurable (measurable_const (a := ⊤))).compl
  have hdom : ∀ᵐ x ∂(μ : Measure (E d)), x ∈ finiteDomain φ := by
    rw [← hfst]
    exact (ae_map_iff measurable_fst.aemeasurable hm).mpr (ha.mono fun _ hz => hz.1)
  obtain ⟨hd, T, hT, hgrad, _, _⟩ := convex_gradient hac hφ hl hdom
  have hsing : ∀ᵐ x ∂(μ : Measure (E d)), OTPotential.DifferentiableAt φ x ∧
      T x = OTPotential.gradient φ x ∧ subdifferential φ x = {T x} := by
    filter_upwards [hd] with x hx
    exact ⟨hx.1, hgrad x hx.1, by rw [hgrad x hx.1, hx.2]⟩
  refine ⟨φ, hφ, hl, hsub, ⟨p, hp, hsub p hp⟩, ha, hdom, T, hT, hgrad, hsing, ?_⟩
  rw [← hfst] at hsing
  have hg : ∀ᵐ z ∂(π : Measure (E d × E d)), z.2 = T z.1 := by
    filter_upwards [ha, ae_of_ae_map measurable_fst.aemeasurable hsing] with z hz hx
    rw [hx.2.2] at hz
    exact hz
  exact ⟨hg, eq_graphLaw_of_full_mass hT hopt.1
    ((prob_compl_eq_zero_iff (measurableSet_eq_fun measurable_snd (hT.comp measurable_fst))).mp hg)⟩

end A056.OT
