import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.AN20_C03_04
import MathGenome.Internal.PC2GeometryTransportA056.A056.Transport.AN20_C01_04
import MathGenome.Internal.PC2GeometryTransportA056.A056.Transport.AN20_C03_03
import MathGenome.Internal.PC2GeometryTransportA056.A056.Transport.OTFenchel
import MathGenome.Internal.PC2GeometryTransportA056.A056.Transport.OTQuadraticCycles

open MeasureTheory
open scoped RealInnerProductSpace
namespace A056.OT
open OTPotential

private lemma inner_integrable {d : ℕ} {μ : ProbabilityMeasure (E d)}
    (h : Integrable (fun x => ‖x‖ ^ 2) (μ : Measure (E d))) (b : E d) :
    Integrable (fun x => ⟪x, b⟫) (μ : Measure (E d)) := by
  refine ((h.add (integrable_const (‖b‖ ^ 2))).div_const 2).mono'
    (continuous_id.inner continuous_const).aestronglyMeasurable ?_
  filter_upwards with x
  dsimp
  exact (abs_real_inner_le_norm x b).trans (by nlinarith [sq_nonneg (‖x‖ - ‖b‖)])

theorem optimal_of_contact : Spec.optimal_of_contact := by
  intro d μ ν π hμ hν hp φ hc hl hs
  obtain ⟨p, hcontact⟩ := hs.exists
  obtain ⟨lb, rb⟩ := affine_bounds hcontact
  obtain ⟨px, py⟩ := mem_couplings_iff.mp hp
  let f := realPart φ
  let g := realPart (conjugate φ)
  have mf : Measurable f := hl.measurable.ereal_toReal
  have mg : Measurable g := (conjugate_lsc φ).measurable.ereal_toReal
  have fx : ∀ᵐ x ∂(μ : Measure (E d)), (f x : EReal) = φ x := by
    rw [← px]
    apply (ae_map_iff measurable_fst.aemeasurable
      (measurableSet_eq_fun mf.coe_real_ereal hl.measurable)).mpr
    filter_upwards [hs] with z hz
    exact EReal.coe_toReal hz.1.2 hz.1.1
  have gy : ∀ᵐ y ∂(ν : Measure (E d)), (g y : EReal) = conjugate φ y := by
    rw [← py]
    apply (ae_map_iff measurable_snd.aemeasurable
      (measurableSet_eq_fun mg.coe_real_ereal (conjugate_lsc φ).measurable)).mpr
    filter_upwards [hs] with z hz
    have hy := dual_contact hc ((fenchel_eq_iff hc _ _).mpr hz)
    exact EReal.coe_toReal hy.1.2 hy.1.1
  have finite_on (ρ) (hr : ρ ∈ couplings μ ν) :
      ∀ᵐ z ∂(ρ : Measure (E d × E d)), (f z.1 : EReal) = φ z.1 ∧
        (g z.2 : EReal) = conjugate φ z.2 := by
    obtain ⟨rx, ry⟩ := mem_couplings_iff.mp hr
    rw [← rx] at fx
    rw [← ry] at gy
    exact (ae_of_ae_map measurable_fst.aemeasurable fx).and
      (ae_of_ae_map measurable_snd.aemeasurable gy)
  have eq : ∀ᵐ z ∂(π : Measure (E d × E d)), f z.1 + g z.2 = ⟪z.1, z.2⟫ := by
    filter_upwards [hs, finite_on π hp] with z hz hf
    rw [← EReal.coe_eq_coe_iff, EReal.coe_add, hf.1, hf.2]
    exact (fenchel_eq_iff hc _ _).mpr hz
  let l := fun x : E d => realPart φ p.1 + (⟪x, p.2⟫ - ⟪p.2, p.1⟫)
  let r := fun y : E d => ⟪y, p.1⟫ - realPart φ p.1
  have il : Integrable l ((π : Measure (E d × E d)).map Prod.fst) := by
    rw [px]
    exact (integrable_const _).add ((inner_integrable hμ p.2).sub (integrable_const _))
  have ir : Integrable r ((π : Measure (E d × E d)).map Prod.snd) := by
    rw [py]
    exact (inner_integrable hν p.1).sub (integrable_const _)
  have hi := (quadratic_identity hμ hν hp).1
  have ifp : Integrable (f ∘ Prod.fst) (π : Measure (E d × E d)) := by
    refine integrable_of_le_of_le (mf.comp measurable_fst).aestronglyMeasurable ?_ ?_
      (il.comp_measurable measurable_fst) (hi.sub (ir.comp_measurable measurable_snd))
    · filter_upwards [finite_on π hp] with z hf
      change l z.1 ≤ f z.1
      rw [← EReal.coe_le_coe_iff, hf.1]
      simpa only [l, inner_sub_right, real_inner_comm p.2 z.1] using lb z.1
    · filter_upwards [finite_on π hp, eq] with z hf he
      change f z.1 ≤ ⟪z.1, z.2⟫ - r z.2
      rw [← he, le_sub_iff_add_le, add_le_add_iff_left, ← EReal.coe_le_coe_iff, hf.2]
      exact rb z.2
  have fi : Integrable f (μ : Measure (E d)) := by
    rw [← px]
    exact (integrable_map_measure mf.aestronglyMeasurable measurable_fst.aemeasurable).mpr ifp
  have gi : Integrable g (ν : Measure (E d)) := by
    rw [← py]
    apply (integrable_map_measure mg.aestronglyMeasurable measurable_snd.aemeasurable).mpr
    apply (hi.sub ifp).congr
    filter_upwards [eq] with z he
    exact sub_eq_of_eq_add' he.symm
  refine (quadratic_optimal_iff hμ hν).mpr ⟨hp, ?_⟩
  intro ρ hr
  obtain ⟨isum, esum⟩ := integral_marginal_sum hr fi gi
  rw [← MeasureTheory.integral_congr_ae eq, (integral_marginal_sum hp fi gi).2, ← esum]
  apply MeasureTheory.integral_mono_ae (quadratic_identity hμ hν hr).1 isum
  filter_upwards [finite_on ρ hr] with z hf
  rw [← EReal.coe_le_coe_iff, EReal.coe_add, hf.1, hf.2]
  exact fenchel hc _ _

theorem optimal_of_quadratic_cycles : Spec.optimal_of_quadratic_cycles := by
  intro d μ ν π hμ hν hp Γ hn hcy hs
  obtain ⟨φ, hc, hl, h⟩ := (Rockafellar.characterization hn).mp ((quadraticCycles Γ).mp hcy)
  exact optimal_of_contact hμ hν hp hc hl (hs.mono h)

end A056.OT
