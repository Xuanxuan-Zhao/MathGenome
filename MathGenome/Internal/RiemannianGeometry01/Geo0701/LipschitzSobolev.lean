import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.LipschitzSobolev
import MathGenome.Internal.FourierSobolev.P102.U4.BiLipschitzPullback
import MathGenome.Internal.LinearPDE.P201.Elliptic.InteriorH2

open MeasureTheory Set TopologicalSpace
open scoped ENNReal

namespace Geo0701.LipschitzSobolev

open P201Specs P201Specs.InteriorH2

theorem aeDifferentiable {n : ℕ} (_hn : 1 ≤ n) (Ω : Domain n) (u : Space n → ℝ)
    (hu : LocallyLipschitzOn (Ω : Set (Space n)) u) :
    ∀ᵐ x ∂domainMeasure Ω, DifferentiableAt ℝ u x := by
  apply ExpandedFA.Sobolev.Lines.ae_on_set_of_locally_ae
  intro x hx
  obtain ⟨L, s, hs, hL⟩ := hu hx
  rw [Ω.isOpen.nhdsWithin_eq hx] at hs
  obtain ⟨r, hr, hrs⟩ := Metric.mem_nhds_iff.mp hs
  refine ⟨⟨Metric.ball x r, Metric.isOpen_ball⟩, Metric.mem_ball_self hr, ?_⟩
  filter_upwards [(hL.mono hrs).ae_differentiableWithinAt Metric.isOpen_ball.measurableSet,
    ae_restrict_mem Metric.isOpen_ball.measurableSet] with y hy hyball
  exact hy.differentiableAt (Metric.isOpen_ball.mem_nhds hyball)

private theorem derivativeMemLpTop {n : ℕ} {Ω V : Domain n} {u : Space n → ℝ}
    (hu : LocallyLipschitzOn (Ω : Set (Space n)) u) (hV : RelativelyCompactIn V Ω)
    (j : Fin n) :
    MemLp (fun x => fderiv ℝ u x (coordinate n j)) ∞ (domainMeasure V) := by
  obtain ⟨L, hL⟩ := (hu.mono hV.2).exists_lipschitzOnWith_of_compact hV.1
  have hLV := hL.mono (subset_closure : (V : Set (Space n)) ⊆ closure (V : Set (Space n)))
  apply memLp_top_of_bound
    (measurable_fderiv_apply_const ℝ u (coordinate n j)).aestronglyMeasurable
    ((L : ℝ) * ‖coordinate n j‖)
  filter_upwards [ae_restrict_mem V.isOpen.measurableSet] with x hx
  exact ((fderiv ℝ u x).le_opNorm (coordinate n j)).trans
    (mul_le_mul_of_nonneg_right
      (norm_fderiv_le_of_lipschitzOn ℝ (V.isOpen.mem_nhds hx) hLV) (norm_nonneg _))

private theorem existsLocalRepresentative {n : ℕ} (hn : 1 ≤ n) {Ω V : Domain n}
    {u : Space n → ℝ} (hu : LocallyLipschitzOn (Ω : Set (Space n)) u)
    (hV : RelativelyCompactIn V Ω) :
    ∃ v : H ℝ V 1, (hUnderlying V 1 v : Space n → ℝ) =ᵐ[domainMeasure V] u ∧
      ∀ j, (hFirstDerivative v j : Space n → ℝ) =ᵐ[domainMeasure V]
        fun x => fderiv ℝ u x (coordinate n j) := by
  have hsub : (V : Set (Space n)) ⊆ Ω := subset_closure.trans hV.2
  have huV := hu.mono hsub
  let : IsFiniteMeasure (domainMeasure V) :=
    ⟨by
      rw [domainMeasure, Measure.restrict_apply_univ]
      exact (measure_mono subset_closure).trans_lt (hV.1.measure_lt_top (μ := volume))⟩
  obtain ⟨C, hC⟩ := hV.1.exists_bound_of_continuousOn (hu.continuousOn.mono hV.2)
  have hu2 : MemLp u 2 (domainMeasure V) :=
    MemLp.of_bound (huV.continuousOn.aestronglyMeasurable V.isOpen.measurableSet) C
      ((ae_restrict_mem V.isOpen.measurableSet).mono fun x hx => hC x (subset_closure hx))
  let du (j : Fin n) (x : Space n) := fderiv ℝ u x (coordinate n j)
  have hd2 (j : Fin n) : MemLp (du j) 2 (domainMeasure V) :=
    (derivativeMemLpTop hu hV j).mono_exponent le_top
  let u₂ : P201Specs.Lp ℝ V 2 := hu2.toLp u
  let d₂ (j : Fin n) : P201Specs.Lp ℝ V 2 := (hd2 j).toLp (du j)
  have huR : regularDistribution V u₂ = regularDistribution V u :=
    (P102.U4.regular_injectivity n ℝ V _ _
      (P102.U4.domainLp_locallyIntegrable V 2 u₂)
      (huV.continuousOn.locallyIntegrableOn V.isOpen.measurableSet)).mpr hu2.coeFn_toLp
  have hdLI (j : Fin n) : LocallyIntegrableOn (du j) V volume :=
    locallyIntegrableOn_of_locallyIntegrable_restrict ((hd2 j).locallyIntegrable (by norm_num))
  have hdR (j : Fin n) : regularDistribution V (d₂ j) = regularDistribution V (du j) :=
    (P102.U4.regular_injectivity n ℝ V _ _
      (P102.U4.domainLp_locallyIntegrable V 2 (d₂ j)) (hdLI j)).mpr (hd2 j).coeFn_toLp
  have hD : ∀ᵐ x ∂domainMeasure V, HasFDerivAt u (fderiv ℝ u x) x :=
    (aeDifferentiable hn V u huV).mono fun _ hx => hx.hasFDerivAt
  obtain ⟨v, hv, hdv⟩ := P201.InteriorH2.h1FromWeakDerivatives V u₂ d₂ (fun j => by
    change distributionDerivative {j} (regularDistribution V u₂) = regularDistribution V (d₂ j)
    rw [huR, hdR j]
    exact P102.U4.weakDerivative_of_locallyLipschitzOn hn V u (fderiv ℝ u) huV hD j (hdLI j))
  refine ⟨v, ?_, fun j => ?_⟩
  · rw [hv]
    exact hu2.coeFn_toLp
  · change (P201.hFirstDerivative v j : Space n → ℝ) =ᵐ[domainMeasure V] du j
    rw [hdv j]
    exact (hd2 j).coeFn_toLp

theorem locallyH1 {n : ℕ} (hn : 1 ≤ n) (Ω : Domain n) (u : Space n → ℝ)
    (hu : LocallyLipschitzOn (Ω : Set (Space n)) u) : LocallyH Ω 1 u := by
  intro V hV
  obtain ⟨v, hv, _⟩ := existsLocalRepresentative hn hu hV
  exact ⟨v, hv⟩

theorem weakDerivatives {n : ℕ} (hn : 1 ≤ n) (Ω : Domain n) (u : Space n → ℝ)
    (hu : LocallyLipschitzOn (Ω : Set (Space n)) u)
    (V : Domain n) (hV : RelativelyCompactIn V Ω) (j : Fin n) :
    MemLp (fun x => fderiv ℝ u x (coordinate n j)) ∞ (domainMeasure V) ∧
    ∀ v : H ℝ V 1, (hUnderlying V 1 v : Space n → ℝ) =ᵐ[domainMeasure V] u →
      (hFirstDerivative v j : Space n → ℝ) =ᵐ[domainMeasure V]
        fun x => fderiv ℝ u x (coordinate n j) := by
  refine ⟨derivativeMemLpTop hu hV j, fun v hv => ?_⟩
  obtain ⟨w, hw, hdw⟩ := existsLocalRepresentative hn hu hV
  have hvw : v = w :=
    P201.hilbertUnderlyingInjective V 1 (MeasureTheory.Lp.ext (hv.trans hw.symm))
  simpa only [hvw] using hdw j

end Geo0701.LipschitzSobolev
