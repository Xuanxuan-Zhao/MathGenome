import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Field
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.CWeakStrong
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith

noncomputable section

open Filter MeasureTheory
open scoped Topology

namespace YeChenExp

abbrev WeakStarConvergesOn := @Specs.YeChenExp.CWeakStrong.WeakStarConvergesOn

private theorem norm_sub_le_of_unit_modulus {a b : ℂ} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ = 1)
    {δ : ℝ} (hδ : 0 < δ) :
    ‖a - b‖ ≤ δ + (1 - (a * starRingEnd ℂ b).re) / δ := by
  have ha₂ : ‖a‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg a]
  have hsq : ‖a - b‖ ^ 2 ≤ 2 * (1 - (a * starRingEnd ℂ b).re) := by
    rw [Complex.sq_norm, Complex.normSq_sub, ← Complex.sq_norm, ← Complex.sq_norm, hb]
    linarith
  rw [add_div' _ _ _ hδ.ne', le_div_iff₀ hδ]
  nlinarith [sq_nonneg (‖a - b‖ - δ)]

/-- Weak-star convergence to a coefficient of unit modulus gives local
convergence of the integrals of the norm of the difference. -/
theorem locallyL1ConvergesOn_of_weakStar
    {ι : Type*} (l : Filter ι) (V : Set ℂ) (ν : ι → ℂ → ℂ) (μ : ℂ → ℂ)
    (hνm : ∀ i, AEMeasurable (ν i) (planeArea.restrict V))
    (hμm : AEMeasurable μ (planeArea.restrict V))
    (hν : ∀ i, ∀ᵐ z ∂planeArea.restrict V, ‖ν i z‖ ≤ 1)
    (hμ : ∀ᵐ z ∂planeArea.restrict V, ‖μ z‖ = 1)
    (hweak : WeakStarConvergesOn l V ν μ) :
    LocallyL1ConvergesOn l (fun _ => V) V ν μ := by
  intro K hK hKV
  let m := planeArea.restrict K
  let : IsFiniteMeasure m := ⟨by simpa [m, Measure.restrict_apply_univ] using hK.measure_lt_top⟩
  have hmV : m ≤ planeArea.restrict V := Measure.restrict_mono hKV le_rfl
  have hμmK := hμm.mono_measure hmV
  have hμK := ae_restrict_of_ae_restrict_of_subset hKV hμ
  have hνmK (i : ι) := (hνm i).mono_measure hmV
  have hνK (i : ι) := ae_restrict_of_ae_restrict_of_subset hKV (hν i)
  have hμI : Integrable μ m :=
    (integrable_const (1 : ℝ)).mono' hμmK.aestronglyMeasurable
      (hμK.mono fun _ h => h.le)
  have hνI (i : ι) : Integrable (ν i) m :=
    (integrable_const (1 : ℝ)).mono' (hνmK i).aestronglyMeasurable (hνK i)
  let c : ℂ → ℂ := fun z => starRingEnd ℂ (μ z)
  have hcm : AEMeasurable c m := Complex.continuous_conj.measurable.comp_aemeasurable hμmK
  have hc : ∀ᵐ z ∂m, ‖c z‖ = 1 := hμK.mono fun z hz => by simpa [c] using hz
  have hcI : Integrable c m :=
    (integrable_const (1 : ℝ)).mono' hcm.aestronglyMeasurable (hc.mono fun _ h => h.le)
  have htest : IntegrableOn (K.indicator c) V planeArea := by
    rw [IntegrableOn, integrable_indicator_iff hK.measurableSet, IntegrableOn,
      Measure.restrict_restrict_of_subset hKV]
    exact hcI
  have localize (f : ℂ → ℂ) :
      (∫ z in V, f z * K.indicator c z ∂planeArea) = ∫ z, f z * c z ∂m := by
    simp only [← Set.indicator_mul_right K f c, integral_indicator hK.measurableSet,
      Measure.restrict_restrict_of_subset hKV, m]
  have hpair : Tendsto (fun i => ∫ z, ν i z * c z ∂m) l
      (𝓝 (∫ z, μ z * c z ∂m)) := by
    simpa only [localize] using hweak (K.indicator c) htest
  have hpairI (i : ι) : Integrable (fun z => ν i z * c z) m :=
    (hνI i).mul_bdd hcm.aestronglyMeasurable (hc.mono fun _ h => h.le)
  let d (i : ι) (z : ℂ) := 1 - (ν i z * c z).re
  have hdI (i : ι) : Integrable (d i) m :=
    (integrable_const 1).sub (Complex.reCLM.integrable_comp (hpairI i))
  have hlimit : (∫ z, μ z * c z ∂m) = ∫ _ : ℂ, (1 : ℂ) ∂m := by
    apply integral_congr_ae
    filter_upwards [hμK] with z hz
    simp [c, Complex.mul_conj', hz]
  have hdint (i : ι) : (∫ z, d i z ∂m) = m.real Set.univ -
      (∫ z, ν i z * c z ∂m).re := by
    change (∫ z, 1 - (ν i z * c z).re ∂m) = _
    have hreI : Integrable (fun z => (ν i z * c z).re) m :=
      Complex.reCLM.integrable_comp (hpairI i)
    rw [integral_sub (integrable_const 1) hreI, integral_const, smul_eq_mul, mul_one]
    exact congrArg (fun x : ℝ => m.real Set.univ - x)
      (Complex.reCLM.integral_comp_comm (hpairI i))
  have hd : Tendsto (fun i => ∫ z, d i z ∂m) l (𝓝 0) := by
    have hre := (Complex.continuous_re.tendsto _).comp hpair
    have hsub := (tendsto_const_nhds (x := m.real Set.univ)).sub hre
    simpa [hdint, Function.comp_def, hlimit, integral_const] using hsub
  refine ⟨hμI, Eventually.of_forall fun i => ⟨hKV, hνI i⟩, ?_⟩
  change Tendsto (fun i => ∫ z, ‖ν i z - μ z‖ ∂m) l (𝓝 0)
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have harea : 0 ≤ m.real Set.univ := ENNReal.toReal_nonneg
  let δ := ε / (2 * (m.real Set.univ + 1))
  have hδ : 0 < δ := by positivity
  have hδarea : δ * m.real Set.univ ≤ ε / 2 := by
    dsimp [δ]
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith
  have hdsmall : ∀ᶠ i in l, (∫ z, d i z ∂m) / δ < ε / 2 :=
    (hd.div_const δ).eventually_lt_const (by simpa using half_pos hε)
  filter_upwards [hdsmall] with i hi
  have herrI := ((hνI i).sub hμI).norm
  have hupper : (∫ z, ‖ν i z - μ z‖ ∂m) ≤ δ * m.real Set.univ + (∫ z, d i z ∂m) / δ := by
    calc
      _ ≤ ∫ z, (δ + d i z / δ) ∂m := by
        apply integral_mono_ae herrI ((integrable_const δ).add ((hdI i).div_const δ))
        filter_upwards [hνK i, hμK] with z hzi hz
        exact norm_sub_le_of_unit_modulus hzi hz hδ
      _ = _ := by
        rw [integral_add (integrable_const δ) ((hdI i).div_const δ), integral_div δ (d i),
          integral_const, smul_eq_mul]
        exact congrArg (fun a : ℝ => a + (∫ z, d i z ∂m) / δ) (mul_comm _ _)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun z => norm_nonneg _)]
  linarith

end YeChenExp
