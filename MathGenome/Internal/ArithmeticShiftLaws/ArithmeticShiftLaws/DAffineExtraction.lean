import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.DAffineExtraction
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.DAffineData
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.Companion.ArrayExtraction
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.Companion.ArrayPrefixLimits
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.Companion.ArrayLimitTests
import Batteries.Tactic.OpenPrivate

open Filter MeasureTheory
open scoped Topology ENNReal BoundedContinuousFunction

namespace ArithmeticShiftLaws.DAffineExtraction

open ComplexShiftLimits.Companion
open DAffineExtractionSpec
open OrdinaryV89.AffineWeakSpec (cutoff)

noncomputable section

theorem recenter : recenterStatement := by
  intro k d hk N ψ h v hv
  exact ⟨ArrayExtractionSpec.translatedWeight ψ (h (AArrayDataSpec.firstSite hk)),
    ArrayExtraction.translatedWeightAt ψ _,
    ArrayExtraction.recenterCorrelation N ψ h v (AArrayDataSpec.firstSite hk) hv⟩

open private correlationTest continuous_correlationTest correlationTest_integral
  windowTest continuous_windowTest windowTest_integral from
  MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.Companion.ArrayLimitTests

private theorem integrate_correlation {k : ℕ} {d : ℕ+}
    (ψ : AArrayDataSpec.PeriodicWeight d) (h : Fin k → ℤ)
    (α : Fin k → CoreSpec.CompletePhase) (v : ℕ → Fin k → OrdinaryV89.ArithmeticSequence)
    (hv : ∀ l j, OrdinaryV89.OneBounded (v l j)) (N : ℕ → ℕ) (hN : ∀ l, 0 < N l)
    (μ : ProbabilityMeasure (DAffineDataSpec.Record k)) (γ : ℂ)
    (hweak : DAffineDataSpec.ConvergesAt α v hv N (1 / 4) μ)
    (hγ : Tendsto (fun l => AArrayDataSpec.weightedCorrelation (N l) ψ h (v l)) atTop (𝓝 γ)) :
    (∫ y, correlationTest ψ h y ∂(μ : Measure _)) = γ := by
  let f := correlationTest ψ h
  let F : DAffineDataSpec.Record k →ᵇ ℂ :=
    BoundedContinuousFunction.mkOfCompact ⟨f, continuous_correlationTest ψ h⟩
  have component (A : ℂ →L[ℝ] ℝ) : A (∫ y, f y ∂(μ : Measure _)) = A γ := by
    let G : DAffineDataSpec.Record k →ᵇ ℝ :=
      BoundedContinuousFunction.mkOfCompact ⟨fun y => A (f y),
        A.continuous.comp (continuous_correlationTest ψ h)⟩
    have heq (ρ : Measure (DAffineDataSpec.Record k)) [IsFiniteMeasure ρ] :
        (∫ y, G y ∂ρ) = A (∫ y, f y ∂ρ) :=
      A.integral_comp_comm (F.integrable ρ)
    have hrow (l : ℕ) :
        (∫ y, G y ∂DAffineDataSpec.rowLaw α v hv N l (1 / 4)) =
          A (AArrayDataSpec.weightedCorrelation (N l) ψ h (v l)) := by
      have : IsProbabilityMeasure (DAffineDataSpec.rowLaw α v hv N l (1 / 4)) :=
        ArrayRecords.finiteLawProbability α (v l) (hv l) _ _
          (by simpa using (show (1 : ℝ) ≤ N l by exact_mod_cast hN l))
      rw [heq]
      exact congrArg A (correlationTest_integral ψ h α v hv N l)
    have ht := hweak G
    simp only [hrow, heq (μ : Measure _)] at ht
    exact tendsto_nhds_unique ht (A.continuous.continuousAt.tendsto.comp hγ)
  exact Complex.ext (component Complex.reCLM) (component Complex.imCLM)

theorem extraction : extractionStatement := by
  intro k d N h v α ψ H hlimsup
  let i := AArrayDataSpec.firstSite H.1
  let ψ' := ArrayExtractionSpec.translatedWeight ψ (h i)
  obtain ⟨φ, hφ, γ, L, hγ, horiginal, hrecenter, hwindows⟩ :=
    ArrayExtraction.commonSubsequence ψ H hlimsup
  obtain ⟨τ, M, hτ, hM⟩ := ArrayPrefixLimits.extraction H.1 α (v ∘ φ)
    (fun l j => H.2.2.2.2.1 (φ l) j) (N ∘ φ)
    (fun l => H.2.2.1 (φ l)) (H.2.2.2.1.comp hφ.tendsto_atTop)
  have hmono := hφ.comp hτ
  obtain ⟨hzero, H'⟩ := ArrayExtraction.recenterHypotheses H
  have hmarg (t : ℝ) (ht : 0 < t) :=
    ArrayPrefixLimits.realTimeMarginal (M t : Measure (DAffineDataSpec.Record k))
      (hM.marginal t ht)
  refine ⟨ψ', φ ∘ τ, γ, L, M, ArrayExtraction.translatedWeightAt ψ _, hzero,
    hmono, ?_, hγ, horiginal.comp hτ.tendsto_atTop, hrecenter.comp hτ.tendsto_atTop,
    ?_, hM, hmarg, ?_, ?_, ?_, ?_⟩
  · exact ⟨H'.1, H'.2.1, fun l => H'.2.2.1 ((φ ∘ τ) l),
      H'.2.2.2.1.comp hmono.tendsto_atTop, fun l => H'.2.2.2.2.1 ((φ ∘ τ) l),
      fun j c A hA => (H'.2.2.2.2.2 j c A hA).comp hmono.tendsto_atTop⟩
  · intro m B hm hB hd
    exact (hwindows m B hm hB hd).comp hτ.tendsto_atTop
  · intro t ht s
    have hu : Measurable (DAffineDataSpec.time (k := k)) :=
      (measurable_subtype_coe.comp measurable_fst).div
        (measurable_const.sub (measurable_subtype_coe.comp measurable_fst))
    let f := fun y : DAffineDataSpec.Record k =>
      (DAffineDataSpec.time y, y.2.1, y.2.2.1)
    have hf : Measurable f := hu.prodMk (measurable_snd.fst.prodMk measurable_snd.snd.fst)
    have hlevel : f ⁻¹' ({s} ×ˢ Set.univ) = {y | DAffineDataSpec.time y = s} := by
      ext y
      simp [f]
    rw [← hlevel, ← Measure.map_apply hf ((measurableSet_singleton s).prod MeasurableSet.univ),
      hmarg t ht, Measure.prod_prod, ProbabilityTheory.cond_apply measurableSet_Ioc]
    simp [measure_mono_null (Set.inter_subset_right (s := Set.Ioc 0 t) (t := {s}))
      (show (volume : Measure ℝ) {s} = 0 by simp)]
  · intro s t hs hst
    have hsets : cutoff (k := k) s =ᵐ[(M t : Measure _)] {y | DAffineDataSpec.time y ≤ s} := by
      filter_upwards [hM.positive_time t (hs.trans_le hst)] with y hy
      exact propext (OrdinaryV89.AffineWeak.mem_cutoff_iff hs y hy)
    rw [← measure_congr hsets, ← Measure.restrict_apply_univ, hM.restrict_eq s t hs hst]
    simp
  · exact integrate_correlation ψ' _ α (v ∘ (φ ∘ τ)) _
      (N ∘ (φ ∘ τ)) (fun l => H.2.2.1 ((φ ∘ τ) l)) _ γ
      (hM.converges (1 / 4) (by norm_num)) (hrecenter.comp hτ.tendsto_atTop)
  · intro m B hm hB hd
    have hBpos : 0 < (B : ℝ) := Nat.cast_pos.mpr (by omega)
    let F : DAffineDataSpec.Record k →ᵇ ℝ :=
      BoundedContinuousFunction.mkOfCompact ⟨windowTest i m, continuous_windowTest H.1 i m⟩
    have ht := hM.converges (B : ℝ) hBpos F
    let w := v ∘ (φ ∘ τ)
    let R := N ∘ (φ ∘ τ)
    let hw := fun l j => H.2.2.2.2.1 ((φ ∘ τ) l) j
    change Tendsto (fun l => ∫ y, windowTest i m y ∂
      ArrayRecordsSpec.rowLaw α w hw R l (B : ℝ)) atTop _ at ht
    have hrow : (fun l => ∫ y, windowTest i m y ∂
        ArrayRecordsSpec.rowLaw α w hw R l (B : ℝ)) =
        fun l => AArrayDataSpec.firstWindowAverage H.1 m B (R l) (w l) :=
      funext (windowTest_integral H.1 m B α w hw R)
    rw [hrow] at ht
    exact tendsto_nhds_unique ht ((hwindows m B hm hB hd).comp hτ.tendsto_atTop)

end
end ArithmeticShiftLaws.DAffineExtraction
