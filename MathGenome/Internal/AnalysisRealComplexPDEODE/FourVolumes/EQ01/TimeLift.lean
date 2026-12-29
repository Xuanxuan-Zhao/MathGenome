import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.TimeLift
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ01.SpatialTrace
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

open MeasureTheory P201
namespace FourVolumes.EQ01.TimeLift
open Time
set_option maxRecDepth 8000
set_option maxHeartbeats 1600000

variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {b : {t : ℝ // 0 < t}} {u v d : ℝ → X}

private theorem completeSection (T : X →L[ℝ] Y) (L : Y →L[ℝ] X)
    (inv : ∀ g, T (L g) = g) : CompleteSpace Y := by
  apply Metric.complete_of_cauchySeq_tendsto
  intro f hf
  obtain ⟨x,hx⟩ := cauchySeq_tendsto_of_complete (L.uniformContinuous.comp_cauchySeq hf)
  exact ⟨T x, by simpa [Function.comp_def, inv] using (T.continuous.tendsto x).comp hx⟩

omit [CompleteSpace X] in
private lemma weighted (hu : MemLp u 2 (timeMeasure b)) {η : ℝ → ℝ}
    (hc : Continuous η) (hk : HasCompactSupport η) :
    Integrable (fun t => η t • u t) (timeMeasure b) := by
  have : IsFiniteMeasure (timeMeasure b) := by unfold timeMeasure timeInterval; infer_instance
  have h : MemLp (η • u) 2 (timeMeasure b) :=
    (hc.memLp_top_of_hasCompactSupport hk _).smul hu
  exact h.integrable (by norm_num)

theorem mapDerivative [CompleteSpace Y] (L : X →L[ℝ] Y)
    (hu : MemLp u 2 (timeMeasure b)) (hd : MemLp d 2 (timeMeasure b))
    (h : HasTimeDeriv b u d) : HasTimeDeriv b (L ∘ u) (L ∘ d) := by
  refine ⟨L.locallyIntegrableOn_comp h.1, L.locallyIntegrableOn_comp h.2.1, ?_⟩
  intro η hη
  have e := congrArg L (h.2.2 η hη)
  rw [map_neg, ← L.integral_comp_comm (weighted hu
    (hη.1.continuous_deriv (by simp)) hη.2.1.deriv),
    ← L.integral_comp_comm (weighted hd hη.1.continuous hη.2.1)] at e
  simpa only [map_smul, Function.comp_apply] using e

theorem mapH1 [CompleteSpace Y] (L : X →L[ℝ] Y) (h : MemTimeH1 b u) :
    MemTimeH1 b (L ∘ u) := by
  obtain ⟨hu,d,hd,e⟩ := h
  exact ⟨L.comp_memLp' hu, _, L.comp_memLp' hd, mapDerivative L hu hd e⟩

theorem subH1 (h : MemTimeH1 b u) (k : MemTimeH1 b v) :
    MemTimeH1 b (u - v) := by
  obtain ⟨hu,d,hd,e⟩ := h
  obtain ⟨hv,f,hf,g⟩ := k
  refine ⟨hu.sub hv, d - f, hd.sub hf, e.1.sub g.1, e.2.1.sub g.2.1, ?_⟩
  intro η hη
  have hc := hη.1.continuous_deriv (by simp)
  simp only [Pi.sub_apply, smul_sub]
  rw [integral_sub (weighted hu hc hη.2.1.deriv) (weighted hv hc hη.2.1.deriv),
    integral_sub (weighted hd hη.1.continuous hη.2.1) (weighted hf hη.1.continuous hη.2.1),
    ← e.2.2 η hη, ← g.2.2 η hη]
  abel

private theorem difference {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [CompleteSpace Z] (S : Submodule ℝ X) (T : X →L[ℝ] Y) (L : Y →L[ℝ] X)
    (inv : ∀ g, T (L g) = g) (ker : ∀ x, T x = 0 ↔ x ∈ S)
    (q : S →L[ℝ] Z) (hu : MemTimeH1 b u) (hv : MemTimeH1 b v)
    (he : T ∘ u =ᵐ[timeMeasure b] T ∘ v) :
    ∃ w : ℝ → S, (∀ᵐ t ∂timeMeasure b, (w t).val = u t - v t) ∧
      MemLp w 2 (timeMeasure b) ∧ MemTimeH1 b (fun t => q (w t)) := by
  let P : X →L[ℝ] S :=
    (ContinuousLinearMap.id ℝ _ - L.comp T).codRestrict S (fun x => by
      apply (ker _).mp
      change T (x - L (T x)) = 0
      rw [map_sub, inv, sub_self])
  have hw := subH1 hu hv
  refine ⟨P ∘ (u - v), ?_, P.comp_memLp' hw.1, mapH1 (q.comp P) hw⟩
  filter_upwards [he] with t ht
  change T (u t) = T (v t) at ht
  change u t - v t - L (T (u t - v t)) = _
  rw [map_sub, ht, sub_self, map_zero, sub_zero]

set_option backward.isDefEq.respectTransparency false in
theorem acts {n : ℕ} {Ω : Domain n} {𝕜 : Type} [RCLike 𝕜]
    (T : H 𝕜 Ω 1 →L[ℝ] Y) (L : Y →L[ℝ] H 𝕜 Ω 1)
    (inv : ∀ g, T (L g) = g)
    (ker : ∀ x, T x = 0 ↔ x ∈ P201Specs.hZeroSubmodule 𝕜 Ω) :
    Spec.Acts T L := by
  let this := completeSection T L inv
  refine ⟨this, fun b => ⟨?_, ?_⟩⟩
  · intro g hg
    exact ⟨mapH1 L hg, fun t => inv _, fun d hd e =>
      ⟨L.comp_memLp' hd, mapDerivative L hg.1 hd e⟩⟩
  · intro u v hu hv he
    let i := hZeroUnderlying (𝕜 := 𝕜) Ω
    let Q := (((innerSL 𝕜).comp i).flip.comp i).restrictScalars ℝ
    refine difference (Z := H10 𝕜 Ω →L⋆[𝕜] 𝕜)
      ((P201Specs.hZeroSubmodule 𝕜 Ω).restrictScalars ℝ) T L inv ker
      { toFun := fun x => Q x
        map_add' := fun x y => map_add Q x y
        map_smul' := fun r x => ?_
        cont := Q.continuous } hu hv he
    exact map_smul Q r x

theorem realTimeLift : Spec.realTimeLift := by
  intro m Ω h
  obtain ⟨T,L,hs,ho,hi,hk⟩ := SpatialTrace.realTrace.2.2.1 m Ω h
  refine ⟨T,L,hs,ho,hi,hk,acts T L hi ?_⟩
  intro x
  rw [← hk]
  rfl

theorem complexTimeLift : Spec.complexTimeLift := by
  intro m Ω h
  obtain ⟨T,L,e⟩ := SpatialTrace.complexTrace m Ω h
  exact ⟨T,L,e,acts T L e.2.2.2.1 e.2.2.2.2.1⟩

end FourVolumes.EQ01.TimeLift
