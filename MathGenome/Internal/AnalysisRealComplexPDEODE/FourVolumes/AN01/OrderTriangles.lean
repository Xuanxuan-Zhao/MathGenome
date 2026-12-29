import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN01.SignedIntegral
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN01.OrderTriangles

open Set MeasureTheory

namespace FourVolumes.AN01

local instance finiteVar (μ : SignedMeasure ℝ) : IsFiniteMeasure μ.variation := by
  rw [← totalVariation_eq_variation]
  infer_instance

theorem orderIndicators_integrable (μ ν : SignedMeasure ℝ) :
    Integrable ({p : ℝ × ℝ | p.1 ≤ p.2}.indicator (fun _ => (1 : ℝ)))
      (μ.variation.prod ν.variation) ∧
    Integrable ({p : ℝ × ℝ | p.2 ≤ p.1}.indicator (fun _ => (1 : ℝ)))
      (μ.variation.prod ν.variation) :=
  ⟨(integrable_const _).indicator (measurableSet_le measurable_fst measurable_snd),
   (integrable_const _).indicator (measurableSet_le measurable_snd measurable_fst)⟩

private theorem mass (μ : SignedMeasure ℝ) {s : Set ℝ} (hs : MeasurableSet s) :
    (∫ᵛ x, s.indicator (fun _ => (1 : ℝ)) x ∂•μ) = μ s := by
  rw [VectorMeasure.integral_indicator_const _ hs]
  exact one_mul _

private theorem sections (μ ν : SignedMeasure ℝ) (s : ℝ → Set ℝ)
    (hs : ∀ t, MeasurableSet (s t))
    (h : Integrable (fun p : ℝ × ℝ => (s p.1).indicator (fun _ => (1 : ℝ)) p.2)
      (ν.variation.prod μ.variation)) :
    ν.Integrable (fun t => μ (s t)) := by
  have e : (fun t => μ (s t)) =
      (fun t => ∫ᵛ x, (s t).indicator (fun _ => (1 : ℝ)) x ∂•μ) :=
    funext fun t => (mass μ (hs t)).symm
  rw [e]
  exact h.integral_vectorMeasure_prod_left

private theorem exchange (μ ν : SignedMeasure ℝ) :
    (∫ᵛ t, ν (Iic t) ∂•μ) = ∫ᵛ t, μ (Ici t) ∂•ν := by
  let B := ContinuousLinearMap.lsmul ℝ ℝ (E := ℝ)
  have flip : B.flip = B := by
    refine ContinuousLinearMap.ext fun x => ContinuousLinearMap.ext fun y => ?_
    exact mul_comm y x
  have h := VectorMeasure.integral_integral_smul_swap (μ := μ) (ν := ν) (B := B)
    (f := fun x y => (Iic x).indicator (fun _ => (1 : ℝ)) y)
    (orderIndicators_integrable μ ν).2
  have e (y x : ℝ) : (Iic x).indicator (fun _ => (1 : ℝ)) y =
      (Ici y).indicator (fun _ => (1 : ℝ)) x := by
    simp [Set.indicator, mem_Iic, mem_Ici]
  rw [flip] at h
  conv at h =>
    rhs
    arg 2
    ext y
    arg 2
    ext x
    rw [e]
  simpa only [mass ν measurableSet_Iic, mass μ measurableSet_Ici] using h

private theorem splitMass (μ : SignedMeasure ℝ) (t : ℝ) :
    μ (Iic t) + μ (Ici t) = μ univ + μ {t} := by
  have h := VectorMeasure.of_add_of_sdiff (v := μ) (measurableSet_singleton t) measurableSet_Ici
    (singleton_subset_iff.mpr (show t ∈ Ici t by simp))
  have e : Ici t \ {t} = (Iic t)ᶜ := by
    ext x
    simp only [mem_sdiff, mem_Ici, mem_singleton_iff, mem_compl_iff, mem_Iic]
    exact ⟨fun ⟨a,b⟩ c => b (le_antisymm c a), fun c => ⟨(lt_of_not_ge c).le, (lt_of_not_ge c).ne'⟩⟩
  rw [e, VectorMeasure.of_compl measurableSet_Iic] at h
  rw [← h]
  abel

private theorem supportedMass (μ : SignedMeasure ℝ) {a b : ℝ}
    (h : μ.totalVariation (Ioc a b)ᶜ = 0) {s u : Set ℝ}
    (hs : MeasurableSet s) (hu : MeasurableSet u) (sub : s ⊆ u)
    (he : u ∩ Ioc a b ⊆ s) : μ s = μ u := by
  rw [totalVariation_eq_variation] at h
  have hz : μ (u \ s) = 0 := by
    apply (VectorMeasure.variation_apply_eq_zero (μ := μ) measurableSet_Ioc.compl).mp h _ _ (hu.diff hs)
    exact fun x hx hx' => hx.2 (he ⟨hx.1, hx'⟩)
  simpa only [hz, add_zero] using VectorMeasure.of_add_of_sdiff (v := μ) hs hu sub

private theorem lower (μ : SignedMeasure ℝ) {a b : ℝ}
    (h : μ.totalVariation (Ioc a b)ᶜ = 0) :
    (fun t => μ (Ioc a t)) = (fun t => μ (Iic t)) :=
  funext fun _ => supportedMass μ h measurableSet_Ioc measurableSet_Iic
    (fun _ hx => hx.2) (fun _ hx => ⟨hx.2.1, hx.1⟩)

theorem orderTriangles (μ ν : SignedMeasure ℝ) (a b : ℝ)
    (hμ : μ.totalVariation (Ioc a b)ᶜ = 0) (hν : ν.totalVariation (Ioc a b)ᶜ = 0) :
    (∫ᵛ t, μ (Ioc a t) ∂•ν) + (∫ᵛ t, ν (Ioc a t) ∂•μ) =
      μ (Ioc a b) * ν (Ioc a b) + (∫ᵛ t, μ {t} ∂•ν) := by
  have l := sections μ ν Iic (fun _ => measurableSet_Iic) (orderIndicators_integrable ν μ).2
  have r := sections μ ν Ici (fun _ => measurableSet_Ici) (orderIndicators_integrable ν μ).1
  have d := sections μ ν (fun t => {t}) (fun t => measurableSet_singleton t)
    (show Integrable ({p : ℝ × ℝ | p.2 = p.1}.indicator (fun _ => (1 : ℝ)))
        (ν.variation.prod μ.variation) from
      (integrable_const _).indicator (measurableSet_eq_fun measurable_snd measurable_fst))
  have c : ν.Integrable (fun _ => μ univ) := integrable_const _
  rw [lower μ hμ, lower ν hν, exchange μ ν, ← VectorMeasure.integral_fun_add l r,
    supportedMass μ hμ measurableSet_Ioc MeasurableSet.univ (subset_univ _) inter_subset_right,
    supportedMass ν hν measurableSet_Ioc MeasurableSet.univ (subset_univ _) inter_subset_right]
  simp_rw [splitMass μ]
  rw [VectorMeasure.integral_fun_add c d, VectorMeasure.integral_const]
  rfl

end FourVolumes.AN01
