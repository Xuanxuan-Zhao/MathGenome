import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN03.CountableDensities
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN03.C03_05

open MeasureTheory Set
open scoped ENNReal
namespace JointAnalysis.AN08.D02_02
open JointAnalysis.AN03

private theorem contraction {I J : Type*} {E : I → Type*} {F : J → Type*}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]
    [∀ j, NormedAddCommGroup (F j)] [∀ j, NormedSpace ℝ (F j)]
    (g : lp E 1 → ∀ j, F j)
    (add : ∀ x y j, g (x + y) j = g x j + g y j)
    (smul : ∀ (c : ℝ) x j, g (c • x) j = c • g x j)
    (bound : ∀ x (s : Finset J), ∑ j ∈ s, ‖g x j‖ ≤ ‖x‖) :
    ∃ T : lp E 1 →L[ℝ] lp F 1, ∀ x j, T x j = g x j := by
  let L : lp E 1 →ₗ[ℝ] lp F 1 :=
    { toFun := fun x => ⟨g x, (memℓp_gen_iff'' (by simp)).mpr
        ⟨‖x‖, norm_nonneg _, fun s => by simpa using bound x s⟩⟩
      map_add' := fun x y => lp.ext (funext (add x y))
      map_smul' := fun c x => lp.ext (funext (smul c x)) }
  have hL (x) : ‖L x‖ ≤ 1 * ‖x‖ := by
    rw [one_mul]
    apply lp.norm_le_of_forall_sum_le (by simp) (norm_nonneg _)
    intro s
    simpa using (show ∑ j ∈ s, ‖L x j‖ ≤ ‖x‖ from bound x s)
  exact ⟨L.mkContinuous 1 hL, fun _ _ => rfl⟩

theorem rnp_lp_one.{u,v,w} {I : Type w} {E : I → Type v}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]
    [∀ i, CompleteSpace (E i)]
    (h : ∀ i, C03_12.RNP.{v,u} (E i)) : C03_12.RNP.{max w v,u} (lp E 1) := by
  classical
  intro X _ μ _ m hb ha
  let ν := fun i => VectorMeasure.mapRangeL (lp.evalCLM ℝ E 1 i) m
  let J := Function.support (fun i => (ν i).variation univ)
  have fin : (∑' i, (ν i).variation univ) < ∞ := by
    rw [ENNReal.tsum_eq_iSup_sum]
    exact lt_of_le_of_lt (iSup_le fun s => CoordinateVariation.sum_le (𝕜 := ℝ) m hb s) hb
  have : Countable J := (Summable.countable_support_ennreal fin.ne).to_subtype
  let F := fun j : J => E j.val
  obtain ⟨R, hR⟩ := contraction (E := E) (F := F) (fun x j => x j.val)
    (fun _ _ _ => rfl) (fun _ _ _ => rfl) (by
      intro x s
      simpa only [Finset.sum_map, Function.Embedding.subtype_apply, ENNReal.toReal_one,
        Real.rpow_one] using! lp.sum_rpow_le_norm_rpow (by simp) x
          (s.map (Function.Embedding.subtype (· ∈ J))))
  let g : lp F 1 → ∀ i, E i := fun x i => if hi : i ∈ J then x ⟨i, hi⟩ else 0
  obtain ⟨T, hT⟩ := contraction (E := F) (F := E) g
    (by intro x y i; by_cases hi : i ∈ J <;> simp [g, hi])
    (by intro c x i; by_cases hi : i ∈ J <;> simp [g, hi])
    (by
      intro x s
      rw [← Finset.sum_subset (Finset.filter_subset (· ∈ J) s)
        (by intro i hi hn; simp [g, show i ∉ J from fun h' => hn (Finset.mem_filter.mpr ⟨hi,h'⟩)])]
      rw [← Finset.sum_subtype_eq_sum_filter]
      refine le_trans (Finset.sum_le_sum fun j _ => ?_)
        (show ∑ j ∈ s.subtype (· ∈ J), ‖x j‖ ≤ ‖x‖ by
          simpa using lp.sum_rpow_le_norm_rpow (by simp) x (s.subtype (· ∈ J)))
      simp [g, j.property])
  obtain ⟨f,hf,he⟩ := CountableDensities.rnp_lp_one (E := F) (fun j => h j.val)
    X μ (VectorMeasure.mapRangeL R m) (VectorImage.boundedVariation R m hb)
      (VectorImage.absolutelyContinuous R m μ ha)
  refine ⟨fun x => T (f x), T.integrable_comp hf, fun A hA => ?_⟩
  rw [T.integral_comp_comm hf.integrableOn, ← he A hA, VectorImage.image_apply]
  refine lp.ext (funext fun i => ?_)
  rw [hT]
  by_cases hi : i ∈ J
  · simp [g, hi, hR]
  · rw [show g (R (m A)) i = 0 by simp [g, hi]]
    have hz : (ν i).variation univ = 0 := not_ne_iff.mp hi
    exact (VectorMeasure.variation_apply_eq_zero MeasurableSet.univ).mp hz A (subset_univ A) hA

private theorem variation_ac {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E]
    {μ : Measure X} {m : VectorMeasure X E} (ha : Variation.AbsolutelyContinuous m μ) :
    m.variation ≪ μ :=
  Measure.AbsolutelyContinuous.mk fun _ hs hz =>
    (VectorMeasure.variation_apply_eq_zero hs).mpr fun t ht hm =>
      ha t hm (measure_mono_null ht hz)

theorem rnp_real.{u,w} (I : Type w) : C03_12.RNP.{w,u} (lp (fun _ : I => ℝ) 1) := by
  apply rnp_lp_one
  intro i X _ μ _ m _ ha
  obtain ⟨f,hf,_⟩ := C03_05.rn_signed μ m (variation_ac ha)
  exact ⟨f, memLp_one_iff_integrable.mp (Lp.memLp f), fun A hA => (hf A hA).1⟩

theorem rnp_complex.{u,w} (I : Type w) : C03_12.RNP.{w,u} (lp (fun _ : I => ℂ) 1) := by
  apply rnp_lp_one
  intro i X _ μ _ m _ ha
  obtain ⟨f,hf,_⟩ := C03_05.rn_complex μ m (variation_ac ha)
  exact ⟨f, memLp_one_iff_integrable.mp (Lp.memLp f), fun A hA => (hf A hA).1⟩

end JointAnalysis.AN08.D02_02
