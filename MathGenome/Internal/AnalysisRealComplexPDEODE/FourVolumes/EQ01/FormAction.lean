import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ01.Triple
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.FormAction
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Inner

open MeasureTheory Filter TopologicalSpace
noncomputable section
namespace FourVolumes.EQ01.FormAction
open Forms Triple
variable {𝕜 : Type*} {V : Type*} [RCLike 𝕜] [NormedAddCommGroup V]
  [InnerProductSpace 𝕜 V] [CompleteSpace V] [SeparableSpace V]

private theorem countableBasis {w : Set V} (b : HilbertBasis w 𝕜 V)
    (hb : ⇑b = ((↑) : w → V)) : Countable w := by
  classical
  have : DiscreteTopology w := by
    apply discreteTopology_iff_isOpen_singleton.mpr
    intro i
    have hc : Continuous (fun j => inner 𝕜 (b i) (b j)) :=
      continuous_const.inner (hb.symm ▸ continuous_subtype_val : Continuous (⇑b))
    convert isOpen_ne_fun hc (continuous_const (y := 0)) using 1
    ext j
    simp [orthonormal_iff_ite.mp b.orthonormal, eq_comm]
  exact separableSpace_iff_countable.mp inferInstance

omit [SeparableSpace V] in
private theorem represent (g : Antidual 𝕜 V) :
    ∃ x : V, ∀ y, inner 𝕜 y x = g y := by
  let d : V →L[𝕜] 𝕜 := (starL 𝕜 : 𝕜 ≃L⋆[𝕜] 𝕜).toContinuousLinearMap.comp g
  refine ⟨(InnerProductSpace.toDual 𝕜 V).symm d, fun y => ?_⟩
  rw [← inner_conj_symm, InnerProductSpace.toDual_symm_apply]
  change star (star (g y)) = _
  exact star_star _

private theorem measurableSeries {ι E : Type*} [Countable ι] [NormedAddCommGroup E]
    {μ : Measure ℝ} {f : ι → ℝ → E} {g : ℝ → E}
    (hf : ∀ i, AEStronglyMeasurable (f i) μ)
    (hs : ∀ t, HasSum (fun i => f i t) (g t)) : AEStronglyMeasurable g μ :=
  aestronglyMeasurable_of_tendsto_ae (atTop : Filter (Finset ι))
    (fun s => s.aestronglyMeasurable_fun_sum (f := f) (fun i _ => hf i))
    (Eventually.of_forall hs)

variable {T : {t : ℝ // 0 < t}} {a : ℝ → V →ₗ[𝕜] V →ₗ⋆[𝕜] 𝕜} {M : ℝ}

theorem measurableAction (ha : MeasurableFamily T a M) {u : ℝ → V}
    (hu : AEStronglyMeasurable u (timeMeasure T)) :
    AEStronglyMeasurable (fun t => action a M t (u t)) (timeMeasure T) := by
  obtain ⟨w, b, hb⟩ := exists_hilbertBasis 𝕜 V
  have : Countable w := countableBasis b hb
  have fixed (x : V) : AEStronglyMeasurable (fun t => action a M t x) (timeMeasure T) := by
    choose z hz using fun t => represent (action a M t x)
    have hm : AEStronglyMeasurable z (timeMeasure T) := by
      apply measurableSeries (f := fun i t => b.repr (z t) i • b i) _ (fun t => b.hasSum_repr (z t))
      intro i
      apply AEStronglyMeasurable.smul _ aestronglyMeasurable_const
      apply (ha.1 x (b i)).congr
      filter_upwards [action_ae ha] with t ht
      rw [b.repr_apply_apply, hz, ht]
    apply ((innerSL 𝕜 (E := V)).flip.continuous.comp_aestronglyMeasurable hm).congr
    exact Eventually.of_forall fun t => ContinuousLinearMap.ext (hz t)
  apply measurableSeries (f := fun i t => inner 𝕜 (b i) (u t) • action a M t (b i))
  · exact fun i => (hu.const_inner (𝕜 := 𝕜) (c := b i)).smul (fixed (b i))
  · intro t
    simpa only [map_smul, b.repr_apply_apply] using (b.hasSum_repr (u t)).mapL (action a M t)

theorem boundedAction (hM : 0 ≤ M) (ha : MeasurableFamily T a M) :
    ∃ A : Lp V 2 (timeMeasure T) →L[𝕜] Lp (Antidual 𝕜 V) 2 (timeMeasure T),
      ‖A‖ ≤ M ∧ ∀ u, ⇑(A u) =ᵐ[timeMeasure T] fun t => action a M t (u t) := by
  have bound (u : Lp V 2 (timeMeasure T)) :
      ∀ᵐ t ∂timeMeasure T, ‖action a M t (u t)‖ ≤ M * ‖u t‖ := by
    filter_upwards [action_ae ha, ha.2] with t ht h
    apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hM (norm_nonneg _))
    intro y
    rw [ht]
    exact h _ _
  have mem (u : Lp V 2 (timeMeasure T)) :
      MemLp (fun t => action a M t (u t)) 2 (timeMeasure T) :=
    (Lp.memLp u).of_le_mul (measurableAction ha (Lp.aestronglyMeasurable u)) (bound u)
  let F (u : Lp V 2 (timeMeasure T)) := (mem u).toLp _
  have rep (u : Lp V 2 (timeMeasure T)) :
      ⇑(F u) =ᵐ[timeMeasure T] fun t => action a M t (u t) := (mem u).coeFn_toLp
  let L : Lp V 2 (timeMeasure T) →ₗ[𝕜] Lp (Antidual 𝕜 V) 2 (timeMeasure T) :=
    { toFun := F
      map_add' := by
        intro u v
        apply Lp.ext
        filter_upwards [rep (u + v), Lp.coeFn_add u v, Lp.coeFn_add (F u) (F v),
          rep u, rep v] with t h1 h2 h3 h4 h5
        rw [h1, h2, h3, Pi.add_apply, Pi.add_apply, h4, h5, map_add]
      map_smul' := by
        intro c u
        change F (c • u) = c • F u
        apply Lp.ext
        filter_upwards [rep (c • u), Lp.coeFn_smul c u, Lp.coeFn_smul c (F u),
          rep u] with t h1 h2 h3 h4
        rw [h1, h2, h3, Pi.smul_apply, Pi.smul_apply, h4, map_smul] }
  have est (u) : ‖L u‖ ≤ M * ‖u‖ := by
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [rep u, bound u] with t ht hb
    change ‖F u t‖ ≤ _
    rwa [ht]
  exact ⟨L.mkContinuous M est, ContinuousLinearMap.opNorm_le_bound _ hM est, rep⟩

end FourVolumes.EQ01.FormAction
