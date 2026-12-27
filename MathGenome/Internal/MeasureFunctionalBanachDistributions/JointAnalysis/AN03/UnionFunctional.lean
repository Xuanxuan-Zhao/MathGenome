import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN03.UnionFunctional
import Mathlib.Topology.Order.MonotoneConvergence

open MeasureTheory Filter Topology

universe u v
namespace JointAnalysis.AN03.UnionFunctional

theorem exists_functional :
    Specs.JointAnalysis.AN03.UnionFunctional.exists_functional.{u,v} := by
  classical
  intro X _ μ ι A _hA S P
  let U (t : Finset ι) := ⋃ i ∈ t, A i
  let I (f : Lp ℝ 1 μ) (t : Finset ι) := ∫ x in U t, f x ∂μ
  have upper (f : Lp ℝ 1 μ) (hf : P f) (t : Finset ι) :
      I f t ≤ ∫ x, f x ∂μ :=
    integral_mono_measure Measure.restrict_le_self hf (L1.integrable_coeFn f)
  -- The finite subfamilies form a directed set, including the empty subfamily.
  have posLim (f : Lp ℝ 1 μ) (hf : P f) : Tendsto (I f) atTop (𝓝 (S f)) := by
    apply tendsto_atTop_ciSup
    · intro s t h
      apply integral_mono_measure (Measure.restrict_mono _ le_rfl)
        (ae_restrict_of_ae hf) (L1.integrable_coeFn f).integrableOn
      exact Set.iUnion₂_mono' fun i hi => ⟨i, h hi, Set.Subset.rfl⟩
    · exact ⟨_, Set.forall_mem_range.mpr (upper f hf)⟩
  let F (f : Lp ℝ 1 μ) := S (Lp.posPart f) - S (Lp.negPart f)
  have lim (f : Lp ℝ 1 μ) : Tendsto (I f) atTop (𝓝 (F f)) := by
    have hp : P (Lp.posPart f) := by
      filter_upwards [Lp.coeFn_posPart f] with x hx
      exact hx.symm ▸ le_max_right (f x) 0
    have hn : P (Lp.negPart f) := by
      filter_upwards [Lp.coeFn_negPart_eq_max f] with x hx
      exact hx.symm ▸ le_max_right (-f x) 0
    apply ((posLim _ hp).sub (posLim _ hn)).congr'
    refine Eventually.of_forall fun t => ?_
    dsimp only [I]
    rw [← integral_sub (L1.integrable_coeFn _).integrableOn
      (L1.integrable_coeFn _).integrableOn]
    apply integral_congr_ae
    apply ae_restrict_of_ae
    filter_upwards [Lp.coeFn_posPart f, Lp.coeFn_negPart_eq_max f] with x hx hy
    exact (congrArg₂ (· - ·) hx hy).trans (max_zero_sub_max_neg_zero_eq_self _)
  let T : Lp ℝ 1 μ →ₗ[ℝ] ℝ :=
    { toFun := F
      map_add' := by
        intro f g
        apply tendsto_nhds_unique (lim (f + g))
        apply ((lim f).add (lim g)).congr'
        refine Eventually.of_forall fun t => ?_
        dsimp only [I]
        rw [← integral_add (L1.integrable_coeFn _).integrableOn
          (L1.integrable_coeFn _).integrableOn]
        exact integral_congr_ae (ae_restrict_of_ae (Lp.coeFn_add f g).symm)
      map_smul' := by
        intro c f
        change F (c • f) = c • F f
        apply tendsto_nhds_unique (lim (c • f))
        apply ((lim f).const_smul c).congr'
        refine Eventually.of_forall fun t => ?_
        dsimp only [I]
        rw [← integral_smul]
        exact integral_congr_ae (ae_restrict_of_ae (Lp.coeFn_smul c f).symm) }
  have bound (f : Lp ℝ 1 μ) : ‖T f‖ ≤ 1 * ‖f‖ := by
    rw [one_mul, L1.norm_eq_integral_norm]
    apply le_of_tendsto (lim f).norm
    refine Eventually.of_forall fun t => ?_
    exact (norm_integral_le_integral_norm _).trans
      (integral_mono_measure Measure.restrict_le_self
        (Eventually.of_forall fun x => norm_nonneg (f x)) (L1.integrable_coeFn f).norm)
  let L := T.mkContinuous 1 bound
  have eqS (f : Lp ℝ 1 μ) (hf : P f) : L f = S f :=
    tendsto_nhds_unique (lim f) (posLim f hf)
  refine ⟨L, T.mkContinuous_norm_le zero_le_one bound, ?_, ?_, ?_⟩
  · intro f hf
    refine ⟨eqS f hf, ge_of_tendsto (lim f) ?_, le_of_tendsto (lim f)
      (Eventually.of_forall (upper f hf))⟩
    exact Eventually.of_forall fun t => integral_nonneg_of_ae (ae_restrict_of_ae hf)
  · intro a b ha hb
    have hab : P (a + b) := by
      filter_upwards [ha, hb, Lp.coeFn_add a b] with x h k e
      exact e.symm ▸ add_nonneg h k
    rw [← eqS _ hab, map_add, map_sub, eqS a ha, eqS b hb]
    exact ⟨rfl, rfl⟩
  · intro f
    refine ⟨rfl, ?_⟩
    change |T f| ≤ _
    simpa only [one_mul, L1.norm_eq_integral_norm, Real.norm_eq_abs] using bound f

end JointAnalysis.AN03.UnionFunctional
