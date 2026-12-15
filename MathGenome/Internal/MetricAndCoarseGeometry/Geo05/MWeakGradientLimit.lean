import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.MFieldEnergy
import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.MPeriodicSmooth
import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.MWeakGradientLimit
import MathGenome.FunctionalAnalysis.Topics.ExpandedFA.Geometry

open Filter MeasureTheory
open scoped Topology InnerProductSpace

namespace Geo05

private theorem memLp_continuous_on_torus {V : Type*} [NormedAddCommGroup V]
    {g : T → V} (hg : Continuous g) : MemLp g 2 haar := by
  let : IsFiniteMeasure haar := by
    unfold haar MTorusSpec.haar
    infer_instance
  obtain ⟨C, hC⟩ := (isCompact_range hg.norm).bddAbove
  exact MemLp.of_bound hg.aestronglyMeasurable C
    (Eventually.of_forall fun x => hC (Set.mem_range_self x))

/-- Weak convergence of the vector fields and strong convergence of the
scalar functions preserve the periodic distributional gradient identities. -/
private theorem distributionalGradient_of_tendsto
    {f : ℕ → TorusL2} {u : TorusL2} {G : ℕ → TorusVectorL2} {V : TorusVectorL2}
    (hf : Tendsto f atTop (𝓝 u))
    (hG : Tendsto (fun n => toWeakSpace ℝ TorusVectorL2 (G n)) atTop
      (𝓝 (toWeakSpace ℝ TorusVectorL2 V)))
    (hgrad : ∀ n, HasDistributionalGradient (f n) (G n)) :
    HasDistributionalGradient u V := by
  intro φ hφ i
  have hφcont : Continuous φ :=
    proj_isOpenQuotientMap.isQuotientMap.continuous_iff.mpr hφ.continuous
  let e : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single i 1
  have htest : MemLp (fun x => φ x • e) 2 haar :=
    memLp_continuous_on_torus (hφcont.smul continuous_const)
  have hpartial : MemLp (periodicPartial φ i) 2 haar :=
    memLp_continuous_on_torus (continuous_periodicPartial φ hφ i)
  let A : TorusVectorL2 := htest.toLp _
  let B : TorusL2 := hpartial.toLp _
  have hleft (W : TorusVectorL2) :
      ⟪A, W⟫_ℝ = ∫ x, WithLp.ofLp (W x) i * φ x ∂haar := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [htest.coeFn_toLp] with x hx
    change ⟪htest.toLp _ x, W x⟫_ℝ = WithLp.ofLp (W x) i * φ x
    rw [hx, real_inner_smul_left]
    simp [e, EuclideanSpace.inner_single_left, mul_comm]
  have hright (w : TorusL2) :
      ⟪B, w⟫_ℝ = ∫ x, w x * periodicPartial φ i x ∂haar := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hpartial.coeFn_toLp] with x hx
    change ⟪hpartial.toLp _ x, w x⟫_ℝ = w x * periodicPartial φ i x
    rw [hx]
    rfl
  have hweak : Continuous (fun W : WeakSpace ℝ TorusVectorL2 =>
      innerSL ℝ A ((toWeakSpace ℝ TorusVectorL2).symm W)) :=
    WeakBilin.eval_continuous (topDualPairing ℝ TorusVectorL2).flip (innerSL ℝ A)
  have hL : Tendsto (fun n => ⟪A, G n⟫_ℝ) atTop (𝓝 ⟪A, V⟫_ℝ) :=
    hweak.tendsto _ |>.comp hG
  have hR : Tendsto (fun n => -⟪B, f n⟫_ℝ) atTop (𝓝 (-⟪B, u⟫_ℝ)) :=
    (((innerSL ℝ B).continuous.neg).tendsto _).comp hf
  have heq : (fun n => ⟪A, G n⟫_ℝ) = fun n => -⟪B, f n⟫_ℝ := by
    funext n
    rw [hleft, hright]
    exact hgrad n φ hφ i
  rw [heq] at hL
  simpa only [hleft, hright] using tendsto_nhds_unique hL hR

/-- Uniformly energy-bounded periodic gradients admit a weakly convergent
subsequence, with a distributional gradient of the strong limit as its limit. -/
theorem weakGradientLimit (F : PlaneNorm) (f : ℕ → TorusL2) (u : TorusL2)
    (G : ℕ → TorusVectorL2) (hf : Tendsto f atTop (𝓝 u))
    (hgrad : ∀ n, HasDistributionalGradient (f n) (G n))
    (henergy : ∃ C : ℝ, ∀ n, fieldEnergy F (G n) ≤ C) :
    ∃ (V : TorusVectorL2) (r : ℕ → ℕ), StrictMono r ∧
      Tendsto (fun n => toWeakSpace ℝ TorusVectorL2 (G (r n))) atTop
        (𝓝 (toWeakSpace ℝ TorusVectorL2 V)) ∧
      HasDistributionalGradient u V := by
  obtain ⟨C, hC⟩ := henergy
  obtain ⟨c, _, hc, _, hbounds⟩ := fieldEnergy_bounds F
  have hb : Bornology.IsBounded (Set.range G) := by
    apply isBounded_iff_forall_norm_le.mpr
    refine ⟨Real.sqrt (C / c), ?_⟩
    rintro _ ⟨n, rfl⟩
    apply Real.le_sqrt_of_sq_le
    exact (le_div_iff₀ hc).mpr (by
      rw [mul_comm]
      exact (hbounds (G n)).1.trans (hC n))
  obtain ⟨V, r, hr, hV⟩ :=
    ExpandedFA.Geometry.NearestPairWeakConvergence.bounded_weak_subsequence
      ℝ TorusVectorL2 G hb
  refine ⟨V, r, hr, hV, ?_⟩
  exact distributionalGradient_of_tendsto (hf.comp hr.tendsto_atTop) hV (fun n => hgrad (r n))

end Geo05
