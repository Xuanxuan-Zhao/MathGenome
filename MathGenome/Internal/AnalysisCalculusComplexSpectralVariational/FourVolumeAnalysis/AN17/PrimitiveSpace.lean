import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN17.PrimitiveSpace
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli

noncomputable section
open MeasureTheory Set Filter
open scoped unitInterval RealInnerProductSpace Topology BoundedContinuousFunction

namespace FourVolumeAnalysis.AN17.PrimitiveSpace

theorem mem_meanZero (v : Velocity) :
    v ∈ meanZero ↔ (∫ x, v x) = 0 := by
  rw [meanZero, LinearMap.mem_ker, ContinuousLinearMap.coe_coe, innerSL_apply_apply,
    L2.inner_indicatorConstLp_one, setIntegral_univ]

theorem closed_meanZero : IsClosed (meanZero : Set Velocity) :=
  ContinuousLinearMap.isClosed_ker _

instance : CompleteSpace X := closed_meanZero.completeSpace_coe

theorem velocity_integrable (u : X) : Integrable (fun x => u.val x) :=
  (Lp.memLp u.val).integrable (by norm_num)

theorem integral_bound (u : X) {A : Set I} (h : MeasurableSet A) :
    |∫ x in A, u.val x| ≤ ‖u‖ * Real.sqrt (volume.real A) := by
  rw [← L2.inner_indicatorConstLp_one h (measure_ne_top volume _) u.val,
    ← Real.norm_eq_abs]
  refine (norm_inner_le_norm _ _).trans_eq ?_
  rw [norm_indicatorConstLp (by norm_num) (by norm_num), norm_one, one_mul,
    Real.sqrt_eq_rpow, mul_comm]
  simp

theorem point_bound (u : X) (t : I) : |primitive u t| ≤ ‖u‖ * Real.sqrt t := by
  simpa [primitive, Measure.real, ENNReal.toReal_ofReal t.property.1] using
    integral_bound u (measurableSet_Iic (a := t))

theorem space : Specs.space := by
  refine ⟨mem_meanZero, closed_meanZero, inferInstance, fun u => ⟨rfl, ?_, ?_⟩⟩
  · simpa using point_bound u 0
  · have h : Iic (1 : I) = univ := eq_univ_of_forall fun t => t.property.2
    rw [primitive, h, setIntegral_univ]
    exact (mem_meanZero _).mp u.property

private theorem ordered_bound (u : X) {s t : I} (h : s ≤ t) :
    |primitive u t - primitive u s| ≤ ‖u‖ * Real.sqrt |(t : ℝ) - s| := by
  have he : Iic t \ Iic s = Ioc s t := by
    ext x
    simp [and_comm]
  have hn : 0 ≤ (t : ℝ) - s := sub_nonneg.mpr h
  unfold primitive
  rw [← setIntegral_sdiff measurableSet_Iic (velocity_integrable u).integrableOn
    (Iic_subset_Iic.mpr h), he, abs_of_nonneg hn]
  simpa [Measure.real, ENNReal.toReal_ofReal hn] using
    integral_bound u (show MeasurableSet (Ioc s t) from measurableSet_Ioc)

theorem modulus : Specs.modulus := by
  intro u s t
  rcases le_total s t with h | h
  · exact ordered_bound u h
  · rw [abs_sub_comm, abs_sub_comm (t : ℝ)]
    exact ordered_bound u h

theorem primitive_injective : Function.Injective primitive := by
  intro u v h
  apply Subtype.ext
  apply Lp.ext
  have hu := velocity_integrable u
  have hv := velocity_integrable v
  refine Integrable.ae_eq_of_forall_setIntegral_eq _ _ hu hv ?_
  intro A hA _
  refine MeasurableSpace.induction_on_inter
    (C := fun S _ => (∫ x in S, u.val x) = ∫ x in S, v.val x)
    (BorelSpace.measurable_eq.trans (borel_eq_generateFrom_Iic I))
    isPiSystem_Iic (by simp) ?_ ?_ ?_ A hA
  · rintro _ ⟨t, rfl⟩
    exact congrFun h t
  · intro S hS ih
    rw [setIntegral_compl hS hu, setIntegral_compl hS hv, ih,
      (mem_meanZero _).mp u.property, (mem_meanZero _).mp v.property]
  · intro f hd hm ih
    rw [integral_iUnion hm hd hu.integrableOn, integral_iUnion hm hd hv.integrableOn]
    exact tsum_congr ih

theorem dist_bound (u : X) (s t : I) :
    dist (primitive u t) (primitive u s) ≤ ‖u‖ * Real.sqrt (dist t s) := by
  rw [Subtype.dist_eq, Real.dist_eq, Real.dist_eq]
  exact modulus u s t

private theorem tendsto_bound (R : ℝ) (s : I) :
    Tendsto (fun t => R * Real.sqrt (dist t s)) (𝓝 s) (𝓝 0) := by
  simpa using (show Continuous (fun t => R * Real.sqrt (dist t s)) by fun_prop).tendsto s

theorem continuous_primitive (u : X) : Continuous (primitive u) := by
  refine continuous_iff_continuousAt.mpr fun s => tendsto_iff_dist_tendsto_zero.mpr ?_
  exact squeeze_zero (fun _ => dist_nonneg) (dist_bound u s) (tendsto_bound ‖u‖ s)

theorem primitive_inner (u : X) (t : I) :
    primitive u t = ⟪indicatorConstLp 2 (show MeasurableSet (Iic t) from measurableSet_Iic)
      (measure_ne_top volume _) (1 : ℝ), u.val⟫ :=
  (L2.inner_indicatorConstLp_one _ _ _).symm

def primitiveLinear : X →ₗ[ℝ] C(I, ℝ) where
  toFun u := ⟨primitive u, continuous_primitive u⟩
  map_add' u v := by
    ext t
    change primitive (u + v) t = primitive u t + primitive v t
    simp only [primitive_inner, Submodule.coe_add, inner_add_right]
  map_smul' c u := by
    ext t
    change primitive (c • u) t = c * primitive u t
    simp only [primitive_inner, Submodule.coe_smul, inner_smul_right]

theorem sup_bound (u : X) : ‖primitiveLinear u‖ ≤ ‖u‖ := by
  refine (ContinuousMap.norm_le _ (norm_nonneg u)).mpr fun t => ?_
  rw [Real.norm_eq_abs]
  exact (point_bound u t).trans (mul_le_of_le_one_right (norm_nonneg _)
    (Real.sqrt_le_one.mpr t.property.2))

def primitiveCLM : X →L[ℝ] C(I, ℝ) :=
  primitiveLinear.mkContinuous 1 fun u => by simpa using sup_bound u

theorem embedding : Specs.embedding := by
  refine ⟨primitiveCLM, ?_, fun u => ⟨fun _ => rfl, sup_bound u⟩⟩
  intro u v h
  exact primitive_injective (congrArg (fun f : C(I, ℝ) => ⇑f) h)

theorem compactness : Specs.compactness := by
  intro u R hR
  let F : ℕ → I →ᵇ ℝ := fun n => BoundedContinuousFunction.mkOfCompact (primitiveCLM (u n))
  have hc : IsCompact (closure (range F)) := by
    apply BoundedContinuousFunction.arzela_ascoli (Metric.closedBall (0 : ℝ) R)
      (isCompact_closedBall _ _)
    · rintro _ x ⟨n, rfl⟩
      rw [Metric.mem_closedBall, dist_zero_right]
      exact ((ContinuousMap.norm_coe_le_norm (primitiveLinear (u n)) x).trans
        (sup_bound _)).trans (hR n)
    · intro s
      apply Metric.equicontinuousAt_iff.mpr
      intro ε hε
      obtain ⟨δ, hδ, hb⟩ := Metric.eventually_nhds_iff.mp
        ((tendsto_bound R s).eventually (gt_mem_nhds hε))
      refine ⟨δ, hδ, fun t ht => ?_⟩
      rintro ⟨_, n, rfl⟩
      rw [dist_comm]
      exact lt_of_le_of_lt ((dist_bound (u n) s t).trans
        (mul_le_mul_of_nonneg_right (hR n) (Real.sqrt_nonneg _))) (hb ht)
  obtain ⟨g, _, φ, hφ, hg⟩ := hc.tendsto_subseq (x := F)
    (fun n => subset_closure (mem_range_self n))
  exact ⟨g.toContinuousMap, φ, hφ, BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mp hg⟩

end FourVolumeAnalysis.AN17.PrimitiveSpace
