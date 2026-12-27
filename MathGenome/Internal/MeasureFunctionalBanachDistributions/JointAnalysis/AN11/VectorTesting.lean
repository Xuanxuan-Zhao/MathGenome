import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.VectorTesting
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN07.C04_01
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN11.SchwartzFrechet
import MathGenome.Internal.FourierSobolev.P102.U4.StrictLF
import Mathlib.Analysis.LocallyConvex.Barrelled
import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
import Mathlib.Analysis.RCLike.Lemmas
import Mathlib.Topology.Baire.CompleteMetrizable

open TopologicalSpace P102.U4 Filter
open scoped ComplexOrder Topology NNReal
namespace JointAnalysis.AN11.VectorTesting

section
variable {A E : Type*} [AddCommGroup A] [Module ℂ A] [UniformSpace A]
  [IsUniformAddGroup A] [ContinuousSMul ℂ A]
  [AddCommGroup E] [Module ℂ E] [Module ℝ E] [IsScalarTower ℝ ℂ E]
  [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℂ E]
  [LocallyConvexSpace ℝ E]

omit [ContinuousSMul ℂ A] in
private theorem bySeminorms (T : A →ₗ[ℂ] E)
    (h : ∀ q : Seminorm ℂ E, Continuous q → Continuous (q.comp T)) : Continuous T := by
  let : ContinuousSMul ℝ E := IsScalarTower.continuousSMul ℂ
  have : LocallyConvexSpace ℂ E := by
    apply (locallyConvexSpace_iff_exists_convex_subset ℂ E).mpr
    intro x U hU
    obtain ⟨S,hS,hc,hs⟩ :=
      (locallyConvexSpace_iff_exists_convex_subset ℝ E).mp inferInstance x U hU
    exact ⟨S,hS,convex_RCLike_iff_convex_real.mpr hc,hs⟩
  exact (PolynormableSpace.withSeminorms ℂ E).continuous_of_continuous_comp T
    fun q => h q.1 q.2

theorem continuous_of_scalar [CompleteSpace A] [MetrizableSpace A]
    (T : A →ₗ[ℂ] E) (h : ∀ f : E →L[ℂ] ℂ, Continuous (f ∘ T)) : Continuous T := by
  have : (uniformity A).IsCountablyGenerated := by
    rw [uniformity_eq_comap_nhds_zero]
    infer_instance
  apply bySeminorms T
  intro q hq
  apply Seminorm.continuous_of_lowerSemicontinuous
  intro x r hr
  obtain ⟨f,hx,hf⟩ := AN07.C04_01.normingTest ℂ E q hq (T x)
  have hlt : r < ‖f (T x)‖ := by
    rw [hx, RCLike.norm_ofReal, abs_of_nonneg (apply_nonneg q _)]
    exact hr
  filter_upwards [((h f).norm.continuousAt (x := x)).eventually (lt_mem_nhds hlt)]
    with y hy using lt_of_lt_of_le hy (hf (T y))

omit [IsUniformAddGroup A] [ContinuousSMul ℂ A] in
private theorem bound {p : ℕ → Seminorm ℂ A} (hp : WithSeminorms p) (hm : Monotone p)
    (q : Seminorm ℂ A) (hq : Continuous q) :
    ∃ (m : ℕ) (C : ℝ), 0 < C ∧ ∀ x, q x ≤ C * p m x := by
  obtain ⟨s,C,hC,h⟩ := Seminorm.bound_of_continuous hp q hq
  have hs : s.sup p ≤ p (s.sup id) :=
    Finset.sup_le fun i hi => hm (Finset.le_sup (f := id) hi)
  refine ⟨s.sup id, C, NNReal.coe_pos.mpr (pos_of_ne_zero hC), fun x => ?_⟩
  exact (h x).trans (mul_le_mul_of_nonneg_left (hs x) C.coe_nonneg)

omit [ContinuousSMul ℂ A] in
private theorem dominated {p q : Seminorm ℂ A} (hp : Continuous p)
    {C : ℝ} (hC : 0 < C) (h : ∀ x, q x ≤ C * p x) : Continuous q :=
  Seminorm.continuous_of_le (q := C.toNNReal • p)
    (hp.const_smul C.toNNReal) (by
      intro x
      change q x ≤ (C.toNNReal : ℝ) * p x
      rw [Real.coe_toNNReal _ hC.le]
      exact h x)

end

theorem test : VectorTestingSpec.testType := by
  intro d U E _ _ _ _ _ _ _ _ T
  have : ContinuousSMul ℝ E := IsScalarTower.continuousSMul ℂ
  have ht := finalTopology d ℂ U E T
  constructor
  · refine ⟨fun h f => f.continuous.comp h, fun h => ht.mpr ?_⟩
    intro K hK
    obtain ⟨_,hm,_,hc,_⟩ := fixedSupportFrechet d ℂ K
    exact continuous_of_scalar (T.comp (stageInclusion ℂ hK).toLinearMap)
      fun f => (h f).comp (stageInclusion ℂ hK).continuous
  constructor
  · intro h K hK q hq
    have hp := (fixedSupportFrechet d ℂ K).2.2.2.2
    have hm : Monotone (coordinateSupSeminorm ℂ K) :=
      fun _ _ hij => Finset.sup_mono (Finset.range_mono (Nat.succ_le_succ hij))
    exact bound hp hm (q.comp (T.comp (stageInclusion ℂ hK).toLinearMap))
      (hq.comp (ht.mp h K hK))
  · intro h
    apply ht.mpr
    intro K hK
    apply bySeminorms (T.comp (stageInclusion ℂ hK).toLinearMap)
    intro q hq
    obtain ⟨m,C,hC,hb⟩ := h K hK q hq
    exact dominated ((fixedSupportFrechet d ℂ K).2.2.2.2.continuous_seminorm m) hC hb

theorem schwartz : VectorTestingSpec.schwartzType := by
  intro d E _ _ _ _ _ _ _ _ T
  obtain ⟨hp,_,_,hm,hc⟩ := Schwartz.frechet d
  obtain ⟨hmono,_,hd⟩ := Schwartz.diagonal d
  refine ⟨⟨fun h f => f.continuous.comp h, continuous_of_scalar T⟩, ?_, ?_⟩
  · intro h q hq
    obtain ⟨m,C,hC,hb⟩ := bound hd hmono (q.comp T) (hq.comp h)
    exact ⟨m,m,C,hC,hb⟩
  · intro h
    apply bySeminorms T
    intro q hq
    obtain ⟨m,N,C,hC,hb⟩ := h q hq
    exact dominated (hp.continuous_seminorm (m,N)) hC hb

end JointAnalysis.AN11.VectorTesting
