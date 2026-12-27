import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.SemiMontelEvaluation
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN07.StrongDual
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN07.CompactDiskEvaluation
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN07.C02_02
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN07.C02_03
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN07.D01_01
import MathGenome.Internal.FunctionalAnalysis.ExpandedFA.P1.GeneralBipolar

namespace JointAnalysis.AN07.SemiMontelEvaluation
open ExpandedFA.P1 GeneralBipolar Bornology StrongDualSpec Set

private lemma convexHullReal {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E]
    [Module ℝ E] [IsScalarTower ℝ 𝕜 E] (A : Set E) :
    Convex ℝ (aconv 𝕜 A) := by
  intro x hx y hy a b ha hb hab
  rw [RCLike.real_smul_eq_coe_smul (K := 𝕜) a,
      RCLike.real_smul_eq_coe_smul (K := 𝕜) b]
  exact aconv_convex (𝕜 := 𝕜) A hx hy ha hb hab

theorem surjective : SemiMontelEvaluationSpec.Surjectivity := by
  intro 𝕜 E _ _ _ _ _ _ _ hE hM
  let := hE.1.1
  let := hE.1.2
  let : ContinuousSMul ℝ E := IsScalarTower.continuousSMul 𝕜
  intro Φ
  obtain ⟨s, C, hC, hΦ⟩ := (C02_02.seminormCriterion (StrongDual.generates 𝕜 E)
    ((normSeminorm 𝕜 𝕜).comp Φ.toLinearMap)).mp Φ.continuous.norm
  let T : E →L[𝕜] E := (C : 𝕜) • ContinuousLinearMap.id 𝕜 E
  let A : Set E := insert 0 (⋃ i : s, T '' i.val.val)
  have hA : Bounded A := by
    apply (BoundedSets.bounded_iff_isVonNBounded 𝕜 A).mpr
    exact (isVonNBounded_insert _).mpr (isVonNBounded_iUnion.mpr
      fun i => i.val.property.1.image T)
  let D := closure (aconv 𝕜 A)
  have hsub : A ⊆ D := (subset_aconv A).trans subset_closure
  have hz : (0 : E) ∈ D := hsub (mem_insert _ _)
  have hc : IsCompact D := hM D isClosed_closure
    (C02_03.bounded_closure 𝕜 _ hE (C02_03.bounded_aconv 𝕜 A hE hA))
  have ha : AbsolutelyConvex 𝕜 D :=
    ⟨(aconv_balanced A).closure, (convexHullReal (𝕜 := 𝕜) A).closure⟩
  suffices hb : ∀ f : StrongDual 𝕜 E, ‖Φ f‖ ≤ sSup ((fun x => ‖f x‖) '' D) by
    obtain ⟨x, _, hx⟩ := CompactDiskEvaluation.evaluation 𝕜 E hE D ⟨0, hz⟩ hc ha
      Φ.toLinearMap hb
    exact ⟨x, ContinuousLinearMap.ext fun f => (hx f).symm⟩
  intro f
  have upper (x : E) (hx : x ∈ D) : ‖f x‖ ≤ sSup ((fun y => ‖f y‖) '' D) :=
    le_csSup (hc.bddAbove_image f.continuous.norm.continuousOn) (mem_image_of_mem _ hx)
  refine (hΦ f).trans ((le_div_iff₀' hC).mp ?_)
  refine Seminorm.finset_sup_apply_le (div_nonneg
    ((norm_nonneg _).trans (upper 0 hz)) hC.le) ?_
  intro i hi
  change qValue 𝕜 E i.val f ≤ _
  rw [(StrongDual.formula 𝕜 E _ i.property.1 f).2]
  let : Nonempty i.val := i.property.2.to_subtype
  refine ciSup_le fun x => (le_div_iff₀' hC).mpr ?_
  have hx : T x ∈ D := hsub (mem_insert_of_mem _ (mem_iUnion.mpr
    ⟨⟨i, hi⟩, mem_image_of_mem T x.property⟩))
  have hu := upper (T x) hx
  change ‖f ((C : 𝕜) • (x : E))‖ ≤ _ at hu
  rwa [map_smul, norm_smul, RCLike.norm_ofReal, abs_of_pos hC] at hu

end JointAnalysis.AN07.SemiMontelEvaluation
