import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.DFrameSheetTangency
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Ch03.MapClasses
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Normed.Module.ContinuousInverse

namespace JointTopology.DFrameSheetTangency
open SmoothManifolds PairData DiskCollar Filter Topology
open scoped ContDiff

/-- A continuous lift through an immersion is differentiable at a point
where the composite is differentiable. -/
private theorem lift_diff {E F G : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {P : E → F} {Y : G → E} {z : G}
    (hp : ContDiffAt ℝ ∞ P (Y z)) (hi : Function.Injective (fderiv ℝ P (Y z)))
    (hy : ContinuousAt Y z) (hd : DifferentiableAt ℝ (P ∘ Y) z) :
    DifferentiableAt ℝ Y z := by
  let := FiniteDimensional.complete ℝ E
  obtain ⟨g,hg⟩ := ContinuousLinearMap.HasLeftInverse.of_injective_of_finiteDimensional hi
  have h : HasStrictFDerivAt (g ∘ P) (ContinuousLinearEquiv.refl ℝ E : E →L[ℝ] E) (Y z) := by
    have eq : g.comp (fderiv ℝ P (Y z)) = (ContinuousLinearEquiv.refl ℝ E : E →L[ℝ] E) :=
      ContinuousLinearMap.ext hg
    rw [← eq]
    exact g.hasStrictFDerivAt.comp _ (hp.hasStrictFDerivAt (by simp))
  have dg : DifferentiableAt ℝ ((g ∘ P) ∘ Y) z := g.differentiableAt.comp z hd
  exact (h.to_localInverse.hasFDerivAt.differentiableAt.comp z dg).congr_of_eventuallyEq
    ((hy.eventually h.eventually_left_inverse).mono fun _ hw => hw.symm)

set_option backward.isDefEq.respectTransparency false in
theorem tangent_range : tangentRangeType := by
  intro d a M _ S T _hd _hT f hf X z hX hsm K hK
  obtain ⟨c,hc,hx,b,hb,hu,he,rfl⟩ := hK
  let Y := fun w => (c (X w)).val
  have hy : f (X z) ∈ b.source := by rw [hu]; trivial
  obtain ⟨U,ho,hu',P,hP,hE⟩ := (hf.1 (X z)).2 _ hc _ hb hx hy
  have hp : ContDiffAt ℝ ∞ P (Y z) := hP.contDiffAt (ho.mem_nhds hu')
  have eq : FiniteRegularityData.chartDerivative c b f (X z) = fderiv ℝ P (Y z) :=
    FiniteRegularity.coordinateDerivative_eq c _ _ hx _
      ⟨P,(hp.differentiableAt (by simp)).hasFDerivAt,hE⟩
  have hj := (MapClasses.chart_invariants S T f
    (manifoldContDiff_of_le ⊤ 1 _ _ _ (by simp) hf.1) (X z) c b hc hb hx hy).2.1.mp (hf.2 _)
  rw [eq] at hj ⊢
  constructor
  · have hY : ContinuousAt Y z :=
      continuous_subtype_val.continuousAt.comp ((c.continuousAt hx).comp hX)
    have e : P ∘ Y =ᶠ[𝓝 z] f ∘ X :=
      (hX.eventually hE).mono fun w hw => hw.trans (he _)
    have dy := lift_diff hp hj hY ((hsm.differentiableAt (by simp)).congr_of_eventuallyEq e)
    have chain := ((hp.differentiableAt (by simp)).hasFDerivAt.comp z
      dy.hasFDerivAt).congr_of_eventuallyEq e.symm
    rw [chain.fderiv]
    rintro _ ⟨v,rfl⟩
    exact ⟨fderiv ℝ Y z v,rfl⟩
  · rw [LinearMap.finrank_range_of_inj (f := (fderiv ℝ P (Y z)).toLinearMap) hj]
    simp [ModelData.Euclidean]

end JointTopology.DFrameSheetTangency
