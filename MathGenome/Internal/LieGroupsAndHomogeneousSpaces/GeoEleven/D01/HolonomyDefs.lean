import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C06.RiemannianDefs
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D01.HolonomyDefs

open ContinuousLinearMap
open scoped ContDiff Manifold

namespace GeoEleven

open Specs.GeoEleven.HolonomyDefs
open Specs.GeoEleven.RiemannianDefs (pullbackTangentFormValue)

noncomputable section

abbrev PiecewiseSmoothPath := @PiecewiseSmoothPathValue
abbrev BasedSmoothPath := @BasedSmoothPathValue
abbrev BasedSmoothLoop := @BasedSmoothLoopValue
abbrev basedSmoothPathToPath := @basedSmoothPathToPathValue

abbrev IsLeviCivitaConnection := @IsLeviCivitaConnectionValue
abbrev IsParallelTransport := @IsParallelTransportValue
abbrev fullHolonomy := @fullHolonomyValue
abbrev restrictedHolonomy := @restrictedHolonomyValue
abbrev HolonomyInvariant := @HolonomyInvariantValue
abbrev HolonomyIrreducibleAt := @HolonomyIrreducibleAtValue

abbrev productTangentForm := @productTangentFormValue
abbrev IsRiemannianProduct := @IsRiemannianProductValue

section Product

variable {E H M F K N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [TopologicalSpace M] [ChartedSpace H M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace K]
  [TopologicalSpace N] [ChartedSpace K N]
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F K}
  [IsManifold I ∞ M] [IsManifold J ∞ N]

/-- In the product tangent identification the two pullbacks evaluate on the
two corresponding components. -/
theorem productTangentForm_apply (g : RiemannianMetric (M := M) I)
    (h : RiemannianMetric (M := N) J) (x : M × N) (v w : TangentSpace (I.prod J) x) :
    productTangentForm g h x v w =
      g.inner x.1 v.1 w.1 + h.inner x.2 v.2 w.2 := by
  simp only [productTangentForm, productTangentFormValue, pullbackTangentFormValue,
    pullbackBilinear, mfderiv_fst, mfderiv_snd, add_apply, flip_apply]
  rfl

end Product

/-- The smooth product carries the metric given by the orthogonal sum. -/
theorem exists_productRiemannianMetric : exists_productRiemannianMetricType := by
  intro E H M F K N _ _ _ _ _ _ _ _ _ _ I J _ _ g h
  refine ⟨⟨productTangentForm g h, ?_, ?_, ?_⟩, rfl⟩
  · intro x v w
    calc
      _ = g.inner x.1 v.1 w.1 + h.inner x.2 v.2 w.2 := productTangentForm_apply g h x v w
      _ = g.inner x.1 w.1 v.1 + h.inner x.2 w.2 v.2 :=
        congrArg₂ (· + ·) (g.symm x.1 v.1 w.1) (h.symm x.2 v.2 w.2)
      _ = _ := (productTangentForm_apply g h x w v).symm
  · intro x v hv
    apply lt_of_lt_of_eq _ (productTangentForm_apply g h x v v).symm
    by_cases hv₁ : v.1 = 0
    · have hv₂ : v.2 ≠ 0 := fun he ↦ hv (Prod.ext hv₁ he)
      have hzero := (congrArg (g.inner x.1 v.1) hv₁).trans (g.inner x.1 v.1).map_zero
      rw [hzero, zero_add]
      exact h.pos x.2 v.2 hv₂
    · by_cases hv₂ : v.2 = 0
      · have hzero := (congrArg (h.inner x.2 v.2) hv₂).trans (h.inner x.2 v.2).map_zero
        rw [hzero, add_zero]
        exact g.pos x.1 v.1 hv₁
      · exact add_pos (g.pos x.1 v.1 hv₁) (h.pos x.2 v.2 hv₂)
  · have hg := pullbackTangentForm_smooth (I := I.prod J) (f := @Prod.fst M N) contMDiff_fst g.smooth
    have hh := pullbackTangentForm_smooth (I := I.prod J) (f := @Prod.snd M N) contMDiff_snd h.smooth
    intro x
    have hs := (hg x).prodMk_space (hh x)
    have hadd : ContDiff ℝ ∞
        (fun q : (E × F →L[ℝ] E × F →L[ℝ] ℝ) × (E × F →L[ℝ] E × F →L[ℝ] ℝ) ↦
          q.1 + q.2) := contDiff_fst.add contDiff_snd
    refine (hadd.comp_contMDiffAt hs).congr_of_eventuallyEq (Filter.Eventually.of_forall ?_)
    intro y
    exact ContinuousLinearMap.ext (fun _ ↦ ContinuousLinearMap.ext (fun _ ↦ rfl))

end

end GeoEleven
