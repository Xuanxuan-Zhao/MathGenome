import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C04.BundleCharts

open Set

namespace GeoEleven

open Specs.GeoEleven.BundleCharts

set_option linter.checkUnivs false

@[inherit_doc BundleChartValue]
abbrev BundleChart : BundleChartType := @Specs.GeoEleven.BundleCharts.BundleChart

@[inherit_doc SmoothFiberBundleValue]
abbrev SmoothFiberBundle : SmoothFiberBundleType := @SmoothFiberBundleValue

@[inherit_doc SmoothBundleSectionValue]
abbrev SmoothBundleSection : SmoothBundleSectionType := @SmoothBundleSectionValue

@[inherit_doc SmoothLocalBundleSectionValue]
abbrev SmoothLocalBundleSection : SmoothLocalBundleSectionType := @SmoothLocalBundleSectionValue

@[inherit_doc RightActionOverValue]
abbrev RightActionOver : RightActionOverType := @RightActionOverValue

@[inherit_doc PrincipalBundleChartValue]
abbrev PrincipalBundleChart : PrincipalBundleChartType := @Specs.GeoEleven.BundleCharts.PrincipalBundleChart

@[inherit_doc SmoothPrincipalBundleValue]
abbrev SmoothPrincipalBundle : SmoothPrincipalBundleType := @SmoothPrincipalBundleValue

@[inherit_doc SmoothPrincipalBundleMapValue]
abbrev SmoothPrincipalBundleMap : SmoothPrincipalBundleMapType := @SmoothPrincipalBundleMapValue

@[inherit_doc VectorBundleChartValue]
abbrev VectorBundleChart : VectorBundleChartType := @Specs.GeoEleven.BundleCharts.VectorBundleChart

@[inherit_doc SmoothVectorBundleValue]
abbrev SmoothVectorBundle : SmoothVectorBundleType := @SmoothVectorBundleValue

@[inherit_doc SmoothVectorBundleMapValue]
abbrev SmoothVectorBundleMap : SmoothVectorBundleMapType := @SmoothVectorBundleMapValue

theorem vectorBundleChart_transition_linear : vectorBundleChart_transition_linearType := by
  intro EB EP _ _ _ _ B _ _ V _ _ E _ _ _ 𝕜 _ _ _ _ c d b hb hd
  obtain ⟨ec, hc⟩ := c.linear_fiber b hb
  obtain ⟨ed, hd'⟩ := d.linear_fiber b hd
  refine ⟨ec.symm.trans ed, ?_⟩
  intro v
  let p : Bundle.TotalSpace V E := ⟨b, ec.symm v⟩
  have hp : p ∈ c.chart.source := by
    rw [c.source_eq]
    exact hb
  have hp' : p ∈ d.chart.source := by
    rw [d.source_eq]
    exact hd
  have hchart : c.chart p = (b, v) :=
    Prod.ext (c.over_base p hp) (by rw [hc (ec.symm v), ec.apply_symm_apply])
  rw [← hchart, c.chart.left_inv hp]
  exact Prod.ext (d.over_base p hp') (hd' (ec.symm v))

end GeoEleven
