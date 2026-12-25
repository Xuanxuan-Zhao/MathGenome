import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_Nash

namespace JointGeometry.GEO13_Nash

universe u v

abbrev euclideanSpace := Nash.Euclidean
noncomputable abbrev coordinates := Nash.coordinates
noncomputable abbrev lineCoordinates := Nash.lineCoordinates
abbrev isSemialgebraic := @Nash.IsSemialgebraic
abbrev hasSemialgebraicGraph := @Nash.HasSemialgebraicGraph
abbrev analyticGraphChart := @Nash.AnalyticGraphChart
abbrev isEmbeddedAnalyticManifold := @Nash.IsEmbeddedAnalyticManifold
abbrev isEmbeddedAnalyticManifoldOfDim := @Nash.IsEmbeddedAnalyticManifoldOfDim
abbrev isAffineNashManifold := @Nash.IsAffineNashManifold
abbrev isAffineNashManifoldOfDim := @Nash.IsAffineNashManifoldOfDim
abbrev isAnalyticMap := @Nash.IsAnalyticMap
abbrev isNashMap := @Nash.IsNashMap
abbrev isNashFunction := @Nash.IsNashFunction
abbrev isNashDiffeomorphism := @Nash.IsNashDiffeomorphism
abbrev hasCompactPreimages := @Nash.HasCompactPreimages.{u, v}

end JointGeometry.GEO13_Nash

namespace JointGeometry.Nash.AnalyticGraphChart

variable {n d k : ℕ} {M : Set (Euclidean n)} (c : AnalyticGraphChart M d k)

theorem param_mem_ambient (a : c.base) : (c.param a).val ∈ c.ambient := by
  have h : c.split.symm (a.val, c.height a.val) ∈ M ∩ c.ambient := by
    rw [c.eq_graph]
    exact ⟨a.val, a.property, rfl⟩
  exact h.2

theorem fst_mem_base {x : M} (hx : x.val ∈ c.ambient) : (c.split x.val).1 ∈ c.base := by
  have h : x.val ∈ M ∩ c.ambient := ⟨x.property, hx⟩
  rw [c.eq_graph] at h
  obtain ⟨a, ha, heq⟩ := h
  rw [← heq, c.split.apply_symm_apply]
  exact ha

/-- The parametrization is a homeomorphism from the open base onto the
relative neighborhood in the submanifold, with inverse the first projection. -/
def paramHomeomorph : c.base ≃ₜ {x : M // x.val ∈ c.ambient} where
  toFun a := ⟨c.param a, c.param_mem_ambient a⟩
  invFun x := ⟨(c.split x.val.val).1, c.fst_mem_base x.property⟩
  left_inv a := Subtype.ext (by simp [param])
  right_inv x := by
    have h : x.val.val ∈ M ∩ c.ambient := ⟨x.val.property, x.property⟩
    rw [c.eq_graph] at h
    obtain ⟨a, _, heq⟩ := h
    apply Subtype.ext
    apply Subtype.ext
    change c.split.symm ((c.split x.val.val).1, c.height (c.split x.val.val).1) = x.val.val
    rw [← heq, c.split.apply_symm_apply]
  continuous_toFun := by
    have hh : Continuous fun a : c.base => c.height a.val :=
      continuousOn_iff_continuous_domRestrict.mp c.analytic_height.continuousOn
    have h := c.split.symm.continuous.comp (continuous_subtype_val.prodMk hh)
    exact (h.subtype_mk _).subtype_mk _
  continuous_invFun := by
    exact (continuous_fst.comp (c.split.continuous.comp
      (continuous_subtype_val.comp continuous_subtype_val))).subtype_mk _

end JointGeometry.Nash.AnalyticGraphChart
