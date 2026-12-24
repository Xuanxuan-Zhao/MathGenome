import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Geometry.EnGreen
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Geometry.GreenDecay

open Set

namespace YeChenII

private theorem boundaryDistance_nonneg (U : Set S) (x : S) :
    0 ≤ CoverdefsSpec.boundaryDistance U x := by
  change 0 ≤ sInf (sphericalDist x '' Uᶜ)
  apply Real.sInf_nonneg
  rintro _ ⟨y, _, rfl⟩
  exact Real.arcsin_nonneg.mpr (D12Complex.Chordal.chordal_nonneg x y)

theorem uniformlyThick_green : EnGreenSpec.uniformlyThick_green_type := by
  intro 𝒰 hthick
  obtain ⟨_, a, c, C, _, ha, hc, hC, hbounds, hfar⟩ :=
    uniformlyThick_greenBounds hthick
  obtain ⟨⟨B, ν, hB, hν, hpower⟩, hboundary, hlevel⟩ :=
    uniformlyThick_greenDecay hthick
  refine ⟨⟨a, c, C, ha, hc, hC, ?_⟩, hfar, ⟨B, ν, hB, hν, ?_⟩, hboundary, ?_⟩
  · intro U hU x hx
    obtain ⟨hexists, _, _, hlocal⟩ := hbounds U hU x hx
    exact ⟨hexists, hlocal⟩
  · intro U hU x hx y hxy
    dsimp only
    intro hsep
    by_cases hy : y ∈ U
    · exact hpower U hU x hx y hy hxy hsep
    · change sphereGreen U x y ≤ _
      rw [sphereGreen_eq_zero (fun h => hy (connectedComponentIn_subset U x h.1))]
      exact mul_nonneg hB.le (Real.rpow_nonneg (div_nonneg
        (le_min (boundaryDistance_nonneg U x) (boundaryDistance_nonneg U y))
        (Real.arcsin_nonneg.mpr (D12Complex.Chordal.chordal_nonneg x y))) _)
  · intro χ hχ
    obtain ⟨Cχ, hCχ, hsep⟩ := hlevel χ hχ
    refine ⟨Cχ, hCχ, ?_⟩
    intro U hU x hx y hg
    by_cases h : y = x
    · subst y
      rw [show DiskSpec.sphericalDist x x = 0 from by
        simp only [DiskSpec.sphericalDist, D12Complex.Chordal.chordal_self, Real.arcsin_zero]]
      exact mul_nonneg hCχ.le
        (le_min (boundaryDistance_nonneg U x) (boundaryDistance_nonneg U x))
    · change ENNReal.ofReal χ < sphereGreenExtended U x y at hg
      rw [sphereGreenExtended_of_ne h, ENNReal.ofReal_lt_ofReal_iff_of_nonneg hχ.le] at hg
      have hy : y ∈ U := by
        by_contra hy
        rw [sphereGreen_eq_zero (fun hmem => hy (connectedComponentIn_subset U x hmem.1))] at hg
        exact (not_lt_of_ge hχ.le) hg
      exact hsep U hU x hx y hy hg

end YeChenII
