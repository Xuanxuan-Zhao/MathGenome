import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Rigidity.ClTorusExists
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Rigidity.ClLattes
import MathGenome.Internal.ComplexAnalysis.D12Complex.Ch22.TorusCubicBiholomorphism

noncomputable section

open Set Filter
open scoped Topology

namespace YeChenII

open D12Complex (PlaneSphereHolomorphicOn RiemannSphere SphereCoordinate
  sphereInfty sphereCoordinate finiteCoordinate infinityCoordinate)
open D12Complex.TorusSurface (Torus projection)
open D12Complex.Ch22.WeierstrassDegreeBranching (degree_branching planeMap_holomorphic
  multiplicity_zero)
open Specs.D12Complex.Ch22.WeierstrassDegreeBranching (planeMap)

private abbrev squareMultiplicity := Specs.D12Complex.Ch22.WeierstrassDegreeBranching.multiplicity 1 Complex.I

private theorem square_first_period : (1 : ℂ) ≠ 0 := one_ne_zero

private theorem square_period_ratio : 0 < (Complex.I / (1 : ℂ)).im := by
  simp

private theorem square_lattice_eq_span :
    D12Complex.TorusSurface.lattice 1 Complex.I = Submodule.span ℤ (Set.range Complex.basisOneI) := by
  unfold D12Complex.TorusSurface.lattice Specs.D12Complex.Ch22.LatticeGeometry.lattice
  rw [Complex.coe_basisOneI, Matrix.range_cons_cons_empty]

private def squareLattice : FullLattice where
  carrier := D12Complex.TorusSurface.lattice 1 Complex.I
  discrete := D12Complex.Ch22.LatticeGeometry.discrete 1 Complex.I square_first_period square_period_ratio
  full := by
    let : DiscreteTopology (D12Complex.TorusSurface.lattice 1 Complex.I) :=
      D12Complex.Ch22.LatticeGeometry.discrete 1 Complex.I square_first_period square_period_ratio
    constructor
    rw [square_lattice_eq_span]
    exact ZSpan.span_top Complex.basisOneI

private theorem squareProjection_fiber_iff
    {F : Torus 1 Complex.I → RiemannSphere}
    (hF : F ∘ projection 1 Complex.I = planeMap 1 Complex.I)
    (hpole : ∀ u, F u = sphereInfty ↔ u = 0) (u v : Torus 1 Complex.I) :
    F u = F v ↔ v = u ∨ v = -u := by
  by_cases hu : u = 0
  · subst u
    rw [(hpole 0).mpr rfl, neg_zero, or_self, eq_comm, hpole]
  by_cases hv : v = 0
  · subst v
    simp [(hpole 0).mpr rfl, hpole, hu, Ne.symm hu]
  obtain ⟨z, rfl⟩ := QuotientAddGroup.mk'_surjective
    (D12Complex.TorusSurface.lattice 1 Complex.I).toAddSubgroup u
  obtain ⟨w, rfl⟩ := QuotientAddGroup.mk'_surjective
    (D12Complex.TorusSurface.lattice 1 Complex.I).toAddSubgroup v
  change projection 1 Complex.I z ≠ 0 at hu
  change projection 1 Complex.I w ≠ 0 at hv
  have hz := (D12Complex.Ch22.HalfPeriodValues.projection_zero_iff z).not.mp hu
  have hw := (D12Complex.Ch22.HalfPeriodValues.projection_zero_iff w).not.mp hv
  change F (projection 1 Complex.I z) = F (projection 1 Complex.I w) ↔ _
  rw [show F (projection 1 Complex.I z) = _ from congrFun hF z,
    show F (projection 1 Complex.I w) = _ from congrFun hF w]
  simp only [planeMap, ite_eq_right hz, ite_eq_right hw]
  exact D12Complex.sphereFinite_injective.eq_iff.trans
    (D12Complex.TorusCubicBiholomorphism.fibre_separation 1 Complex.I
      square_first_period square_period_ratio z w hz hw)

private theorem squareProjection_holomorphic
    {F : Torus 1 Complex.I → RiemannSphere}
    (hF : F ∘ projection 1 Complex.I = planeMap 1 Complex.I) :
    PlaneSphereHolomorphicOn univ (F ∘ projection 1 Complex.I) := by
  rw [hF]
  exact planeMap_holomorphic square_first_period square_period_ratio

theorem exists_squareSignQuotient : ClTorusExistsSpec.exists_squareSignQuotient_type := by
  classical
  obtain ⟨d, A, F, hsep, hA, hF, _, hpole, _, horder, hdegree, _, _⟩ :=
    degree_branching 1 Complex.I square_first_period square_period_ratio
  have hol := squareProjection_holomorphic hF
  refine ⟨squareLattice, F, squareMultiplicity, rfl, ⟨?_, ?_, ?_⟩, hpole, ?_, hdegree⟩
  · intro b
    obtain ⟨D, hD, _, hsum⟩ := hdegree b
    by_contra h
    have hzero : D = 0 := by
      ext u
      exact not_ne_iff.mp (fun hu => h ⟨u, (hD u).mp hu⟩)
    simp [hzero] at hsum
  · exact hol
  · exact squareProjection_fiber_iff hF hpole
  · intro u
    obtain ⟨z, rfl⟩ := QuotientAddGroup.mk'_surjective squareLattice.carrier.toAddSubgroup u
    change HasFlatSphereMultiplicity squareLattice F (projection 1 Complex.I z)
      (squareMultiplicity (projection 1 Complex.I z))
    obtain ⟨chart, hchart, _, hsource, hinv, hcoord⟩ :=
      D12Complex.TorusSurface.disk_charts 1 Complex.I square_first_period square_period_ratio
        d hsep z (d / 4) (by linarith [hsep.1]) (by linarith [hsep.1])
    have hz : z ∈ Metric.ball z (d / 4) := Metric.mem_ball_self (by linarith [hsep.1])
    have ht : chart.val (projection 1 Complex.I z) = z := hcoord z hz
    have hs : projection 1 Complex.I z ∈ chart.val.source :=
      hsource.symm ▸ mem_image_of_mem _ hz
    have ho := horder chart (hA.symm ▸ hchart) _ hs
    rw [ht] at ho
    have heq : (fun w => F (chart.val.symm w)) =ᶠ[𝓝 z]
        (fun w => F (projection 1 Complex.I w)) := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hz] with w hw
      exact congrArg F (hinv hw)
    have hh := hol.2 z (mem_univ z)
    refine ⟨?_, z, rfl, hh.1, ?_⟩
    · unfold squareMultiplicity Specs.D12Complex.Ch22.WeierstrassDegreeBranching.multiplicity
      split <;> decide
    · by_cases h : F (projection 1 Complex.I z) = sphereInfty
      · have hsrc : F (projection 1 Complex.I z) ∈ (sphereCoordinate .reciprocal).source := by
          rw [h]
          exact (OnePoint.coe_ne_infty (0 : ℂ)).symm
        have hg := ((D12Complex.planeSphereHolomorphicAt_iff_chart _ _ _ hsrc).mp hh).2
        refine ⟨.reciprocal, hsrc, Complex.analyticAt_iff_eventually_differentiableAt.mpr
          ((D12Complex.holomorphicGermAt_iff_eventually _ _).mp hg), ?_⟩
        change analyticOrderAt (fun w => infinityCoordinate (F (projection 1 Complex.I w)) -
          infinityCoordinate (F (projection 1 Complex.I z))) z = _
        rw [h, D12Complex.infinityCoordinate_sphereInfty]
        simp only [sub_zero]
        rw [analyticOrderAt_congr (heq.symm.mono fun w hw => congrArg infinityCoordinate hw),
          ho.2 h, (hpole _).mp h]
        simp [squareMultiplicity, multiplicity_zero]
      · have hsrc : F (projection 1 Complex.I z) ∈ (sphereCoordinate .finite).source := h
        have hg := ((D12Complex.planeSphereHolomorphicAt_iff_chart _ _ _ hsrc).mp hh).2
        refine ⟨.finite, hsrc, Complex.analyticAt_iff_eventually_differentiableAt.mpr
          ((D12Complex.holomorphicGermAt_iff_eventually _ _).mp hg), ?_⟩
        exact (analyticOrderAt_congr (heq.symm.mono fun w hw =>
          congrArg (fun q => finiteCoordinate q - finiteCoordinate (F (projection 1 Complex.I z)))
            hw)).trans (ho.1 h)

end YeChenII
