import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Foundations.Disk

open MeasureTheory
open D12Complex (SphereCoordinate sphereCoordinate finiteCoordinate infinityCoordinate)
open D12Complex.Chordal (chartRotation reciprocal)
open scoped Topology

noncomputable section

namespace YeChenII

abbrev S : DiskSpec.S_type := DiskSpec.S

abbrev sphereFinite : DiskSpec.sphereFinite_type := DiskSpec.sphereFinite

abbrev sphereInfty : DiskSpec.sphereInfty_type := DiskSpec.sphereInfty

abbrev finiteChart : DiskSpec.finiteChart_type := DiskSpec.finiteChart

abbrev infinityChart : DiskSpec.infinityChart_type := DiskSpec.infinityChart

abbrev IsDomain : DiskSpec.IsDomain_type := DiskSpec.IsDomain

abbrev HolomorphicOn : DiskSpec.HolomorphicOn_type := DiskSpec.HolomorphicOn

abbrev PlaneSphereHolomorphicOn : DiskSpec.PlaneSphereHolomorphicOn_type := DiskSpec.PlaneSphereHolomorphicOn

abbrev SphereHolomorphicOn : DiskSpec.SphereHolomorphicOn_type := DiskSpec.SphereHolomorphicOn

abbrev UnivalentOn : DiskSpec.UnivalentOn_type := DiskSpec.UnivalentOn

abbrev PlaneSphereUnivalentOn : DiskSpec.PlaneSphereUnivalentOn_type := DiskSpec.PlaneSphereUnivalentOn

abbrev SphereUnivalentOn : DiskSpec.SphereUnivalentOn_type := DiskSpec.SphereUnivalentOn

abbrev SpherePlaneHolomorphicOn : DiskSpec.SpherePlaneHolomorphicOn_type := DiskSpec.SpherePlaneHolomorphicOn

abbrev SpherePlaneUnivalentOn : DiskSpec.SpherePlaneUnivalentOn_type := DiskSpec.SpherePlaneUnivalentOn

abbrev disk : DiskSpec.disk_type := DiskSpec.disk

abbrev unitDisk : DiskSpec.unitDisk_type := DiskSpec.unitDisk

abbrev unitCircle : DiskSpec.unitCircle_type := DiskSpec.unitCircle

abbrev sphericalDist : DiskSpec.sphericalDist_type := DiskSpec.sphericalDist

abbrev sphericalDisk : DiskSpec.sphericalDisk_type := DiskSpec.sphericalDisk

abbrev sphericalDistToSet : DiskSpec.sphericalDistToSet_type := DiskSpec.sphericalDistToSet

abbrev sphericalDiam : DiskSpec.sphericalDiam_type := DiskSpec.sphericalDiam

abbrev planeArea : DiskSpec.planeArea_type := DiskSpec.planeArea

abbrev sphericalDensity : DiskSpec.sphericalDensity_type := DiskSpec.sphericalDensity

abbrev sphericalArea : DiskSpec.sphericalArea_type := DiskSpec.sphericalArea

abbrev planeSphericalDeriv : DiskSpec.planeSphericalDeriv_type := DiskSpec.planeSphericalDeriv

abbrev sphereSphericalDerivIn : DiskSpec.sphereSphericalDerivIn_type := DiskSpec.sphereSphericalDerivIn

abbrev sphereSphericalDeriv : DiskSpec.sphereSphericalDeriv_type := DiskSpec.sphereSphericalDeriv

abbrev UnitPhase : DiskSpec.UnitPhase_type := DiskSpec.UnitPhase

abbrev phaseRotation : DiskSpec.phaseRotation_type := DiskSpec.phaseRotation

abbrev rotationAt : DiskSpec.rotationAt_type := DiskSpec.rotationAt

abbrev A : DiskSpec.A_type := DiskSpec.A

abbrev mobiusSimilarityChart : DiskSpec.mobiusSimilarityChart_type := DiskSpec.mobiusSimilarityChart

abbrev ShrinkingPhysicalCharts : DiskSpec.ShrinkingPhysicalCharts_type := DiskSpec.ShrinkingPhysicalCharts

theorem sphericalArea_infty : DiskSpec.sphericalArea_infty_type := by
  change Measure.map D12Complex.sphereFinite _ {D12Complex.sphereInfty} = 0
  rw [Measure.map_apply D12Complex.continuous_sphereFinite.measurable (measurableSet_singleton _)]
  rw [show D12Complex.sphereFinite ⁻¹' {D12Complex.sphereInfty} = ∅ by
    ext z
    exact ⟨fun h => (OnePoint.coe_ne_infty z h).elim, False.elim⟩]
  exact measure_empty

private theorem chartRotation_neg_zero (a : ℂ) :
    chartRotation (-a) (sphereFinite 0) = sphereFinite a := by
  change D12Complex.Mobius.spherePair (1 * 0 + -(-a)) (star (-a) * 0 + 1) = _
  simp [D12Complex.Mobius.spherePair]

private theorem reciprocal_finite (w : ℂ) :
    reciprocal (sphereFinite w) = D12Complex.infinityParametrization w := by
  change D12Complex.Mobius.spherePair (0 * w + 1) (1 * w + 0) = _
  simp [D12Complex.Mobius.spherePair, D12Complex.infinityParametrization, one_div]

theorem rotationAt_center : DiskSpec.rotationAt_center_type := by
  intro c u x hx
  have hphase : phaseRotation u (sphereFinite 0) = sphereFinite 0 := by
    change sphereFinite ((u : ℂ) * 0) = sphereFinite 0
    rw [mul_zero]
  cases c with
  | finite =>
    change chartRotation (-finiteCoordinate x) (phaseRotation u (sphereFinite 0)) = x
    rw [hphase, chartRotation_neg_zero]
    exact (sphereCoordinate .finite).left_inv hx
  | reciprocal =>
    change reciprocal (chartRotation (-infinityCoordinate x) (phaseRotation u (sphereFinite 0))) = x
    rw [hphase, chartRotation_neg_zero, reciprocal_finite]
    exact (sphereCoordinate .reciprocal).left_inv hx

open D12Complex.Chordal (chordal weight chordal_finite reciprocal_chordal chartRotation_chordal)

/-- Multiplication by the unit phase preserves the original chordal distance. -/
theorem phaseRotation_chordal (u : UnitPhase) (p q : S) :
    chordal (phaseRotation u p) (phaseRotation u q) = chordal p q := by
  have hnorm (z : ℂ) : ‖(u : ℂ) * z‖ = ‖z‖ := by rw [norm_mul, u.property, one_mul]
  have hweight (z : ℂ) : weight ((u : ℂ) * z) = weight z := by
    simp only [weight, hnorm]
  rcases D12Complex.sphere_eq_infty_or_finite p with rfl | ⟨z, rfl⟩
  · rcases D12Complex.sphere_eq_infty_or_finite q with rfl | ⟨w, rfl⟩
    · rfl
    · change 1 / weight ((u : ℂ) * w) = 1 / weight w
      rw [hweight]
  · rcases D12Complex.sphere_eq_infty_or_finite q with rfl | ⟨w, rfl⟩
    · change 1 / weight ((u : ℂ) * z) = 1 / weight z
      rw [hweight]
    · change chordal (sphereFinite ((u : ℂ) * z)) (sphereFinite ((u : ℂ) * w)) = _
      rw [chordal_finite, chordal_finite, ← mul_sub]
      simp only [hnorm]

theorem rotationAt_chordal (c : SphereCoordinate) (u : UnitPhase) (x p q : S) :
    chordal (rotationAt c u x p) (rotationAt c u x q) = chordal p q := by
  cases c with
  | finite =>
    change chordal (chartRotation _ (phaseRotation u p)) (chartRotation _ (phaseRotation u q)) = _
    rw [chartRotation_chordal, phaseRotation_chordal]
  | reciprocal =>
    change chordal (reciprocal (chartRotation _ (phaseRotation u p)))
      (reciprocal (chartRotation _ (phaseRotation u q))) = _
    rw [reciprocal_chordal, chartRotation_chordal, phaseRotation_chordal]

open D12Complex.Mobius (Coefficients Regular mobiusMap)

private theorem phaseRotation_mobius (u : UnitPhase) :
    phaseRotation u = mobiusMap !![(u : ℂ), 0; 0, 1] := by
  funext p
  rcases D12Complex.sphere_eq_infty_or_finite p with rfl | ⟨z, rfl⟩
  · change sphereInfty = D12Complex.Mobius.spherePair (u : ℂ) 0
    simp [D12Complex.Mobius.spherePair, sphereInfty]
  · rw [D12Complex.Mobius.mobiusMap_finite _ _ (by simp)]
    simp
    rfl

/-- The local rotations are Möbius maps. Together with chordal preservation,
this identifies them as orientation-preserving spherical isometries. -/
theorem rotationAt_mobius (c : SphereCoordinate) (u : UnitPhase) (x : S) :
    ∃ M : Coefficients, Regular M ∧ rotationAt c u x = mobiusMap M := by
  let P : Coefficients := !![(u : ℂ), 0; 0, 1]
  have hu : (u : ℂ) ≠ 0 := by
    intro hz
    simpa [hz] using u.property
  have hP : Regular P := by
    simpa [Regular, P, Matrix.det_fin_two] using hu
  have hcenter (a : ℂ) : Regular !![1, -a; star a, 1] := by
    rw [Regular, Matrix.det_fin_two]
    change 1 * 1 - (-a) * star a ≠ 0
    simp only [one_mul, neg_mul, sub_neg_eq_add]
    change (1 : ℂ) + a * (starRingEnd ℂ) a ≠ 0
    rw [Complex.mul_conj']
    exact_mod_cast (show (1 : ℝ) + ‖a‖ ^ 2 ≠ 0 by positivity)
  have centered (a : ℂ) : ∃ M : Coefficients, Regular M ∧
      chartRotation a ∘ phaseRotation u = mobiusMap M := by
    let C : Coefficients := !![1, -a; star a, 1]
    refine ⟨C * P, D12Complex.Mobius.regular_mul C P (hcenter a) hP, ?_⟩
    rw [D12Complex.Mobius.mobiusMap_mul C P (hcenter a) hP, phaseRotation_mobius]
    rfl
  cases c with
  | finite => exact centered (-finiteCoordinate x)
  | reciprocal =>
    obtain ⟨M, hM, h⟩ := centered (-infinityCoordinate x)
    let R : Coefficients := !![0, 1; 1, 0]
    have hR : Regular R := by simp [Regular, R, Matrix.det_fin_two]
    refine ⟨R * M, D12Complex.Mobius.regular_mul R M hR hM, ?_⟩
    change mobiusMap R ∘ (chartRotation (-infinityCoordinate x) ∘ phaseRotation u) = _
    rw [h, D12Complex.Mobius.mobiusMap_mul R M hR hM]

end YeChenII
