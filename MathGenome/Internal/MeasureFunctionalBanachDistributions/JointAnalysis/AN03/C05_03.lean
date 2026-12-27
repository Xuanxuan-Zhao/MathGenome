import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN03.C05_03

open Set Metric MeasureTheory Besicovitch

namespace JointAnalysis.AN03

universe u

theorem boundedOverlap : Specs.JointAnalysis.AN03.boundedOverlap.{u} := by
  intro d _
  obtain ⟨N, τ, hτ, hN⟩ :=
    HasBesicovitchCovering.no_satelliteConfig (α := EuclideanSpace ℝ (Fin d))
  refine ⟨N, ?_⟩
  rintro ι c r hr ⟨R, hR⟩
  let q : BallPackage ι (EuclideanSpace ℝ (Fin d)) := ⟨c, r, hr, R, hR⟩
  obtain ⟨s, hd, hc⟩ := exist_disjoint_covering_families hτ hN q
  refine ⟨s, hd, hc, fun x => ⟨⟨fun p => p.val.1, ?_⟩⟩⟩
  rintro ⟨⟨i, j⟩, hj, hx⟩ ⟨⟨k, l⟩, hl, hy⟩ (e : i = k)
  subst k
  have he : j = l := by
    by_contra h
    exact Set.disjoint_left.mp (hd i hj hl h) hx hy
  subst l
  rfl

theorem disjointCoverAE : Specs.JointAnalysis.AN03.disjointCoverAE := by
  intro d _ ν _ E A hA
  exact exists_disjoint_closedBall_covering_ae ν A E hA (fun _ => 1) (fun _ _ => zero_lt_one)

end JointAnalysis.AN03
