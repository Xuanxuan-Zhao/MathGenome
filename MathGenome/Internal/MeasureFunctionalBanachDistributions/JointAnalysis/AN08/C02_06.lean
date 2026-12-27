import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN08.C02_06
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN08.C02_01
import MathGenome.Internal.FunctionalAnalysis.ExpandedFA.BanachConvex.BoundedOrbitFixedPoint

namespace JointAnalysis.AN08.Moduli
open ExpandedFA.BanachConvex AsymptoticCenters BoundedOrbitFixedPoint Filter
universe u v

theorem unique_asymptotic_center : Spec.unique_asymptotic_center.{u,v} := by
  intro 𝕜 X _ _ _ _ huc
  let : UniformConvexSpace X :=
    (native_convexity_pos 𝕜 X).mpr ((convexity_pos 𝕜 X).mp huc)
  let : NormedSpace ℝ X := NormedSpace.restrictScalars ℝ 𝕜 X
  intro C hne hclosed hconv a hb
  have hr (y : X) : limsup (fun j => ‖a j - y‖) atTop = radius a y := by
    change _ = limsup (fun j => ‖y - a j‖) atTop
    simp only [norm_sub_rev (a _) y]
  simp only [hr]
  obtain ⟨c, hc⟩ := exists_center hne hclosed hconv hb
  exact ⟨c, hc, fun _ hd => center_unique hb hconv hd hc⟩

theorem nonexpansive_fixed_point : Spec.nonexpansive_fixed_point.{u,v} := by
  intro 𝕜 X _ _ _ _ huc
  let : UniformConvexSpace X :=
    (native_convexity_pos 𝕜 X).mpr ((convexity_pos 𝕜 X).mp huc)
  let : NormedSpace ℝ X := NormedSpace.restrictScalars ℝ 𝕜 X
  intro C hne hclosed hconv hb T hT
  let a : C := ⟨hne.choose, hne.choose_spec⟩
  have horbit : Bornology.IsBounded (Set.range (orbit T a)) := by
    apply hb.subset
    rintro _ ⟨n, rfl⟩
    exact (T^[n] a).property
  obtain ⟨⟨c, hc, _⟩, hfix⟩ := orbit_center_fixed X C hne hclosed hconv T hT a horbit
  exact ⟨⟨c, hc.1⟩, hfix ⟨c, hc.1⟩ hc⟩

end JointAnalysis.AN08.Moduli
