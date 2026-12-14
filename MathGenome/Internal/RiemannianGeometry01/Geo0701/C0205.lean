import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.C0205
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Geometry.JacobiVariation
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Geometry.ExponentialNormalCoordinates

set_option autoImplicit false

namespace Geo0701.C0205

open P202.Geometry Set

universe u

theorem variation_jacobi : Specs.Geo0701.C0205.variationJacobiType.{u} :=
  JacobiVariation.variation_jacobi

theorem exists_unique : Specs.Geo0701.C0205.existsUniqueType.{u} :=
  JacobiVariation.exists_unique

theorem realization : Specs.Geo0701.C0205.realizationType.{u} := by
  intro n M _ S g C hC R hR I q hq J hJ a b hab hseg
  have ha : a ∈ I.carrier := hseg ⟨le_rfl, hab⟩
  obtain ⟨D, hD⟩ := hJ
  obtain ⟨F, hF⟩ := ExponentialNormalCoordinates.family_exists S C
  obtain ⟨U, hU, hsegU, _, hUI, V, hV, _, _, _⟩ :=
    JacobiVariation.realization S g C hC R hR I q hq J ⟨D, hD⟩
      a ha (D a) (hD a ha).1 a b hab hseg F hF
  exact ⟨U, hU, hsegU, hUI, V, hV⟩

theorem decomposition : Specs.Geo0701.C0205.decompositionType.{u} :=
  JacobiVariation.decomposition

end Geo0701.C0205
