import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Core.Principal
import Mathlib.Topology.Homotopy.Contractible
import Mathlib.Topology.Compactness.Paracompact

set_option autoImplicit false

namespace Specs.Geo0702.Spin.HomotopyTransport

open Specs.Geo0702.Core.Principal

universe u

/-- Homotopic maps out of a paracompact Hausdorff space induce isomorphic
pullbacks of a locally trivial principal right bundle. -/
def endpointIsoType : Prop :=
  ∀ {G B P Y : Type u} [Group G] [TopologicalSpace G] [TopologicalSpace B]
    [TopologicalSpace P] [TopologicalSpace Y] [ParacompactSpace Y] [T2Space Y]
    (E : PrincipalBundle G B P) (f₀ f₁ : C(Y, B)), f₀.Homotopic f₁ →
    Nonempty (PrincipalIso (pullback E f₀ f₀.continuous) (pullback E f₁ f₁.continuous))

/-- A pullback to a contractible paracompact Hausdorff space is the product
principal bundle. In particular this applies to inclusion of a contractible open set. -/
def contractibleTrivializationType : Prop :=
  ∀ {G B P Y : Type u} [Group G] [TopologicalSpace G] [TopologicalSpace B]
    [TopologicalSpace P] [TopologicalSpace Y] [ParacompactSpace Y] [T2Space Y]
    [ContractibleSpace Y] (E : PrincipalBundle G B P) (f : C(Y, B)),
    ∃ e : PullbackTotal E f ≃ₜ Y × G,
      (∀ z, (e z).1 = z.val.1) ∧
      ∀ z g, e ((pullbackAction E f).act z g) = ((e z).1, (e z).2 * g)

end Specs.Geo0702.Spin.HomotopyTransport
