import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.C0103
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Geometry.LeviCivita
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Geometry.ConnectionCalculus

/-! GEO-07, Theorem C01.03. -/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 100000

namespace Geo0701.C0103

open P202.ConnectionData
open P202.Geometry

universe u

theorem exists_unique : Specs.Geo0701.C0103.existsUniqueType.{u} :=
  LeviCivita.exists_unique

theorem koszul_formula : Specs.Geo0701.C0103.koszulFormulaType.{u} :=
  LeviCivita.koszul_formula

theorem christoffel_formula : Specs.Geo0701.C0103.christoffelFormulaType.{u} :=
  LeviCivita.christoffel_formula

theorem localIsometry_intertwines : Specs.Geo0701.C0103.localIsometryIntertwinesType.{u} := by
  intro n m a b M N _ _ S T g h C K hC hK f hi
  let hf := hi.1.1
  let P := P202.PullbackData.bundle (tangentBundle T) S f hf
  obtain ⟨D, hD, _, _, hUnique⟩ :=
    ConnectionCalculus.canonical_pullback_exists_unique (tangentBundle T) K f hf
  exact ⟨D, ⟨hD, LeviCivita.localIsometry_intertwines g h C K hC hK f hi hf P D hD⟩,
    fun D' hD' => hUnique D' hD'.1⟩

end Geo0701.C0103
