import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.D0311
import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.AxisExistence
import MathGenome.Internal.RiemannianGeometry01.Geo0701.UniversalDeck
import MathGenome.Internal.RiemannianGeometry01.Geo0701.UniqueAxis
import MathGenome.Internal.RiemannianGeometry01.Geo0701.DiscreteTranslations
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Geometry.KillingHopf

import MathGenome.Internal.RiemannianGeometry01.Geo0701.AxisExistence
set_option autoImplicit false

namespace Geo0701.D0311

open Geo0701.Specs.UniversalDeck (Total projection)
open P202.KillingHopfData P202Specs.Topology

universe u

theorem preissmann_conditional
    (axisExistence : Specs.Geo0701.AxisExistence.exists_positive_axisType.{u}) :
    Specs.Geo0701.D0311.preissmannType.{u} := by
  intro n M _ _ _ hn S g C hC R hR hK b H hH hab
  obtain ⟨hcover, hsc, T, _, hp, h, hi, _, hcomplete, D, hD, _, Q, hQ, hneg,
    _, _, axes⟩ := axisExistence hn S g C hC R hR hK b
  let : SimplyConnectedSpace (Total b) := hsc
  let p : C(Total b, M) := ⟨projection b, (P202.Topology.covering_to_library hcover).continuous⟩
  obtain ⟨Φ, _, _⟩ := UniversalDeck.deckEquivalence S b
  let K : Subgroup (DeckGroup p) := H.map Φ.toMonoidHom
  let e : H ≃* K := Φ.subgroupMap H
  let : Nontrivial K := e.injective.nontrivial
  obtain ⟨A, hAK, hA⟩ := (Subgroup.nontrivial_iff_exists_ne_one K).mp inferInstance
  obtain ⟨q, hq⟩ := axes A hA
  have hiso (B : K) : IsRiemannianIsometry h h B.val.val :=
    P202.Geometry.KillingHopf.riemannianIsometry_of_homeomorph_over h h g hi hi B.val.val
      (congrFun B.val.property)
  have hline (B : K) :
      B.val.val '' Set.range (Specs.Geo0701.GeodesicLines.linePositionValue q) =
        Set.range (Specs.Geo0701.GeodesicLines.linePositionValue q) := by
    have hcomm : (⟨A, hAK⟩ : K) * B = B * ⟨A, hAK⟩ := by
      rw [← e.apply_symm_apply (⟨A, hAK⟩ : K), ← e.apply_symm_apply B, ← map_mul,
        hab, map_mul]
    have hcommPoint (x : Total b) : A.val (B.val.val x) = B.val.val (A.val x) :=
      congrArg (fun k : K => k.val.val x) hcomm
    exact (UniqueAxis.centralizer T h D hD Q hQ hneg hcomplete A.val B.val.val
      (hiso B) hcommPoint q hq).2
  obtain ⟨_, _, _, _, hcyclic⟩ := deckLineTranslations h D hD p hcover K q hq.2.1 hiso hline
  obtain ⟨k⟩ := hcyclic inferInstance
  exact ⟨e.trans k⟩

end Geo0701.D0311

universe v8_closure_b47d4a73e60b30e7_u0
theorem _root_.«Geo0701».«D0311».«preissmann» : _root_.«Specs».«Geo0701».«D0311».«preissmannType».{v8_closure_b47d4a73e60b30e7_u0} :=
  @_root_.«Geo0701».«D0311».«preissmann_conditional».{v8_closure_b47d4a73e60b30e7_u0} (@_root_.«Geo0701».«AxisExistence».«exists_positive_axis».{v8_closure_b47d4a73e60b30e7_u0})
