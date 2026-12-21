import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C05.CompactLieStructure
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C05.CompactKilling
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C06.BiInvariantMetric

open scoped ContDiff Manifold

namespace GeoEleven.C05.CompactLieStructure

open Specs.GeoEleven.C05.CompactLieStructure

set_option backward.isDefEq.respectTransparency false in
/-- Apply the invariant-inner-product structure theorem to the identity pairing
of the bi-invariant metric on the compact group. -/
theorem exists_biInvariantMetric_with_derived_split :
    exists_biInvariantMetric_with_derived_split_type := by
  intro E G _ _ _ _ _ _ _ _ _ _ _
  dsimp only
  let : LieRing (GroupLieAlgebra 𝓘(ℝ, E) G) :=
    Specs.GeoEleven.TangentLie.tangentLieRingValue (E := E) (G := G)
  let : LieAlgebra ℝ (GroupLieAlgebra 𝓘(ℝ, E) G) :=
    Specs.GeoEleven.TangentLie.tangentLieAlgebraValue (E := E) (G := G)
  let : FiniteDimensional ℝ (GroupLieAlgebra 𝓘(ℝ, E) G) :=
    FiniteDimensional.of_injective
      (tangentSpaceCastModel 𝓘(ℝ, E) (1 : G)).toLinearEquiv.toLinearMap
      (tangentSpaceCastModel 𝓘(ℝ, E) (1 : G)).injective
  obtain ⟨m, hLeft, hRight⟩ := C06.BiInvariantMetric.exists_biInvariantMetric (E := E) (G := G)
  have hAd := (C06.BiInvariantMetric.rightInvariant_iff_adInvariant
    (E := E) (G := G) m hLeft).mp hRight
  let B : LinearMap.BilinForm ℝ (GroupLieAlgebra 𝓘(ℝ, E) G) := (m.inner 1).toBilinForm
  have hSymm : B.IsSymm := ⟨m.symm 1⟩
  have hPos (x : GroupLieAlgebra 𝓘(ℝ, E) G) (hx : x ≠ 0) : 0 < B x x := m.pos 1 x hx
  have hInv : B.lieInvariant (GroupLieAlgebra 𝓘(ℝ, E) G) := by
    intro x y z
    have hSkew := C06.BiInvariantMetric.ad_skew (E := E) (G := G) (m.inner 1) hAd x y z
    exact eq_neg_of_add_eq_zero_left hSkew
  exact ⟨m, hLeft, hRight,
    CompactLieSplit.derivedOrthogonalEqCenter B hSymm hPos hInv,
    CompactLieSplit.centerIsComplDerived B hSymm hPos hInv,
    CompactKilling.derived_killingForm_neg B hSymm hPos hInv,
    CompactKilling.derived_semisimple B hSymm hPos hInv,
    CompactKilling.derived_complexification_semisimple B hSymm hPos hInv⟩

end GeoEleven.C05.CompactLieStructure
