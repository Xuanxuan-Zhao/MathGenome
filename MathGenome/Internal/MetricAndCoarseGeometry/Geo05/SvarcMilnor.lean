import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.OrbitProper
import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.OrbitCocompact
import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.OrbitGeneral
import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.ModelComparison

namespace Geo05

universe u v w

private theorem orbitHypotheses_of_geometricAction
    {G : Type u} {X : Type v} [Group G] [MetricSpace X] [ProperSpace X]
    [MulAction G X] [IsIsometricSMul G X] (o : X)
    (h : IsGeometricAction G X) : HasOrbitHypotheses G o :=
  ⟨(isProperAction_iff_hasFiniteDisplacements o).mp h.1,
    (isCocompactAction_iff_exists_orbitNet G o).mp h.2⟩

/-- The Švarc–Milnor theorem for a discrete group acting geometrically. -/
theorem svarcMilnor {G : Type u} {X : Type v}
    [Group G] [MetricSpace X] [ProperSpace X] [Nonempty X]
    [MulAction G X] [IsIsometricSMul G X] (hgeo : Geodesic X)
    (h : IsGeometricAction G X) :
    Group.FG G ∧
      ∀ (o : X) {S : Set G}, S.Finite → ∀ hS : Subgroup.closure S = ⊤,
        letI : NormedGroup G := wordNormedGroup hS
        IsQuasiIsometry (fun g : G => g • o) := by
  obtain ⟨o⟩ := ‹Nonempty X›
  obtain ⟨hfinite, R, hnet⟩ := orbitHypotheses_of_geometricAction o h
  exact OrbitGeneral.orbitQuasiIsometry o R hgeo hnet hfinite

/-- Two proper geodesic models of the same group are quasi-isometric when
the actions are geometric. -/
theorem exists_quasiIsometry_of_geometricActions
    {G : Type u} {X : Type v} {Y : Type w} [Group G]
    [MetricSpace X] [ProperSpace X] [Nonempty X] [MulAction G X] [IsIsometricSMul G X]
    [MetricSpace Y] [ProperSpace Y] [Nonempty Y] [MulAction G Y] [IsIsometricSMul G Y]
    (hX : Geodesic X) (hY : Geodesic Y)
    (hActionX : IsGeometricAction G X) (hActionY : IsGeometricAction G Y) :
    ∃ f : X → Y, IsQuasiIsometry f := by
  obtain ⟨oX⟩ := ‹Nonempty X›
  obtain ⟨oY⟩ := ‹Nonempty Y›
  exact exists_quasiIsometry_of_orbitHypotheses oX oY hX hY
    (orbitHypotheses_of_geometricAction oX hActionX)
    (orbitHypotheses_of_geometricAction oY hActionY)

end Geo05
