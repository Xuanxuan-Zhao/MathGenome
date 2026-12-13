import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.EtaGaloisCategory
import Mathlib.CategoryTheory.Galois.Equivalence

open AlgebraicGeometry CategoryTheory CategoryTheory.PreGaloisCategory
open GeoVolumeTwo.Etale GeoVolumeTwo.EtaFiniteCovers
universe u

namespace Specs.GeoVolumeTwo.ETA07

/-- Evaluation at every point of every finite discrete fibre induces the
topology on the fundamental group. The classification uses the entire
category of covers, with the action by the components of natural automorphisms. -/
def classification : Prop :=
  ∀ {X : Scheme.{u}} [ConnectedSpace X] [IsLocallyNoetherian X]
    {Ω : Type u} [Field Ω] [IsSepClosed Ω] (s : Point X Ω),
    ∃ h : ∀ Y, Finite ((lifts s).obj Y),
    let F := fiber s h
    let π₁ := Aut F
    IsTopologicalGroup π₁ ∧ CompactSpace π₁ ∧ T2Space π₁ ∧
    TotallyDisconnectedSpace π₁ ∧
    Topology.IsEmbedding (fun g : π₁ => fun (Y : Cover X) (y : F.obj Y) =>
      g.asIso.hom.app Y y) ∧
    (functorToContAction F).IsEquivalence ∧
    (∀ (Y : Cover X) (g : π₁) (y : F.obj Y), g • y = g.asIso.hom.app Y y) ∧
    ∀ Y : Cover X, ConnectedSpace Y.obj.left ↔
      Nonempty (F.obj Y) ∧ MulAction.IsPretransitive π₁ (F.obj Y)

end Specs.GeoVolumeTwo.ETA07
