import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.GPolarRows
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.C02_04
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.GFacets

open scoped RealInnerProductSpace
universe u
namespace A056.Geometry

def dualFace {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (P F : Set V) : Set V :=
  {y ∈ diamondPolar P | ∀ x ∈ F, ⟪y, x⟫ = 1}

namespace C02_07Spec

def dualFaceType := ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V],
  Set V → Set V → Set V

def dualFaceValue : dualFaceType :=
  fun {_} _ _ P F => {y ∈ diamondPolar P | ∀ x ∈ F, ⟪y, x⟫ = 1}

def polarity : Prop :=
  GBodyPolarSpec.diamondPolar_body.{u} ∧ GPolarRowsSpec.IsPolytope_diamondPolar.{u} ∧
  GPolarRowsSpec.diamondPolar_convexHull.{u} ∧ GPolarRowsSpec.normalize_rows.{u} ∧
  GPolarRowsSpec.diamondPolar_rows.{u}

def dualFace_active : Prop :=
  ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [Nontrivial V] {ι : Type} [Finite ι] (a : ι → V) {P F : Set V} {x : V},
    P = rowPolyhedron a (fun _ => 1) → IsPolytope P → (0 : V) ∈ interior P →
    IsFace P F → F ≠ P → x ∈ intrinsicInterior ℝ F →
    dualFace P F = exposedFace (diamondPolar P) x ∧
    dualFace P F = convexHull ℝ (a '' activeIndices a (fun _ => 1) x)

def face_duality : Prop :=
  ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [Nontrivial V] {P : Set V}, IsPolytope P → (0 : V) ∈ interior P →
    Set.BijOn (dualFace P) {F | IsFace P F} {G | IsFace (diamondPolar P) G} ∧
    Antitone (dualFace P) ∧ dualFace P ∅ = diamondPolar P ∧ dualFace P P = ∅ ∧
    (∀ F, IsFace P F → dualFace (diamondPolar P) (dualFace P F) = F) ∧
    ∀ F, IsFace P F → F.Nonempty → F ≠ P →
      (dualFace P F).Nonempty ∧ dualFace P F ≠ diamondPolar P ∧
      affineDim F + affineDim (dualFace P F) + 1 = Module.finrank ℝ V ∧
      ((∃ x : V, F = {x}) ↔ IsFacet (diamondPolar P) (dualFace P F)) ∧
      (IsFacet P F ↔ ∃ y : V, dualFace P F = {y})

end C02_07Spec
end A056.Geometry
