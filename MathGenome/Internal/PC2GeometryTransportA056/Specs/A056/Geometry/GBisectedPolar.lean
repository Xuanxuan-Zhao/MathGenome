import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.GSteinerSymmetry

open MeasureTheory Set
open scoped RealInnerProductSpace
namespace A056.Geometry

def BisectedPolarSpec : Prop :=
  ∀ {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V],
    2 ≤ Module.finrank ℝ V → ∀ u : V, ‖u‖ = 1 → ∀ P : Set V,
    IsCompact P → Convex ℝ P → (0 : V) ∈ interior P →
    let A := diamondPolar P
    let B := diamondPolar (steiner u P)
    let top := fun (S : Set V) (v : V) => sSup ((fun x : V => ⟪x,v⟫) '' S)
    let area := fun (S : Set V) (t : ℝ) =>
      volume {x : (ℝ ∙ u)ᗮ | t • u + (x : V) ∈ S}
    volume (A ∩ {x | 0 ≤ ⟪u,x⟫}) = volume (A ∩ {x | ⟪u,x⟫ ≤ 0}) →
    volume A ≤ volume B ∧
      (volume A = volume B → top A u = top A (-u) ∧ top A u = top B u ∧
        ∀ a ∈ Ioo 0 (top A u), area A a = area A (-a) ∧ area A a = area B a)

end A056.Geometry
