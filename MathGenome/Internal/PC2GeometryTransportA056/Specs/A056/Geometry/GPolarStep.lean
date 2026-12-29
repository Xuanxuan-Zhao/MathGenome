import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.GBisectedPolar
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.GPolarMinimum

open MeasureTheory Set
open scoped RealInnerProductSpace
namespace A056.Geometry

def PolarStepSpec : Prop :=
  ∀ {n : ℕ}, 2 ≤ n → ∀ K : ConvexBody (E n),
    (interior (K : Set (E n))).Nonempty → santaloPoint (K : Set (E n)) = 0 →
    ∀ u : E n, ‖u‖ = 1 →
    let C := (K : Set (E n))
    let bisects := fun m : ℝ =>
      volume (C ∩ {x | m ≤ ⟪u,x⟫}) = volume (C ∩ {x | ⟪u,x⟫ ≤ m})
    let symm := fun (v : E n) (D : Set (E n)) => (ℝ ∙ v)ᗮ.reflection '' D = D
    let prod := fun D : Set (E n) => volume D * volume (diamondPolar D)
    let area := fun (D : Set (E n)) (t : ℝ) =>
      volume {x : (ℝ ∙ u)ᗮ | t • u + (x : E n) ∈ D}
    ∃ m : ℝ, bisects m ∧ (∀ t, bisects t → t = m) ∧
      let S := interior C ∩ {x | ⟪u,x⟫ = m}
      ∃ z ∈ S, IsMinOn (polarVolume C) S z ∧
        (∀ y ∈ S, IsMinOn (polarVolume C) S y → y = z) ∧
        let P := diamondPolar ((fun x => x - z) '' C)
        ∃ L : ConvexBody (E n),
          let D := (L : Set (E n))
          D = diamondPolar (steiner u P) ∧ (0 : E n) ∈ interior D ∧
          santaloPoint D = 0 ∧ symm u D ∧
          (∀ v : E n, ⟪v,u⟫ = 0 → symm v C → (ℝ ∙ v)ᗮ.reflection z = z ∧ symm v D) ∧
          prod C ≤ prod D ∧
          (prod C = prod D → z = 0 ∧ bisects 0 ∧ bodySupport K u = bodySupport K (-u) ∧
            bodySupport K u = bodySupport L u ∧
            ∀ a ∈ Ioo 0 (bodySupport K u), area C a = area C (-a) ∧ area C a = area D a)

end A056.Geometry
