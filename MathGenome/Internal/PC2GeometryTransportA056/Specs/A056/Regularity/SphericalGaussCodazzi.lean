import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.SmoothLinkData
import Mathlib.Data.Fin.VecNotation

noncomputable section
open scoped InnerProductSpace
namespace A056.SmoothLink

def SphericalIdentities : Prop :=
  ∀ {m : ℕ} {S : Set (E (m+1))} {T : E (m+1) → Submodule ℝ (E (m+1))}
    {ν : E (m+1) → E (m+1)}, IsLink S T → LinkNormal S T ν →
    ∀ {x}, x ∈ S →
    ∀ {X Y Z W}, TangentField S T X → TangentField S T Y →
      TangentField S T Z → TangentField S T W →
    let h := secondForm S T ν
    let d := covariant S T h
    let dd := covariant S T d
    let A := shape S T ν x
    let R := curvature S T X Y
    fderivWithin ℝ Y S x (X x) =
      connection S T X Y x + h x ![X x,Y x] • ν x - ⟪X x,Y x⟫_ℝ • x ∧
    h x ![X x,Y x] = ⟪A (X x),Y x⟫_ℝ ∧
    h x ![X x,Y x] = h x ![Y x,X x] ∧
    d x ![X x,Y x,Z x] = d x ![Y x,X x,Z x] ∧
    R Z x = h x ![Y x,Z x] • A (X x) - h x ![X x,Z x] • A (Y x) +
      ⟪Y x,Z x⟫_ℝ • X x - ⟪X x,Z x⟫_ℝ • Y x ∧
    (∀ a b : ℝ, ‖X x‖ = 1 → ‖Y x‖ = 1 → ⟪X x,Y x⟫_ℝ = 0 →
      A (X x) = a • X x → A (Y x) = b • Y x →
      R X x = -(1+a*b) • Y x ∧ R Y x = (1+a*b) • X x) ∧
    dd x ![X x,Y x,Z x,W x] - dd x ![Y x,X x,Z x,W x] =
      -h x ![R Z x,W x] - h x ![Z x,R W x]

end A056.SmoothLink
