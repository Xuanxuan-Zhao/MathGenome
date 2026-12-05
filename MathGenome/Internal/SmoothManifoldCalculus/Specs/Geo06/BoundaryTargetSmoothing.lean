import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.InteriorHomotopyEquivalence

/-! GEO-06 D04.01, smoothing maps and homotopies with ordinary boundary allowed. -/

set_option autoImplicit false

namespace Specs.Geo06.BoundaryTargetSmoothing

open _root_.SmoothManifolds (ModelKind)
open _root_.SmoothManifolds.AtlasData (SmoothManifold)
open _root_.SmoothManifolds.MapData (IsSmoothMap)
open _root_.SmoothManifolds.InteriorHomotopyData (HomotopyTime timeZero timeOne SmoothHomotopy)

universe u v

/-- Every continuous map between ordinary smooth manifolds is continuously
homotopic to a smooth map. Both manifolds may have boundary. -/
def continuous_map_homotopic_smoothType : Prop :=
  ∀ {n m : ℕ} {a b : ModelKind} {X : Type u} {N : Type v}
    [TopologicalSpace X] [TopologicalSpace N]
    (S : SmoothManifold n a X) (T : SmoothManifold m b N)
    (f : X → N), Continuous f →
    ∃ g : X → N, IsSmoothMap S T g ∧
      ∃ H : HomotopyTime × X → N, Continuous H ∧
        (∀ x, H (timeZero, x) = f x) ∧ (∀ x, H (timeOne, x) = g x)

/-- A continuous homotopy between smooth maps can be replaced by a smooth
homotopy with the same endpoints. The smoothness test uses a joint local
extension in time and space at every point, including cylinder corners. -/
def continuous_homotopy_smoothingType : Prop :=
  ∀ {n m : ℕ} {a b : ModelKind} {X : Type u} {N : Type v}
    [TopologicalSpace X] [TopologicalSpace N]
    (S : SmoothManifold n a X) (T : SmoothManifold m b N)
    (f₀ f₁ : X → N), IsSmoothMap S T f₀ → IsSmoothMap S T f₁ →
    (∃ H : HomotopyTime × X → N, Continuous H ∧
      (∀ x, H (timeZero, x) = f₀ x) ∧ (∀ x, H (timeOne, x) = f₁ x)) →
    ∃ K : HomotopyTime × X → N,
      SmoothHomotopy S.smoothStructure.val T.smoothStructure.val K ∧
      (∀ x, K (timeZero, x) = f₀ x) ∧ (∀ x, K (timeOne, x) = f₁ x)

end Specs.Geo06.BoundaryTargetSmoothing
