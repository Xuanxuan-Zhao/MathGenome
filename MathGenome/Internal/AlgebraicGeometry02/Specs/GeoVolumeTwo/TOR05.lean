import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.ToricCartier
import Mathlib.FieldTheory.IsAlgClosed.Basic

open AlgebraicGeometry CategoryTheory SchemeFoundations.DivisorSpecs
universe u
namespace Specs.GeoVolumeTwo.TOR05
open _root_.GeoVolumeTwo.Toric
attribute [local instance] Model.integral Model.locNoeth Atlas.immersion

/-- Finite ray coordinates represent the direct sum. The presentation records
the character divisor coefficientwise and exactness at both subsequent groups.
The local equations of C are the monomial frames with the sign of O(-C). -/
def divisorClasses : Prop :=
  ∀ {k : Type u} [Field k] [IsAlgClosed k] {N : Type u} [AddCommGroup N]
    {Δ : Set (Set (RealSpace N))} (A : Model k Δ),
    Finite (FanRay Δ) ∧
    ∃ p, RayCenters A p ∧ RayOrders A p ∧
    ∃ D, BoundaryMap A p D ∧ Presentation A D ∧
    ∃ w, ComputesWeil (X := A.X.left) w ∧ Function.Injective w ∧
    ∀ a, ((∃ C, w C = D a) ↔ ∀ σ ∈ Δ, ∃ m, MatchesRays a σ m) ∧
      ∀ C, w C = D a →
        (∃ ψ, SupportFunction a ψ) ∧
        ∀ σ (h : σ ∈ Δ) m, MatchesRays a σ m →
          ∃ f : A.X.left.functionFieldˣ, f.val = laurentGerm A (chi k m) ∧
            HasEquation C ((A.j σ h) ''ᵁ ⊤) f

end Specs.GeoVolumeTwo.TOR05
