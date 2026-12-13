import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.ToricWeil

noncomputable section
open AlgebraicGeometry CategoryTheory SchemeFoundations.DivisorSpecs
universe u
namespace GeoVolumeTwo.Toric
attribute [local instance] Model.integral Model.locNoeth

def ComputesWeil {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X]
    (w : CartierDiv X →+ WeilDiv X) : Prop :=
  ∀ D U f, HasEquation D U f → ∀ x : U, weilCoefficient (w D) x.val = Scheme.ord f.val x.val

variable {N : Type u} [AddCommGroup N] {Δ : Set (Set (RealSpace N))}

def MatchesRays (a : FanRay Δ → ℤ) (σ : Set (RealSpace N)) (m : Character N) : Prop :=
  ∀ v : FanRay Δ, ray v.val ⊆ σ → m v.val = a v

/-- Sign convention of the local equations of D, i.e. frames of O(-D). -/
def SupportFunction (a : FanRay Δ → ℤ) (ψ : RealSpace N → ℝ) : Prop :=
  ∀ σ ∈ Δ, ∃ m, MatchesRays a σ m ∧ ∀ x ∈ σ, ψ x = extendCharacter N m x

end GeoVolumeTwo.Toric
namespace GeoVolumeTwo.ToricCartierSpec
open Toric
attribute [local instance] Model.integral Model.locNoeth Atlas.immersion

def criterion : Prop :=
  ∀ {k : Type u} [Field k] {N : Type u} [AddCommGroup N]
    {Δ : Set (Set (RealSpace N))} (A : Model k Δ) (p : FanRay Δ ≃ BoundaryPrime A),
    RayCenters A p → RayOrders A p → ∀ D, BoundaryMap A p D →
    ∀ w, ComputesWeil (X := A.X.left) w → ∀ a,
    (∃ C, w C = D a) ↔ ∀ σ ∈ Δ, ∃ m, MatchesRays a σ m

def frames : Prop :=
  ∀ {k : Type u} [Field k] {N : Type u} [AddCommGroup N]
    {Δ : Set (Set (RealSpace N))} (A : Model k Δ) (p : FanRay Δ ≃ BoundaryPrime A),
    RayCenters A p → RayOrders A p → ∀ D, BoundaryMap A p D →
    ∀ w, ComputesWeil (X := A.X.left) w → ∀ C a, w C = D a →
    (∃ ψ, SupportFunction a ψ) ∧
    ∀ σ (h : σ ∈ Δ) m, MatchesRays a σ m →
      ∃ f : A.X.left.functionFieldˣ, f.val = laurentGerm A (chi k m) ∧
        HasEquation C ((A.j σ h) ''ᵁ ⊤) f

def sections : Prop :=
  ∀ {k : Type u} [Field k] {N : Type u} [AddCommGroup N]
    {Δ : Set (Set (RealSpace N))} (A : Model k Δ) (p : FanRay Δ ≃ BoundaryPrime A),
    RayOrders A p → ∀ D, BoundaryMap A p D →
    ∀ w, ComputesWeil (X := A.X.left) w → ∀ C a, w C = D a →
    ∀ b : A.X.left.functionField,
      (∃ s : FractionalSection C ⊤, ∀ x, fractionalValue s x = b) ↔
      ∃ f, laurentGerm A f = b ∧ ∀ m, f.coeff m ≠ 0 → ∀ v : FanRay Δ, -a v ≤ m v.val

def refinement : Prop :=
  ∀ {k : Type u} [Field k] {N : Type u} [AddCommGroup N]
    {Δ Θ : Set (Set (RealSpace N))} (A : Model k Δ) (B : Model k Θ)
    (p : FanRay Δ ≃ BoundaryPrime A) (q : FanRay Θ ≃ BoundaryPrime B),
    RayCenters A p → RayOrders A p → RayCenters B q → RayOrders B q →
    ∀ D, BoundaryMap A p D → ∀ w, ComputesWeil (X := A.X.left) w →
    ∀ C a, w C = D a → ∀ ψ, SupportFunction a ψ →
    Subdivides Θ Δ → ∀ (g : B.X.left ⟶ A.X.left) [IsDominant g],
    Induced B A (RingHom.id k) LinearMap.id g →
    ∀ w', ComputesWeil (X := B.X.left) w' →
    ∀ C' : CartierDiv B.X.left,
      (∀ U f, HasEquation C U f → HasEquation C' (g ⁻¹ᵁ U)
        (Units.map (functionFieldPullback g).toMonoidHom f)) →
      ∀ v : FanRay Θ, (weilCoefficient (w' C') (q v).val : ℝ) = ψ (toReal N v.val)

end GeoVolumeTwo.ToricCartierSpec
