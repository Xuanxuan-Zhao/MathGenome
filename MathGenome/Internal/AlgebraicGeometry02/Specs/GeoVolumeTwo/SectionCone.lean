import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.ToricCartier
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.ToricProper
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.BirDivisors
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.TOR01

noncomputable section
open AlgebraicGeometry SchemeFoundations.DivisorSpecs
universe u
namespace GeoVolumeTwo.SectionCone
open Toric Birational
attribute [local instance] Model.integral Model.locNoeth
variable {k : Type u} [Field k] {N : Type u} [AddCommGroup N]
  {Δ : Set (Set (RealSpace N))}

def poly (a : FanRay Δ → ℚ) : Set (RealDual N) :=
  {m | ∀ v, -(a v : ℝ) ≤ m (toReal N v.val)}

def full (P : Set (RealDual N)) : Prop :=
  ∀ x : RealSpace N, ∀ c : ℝ, (∀ m ∈ P, m x = c) → x = 0

def pair (m : Character N) (n : ℤ) : Character (N × ℤ) :=
  m.coprod (n • LinearMap.id)

def invariant (A : Model k Δ) (p : FanRay Δ ≃ BoundaryPrime A)
    (D : QDiv A.X.left) (a : FanRay Δ → ℚ) : Prop :=
  (∀ v, D.val (p v).val = a v) ∧
  ∀ x, x ∉ Set.range (fun v => (p v).val) → D.val x = 0

/-- The graded ring in Laurent coordinates. The coefficient inclusion is
injective and identifies every degree with the full space of rational sections.
Products use addition of character and degree in the ambient group algebra. -/
def realizes (A : Model k Δ) (C : CartierDiv A.X.left)
    (σ : Set (RealSpace (N × ℤ))) : Prop :=
  Function.Injective (laurentGerm A) ∧
  ∀ (n : ℕ) (b : A.X.left.functionField),
    (∃ s : FractionalSection (n • C) ⊤, ∀ x, fractionalValue s x = b) ↔
    ∃ f, laurentGerm A f = b ∧ ∀ m, f.coeff m ≠ 0 → pair m n ∈ chartMonoid σ

/-- The whole section ring as finite sums of rational functions times T^n.
The monomial formula fixes the grading and coefficient map. -/
def ringImage (A : Model k Δ) (C : CartierDiv A.X.left)
    (σ : Set (RealSpace (N × ℤ))) : Prop :=
  ∃ F : MonoidRing k (chartMonoid σ) →+* AddMonoidAlgebra A.X.left.functionField ℤ,
    Function.Injective F ∧
    (∀ (m : Character N) (n : ℕ) (h : pair m n ∈ chartMonoid σ) (c : k),
      F (.single ⟨pair m n,h⟩ c) =
        .single (n : ℤ) (laurentGerm A (.single m c))) ∧
    ∀ g, g ∈ F.range ↔ ∀ i, g.coeff i ≠ 0 →
      ∃ n : ℕ, i = n ∧ ∃ s : FractionalSection (n • C) ⊤,
        ∀ x, fractionalValue s x = g.coeff i

def result : Prop :=
  ∀ {k : Type u} [Field k] {N : Type u} [AddCommGroup N]
    {Δ : Set (Set (RealSpace N))} (A : Model k Δ), IsProper A.X.hom →
    ∀ p, RayCenters A p → RayOrders A p →
    ∀ D a, invariant A p D a → IsQCartier D → (poly a).Nonempty → full (poly a) →
    (∃ S : Set (RealDual N), S.Finite ∧ poly a = convexHull ℝ S) ∧
    ∃ q₀ : ℕ, 0 < q₀ ∧ ∀ q : ℕ, 0 < q → q₀ ∣ q →
    ∃ C, CartierMultiple D q C ∧
    (∃ S : Set (Character N), S.Finite ∧
      (fun x => (q : ℝ) • x) '' poly a = convexHull ℝ (extendCharacter N '' S)) ∧
    ∃ σ : Set (RealSpace (N × ℤ)), IsCone σ ∧
      (∀ t : Character (N × ℤ), t ∈ chartMonoid σ ↔
        ∃ (m : Character N) (n : ℕ), t = pair m n ∧
          extendCharacter N m ∈ (fun x => ((n : ℝ) * q) • x) '' poly a) ∧
      realizes A C σ ∧ ringImage A C σ ∧ IsDomain (MonoidRing k (chartMonoid σ)) ∧
      IsIntegrallyClosed (MonoidRing k (chartMonoid σ)) ∧
      Algebra.FiniteType k (MonoidRing k (chartMonoid σ))
end GeoVolumeTwo.SectionCone
