import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.SectionCone
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.PolytopeProj

noncomputable section
open AlgebraicGeometry CategoryTheory SchemeFoundations.DivisorSpecs Order
open Specs.GeoVolumeTwo.Veronese
universe u
namespace GeoVolumeTwo.AmpleModel
open Toric Polytope Birational SectionCone
attribute [local instance] Model.integral Model.locNoeth Atlas.immersion

variable {k : Type u} [Field k] {N : Type u} [AddCommGroup N]
  {Δ : Set (Set (RealSpace N))} (A : Model k Δ) (P : Poly N)

def sectionValue (C : CartierDiv A.X.left) (b : A.X.left.functionField) : Prop :=
  ∃ s : FractionalSection C ⊤, ∀ x, fractionalValue s x = b

/-- Orders of the complete linear system, with attainment by a vertex power. -/
def fixed (C E : CartierDiv A.X.left) (w : CartierDiv A.X.left →+ WeilDiv A.X.left) : Prop :=
  ∀ n : ℕ, 0 < n → ∀ x : A.X.left, coheight x = 1 →
    let order := fun b : A.X.left.functionField =>
      Scheme.ord b x + weilCoefficient (w (n • C)) x
    IsLeast (order '' {b | b ≠ 0 ∧ sectionValue A (n • C) b})
      (n * weilCoefficient (w E) x) ∧
    ∃ v : Vertex P, let b := laurentGerm A (chi k v.val) ^ n
                    b ≠ 0 ∧ sectionValue A (n • C) b ∧ order b = n * weilCoefficient (w E) x

def decomposition (a : FanRay Δ → ℚ) (q : ℕ) (p : FanRay Δ ≃ BoundaryPrime A) (C : CartierDiv A.X.left)
    (Y : Model k (fan P)) (H : CartierDiv Y.X.left) : Prop :=
  Subdivides Δ (fan P) →
  ∃ (f : A.X.left ⟶ Y.X.left) (_ : IsDominant f),
    Induced A Y (RingHom.id k) LinearMap.id f ∧ IsProper f ∧
    A.embedding.left ≫ f = Y.embedding.left ∧
    ∃ (F E : CartierDiv A.X.left) (w : CartierDiv A.X.left →+ WeilDiv A.X.left),
      ComputesWeil w ∧
      (∀ U b, HasEquation H U b → HasEquation F (f ⁻¹ᵁ U)
        (Units.map (functionFieldPullback f).toMonoidHom b)) ∧
      C = F + E ∧
      (∀ r, IsLeast (Set.range fun v : Vertex P => v.val (r : FanRay Δ).val)
        (-weilCoefficient (w F) (p r).val)) ∧
      (∀ r : FanRay Δ, (weilCoefficient (w E) (p r).val : ℚ) =
        q * a r + (-weilCoefficient (w F) (p r).val : ℤ)) ∧
      (∀ x : A.X.left, coheight x = 1 → 0 ≤ weilCoefficient (w E) x ∧
        (x ∈ Set.range A.embedding.left → weilCoefficient (w E) x = 0)) ∧
      fixed A P C E w

def result : Prop :=
  ∀ {k : Type u} [Field k] {N : Type u} [AddCommGroup N]
    {Δ : Set (Set (RealSpace N))} (A : Model k Δ), IsProper A.X.hom →
    ∀ p, RayCenters A p → RayOrders A p →
    ∀ D a, invariant A p D a → IsQCartier D → (poly a).Nonempty → full (poly a) →
    ∃ q₀ : ℕ, 0 < q₀ ∧ ∀ q : ℕ, 0 < q → q₀ ∣ q →
    ∃ C, CartierMultiple D q C ∧ ∃ P : Poly N,
      (fun x => (q : ℝ) • x) '' poly a =
        convexHull ℝ (extendCharacter N '' (P.vertices : Set (Character N))) ∧
      (∀ v : Vertex P, ∃ m ∈ poly a, (q : ℝ) • m = extendCharacter N v.val ∧
        normal P v = {x | ∀ l ∈ poly a, m x ≤ l x}) ∧
      (∃ σ : Set (RealSpace (N × ℤ)), ringImage A C σ ∧
        IsDomain (MonoidRing k (chartMonoid σ)) ∧
        IsIntegrallyClosed (MonoidRing k (chartMonoid σ)) ∧
        Algebra.FiniteType k (MonoidRing k (chartMonoid σ)) ∧
        ∃ e : RingP P k ≃ₐ[k] MonoidRing k (chartMonoid σ),
          ∀ (t : cone P) (c : k), ∃ h : pair t.val.1 t.val.2 ∈ chartMonoid σ,
            e (.single t c) = .single ⟨pair t.val.1 t.val.2,h⟩ c) ∧
      ∃ (Y : Model k (fan P)) (i : Y.X.left ≅ Proj (gr P k)), Identifies P k Y i ∧
      ∃ L : LineBundle (Proj (gr P k)), Twist (gr P k) 1 L ∧
        ClassicallyProjective (Proj.toSpecZero (gr P k)) ∧
        (∃ d : ℕ, 0 < d ∧ Standard (gr P k) d ∧
          ∃ M : LineBundle (Proj (gr P k)), Twist (gr P k) d M ∧
            Nonempty (SchemeFoundations.LineBundleSpecs.tensorPower L.val d ≅ M.val) ∧
            IsVeryAmple (Proj.toSpecZero (gr P k)) M) ∧
        ∃ H : CartierDiv Y.X.left,
          Nonempty ((modulePullback i.hom).obj L.val ≅ associatedModule H) ∧
          (∀ v : Vertex P, ∃ (h : normal P v ∈ fan P) (b : Y.X.left.functionFieldˣ),
            b.val = laurentGerm Y (chi k (-v.val)) ∧ HasEquation H ((Y.j _ h) ''ᵁ ⊤) b) ∧
          decomposition A P a q p C Y H

end GeoVolumeTwo.AmpleModel
