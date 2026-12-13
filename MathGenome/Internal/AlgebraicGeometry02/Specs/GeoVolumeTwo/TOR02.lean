import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.ToricOrbits

noncomputable section
open AlgebraicGeometry CategoryTheory CartesianMonoidalCategory MonObj GrpObj ModObj
open scoped CategoryTheory.Obj
universe u
namespace GeoVolumeTwo.Toric
variable {k : Type u} [Field k] {N P : Type u} [AddCommGroup N] [AddCommGroup P]
  {Δ : Set (Set (RealSpace N))} {Θ : Set (Set (RealSpace P))}

/-- Multiplication and equivariance are tested on all scheme-valued points. -/
def ToricMorphism (A : Model k Δ) (B : Model k Θ) (p : A.X.left ⟶ B.X.left) : Prop :=
  letI := A.group
  letI := B.group
  letI := A.action
  letI := B.action
  ∃ hp : p ≫ B.X.hom = A.X.hom,
  ∃ t : torus k N ⟶ torus k P,
    A.embedding.left ≫ p = t.left ≫ B.embedding.left ∧
    ∀ (Z : SchemeOverRing k) (g : Z ⟶ torus k N),
      (∀ s : Z ⟶ torus k N, (g * s) ≫ t = (g ≫ t) * (s ≫ t)) ∧
      ∀ x : Z ⟶ A.X, (lift g x ≫ leftMap _ A.X).left ≫ p =
        (lift (g ≫ t) (x ≫ Over.homMk p hp) ≫ leftMap _ B.X).left

end GeoVolumeTwo.Toric
namespace GeoVolumeTwo.TOR02Spec
open Toric

def gluing : Prop :=
  ∀ (k : Type u) [Field k] [IsAlgClosed k] {N : Type u} [AddCommGroup N]
    {Δ : Set (Set (RealSpace N))}, IsFan Δ → ∃ A : Model k Δ, ∃ i, OrbitFamily A i

def classification : Prop :=
  ∀ {k : Type u} [Field k] [IsAlgClosed k] {N P : Type u} [AddCommGroup N] [AddCommGroup P]
    {Δ : Set (Set (RealSpace N))} {Θ : Set (Set (RealSpace P))}
    (A : Model k Δ) (B : Model k Θ),
    (∀ f, Compatible f Δ Θ → ∃! p, ToricMorphism A B p ∧ Induced A B (RingHom.id k) f p) ∧
    ∀ p, ToricMorphism A B p → ∃! f, Induced A B (RingHom.id k) f p
end GeoVolumeTwo.TOR02Spec
