import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.ToricCharts
import Mathlib.AlgebraicGeometry.Morphisms.Immersion

noncomputable section
open AlgebraicGeometry CategoryTheory CartesianMonoidalCategory ModObj
open scoped CategoryTheory.Obj
universe u
namespace GeoVolumeTwo.Toric
variable {k : Type u} [Field k] {N : Type u} [AddCommGroup N]
  {Δ : Set (Set (RealSpace N))}

def annihilates (τ : Set (RealSpace N)) (m : Character N) : Prop :=
  ∀ x ∈ τ, extendCharacter N m x = 0

abbrev OrbitLattice (τ : Set (RealSpace N)) := N ⧸ spanLattice τ

def OrbitFamily (A : Model k Δ)
    (i : ∀ τ ∈ Δ, torus k (OrbitLattice τ) ⟶ A.X) : Prop :=
  (∀ x : A.X.left, ∃! t : Δ, x ∈ Set.range (i t.val t.property).left) ∧
  ∀ τ h,
    IsImmersion (i τ h).left ∧
    (∀ σ hs, ∀ x ∈ Set.range (i τ h).left, x ∈ Set.range (A.j σ hs) ↔ τ ⊆ σ) ∧
    (∃ B : Model k (star Δ τ), ∃ c : B.X ⟶ A.X,
      IsClosedImmersion c.left ∧ B.embedding ≫ c = i τ h ∧
      Set.range c.left = closure (Set.range (i τ h).left) ∧
      ∀ σ hs (e : FaceOf τ σ),
        let q := (spanLattice τ).mkQ
        let ρ := realMap q '' σ
        ∃ r : chartRing k σ →ₐ[k] chartRing k ρ,
          Function.Surjective r ∧
          (∀ m : chartMonoid σ,
            (annihilates τ m.val → ∃ n : chartMonoid ρ, n.val.comp q = m.val ∧
              r (AddMonoidAlgebra.single m 1) = AddMonoidAlgebra.single n 1) ∧
            (¬ annihilates τ m.val → r (AddMonoidAlgebra.single m 1) = 0)) ∧
          IsPullback (B.j ρ ⟨σ,hs,e,rfl⟩) (Spec.map (CommRingCat.ofHom r.toRingHom))
            c.left (A.j σ hs)) ∧
    (letI := A.group
     letI := A.action
     ∃ d : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ torus k (OrbitLattice τ),
       (∀ m : Character (OrbitLattice τ), readChar d.left (chi k m) = 1) ∧
       ∀ (Z : SchemeOverRing k) (x : Z ⟶ A.X),
         (∃ y, y ≫ i τ h = x) ↔
         ∃ g : Z ⟶ torus k N,
           lift g (Over.homMk Z.hom (by simp) ≫ d ≫ i τ h) ≫ leftMap _ A.X = x)

end GeoVolumeTwo.Toric

namespace GeoVolumeTwo.ToricOrbitsSpec
open Toric

def faces : Prop :=
  ∀ {N : Type u} [AddCommGroup N], IsLattice N →
  ∀ {σ : Set (RealSpace N)}, IsCone σ →
  ∀ F : Set (Character N), F ⊆ chartMonoid σ → 0 ∈ F →
    (∀ a ∈ chartMonoid σ, ∀ b ∈ chartMonoid σ, a + b ∈ F ↔ a ∈ F ∧ b ∈ F) →
    ∃! τ, FaceOf τ σ ∧ F = {m ∈ chartMonoid σ | annihilates τ m}

def characters : Prop :=
  ∀ {N : Type u} [AddCommGroup N], IsLattice N →
  ∀ {τ : Set (RealSpace N)}, RationalPolyhedral τ →
    (∀ m, annihilates τ m ↔ ∃! n : Character (OrbitLattice τ),
      n.comp (spanLattice τ).mkQ = m) ∧
    ∃ r : Character N →ₗ[ℤ] Character (OrbitLattice τ),
      ∀ n : Character (OrbitLattice τ), r (n.comp (spanLattice τ).mkQ) = n

def strata : Prop :=
  ∀ {k : Type u} [Field k] {N : Type u} [AddCommGroup N]
    {Δ : Set (Set (RealSpace N))} (A : Model k Δ), ∃ i, OrbitFamily A i

def refinement : Prop :=
  ∀ {k : Type u} [Field k] {N : Type u} [AddCommGroup N]
    {Δ Θ : Set (Set (RealSpace N))} (A : Model k Δ) (B : Model k Θ)
    (i j), OrbitFamily A i → OrbitFamily B j → Subdivides Δ Θ →
    ∀ p, Induced A B (RingHom.id k) LinearMap.id p →
    ∀ τ h, ∃ ρ, ∃ hr : ρ ∈ Θ, τ ⊆ ρ ∧ (∀ σ ∈ Θ, τ ⊆ σ → ρ ⊆ σ) ∧
      ∃ f : OrbitLattice τ →ₗ[ℤ] OrbitLattice ρ,
        f.comp (spanLattice τ).mkQ = (spanLattice ρ).mkQ ∧
        (i τ h).left ≫ p = Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k
          (Module.Dual.transpose f).toAddMonoidHom)) ≫ (j ρ hr).left

end GeoVolumeTwo.ToricOrbitsSpec
