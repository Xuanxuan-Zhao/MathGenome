import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.GitClosed
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.GitOrbits

open LinearAlgebraicGroups RepTheorySurvey.Invariants.Specs PrimeSpectrum
open GeoVolumeTwo.GitClosed AlgebraicGeometry CategoryTheory
open scoped TensorProduct
universe u
noncomputable section
namespace GeoVolumeTwo.GIT02
variable {k : Type u} [Field k] {H : HopfAlgebraCategory k}
  {A : Type u} [CommRing A] [Algebra k A] (ρ : RationalAlgebraAction H A)
  {K : Type u} [Field K] [Algebra k K]

/-- The image of G_K in X_K by translation of x, with all scheme points. -/
def orbitHom (x : A →ₐ[k] K) : K ⊗[k] A →ₐ[K] K ⊗[k] H :=
  Algebra.TensorProduct.lift (Algebra.ofId K _)
    ((Algebra.TensorProduct.map x (AlgHom.id k H)).comp ρ.coaction)
    (fun _ _ => Commute.all _ _)

def orbit (x : A →ₐ[k] K) := Set.range (comap (orbitHom ρ x).toRingHom)

/-- The fiber over y is closed in X_K since y is K-rational on Y_K. -/
def closedOrbit (y : B ρ →ₐ[k] K) : Prop :=
  ∃! Z : Set (PrimeSpectrum (K ⊗[k] A)),
    IsClosed Z ∧ (∃ x : A →ₐ[k] K, x.comp (B ρ).val = y ∧ orbit ρ x = Z)

/-- Descent of an invariant scheme morphism, with both triangles over k. -/
def categorical : Prop :=
  ∀ (Z : SchemeOverRing k) [LocallyOfFiniteType Z.hom] [QuasiCompact Z.hom]
    (q : Spec (.of A) ⟶ Z.left),
    q ≫ Z.hom = Spec.map (CommRingCat.ofHom (algebraMap k A)) →
    Spec.map (CommRingCat.ofHom ρ.coaction.toRingHom) ≫ q =
      Spec.map (CommRingCat.ofHom (proj (k := k) (H := H) (A := A)).toRingHom) ≫ q →
    ∃! f : Spec (.of (B ρ)) ⟶ Z.left,
      f ≫ Z.hom = Spec.map (CommRingCat.ofHom (algebraMap k (B ρ))) ∧
      Spec.map (CommRingCat.ofHom (B ρ).val.toRingHom) ≫ f = q
end GeoVolumeTwo.GIT02

namespace Specs.GeoVolumeTwo.GIT02
open _root_.GeoVolumeTwo.GIT02
def affineGoodQuotient : Prop :=
  ∀ {k : Type u} [Field k] [IsAlgClosed k] {H : HopfAlgebraCategory k}
    [Algebra.Smooth k H] {A : Type u} [CommRing A] [Algebra k A]
    [Algebra.FiniteType k A] (ρ : RationalAlgebraAction H A),
    rationalLinearlyReductive H →
    Function.Surjective (quotientMap ρ) ∧
    (∀ U : TopologicalSpace.Opens (PrimeSpectrum (B ρ)),
      descent U (actionOver ρ) (projectionOver ρ)) ∧
    (∀ Z, IsClosed Z → stableSet ρ Z → IsClosed (quotientMap ρ '' Z) ∧
      ∀ W, IsClosed W → stableSet ρ W → Disjoint Z W →
        Disjoint (quotientMap ρ '' Z) (quotientMap ρ '' W)) ∧
    (∀ {K : Type u} [Field K] [Algebra k K] [IsAlgClosed K] (y : B ρ →ₐ[k] K),
      closedOrbit ρ y) ∧ categorical ρ
end Specs.GeoVolumeTwo.GIT02
