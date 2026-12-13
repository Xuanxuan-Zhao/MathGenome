import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.CohBase
import Mathlib.AlgebraicGeometry.Noetherian

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits GeoVolumeTwo
universe u
noncomputable section
namespace Specs.GeoVolumeTwo.EtaAffineTests

def neighbourhood : Prop :=
  ∀ {S : Scheme.{u}} [AlgebraicGeometry.IsNoetherian S] (s : S),
    ∃ (A : CommRingCat.{u}) (_ : IsNoetherianRing A) (g : Spec A ⟶ S)
      (_ : IsOpenImmersion g) (z : PrimeSpectrum A), g z = s ∧
      ∀ c : A, c ∉ z.asIdeal →
        ∃ W : S.affineOpens, s ∈ W.1 ∧
          ∃ φ : A ⟶ Γ(W.1.toScheme, ⊤), IsUnit (φ c) ∧
            W.1.ι = W.1.toScheme.toSpecΓ ≫ Spec.map φ ≫ g

def testSquares : Prop :=
  ∀ {S U : Scheme.{u}} {A : CommRingCat.{u}} (X : Over S)
    (g : Spec A ⟶ S) [IsOpenImmersion g] (i : U ⟶ S) (φ : A ⟶ Γ(U, ⊤)),
    i = U.toSpecΓ ≫ Spec.map φ ≫ g →
    let r := fun T : Over U => projection X (T.hom ≫ i)
    let l := fun T : Over U => structureMap X (T.hom ≫ i)
    let d := fun T : Over U => l T ≫ T.left.toSpecΓ
    ∃ q : ∀ T : Over U, ((baseChange (T.hom ≫ i)).obj X).left ⟶ ((baseChange g).obj X).left,
      (∀ T : Over U, q T ≫ projection X g = r T ∧
        (IsAffine T.left → IsPullback (q T) (d T) (structureMap X g)
          (Spec.map (φ ≫ T.hom.appTop))) ∧
        (Scheme.ΓSpecIso Γ(T.left, ⊤)).inv ≫ (d T).appTop = (l T).appTop) ∧
      ∀ {T' T : Over U} (f : T' ⟶ T)
        (h : ((baseChange (T'.hom ≫ i)).obj X).left ⟶ ((baseChange (T.hom ≫ i)).obj X).left),
        h ≫ r T = r T' → h ≫ l T = l T' ≫ f.left →
          h ≫ q T = q T' ∧ h ≫ d T = d T' ≫ Spec.map f.left.appTop

end Specs.GeoVolumeTwo.EtaAffineTests
