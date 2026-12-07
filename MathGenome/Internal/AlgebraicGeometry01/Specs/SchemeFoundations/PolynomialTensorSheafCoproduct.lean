import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.AffineModuleOperations
import Mathlib.LinearAlgebra.TensorProduct.Basic

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry TensorProduct

universe u

namespace Specs.SchemeFoundations.PolynomialTensorSheafCoproduct

open AffineModuleOperations (sectionsOn)

/-- Sections on an affine open carry a coproduct of quasi-coherent modules
to the coproduct of their modules of sections, with the given injections. -/
def affineCoproductSections : Prop :=
  ∀ {X : Scheme.{u}} {J : Type} {U : X.Opens} (_hU : IsAffineOpen U)
    {M : J → X.Modules} {N : X.Modules}
    (ι : ∀ j, M j ⟶ N) (_hι : IsColimit (Cofan.mk N ι)),
    (∀ j, (M j).IsQuasicoherent) →
    Nonempty (IsColimit
      (Cofan.mk ((sectionsOn X U).obj N) (fun j => (sectionsOn X U).map (ι j))))

/-- A sheaf with sections identified with the polynomial tensor product on each
affine open is a coproduct of copies of the quasi-coherent sheaf, provided the
given maps identify each copy with the corresponding monomial. -/
def polynomialCoproductOfAffineSections : Prop :=
  ∀ {A : CommRingCat.{u}} {X : Scheme.{u}} (f : X ⟶ Spec A)
    (F N : X.Modules) (d : ℕ → (F ⟶ N)), F.IsQuasicoherent →
    (∀ (U : X.Opens), IsAffineOpen U →
      let M := (sectionsOn X U).obj F
      let : Module A M :=
        Module.compHom M ((Scheme.ΓSpecIso A).inv ≫ f.appLE ⊤ U le_top).hom
      ∃ e : Γ(N, U) ≃+ Polynomial A ⊗[A] M,
        ∀ (m : ℕ) (x : M), e ((d m).app U x) = Polynomial.monomial m 1 ⊗ₜ[A] x) →
    Nonempty (IsColimit (Cofan.mk N d))

end Specs.SchemeFoundations.PolynomialTensorSheafCoproduct
