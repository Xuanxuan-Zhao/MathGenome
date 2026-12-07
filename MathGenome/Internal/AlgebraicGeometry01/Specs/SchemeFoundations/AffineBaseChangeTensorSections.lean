import Mathlib.AlgebraicGeometry.Modules.Tilde
import Mathlib.AlgebraicGeometry.Morphisms.Affine

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open Scheme.Modules
open scoped AlgebraicGeometry TensorProduct

universe u

namespace Specs.SchemeFoundations.AffineBaseChangeTensorSections

/-- The map from the base ring to sections on an open of a scheme over its spectrum. -/
noncomputable def baseSection {A : CommRingCat.{u}} {X : Scheme.{u}}
    (f : X ⟶ Spec A) (U : X.Opens) : A ⟶ Γ(X, U) :=
  (Scheme.ΓSpecIso A).inv ≫ f.appLE ⊤ U le_top

def BaseChangeSections : Prop :=
  ∀ {A B : CommRingCat.{u}} {X Y : Scheme.{u}}
    {f : X ⟶ Spec A} {p : Y ⟶ X} {g : Y ⟶ Spec B} {φ : A ⟶ B},
    IsPullback p g f (Spec.map φ) → ∀ [IsAffineHom p]
    {U : X.Opens}, IsAffineOpen U → ∀ (F : X.Modules), F.IsQuasicoherent →
    let _ : Module A Γ(F, U) := Module.compHom Γ(F, U) (baseSection f U).hom
    let _ : Algebra A B := φ.hom.toAlgebra
    ∃ e : Γ((Scheme.Modules.pullback p).obj F, p ⁻¹ᵁ U) ≃+ B ⊗[A] Γ(F, U),
      ∀ (b : B) (x : Γ(F, U)),
        e (baseSection g (p ⁻¹ᵁ U) b •
          (show Γ((Scheme.Modules.pullback p).obj F, p ⁻¹ᵁ U) from
            ((pullbackPushforwardAdjunction p).unit.app F).app U x)) = b ⊗ₜ[A] x

def PullbackUnitCompApp : Prop :=
  ∀ {X Y Z : Scheme.{u}} (p : Y ⟶ X) (q : Z ⟶ Y)
    (F : X.Modules) (U : X.Opens) (x : Γ(F, U)),
    ((pullbackComp q p).hom.app F).app ((q ≫ p) ⁻¹ᵁ U)
      (((pullbackPushforwardAdjunction q).unit.app ((Scheme.Modules.pullback p).obj F)).app (p ⁻¹ᵁ U)
        (((pullbackPushforwardAdjunction p).unit.app F).app U x)) =
      ((pullbackPushforwardAdjunction (q ≫ p)).unit.app F).app U x

end Specs.SchemeFoundations.AffineBaseChangeTensorSections
