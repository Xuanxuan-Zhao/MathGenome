import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.Puncture
import Mathlib.Algebra.Module.Torsion.Basic
import Mathlib.RingTheory.Length

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits IsLocalRing
universe u
noncomputable section

namespace GeoVolumeTwo.CurveBound
variable {A : CommRingCat.{u}} {W : Scheme.{u}}

abbrev D (c : A) := A ⧸ Ideal.span {c}
abbrev B (c : A) := integralClosure (D c) (FractionRing (D c))
abbrev delta (c : A) := B c ⧸ LinearMap.range (Algebra.linearMap (D c) (B c))
abbrev torsion (f : W ⟶ Spec A) (c : A) :=
  Submodule.torsionBy A ((baseCohomology f ⊤ 1).obj
    (SheafOfModules.unit.{u} W.ringCatSheaf)) c

abbrev inclusion (c : A) : Spec (.of (D c)) ⟶ Spec A :=
  Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {c})))
abbrev cut (f : W ⟶ Spec A) (c : A) := pullback f (inclusion c)
abbrev proj (f : W ⟶ Spec A) (c : A) : cut f c ⟶ Spec (.of (D c)) :=
  pullback.snd f (inclusion c)
abbrev punctured [IsLocalRing A] (f : W ⟶ Spec A) (c : A) : (cut f c).Opens :=
  (proj f c ≫ inclusion c) ⁻¹ᵁ
    (⟨{closedPoint A}ᶜ, (isClosed_singleton_closedPoint A).isOpen_compl⟩ : (Spec A).Opens)

abbrev constants (f : W ⟶ Spec A) (c : A) : D c →+* Γ(cut f c, ⊤) :=
  ((Scheme.ΓSpecIso (.of (D c))).inv ≫ (proj f c).appTop).hom

end GeoVolumeTwo.CurveBound

open GeoVolumeTwo GeoVolumeTwo.CurveBound
namespace Specs.GeoVolumeTwo.CurveBound

def normalization : Prop :=
  ∀ (A : CommRingCat.{u}) [IsLocalRing A] [IsDomain A] [IsNoetherianRing A]
    [IsIntegrallyClosed A] [IsAdicComplete (maximalIdeal A) A] [IsAlgClosed (ResidueField A)],
    ringDimension A = 2 → ringChar (ResidueField A) = ringChar A →
    ∀ c : A, c ≠ 0 → ¬ IsUnit c → IsReduced (D c) →
      Module.Finite (D c) (B c) ∧ IsFiniteLength A (delta c)

def model : Prop :=
  ∀ (A : CommRingCat.{u}) [IsLocalRing A] [IsDomain A] [IsNoetherianRing A]
    [IsIntegrallyClosed A] [IsAdicComplete (maximalIdeal A) A] [IsAlgClosed (ResidueField A)],
    ringDimension A = 2 → ringChar (ResidueField A) = ringChar A →
    ∀ c : A, c ≠ 0 → ¬ IsUnit c → IsReduced (D c) →
    ∀ {W : Scheme.{u}} (f : W ⟶ Spec A), IsNormalModification f →
    let j := (punctured f c).ι
    letI := (constants f c).toAlgebra
    letI := ((constants f c).comp (algebraMap A (D c))).toAlgebra
    letI : IsScalarTower A (D c) Γ(cut f c, ⊤) := IsScalarTower.of_algebraMap_eq' rfl
    IsFinite (j.imageι ≫ proj f c) ∧
    Function.Injective j.imageι.appTop.hom ∧
    Function.Injective (constants f c) ∧
    Nonempty (torsion f c ≃ₗ[A]
      (Γ(cut f c, ⊤) ⧸ LinearMap.range (Algebra.linearMap (D c) Γ(cut f c, ⊤)))) ∧
    ∃ e : torsion f c →ₗ[A] delta c, Function.Injective e

end Specs.GeoVolumeTwo.CurveBound
