import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.RationalSections
import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.ExceptionalPointConormal

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits IsLocalRing GeoVolumeTwo
open GeoVolumeTwo.RationalSections
open Specs.SchemeFoundations.BlowupOfIdeal
open Specs.SchemeFoundations.IntegralSchemeNormalization
open Specs.SchemeFoundations.ExceptionalPointConormal (idealModule IdealSheafCondition)
universe u
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace GeoVolumeTwo.RationalBlowup
variable {X : Scheme.{u}} (I : X.IdealSheafData)
  (h : ∀ n : ℕ, IdealSheafCondition (I ^ n))

/-- The inclusion of consecutive ideal powers. -/
def step (n : ℕ) : idealModule (I ^ (n+1)) (h _) ⟶ idealModule (I ^ n) (h _) := by
  have le (U : X.Opens) : powerSections I U (n+1) ≤ powerSections I U n := by
    intro x hx
    simp only [powerSections, Specs.SchemeFoundations.ClosedSubschemes.idealSections,
      Ideal.mem_iInf, Ideal.mem_comap] at *
    intro V hv
    exact Ideal.pow_le_pow_right (Nat.le_succ n) (hx V hv)
  exact ⟨PresheafOfModules.Submodule.homOfLE (fun U => le U.unop)⟩

/-- Ambient sheaf model of O_E(n), i.e. I^n / I^(n+1), with I=mO_B. -/
abbrev layer (n : ℕ) := cokernel (step I h n)

abbrev reduce (n : ℕ) (a : powerSections I ⊤ n) : Γ(layer I h n,⊤) :=
  (cokernel.π (step I h n)).app ⊤ a

/-- Quotient presentation of global sections. Multiplication is specified
on every pair of representatives by multiplication in the ambient ring. -/
def Graded {A : CommRingCat.{u}} [IsLocalRing A] (p : X ⟶ Spec A) : Prop :=
  let f := ((Scheme.ΓSpecIso A).inv ≫ p.appTop).hom
  (∀ n : ℕ, Subsingleton ((cohomology (X := X) ⊤ 1).obj (layer I h n)) ∧
    Function.Surjective (reduce I h n) ∧
    ∀ a : powerSections I ⊤ n, reduce I h n a = 0 ↔
      ∃ x ∈ maximalIdeal A ^ (n+1), f x = a.val) ∧
  ∀ n m : ℕ, ∃ mul : Γ(layer I h n,⊤) → Γ(layer I h m,⊤) → Γ(layer I h (n+m),⊤),
    ∀ (a : powerSections I ⊤ n) (b : powerSections I ⊤ m) (c : powerSections I ⊤ (n+m)),
      c.val = a.val * b.val → mul (reduce I h n a) (reduce I h m b) = reduce I h (n+m) c

end GeoVolumeTwo.RationalBlowup
open GeoVolumeTwo.RationalBlowup
namespace Specs.GeoVolumeTwo.RationalBlowup

def result : Prop :=
  ∀ (A : CommRingCat.{u}) [IsNoetherianRing A] [IsLocalRing A] [IsDomain A]
    [IsIntegrallyClosed A] [IsAlgClosed (ResidueField A)],
    ringDimension A = 2 → SurfacePresentation (Spec A) →
    NormalModificationVanishing (Spec A) →
    let B := blowup (Spec A) (center A)
    ∃ _ : IsIntegral B.left,
      let ν := fromNormalization B.left
      let I := imageIdeal (center A) B.hom
      IsFinite ν ∧ IsIso ν ∧ Sections (ν ≫ B.hom) ∧
      IsNormalModification B.hom ∧ Sections B.hom ∧
      (∀ i : ℕ, 0 < i → Subsingleton ((cohomology (X := B.left) ⊤ i).obj
        (SheafOfModules.unit.{u} B.left.ringCatSheaf))) ∧
      ∃ h : ∀ n : ℕ, IdealSheafCondition (I ^ n), Graded I h B.hom

end Specs.GeoVolumeTwo.RationalBlowup
