import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.DOP01
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.Module.FinitePresentation

noncomputable section
open AlgebraicGeometry
namespace GeoVolumeTwo.DopDelta
open Differential DOP01 Specs.GeoVolumeTwo.DopParts

def vacuum (n : ℕ) : Delta n := (deltaIdeal n).mkQ 1

/-- Standard grading in derivative variables. In degree t the surviving
coefficients are exactly those of weight t. -/
def bounded {n : ℕ} (t : ℤ) (p : Poly n) : Prop :=
  ∀ a : Fin n →₀ ℕ, t < (∑ i, (a i : ℤ)) → p.coeff a = 0

def structureStep {X : Space} (U : X.left.Opens) (t : ℤ) :
    Submodule Γ(X.left,U) Γ(X.left,U) := if t < 0 then ⊥ else ⊤

end GeoVolumeTwo.DopDelta

namespace Specs.GeoVolumeTwo.DopDelta
open _root_.GeoVolumeTwo.Differential _root_.GeoVolumeTwo.DOP01
open _root_.GeoVolumeTwo.DopDelta Specs.GeoVolumeTwo.DopParts

/-- On all opens use representatives for the graded pieces. On an affine
coordinate cover the resulting augmentation module is cyclic over a
Noetherian polynomial symbol algebra. -/
def structureGraded : Prop :=
  ∀ (X : Space), SmoothVariety X →
    (∀ x : X.left, ∃ U, x ∈ U ∧ ∃ n, ∃ (D : Fin n → Op X U),
      gradedFrame D ∧ IsNoetherianRing (MvPolynomial (Fin n) Γ(X.left,U))) ∧
    ∀ U : X.left.Opens,
      Monotone (structureStep U) ∧ structureStep U 0 = ⊤ ∧
      (∀ t : ℤ, t < 0 → structureStep U t = ⊥) ∧
      (∀ t : ℤ, t ≠ 0 → structureStep U t = structureStep U (t-1)) ∧
      (∀ t s, s ∈ structureStep U t ↔ ∃ P : Op X U, orderLE t P ∧
        P ⟨U,show U ≤ U from le_rfl⟩ 1 = s) ∧
      (∀ f s : Γ(X.left,U), mult f ⟨U,show U ≤ U from le_rfl⟩ s = f*s) ∧
      ∀ i j (P : Op X U), orderLE i P → ∀ s ∈ structureStep U j,
        P ⟨U,show U ≤ U from le_rfl⟩ s ∈ structureStep U (i+j) ∧
        (0 < i → P ⟨U,show U ≤ U from le_rfl⟩ s ∈ structureStep U (i+j-1))

/-- The filtered linear equivalence identifies every successive quotient
with the corresponding homogeneous polynomials. The last two laws give
the actions of x (zero on classes) and ξ (ordinary multiplication). -/
def deltaGraded : Prop :=
  ∀ n : ℕ, Module.FinitePresentation (Weyl n) (Delta n) ∧
    (∀ r : ℕ, ∀ f : (Fin r → Weyl n) →ₗ[Weyl n] Delta n, (LinearMap.ker f).FG) ∧
    ∃ e : Delta n ≃ₗ[ℂ] Poly n, ∃ F : ℤ → Submodule ℂ (Delta n),
      e (vacuum n) = 1 ∧
      (∀ a : Fin n → ℕ, e (powerWord deriv a • vacuum n) =
        ∏ i, MvPolynomial.X i ^ a i) ∧
      WeylGood n .order (Delta n) F ∧
      (∀ t s, s ∈ F t ↔ bounded t (e s)) ∧
      (∀ t s, s ∈ F t ↔ ∃ P ∈ weylStep n .order t, P • vacuum n = s) ∧
      (∀ (i : Fin n) s, e (coord i • s) = -MvPolynomial.pderiv i (e s)) ∧
      (∀ (i : Fin n) t, ∀ s ∈ F t, coord i • s ∈ F (t-1)) ∧
      ∀ (i : Fin n) s, e (deriv i • s) = MvPolynomial.X i * e s


/-- The local augmentation presentation of gr O. In a tangent frame
the symbol action factors through constant coefficient. For any finite
tuple in O all polynomial relations are finitely generated, including
for tuples which do not generate O. -/
def structureCoherence : Prop :=
  ∀ (X : Space), SmoothVariety X → ∀ U : X.left.Opens,
    (∀ P : Op X U, orderLE 0 P → P = mult (P ⟨U,show U ≤ U from le_rfl⟩ 1)) ∧
    (∀ V (h : V ≤ U) t s, s ∈ structureStep U t →
      X.left.presheaf.map (CategoryTheory.homOfLE h).op s ∈ structureStep V t) ∧
    ∀ n g, chart X U n g →
      (∃ D, partialFrame g D ∧ gradedFrame D) ∧
      Function.Surjective (MvPolynomial.constantCoeff :
        MvPolynomial (Fin n) Γ(X.left,U) →+* Γ(X.left,U)) ∧
      (∀ i : Fin n, (MvPolynomial.X i : MvPolynomial (Fin n) Γ(X.left,U)).constantCoeff = 0) ∧
      ∀ r : ℕ, ∀ v : Fin r → Γ(X.left,U),
        ∃ K : Submodule (MvPolynomial (Fin n) Γ(X.left,U))
          (Fin r → MvPolynomial (Fin n) Γ(X.left,U)),
          K.FG ∧ ∀ a, a ∈ K ↔ ∑ i, (a i).constantCoeff * v i = 0

end Specs.GeoVolumeTwo.DopDelta
