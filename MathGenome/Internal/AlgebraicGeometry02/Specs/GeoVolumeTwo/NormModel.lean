import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.Blowup
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.ModelDimension
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.SURA05
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.RingTheory.Norm.Transitivity

open AlgebraicGeometry CategoryTheory MvPolynomial
open Specs.SchemeFoundations.RelativeProjectiveSpace
open Specs.SchemeFoundations.BlowupOfIdeal (chartAlgebra)
universe u
noncomputable section
namespace GeoVolumeTwo.NormModel

/-- Read homogeneous coordinates in a frame on one of the standard opens.
Applies to the composite Spec L → Y_K → Pⁿ_K for any chosen embedding. -/
def Represents {K L : Type u} [Field K] [Field L] {n : ℕ}
    (D : StandardCharts (Spec (CommRingCat.of K)) n)
    (f : Spec (CommRingCat.of L) ⟶ (projectiveSpace (Spec (CommRingCat.of K)) n).left)
    (a : Fin (n+1) → L) : Prop :=
  ∃ i, ∃ h : ⊤ ≤ f ⁻¹ᵁ D.opens i, a i ≠ 0 ∧ ∀ j,
    (Scheme.ΓSpecIso (CommRingCat.of L)).hom (f.appLE _ ⊤ h (D.coord i j)) = a j / a i

def linear {n : ℕ} {L : Type u} [Field L] (a : Fin (n+1) → L) :=
  ∑ i, C (a i) * X i

def product (K : Type u) [Field K] {L : Type u} [Field L] [Algebra K L]
    [FiniteDimensional K L] {n : ℕ} (a : Fin (n+1) → L) :=
  ∏ σ : L →ₐ[K] SeparableClosure K, MvPolynomial.map σ.toRingHom (linear a)

abbrev Index (n r : ℕ) := {d : Fin (n+1) →₀ ℕ // d.degree = r}

variable {R K : Type u} [CommRing R] [Field K] [Algebra R K] {ι : Type}
def Clears (a : ι → K) (c : ι → R) : Prop :=
  ∃ s : K, s ≠ 0 ∧ ∀ i, algebraMap R K (c i) = s * a i

/-- The reduced closure on D₊(Zᵢ) for aᵢ ≠ 0, in coordinates Zⱼ/Zᵢ.
The redundant coordinate Zᵢ/Zᵢ has image one. -/
def imageChart (R : Type u) [CommRing R] [Algebra R K] (a : ι → K) (i : ι) :=
  (aeval (R := R) fun j => a j / a i).range

/-- Comparison on the entire standard cover, in the common fraction field.
For a zero coordinate the point lies in the closed hyperplane Zᵢ = 0,
and the corresponding Rees chart is the zero ring. -/
def ChartComparison (a : ι → K) (c : ι → R) : Prop :=
  let I := Ideal.span (Set.range c)
  ∀ i, (a i = 0 ↔ c i = 0) ∧
    (a i = 0 → Subsingleton (chartAlgebra I (c i))) ∧
    (a i ≠ 0 →
      ∃ e : chartAlgebra I (c i) ≃ₐ[R] imageChart R a i,
        ∀ b : I, ∀ x : chartAlgebra I (c i),
          x.val = IsLocalization.mk' (Localization.Away (c i)) b.val
            ⟨c i, Submonoid.mem_powers _⟩ →
          (e x).val = algebraMap R K b.val / algebraMap R K (c i))

end GeoVolumeTwo.NormModel

namespace Specs.GeoVolumeTwo.NormModel
open _root_.GeoVolumeTwo.NormModel

def coordinates : Prop :=
  ∀ (K L : Type u) [Field K] [Field L] (n : ℕ)
    (f : Spec (CommRingCat.of L) ⟶ (projectiveSpace (Spec (CommRingCat.of K)) n).left)
    [IsClosedImmersion f],
    (∃ D : StandardCharts (Spec (CommRingCat.of K)) n, ∃ a, Represents D f a ∧ a ≠ 0) ∧
    ∀ x, Function.Bijective (f.residueFieldMap x)

def norm : Prop :=
  ∀ (K L : Type u) [Field K] [Field L] [Algebra K L] [FiniteDimensional K L]
    [Algebra.IsSeparable K L] (n : ℕ) (a : Fin (n+1) → L), a ≠ 0 →
    ∃ F : MvPolynomial (Fin (n+1)) K,
      F ≠ 0 ∧ F.IsHomogeneous (Module.finrank K L) ∧
      MvPolynomial.map (algebraMap K (SeparableClosure K)) F = product K a ∧
      linear a ∣ MvPolynomial.map (algebraMap K L) F ∧
      ∀ t : L, t ≠ 0 → ∃ s : K, s ≠ 0 ∧
        MvPolynomial.map (algebraMap K (SeparableClosure K)) (C s * F) = product K (t • a)

/-- Affine presentation of the blowup and its finite normalization.
The normalization rings are taken inside the same K on every nonempty chart. -/
def model : Prop :=
  ∀ (k : Type u) [Field k] [IsAlgClosed k],
    let R := MvPowerSeries (Fin 2) k
    ∀ (K : Type u) [Field K] [Algebra R K] [IsFractionRing R K]
      (n r : ℕ) (F : MvPolynomial (Fin (n+1)) K), F ≠ 0 → F.IsHomogeneous r →
      let a := fun d : Index n r => F.coeff d.val
      a ≠ 0 ∧ (∃ c : Index n r → R, Clears a c) ∧
      (∀ c : Index n r → R, Clears a c → ChartComparison a c) ∧
      ∀ i, a i ≠ 0 →
        let A := imageChart R a i
        IsFractionRing A K ∧ ringKrullDim A ≤ 2 ∧ Module.Finite A (integralClosure A K)

end Specs.GeoVolumeTwo.NormModel

namespace GeoVolumeTwo.NormModel

def center {R : Type u} [CommRing R] {ι : Type} (c : ι → R) :
    (Spec (CommRingCat.of R)).IdealSheafData :=
  Scheme.IdealSheafData.equivOfIsAffine.symm
    (Ideal.span (Set.range fun i => (Scheme.ΓSpecIso (CommRingCat.of R)).inv (c i)))

/-- The homogeneous ideal of the point over the generic field, contracted
to the base. The auxiliary variable separates the degrees. -/
def pointIdeal (R : Type u) [CommRing R] {K : Type u} [Field K] [Algebra R K]
    {ι : Type} (a : ι → K) : Ideal (MvPolynomial ι R) :=
  RingHom.ker (aeval (R := R) (fun i => Polynomial.C (a i) * Polynomial.X)).toRingHom

end GeoVolumeTwo.NormModel

namespace Specs.GeoVolumeTwo.NormModel
open _root_.GeoVolumeTwo.NormModel
open Specs.SchemeFoundations.BlowupOfIdeal (blowup)

/-- Homogeneous coordinate presentation of the reduced closure as the
Rees algebra, with each named variable in degree one. -/
def presentation : Prop :=
  ∀ (R K : Type u) [CommRing R] [Field K] [Algebra R K] [IsFractionRing R K]
    (ι : Type) (a : ι → K) (c : ι → R), Clears a c →
    let I := Ideal.span (Set.range c)
    ∃ f : MvPolynomial ι R →ₐ[R] reesAlgebra I,
      Function.Surjective f ∧ (∀ i, (f (X i)).val = Polynomial.monomial 1 (c i)) ∧
      RingHom.ker f.toRingHom = pointIdeal R a ∧ (pointIdeal R a).IsPrime

def finiteNormalization : Prop :=
  ∀ (k : Type u) [Field k] [IsAlgClosed k] (ι : Type)
    (c : ι → MvPowerSeries (Fin 2) k), c ≠ 0 →
    let B := blowup _ (center c)
    ∃ _h : IsIntegral B.left, IsProper B.hom ∧ _root_.GeoVolumeTwo.schemeDimension B.left ≤ 2 ∧
      IsFinite (_root_.GeoVolumeTwo.extensionPoint B.left B.left.functionField).fromNormalization

end Specs.GeoVolumeTwo.NormModel
