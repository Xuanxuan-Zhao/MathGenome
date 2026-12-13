import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.SURA11
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.Regrings
import Mathlib.RingTheory.Length
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.MvPowerSeries.Trunc

open AlgebraicGeometry CategoryTheory IsLocalRing GeoVolumeTwo GeoVolumeTwo.ExceptionalDual
open AdvCommAlg.Gorenstein.Specs
universe u
noncomputable section
namespace GeoVolumeTwo.DoubleEquation

variable (A : CommRingCat.{u}) [IsLocalRing A]
abbrev Hat := AdicCompletion (maximalIdeal A) A
abbrev Poly := MvPolynomial (Fin 3) (ResidueField A)
abbrev Series := MvPowerSeries (Fin 3) (ResidueField A)

def Hyp [IsNoetherianRing A] : Prop :=
  IsDomain A ∧ IsIntegrallyClosed A ∧ IsAlgClosed (ResidueField A) ∧
  ringDimension A = 2 ∧ ¬ IsRegularLocalRing A ∧ SurfacePresentation (Spec A) ∧
  NormalModificationVanishing (Spec A) ∧ LocalGorensteinValue A ∧
  (letI := P103.Ch07.CompletedNoetherian.completed_noetherian A (maximalIdeal A)
   AdvCommAlg.Normality.IsNormal (Hat A))

def Successors : Prop :=
  ∀ z : (B A).left, (B A).hom z = closedPoint A → IsClosed ({z} : Set (B A).left) →
    let R := (B A).left.presheaf.stalk z
    ¬ IsRegularLocalRing R → ∃ _ : IsNoetherianRing R, Hyp R

def DegreeTwo : Prop :=
  let p := (E A).hom
  let O := SheafOfModules.unit.{u} (E A).left.ringCatSheaf
  ∃ (hl : HasFiniteCohomology p (L A)) (ho : HasFiniteCohomology p O),
    eulerCharacteristic p (L A) hl - eulerCharacteristic p O ho = 2

/-- Length equals residue field dimension on modules killed by m. -/
def Hilbert : Prop :=
  ∀ n : ℕ, Module.length A
    ((maximalIdeal A ^ n : Ideal A) ⧸
      Submodule.comap (maximalIdeal A ^ n : Ideal A).subtype (maximalIdeal A ^ (n+1) : Ideal A))
      = 2 * n + 1

/-- Homogeneous evaluation modulo the next power, using completion to lift
coefficients. Each evaluated class has a representative in A and conversely.
The kernel in each degree consists exactly of the multiples of Q. -/
def Graded (F : Series A →+* Hat A) (Q : Poly A) : Prop :=
  let j := algebraMap A (Hat A)
  let J := (maximalIdeal A).map j
  ∀ n : ℕ,
    (∀ P : Poly A, P.IsHomogeneous n →
      (∃ a ∈ maximalIdeal A ^ n, F P - j a ∈ J ^ (n+1)) ∧
      (F P ∈ J ^ (n+1) ↔ P = 0 ∨ (2 ≤ n ∧ ∃ R : Poly A, R.IsHomogeneous (n-2) ∧ P = Q * R))) ∧
    (∀ a ∈ maximalIdeal A ^ n, ∃ P : Poly A, P.IsHomogeneous n ∧ F P - j a ∈ J ^ (n+1)) ∧
    (J ^ (n+1)).comap j = maximalIdeal A ^ (n+1)

def Equation : Prop :=
  ∃ (x : Fin 3 → A) (Q : Poly A) (F : Series A →+* Hat A) (f : Series A),
    Ideal.span (Set.range x) = maximalIdeal A ∧ Q.IsHomogeneous 2 ∧ Q ≠ 0 ∧
    Function.Surjective F ∧
    (∀ a : A, F (MvPowerSeries.C (residue A a)) - algebraMap A (Hat A) a ∈
      (maximalIdeal A).map (algebraMap A (Hat A))) ∧
    (∀ i, F (MvPowerSeries.X i) = algebraMap A (Hat A) (x i)) ∧
    Graded A F Q ∧ RingHom.ker F = Ideal.span {f} ∧
    f - (Q : Series A) ∈ maximalIdeal (Series A) ^ 3

end GeoVolumeTwo.DoubleEquation
open GeoVolumeTwo.DoubleEquation
namespace Specs.GeoVolumeTwo.DoubleEquation

def result : Prop :=
  ∀ (A : CommRingCat.{u}) [IsLocalRing A] [IsNoetherianRing A],
    Hyp A → Successors A ∧ DegreeTwo A ∧ Hilbert A ∧ Equation A

end Specs.GeoVolumeTwo.DoubleEquation
