import Mathlib.RingTheory.RingHom.Etale
import Mathlib.RingTheory.Smooth.Locus
import Mathlib.RingTheory.Ideal.Cotangent
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Data.Finsupp.Weight

noncomputable section
open MvPolynomial
universe u
namespace GeoVolumeTwo.SignQuotient
variable (k : Type u) [Field k]
abbrev P := MvPolynomial (Fin 3) k
def sign : P k →ₐ[k] P k := aeval fun i => -X i
def invRing : Subalgebra k (P k) := (sign k).equalizer (.id _ _)
def origin : Ideal (invRing k) :=
  RingHom.ker (constantCoeff.comp (invRing k).val.toRingHom)
def quad (i j : Fin 3) : invRing k :=
  ⟨X i * X j, show sign k _ = X i * X j by simp [sign]⟩
abbrev sq (i : Fin 3) := quad k i i
def chartMap (i : Fin 3) : Localization.Away (sq k i) →+* Localization.Away (sq k i).val :=
  Localization.awayMap (invRing k).val.toRingHom (sq k i)

def SquareRootChart (i : Fin 3) : Prop :=
  let f := chartMap k i
  let x := algebraMap (P k) (Localization.Away (sq k i).val) (X i)
  RingHom.Etale (R := Localization.Away (sq k i)) (S := Localization.Away (sq k i).val) f ∧ x ^ 2 = f (algebraMap _ _ (sq k i)) ∧
    ∀ y, ∃! c : Localization.Away (sq k i) × Localization.Away (sq k i),
      y = f c.1 + f c.2 * x
end GeoVolumeTwo.SignQuotient

namespace Specs.GeoVolumeTwo.SignQuotient
open _root_.GeoVolumeTwo.SignQuotient

def invariants : Prop :=
  ∀ (k : Type u) [Field k] [IsAlgClosed k] [CharZero k] (p : P k),
    p ∈ invRing k ↔ ∀ d ∈ p.support, Even (Finsupp.degree d)

def finiteNormal : Prop :=
  ∀ (k : Type u) [Field k] [IsAlgClosed k] [CharZero k],
    IsIntegrallyClosed (invRing k) ∧ Module.Finite (invRing k) (P k) ∧
    Algebra.FiniteType k (invRing k)

def charts : Prop :=
  ∀ (k : Type u) [Field k] [IsAlgClosed k] [CharZero k],
    (∀ i, SquareRootChart k i) ∧
    ∀ p : PrimeSpectrum (invRing k), p.asIdeal ≠ origin k ↔ ∃ i, sq k i ∉ p.asIdeal

def singularity : Prop :=
  ∀ (k : Type u) [Field k] [IsAlgClosed k] [CharZero k],
    (origin k).IsMaximal ∧ Module.finrank k (origin k).Cotangent = 6 ∧
    ∀ p : PrimeSpectrum (invRing k), Algebra.IsSmoothAt k p.asIdeal ↔ p.asIdeal ≠ origin k
end Specs.GeoVolumeTwo.SignQuotient
