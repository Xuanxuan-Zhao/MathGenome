import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.Fans
import Mathlib.Algebra.MonoidAlgebra.Basic

noncomputable section
namespace GeoVolumeTwo.Toric
universe u v
variable (k : Type u) [Field k]

/-- Applies in particular to M = Character N for any lattice N. -/
abbrev Laurent (M : Type v) [AddCommGroup M] := AddMonoidAlgebra k M

variable {M : Type v} [AddCommGroup M]

def chi (m : M) : Laurent k M := AddMonoidAlgebra.single m 1

abbrev MonoidRing (S : AddSubmonoid M) := AddMonoidAlgebra k S

def inclusion (S : AddSubmonoid M) : MonoidRing k S →ₐ[k] Laurent k M :=
  AddMonoidAlgebra.mapDomainAlgHom k k S.subtype

abbrev Exponents (n : ℕ) := Fin n → ℤ

abbrev CoordLaurent (n : ℕ) := Laurent k (Exponents n)

variable {n : ℕ} {K : Type v} [Field K]

/-- Take integral powers in the group of units before coercing to the field. -/
def monomialValue (x : Fin n → Kˣ) : Multiplicative (Exponents n) →* K where
  toFun m := ∏ i, ((x i ^ m.toAdd i : Kˣ) : K)
  map_one' := by simp
  map_mul' a b := by simp [zpow_add, Finset.prod_mul_distrib]

/-- The algebra structure supplies the coefficient embedding into K. -/
def evalOver [Algebra k K] (x : Fin n → Kˣ) : CoordLaurent k n →ₐ[k] K :=
  AddMonoidAlgebra.lift k K (Exponents n) (monomialValue x)

def eval (x : Fin n → kˣ) : CoordLaurent k n →ₐ[k] k := evalOver k x

end GeoVolumeTwo.Toric

namespace GeoVolumeTwo.CharacterTypes
universe u v
def Laurent := type_of% (@GeoVolumeTwo.Toric.Laurent.{u, v})
def chi := type_of% (@GeoVolumeTwo.Toric.chi.{u, v})
def MonoidRing := type_of% (@GeoVolumeTwo.Toric.MonoidRing.{u, v})
def inclusion := type_of% (@GeoVolumeTwo.Toric.inclusion.{u, v})
def Exponents := type_of% (@GeoVolumeTwo.Toric.Exponents)
def CoordLaurent := type_of% (@GeoVolumeTwo.Toric.CoordLaurent.{u})
def monomialValue := type_of% (@GeoVolumeTwo.Toric.monomialValue.{v})
def evalOver := type_of% (@GeoVolumeTwo.Toric.evalOver.{u, v})
def eval := type_of% (@GeoVolumeTwo.Toric.eval.{u})
end GeoVolumeTwo.CharacterTypes
