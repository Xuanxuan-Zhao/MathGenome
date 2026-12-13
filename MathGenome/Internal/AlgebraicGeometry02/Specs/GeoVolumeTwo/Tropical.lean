import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.Characters
import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.Algebra.Order.GroupWithZero.Canonical

noncomputable section
namespace GeoVolumeTwo.Trop
open Toric
open scoped Classical
universe u
abbrev RealVal (K : Type u) [Field K] := Valuation K (WithZero (Multiplicative ℝ))

variable {K : Type u} [Field K] (v : RealVal K) {n : ℕ}

/-- Mathlib stores exp(-ν) in the ordered multiplicative copy of ℝ with zero. -/
def nu (x : K) : WithTop ℝ := if x = 0 then ⊤ else ↑(-WithZero.log (v x))

def unitValue (x : Kˣ) : ℝ := -WithZero.log (v x)

def valueGroup : Set ℝ := Set.range (unitValue v)

abbrev integers := v.valuationSubring
abbrev residueField := IsLocalRing.ResidueField (integers v)

def vector (x : Fin n → Kˣ) : Fin n → ℝ := fun i => unitValue v (x i)

def pairing (w : Fin n → ℝ) (m : Exponents n) : ℝ := ∑ i, w i * m i

def weight (f : CoordLaurent K n) (w : Fin n → ℝ) (m : Exponents n) : WithTop ℝ :=
  nu v (f.coeff m) + ↑(pairing w m)

def active (f : CoordLaurent K n) (w : Fin n → ℝ) : Set (Exponents n) :=
  {m | m ∈ f.coeff.support ∧ ∀ j ∈ f.coeff.support, weight v f w m ≤ weight v f w j}

def tieLocus (f : CoordLaurent K n) : Set (Fin n → ℝ) :=
  {w | (active v f w).Nontrivial}

variable {A : Type u} [CommRing A]

def twist (x : Fin n → Aˣ) : Multiplicative (Exponents n) →* AddMonoidAlgebra A (Exponents n) where
  toFun m := AddMonoidAlgebra.single m.toAdd (∏ i, ((x i ^ m.toAdd i : Aˣ) : A))
  map_one' := by simp [AddMonoidAlgebra.one_def]
  map_mul' a b := by simp [zpow_add, Finset.prod_mul_distrib]

def rescale (x : Fin n → Aˣ) : AddMonoidAlgebra A (Exponents n) →+*
    AddMonoidAlgebra A (Exponents n) :=
  (AddMonoidAlgebra.lift A _ _ (twist x)).toRingHom

abbrev integralLaurent (d : ℕ) := AddMonoidAlgebra (integers v) (Exponents d)

def extend : integralLaurent v n →+* CoordLaurent K n :=
  AddMonoidAlgebra.mapRingHom _ (integers v).subtype

def reduce : integralLaurent v n →+* CoordLaurent (residueField v) n :=
  AddMonoidAlgebra.mapRingHom _ (IsLocalRing.residue (integers v))

/-- Maximal multiplicative value is least additive valuation. -/
def leastCoeff (f : CoordLaurent K n) (m : Exponents n) : Prop :=
  f.coeff m ≠ 0 ∧ ∀ j, v (f.coeff j) ≤ v (f.coeff m)

def normalize (f : CoordLaurent K n) (m : Exponents n) (h : leastCoeff v f m) :
    integralLaurent v n :=
  ∑ j ∈ f.coeff.support, AddMonoidAlgebra.single j
    (⟨f.coeff j / f.coeff m, by
      rw [Valuation.mem_valuationSubring_iff, map_div₀, div_le_one₀]
      · exact h.2 j
      · exact pos_of_ne_zero (by simpa using h.1)⟩ : integers v)

def initialForm (x : Fin n → Kˣ) (f : CoordLaurent K n) (m : Exponents n)
    (h : leastCoeff v (rescale x f) m) : CoordLaurent (residueField v) n :=
  reduce v (normalize v (rescale x f) m h)

/-- The integral-intersection description of TRO04, including the zero reduction.
The weight is vector v x. -/
def reductions (x : Fin n → Kˣ) (I : Ideal (CoordLaurent K n)) :
    Set (CoordLaurent (residueField v) n) :=
  {g | ∃ p : integralLaurent v n, reduce v p = g ∧ ∃ f ∈ I, extend v p = rescale x f}

def initialIdeal (x : Fin n → Kˣ) (I : Ideal (CoordLaurent K n)) :
    Ideal (CoordLaurent (residueField v) n) := Ideal.span (reductions v x I)

def residuePoint (a : Fin n → (integers v)ˣ) : Fin n → (residueField v)ˣ :=
  fun i => Units.map (IsLocalRing.residue (integers v)).toMonoidHom (a i)

end GeoVolumeTwo.Trop
namespace GeoVolumeTwo.TropicalTypes
universe u
def RealVal := type_of% (@GeoVolumeTwo.Trop.RealVal.{u})
def nu := type_of% (@GeoVolumeTwo.Trop.nu.{u})
def unitValue := type_of% (@GeoVolumeTwo.Trop.unitValue.{u})
def valueGroup := type_of% (@GeoVolumeTwo.Trop.valueGroup.{u})
def integers := type_of% (@GeoVolumeTwo.Trop.integers.{u})
def residueField := type_of% (@GeoVolumeTwo.Trop.residueField.{u})
def vector := type_of% (@GeoVolumeTwo.Trop.vector.{u})
def pairing := type_of% (@GeoVolumeTwo.Trop.pairing)
def weight := type_of% (@GeoVolumeTwo.Trop.weight.{u})
def active := type_of% (@GeoVolumeTwo.Trop.active.{u})
def tieLocus := type_of% (@GeoVolumeTwo.Trop.tieLocus.{u})
def twist := type_of% (@GeoVolumeTwo.Trop.twist.{u})
def rescale := type_of% (@GeoVolumeTwo.Trop.rescale.{u})
def integralLaurent := type_of% (@GeoVolumeTwo.Trop.integralLaurent.{u})
def extend := type_of% (@GeoVolumeTwo.Trop.extend.{u})
def reduce := type_of% (@GeoVolumeTwo.Trop.reduce.{u})
def leastCoeff := type_of% (@GeoVolumeTwo.Trop.leastCoeff.{u})
def normalize := type_of% (@GeoVolumeTwo.Trop.normalize.{u})
def initialForm := type_of% (@GeoVolumeTwo.Trop.initialForm.{u})
def reductions := type_of% (@GeoVolumeTwo.Trop.reductions.{u})
def initialIdeal := type_of% (@GeoVolumeTwo.Trop.initialIdeal.{u})
def residuePoint := type_of% (@GeoVolumeTwo.Trop.residuePoint.{u})

open Toric Trop
def changeLifts : Prop :=
  ∀ {K : Type u} [Field K] (v : Trop.RealVal K) {n : ℕ} (x y : Fin n → Kˣ),
    Trop.vector v x = Trop.vector v y →
    ∃ a : Fin n → (Trop.integers v)ˣ,
      (∀ i, (↑(a i) : Trop.integers v).val * (x i : K) = (y i : K)) ∧
      ∀ I : Ideal (CoordLaurent K n), Trop.initialIdeal v y I =
        Ideal.map (Trop.rescale (Trop.residuePoint v a)) (Trop.initialIdeal v x I)
end GeoVolumeTwo.TropicalTypes
