import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.RingTheory.OrderOfVanishing.Basic
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.Ideal.Height
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.Data.Matrix.ColumnRowPartitioned

noncomputable section
open Matrix LinearMap
namespace GeoVolumeTwo.RegularDeterminant
universe u
variable {R : Type u} [CommRing R] [IsDomain R]

/-- Slot i+1 is chain degree i. Slot zero and slots above N are zero. -/
structure Based (R : Type u) [CommRing R] where
  N : ℕ
  n : ℕ → ℕ
  low : n 0 = 0
  high : ∀ i, N < i → n i = 0
  d : ∀ i, Matrix (Fin (n i)) (Fin (n (i+1))) R
  sq : ∀ i, d i * d (i+1) = 0

namespace Based
variable (C : Based R)
abbrev D (A : Type u) [CommRing A] [Algebra R A] (i : ℕ) :=
  (C.d i).map (algebraMap R A)

abbrev F := C.D (FractionRing R)
abbrev r (i : ℕ) := (C.F i).rank

def Exact : Prop := ∀ i, range (C.F (i+1)).mulVecLin = ker (C.F i).mulVecLin

abbrev Lifts := ∀ i, Matrix (Fin (C.n (i+1))) (Fin (C.r i)) (FractionRing R)

def Valid (L : C.Lifts) : Prop := ∀ i,
  Function.Injective (C.F i * L i).mulVecLin ∧
  range (C.F i * L i).mulVecLin = range (C.F i).mulVecLin

/-- Rows in the order of the given basis, columns ordered boundaries then lifts. -/
def rows (h : C.Exact) (i : ℕ) : Fin (C.n (i+1)) ≃ Fin (C.r (i+1)) ⊕ Fin (C.r i) :=
  (finCongr (show C.n (i+1) = C.r (i+1) + C.r i from by
    unfold r Matrix.rank
    rw [h i]
    rw [add_comm (Module.finrank _ _), LinearMap.finrank_range_add_finrank_ker, Module.finrank_pi, Fintype.card_fin])).trans finSumFinEquiv.symm

def block (h : C.Exact) (L : C.Lifts) (i : ℕ) :=
  Matrix.reindex (C.rows h i) (Equiv.refl _)
    (fromCols (C.F (i+1) * L (i+1)) (L i))

def torsion (h : C.Exact) (L : C.Lifts) : FractionRing R :=
  ∏ i ∈ Finset.range C.N, (C.block h L i).det ^ ((-1 : ℤ)^i)

/-- Homology computed after localization, in the localized free bases. -/
def len (p : Ideal R) [p.IsPrime] (i : ℕ) : ℕ∞ :=
  let Z := ker (C.D (Localization.AtPrime p) i).mulVecLin
  let B := range (C.D (Localization.AtPrime p) (i+1)).mulVecLin
  Module.length (Localization.AtPrime p) (Z ⧸ B.comap Z.subtype)

def order [IsNoetherianRing R] (p : Ideal R) [p.IsPrime] (hp : p.height = 1) :=
  letI : Ring.KrullDimLE 1 (Localization.AtPrime p) := Ring.krullDimLE_iff.mpr (by
    rw [IsLocalization.AtPrime.ringKrullDim_eq_height p, hp]; exact le_rfl)
  Ring.ordFrac (Localization.AtPrime p) (K := FractionRing R)
end Based
end GeoVolumeTwo.RegularDeterminant

namespace Specs.GeoVolumeTwo.RegularDeterminant
open _root_.GeoVolumeTwo.RegularDeterminant
universe u
def determinant : Prop :=
  ∀ (R : Type u) [CommRing R] [IsDomain R] [IsRegularLocalRing R]
    (C : Based R) (h : C.Exact),
    (∃ L, C.Valid L) ∧
    ∀ L, C.Valid L →
      (∀ i, (C.block h L i).det ≠ 0) ∧ C.torsion h L ≠ 0 ∧
      (∀ M, C.Valid M → C.torsion h L = C.torsion h M) ∧
      ∀ (p : Ideal R) [p.IsPrime] (hp : p.height = 1),
        (∀ i, C.len p i ≠ ⊤) ∧
        Based.order p hp (C.torsion h L) =
          ↑(Multiplicative.ofAdd (∑ i ∈ Finset.range C.N,
            (-1 : ℤ)^i * ((C.len p i).toNat : ℤ)))
end Specs.GeoVolumeTwo.RegularDeterminant
