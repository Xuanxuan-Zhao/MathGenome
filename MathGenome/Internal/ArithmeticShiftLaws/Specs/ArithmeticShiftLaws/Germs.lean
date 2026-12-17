import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.Core
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Isomorphisms

namespace ArithmeticShiftLaws.GermsSpec

noncomputable section

/-- Functions that vanish after excluding the multiples of a finite set of primes. -/
def germNull : Submodule ℂ (ℕ+ → ℂ) where
  carrier := {g | ∃ S : Finset ℕ, CoreSpec.IsPrimeSet S ∧
    ∀ v : ℕ+, CoreSpec.Avoids (v : ℕ) S → g v = 0}
  zero_mem' := ⟨∅, by simp [CoreSpec.IsPrimeSet], fun _ _ => rfl⟩
  add_mem' := by
    classical
    rintro g h ⟨S, hS, hg⟩ ⟨T, hT, hh⟩
    refine ⟨S ∪ T, ?_, ?_⟩
    · intro p hp
      rcases Finset.mem_union.mp hp with hp | hp
      · exact hS p hp
      · exact hT p hp
    · intro v hv
      change g v + h v = 0
      rw [hg v (fun p hp => hv p (Finset.mem_union_left _ hp)),
        hh v (fun p hp => hv p (Finset.mem_union_right _ hp)), add_zero]
  smul_mem' := by
    rintro c g ⟨S, hS, hg⟩
    refine ⟨S, hS, fun v hv => ?_⟩
    change c • g v = 0
    rw [hg v hv, smul_zero]

/-- The vector space of germs on the positive integers under finite prime exclusion. -/
abbrev Germ := (ℕ+ → ℂ) ⧸ germNull

def germOf : (ℕ+ → ℂ) →ₗ[ℂ] Germ := germNull.mkQ

def germOf_eq_iffStatement : Prop :=
  ∀ g h : ℕ+ → ℂ, germOf g = germOf h ↔
    ∃ S : Finset ℕ, CoreSpec.IsPrimeSet S ∧
      ∀ v : ℕ+, CoreSpec.Avoids (v : ℕ) S → g v = h v

/-- Every allowed restriction contains the integer 1. -/
def germEvalOne : Germ →ₗ[ℂ] ℂ :=
  germNull.liftQ (LinearMap.proj (1 : ℕ+)) (by
    rintro g ⟨S, hS, hg⟩
    exact LinearMap.mem_ker.mpr (hg 1 (fun p hp => (hS p hp).not_dvd_one)))

def germEvalOne_germOfStatement : Prop :=
  ∀ g : ℕ+ → ℂ, germEvalOne (germOf g) = g 1

def germRow (F : ℕ → ℂ) (n : ℕ+) : Germ :=
  germOf (fun v => F ((n : ℕ) * (v : ℕ)))

def rowSpace (F : ℕ → ℂ) : Submodule ℂ Germ :=
  Submodule.span ℂ (Set.range (germRow F))

def row (F : ℕ → ℂ) (n : ℕ+) : rowSpace F :=
  ⟨germRow F n, Submodule.subset_span (Set.mem_range_self n)⟩

abbrev RowDual (F : ℕ → ℂ) := Module.Dual ℂ (rowSpace F)

def rowEvalOne (F : ℕ → ℂ) : RowDual F :=
  germEvalOne.comp (rowSpace F).subtype

def rowEvalOne_rowStatement : Prop :=
  ∀ (F : ℕ → ℂ) (n : ℕ+), rowEvalOne F (row F n) = F n

/-- Positive indices not divisible by p. -/
abbrev PrimeAvoidingIndex (p : ℕ) := {n : ℕ+ // ¬ p ∣ (n : ℕ)}

def primeAvoidingRow (F : ℕ → ℂ) (p : ℕ) (n : PrimeAvoidingIndex p) : rowSpace F :=
  row F n.1

def shiftedRow (F : ℕ → ℂ) (p : ℕ) (hp : p.Prime) (ν : ℕ)
    (n : PrimeAvoidingIndex p) : rowSpace F :=
  row F ⟨(n.1 : ℕ) * p ^ ν, Nat.mul_pos n.1.pos (pow_pos hp.pos _)⟩

/-- The two regularity tests: spanning, and preservation of all finite linear relations. -/
def IsRegularPrime (F : ℕ → ℂ) (p : ℕ) : Prop :=
  ∃ hp : p.Prime,
    Submodule.span ℂ (Set.range (primeAvoidingRow F p)) = ⊤ ∧
    ∀ ν : ℕ, 0 < ν →
      LinearMap.ker (Finsupp.linearCombination ℂ (primeAvoidingRow F p)) ≤
        LinearMap.ker (Finsupp.linearCombination ℂ (shiftedRow F p hp ν))

def isRegularPrime_iffStatement : Prop :=
  ∀ (F : ℕ → ℂ) (p : ℕ) (hp : p.Prime),
    IsRegularPrime F p ↔
      Submodule.span ℂ (Set.range (primeAvoidingRow F p)) = ⊤ ∧
      ∀ ν : ℕ, 0 < ν → ∃ D : rowSpace F →ₗ[ℂ] rowSpace F,
        ∀ n : PrimeAvoidingIndex p, D (primeAvoidingRow F p n) = shiftedRow F p hp ν n

def exceptionalPrimes (F : ℕ → ℂ) : Set ℕ :=
  {p | p.Prime ∧ ¬ IsRegularPrime F p}

/-- Descent of the prime-power shift through the relations of the avoiding generators. -/
def regularOperator (F : ℕ → ℂ) (p : ℕ) (h : IsRegularPrime F p)
    (ν : ℕ) (hν : 0 < ν) : rowSpace F →ₗ[ℂ] rowSpace F :=
  let f := Finsupp.linearCombination ℂ (primeAvoidingRow F p)
  f.liftOfSurjective
    (by rw [← LinearMap.range_eq_top, Finsupp.range_linearCombination]; exact h.choose_spec.1)
    ⟨Finsupp.linearCombination ℂ (shiftedRow F p h.choose ν), h.choose_spec.2 ν hν⟩

def regularOperator_applyStatement : Prop :=
  ∀ (F : ℕ → ℂ) (p : ℕ) (h : IsRegularPrime F p) (ν : ℕ) (hν : 0 < ν)
    (n : PrimeAvoidingIndex p),
    regularOperator F p h ν hν (primeAvoidingRow F p n) = shiftedRow F p h.choose ν n

def existsUnique_regularOperatorStatement : Prop :=
  ∀ (F : ℕ → ℂ) (p : ℕ) (h : IsRegularPrime F p) (ν : ℕ) (_ : 0 < ν),
    ∃! D : rowSpace F →ₗ[ℂ] rowSpace F,
      ∀ n : PrimeAvoidingIndex p, D (primeAvoidingRow F p n) = shiftedRow F p h.choose ν n

def regularLabel (F : ℕ → ℂ) (p : ℕ) (h : IsRegularPrime F p)
    (ν : ℕ) (hν : 0 < ν) : RowDual F :=
  (regularOperator F p h ν hν).dualMap (rowEvalOne F)

/-- A commutative algebra multiplication on the existing complex vector space B,
with unit given by evaluation at 1. -/
structure GermAlgebra (F : ℕ → ℂ) where
  mul : RowDual F →ₗ[ℂ] RowDual F →ₗ[ℂ] RowDual F
  mul_assoc : ∀ x y z, mul (mul x y) z = mul x (mul y z)
  mul_comm : ∀ x y, mul x y = mul y x
  one_mul : ∀ x, mul (rowEvalOne F) x = x

/-- The ring structure on the original dual, with its existing additive group. -/
abbrev GermAlgebra.toCommRing {F : ℕ → ℂ} (A : GermAlgebra F) : CommRing (RowDual F) where
  __ := (inferInstance : AddCommGroup (RowDual F))
  one := rowEvalOne F
  mul x y := A.mul x y
  mul_assoc := A.mul_assoc
  mul_comm := A.mul_comm
  one_mul := A.one_mul
  mul_one x := (A.mul_comm x _).trans (A.one_mul x)
  zero_mul x := by change A.mul 0 x = 0; rw [map_zero]; rfl
  mul_zero x := (A.mul x).map_zero
  left_distrib x y z := (A.mul x).map_add y z
  right_distrib x y z := by change A.mul (x + y) z = _; rw [map_add]; rfl

/-- The algebra structure has the original scalar action of the dual. -/
abbrev GermAlgebra.toAlgebra {F : ℕ → ℂ} (A : GermAlgebra F) :
    letI := A.toCommRing
    Algebra ℂ (RowDual F) :=
  letI := A.toCommRing
  Algebra.ofModule
    (fun c x y => by change A.mul (c • x) y = c • A.mul x y; rw [map_smul]; rfl)
    (fun c x y => (A.mul x).map_smul c y)

/-- The intrinsic algebra data characterized by the regular operators on the dual. -/
structure IntrinsicData (F : ℕ → ℂ) extends GermAlgebra F where
  regular_mul : ∀ (p : ℕ) (h : IsRegularPrime F p) (ν : ℕ) (hν : 0 < ν)
    (w : RowDual F), (regularOperator F p h ν hν).dualMap w =
      mul (regularLabel F p h ν hν) w

abbrev germNullType := type_of% germNull
abbrev GermType := type_of% Germ
abbrev germOfType := type_of% germOf
abbrev germEvalOneType := type_of% germEvalOne
abbrev germRowType := type_of% germRow
abbrev rowSpaceType := type_of% rowSpace
abbrev rowType := type_of% row
abbrev RowDualType := type_of% RowDual
abbrev rowEvalOneType := type_of% rowEvalOne
abbrev PrimeAvoidingIndexType := type_of% PrimeAvoidingIndex
abbrev primeAvoidingRowType := type_of% primeAvoidingRow
abbrev shiftedRowType := type_of% shiftedRow
abbrev IsRegularPrimeType := type_of% IsRegularPrime
abbrev exceptionalPrimesType := type_of% exceptionalPrimes
abbrev regularOperatorType := type_of% regularOperator
abbrev regularLabelType := type_of% regularLabel
abbrev germAlgebraValue := GermAlgebra
abbrev intrinsicDataValue := IntrinsicData
abbrev GermAlgebraType := type_of% GermAlgebra
abbrev germAlgebraCommRingType := type_of% @GermAlgebra.toCommRing
abbrev germAlgebraAlgebraType := type_of% @GermAlgebra.toAlgebra
abbrev IntrinsicDataType := type_of% IntrinsicData

end
end ArithmeticShiftLaws.GermsSpec
