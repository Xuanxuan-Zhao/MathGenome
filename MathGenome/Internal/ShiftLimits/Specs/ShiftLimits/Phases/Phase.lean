import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.ArithDefs
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Model
import Mathlib.Analysis.Complex.Circle
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.NumberTheory.DirichletCharacter.Bounds

open Filter
open scoped BigOperators Topology

namespace ShiftLimits

noncomputable section

/-- Completely multiplicative circle functions on the positive naturals.
The auxiliary value at zero is fixed to one. -/
def phaseSubgroup : Subgroup (ℕ → Circle) where
  carrier := {f | f 0 = 1 ∧ f 1 = 1 ∧
    ∀ m n : ℕ, 0 < m → 0 < n → f (m * n) = f m * f n}
  one_mem' := ⟨rfl, rfl, fun _ _ _ _ ↦ (one_mul 1).symm⟩
  mul_mem' := by
    rintro f g ⟨hf₀, hf₁, hf⟩ ⟨hg₀, hg₁, hg⟩
    refine ⟨?_, ?_, ?_⟩
    · change f 0 * g 0 = 1
      rw [hf₀, hg₀, mul_one]
    · change f 1 * g 1 = 1
      rw [hf₁, hg₁, mul_one]
    · intro m n hm hn
      change f (m * n) * g (m * n) = (f m * g m) * (f n * g n)
      rw [hf m n hm hn, hg m n hm hn, mul_mul_mul_comm]
  inv_mem' := by
    rintro f ⟨hf₀, hf₁, hf⟩
    refine ⟨?_, ?_, ?_⟩
    · change (f 0)⁻¹ = 1
      rw [hf₀, inv_one]
    · change (f 1)⁻¹ = 1
      rw [hf₁, inv_one]
    · intro m n hm hn
      change (f (m * n))⁻¹ = (f m)⁻¹ * (f n)⁻¹
      rw [hf m n hm hn, mul_inv]

abbrev Phase : Type := ↥phaseSubgroup

namespace Phase

instance : CoeFun Phase (fun _ ↦ ℕ → Circle) where
  coe f := f.val

/-- Build a phase from a natural-indexed function with the canonical value at zero. -/
def ofFun (f : ℕ → Circle) (hzero : f 0 = 1) (hone : f 1 = 1)
    (hmul : ∀ m n : ℕ, 0 < m → 0 < n → f (m * n) = f m * f n) : Phase :=
  ⟨f, hzero, hone, hmul⟩

@[simp] theorem zero_apply (f : Phase) : f 0 = 1 := f.property.1
@[simp] theorem one_apply (f : Phase) : f 1 = 1 := f.property.2.1

theorem map_mul (f : Phase) {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    f (m * n) = f m * f n :=
  f.property.2.2 m n hm hn

/-- The extension from prime values by the prime factorization of each integer. -/
def ofPrimeValues (v : ℕ → Circle) : Phase :=
  ofFun (fun n ↦ n.factorization.prod (fun p k ↦ v p ^ k))
    (by simp) (by simp) (by
      intro m n hm hn
      rw [Nat.factorization_mul hm.ne' hn.ne']
      exact Finsupp.prod_add_index' (fun p ↦ pow_zero (v p)) (fun p ↦ pow_add (v p)))

/-- The phase taking the value exp(i t log n) at a positive integer n. -/
def twist (t : ℝ) : Phase :=
  ofFun (fun n ↦ Circle.exp (t * Real.log (n : ℝ))) (by simp) (by simp) (by
    intro m n hm hn
    have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
    have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    rw [Nat.cast_mul, Real.log_mul hm' hn', mul_add, Circle.exp_add])

/-- The prescribed value of the completed character at a prime. -/
def characterPrimeValue (χ : LocalUniformity.ModelCharacter) (p : ℕ) : Circle :=
  if h : p.Prime ∧ ¬ p ∣ (χ.level : ℕ) then
    ⟨χ.character (p : ZMod (χ.level : ℕ)), (mem_sphere_zero_iff_norm).2 (by
      have hu := ZMod.isUnit_prime_of_not_dvd h.1 h.2
      rw [← hu.unit_spec]
      exact χ.character.unit_norm_eq_one hu.unit)⟩
  else 1

/-- The completely multiplicative completion of a primitive character. -/
def characterStar (χ : LocalUniformity.ModelCharacter) : Phase :=
  ofPrimeValues (characterPrimeValue χ)

def toArithmeticSequence (f : Phase) : OrdinaryV89.ArithmeticSequence :=
  fun n ↦ (f n : ℂ)

instance : Coe Phase OrdinaryV89.ArithmeticSequence where
  coe := toArithmeticSequence

/-- Signed evaluation for arithmetic correlations. -/
def zeroExtend (f : Phase) : OrdinaryV89.IntegerSequence :=
  OrdinaryV89.zeroExtend f.toArithmeticSequence

/-- Signed evaluation for circle-valued paths, including the nonpositive boundary. -/
def circleExtend (f : Phase) (n : ℤ) : Circle := f n.toNat

/-- Complex conjugation on the circle is inversion. -/
def conj (f : Phase) : Phase := f⁻¹

/-- Squared prime distance at the observed cutoff. -/
def delta (N : ℕ) (v w : Phase) : ℝ :=
  ∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime,
    ‖(v p : ℂ) - (w p : ℂ)‖ ^ 2 / (p : ℝ)

/-- Mean over the positive integer prefix. -/
def mean (N : ℕ) (a : OrdinaryV89.ArithmeticSequence) : ℂ :=
  (∑ n ∈ Finset.Icc 1 N, a n) / (N : ℂ)

def PrimeConvergence (g : ℕ → Phase) : Prop :=
  ∀ p : ℕ, p.Prime → Tendsto (fun j ↦ g j p) atTop (𝓝 (1 : Circle))

def BoundedPrimeDistance (N : ℕ → ℕ) (g : ℕ → Phase) : Prop :=
  ∃ C : ℝ, ∀ j, delta (N j) (g j) 1 ≤ C

def RowConditions (N : ℕ → ℕ) (g : ℕ → Phase) : Prop :=
  (∀ j, 0 < N j) ∧ Tendsto N atTop atTop ∧ PrimeConvergence g ∧ BoundedPrimeDistance N g

/-- Ordinary mixed shift average, with zero at nonpositive arguments. -/
def mixedShiftAverage {ι : Type*} [Fintype ι] (N : ℕ) (a : ι → Phase) (h : ι → ℤ) : ℂ :=
  mean N fun n ↦ ∏ i, (a i).zeroExtend ((n : ℤ) + h i)

end Phase

namespace PhaseSpec

def phaseType := Type
def oneValue : Phase := 1
def mulValue (v w : Phase) : Phase := v * w
def powValue (v : Phase) (a : ℤ) : Phase := v ^ a

def ofFunType := ∀ (f : ℕ → Circle), f 0 = 1 → f 1 = 1 →
  (∀ m n : ℕ, 0 < m → 0 < n → f (m * n) = f m * f n) → Phase
def ofPrimeValuesType := (ℕ → Circle) → Phase
def twistType := ℝ → Phase
def characterPrimeValueType := LocalUniformity.ModelCharacter → ℕ → Circle
def characterStarType := LocalUniformity.ModelCharacter → Phase
def arithmeticSequenceType := Phase → OrdinaryV89.ArithmeticSequence
def zeroExtendType := Phase → OrdinaryV89.IntegerSequence
def circleExtendType := Phase → ℤ → Circle
def conjType := Phase → Phase
def deltaType := ℕ → Phase → Phase → ℝ
def meanType := ℕ → OrdinaryV89.ArithmeticSequence → ℂ
def primeConvergenceType := (ℕ → Phase) → Prop
def rowPredicateType := (ℕ → ℕ) → (ℕ → Phase) → Prop
def mixedShiftAverageType := ∀ {ι : Type*} [Fintype ι], ℕ → (ι → Phase) → (ι → ℤ) → ℂ
def oneType := Phase
def mulType := Phase → Phase → Phase
def powType := Phase → ℤ → Phase

/-- The phase group operations act pointwise, including for negative exponents. -/
def pointwiseOperations : Prop :=
  (∀ n : ℕ, (1 : Phase) n = 1) ∧
  (∀ (v w : Phase) (n : ℕ), (v * w) n = v n * w n) ∧
  (∀ (v : Phase) (a : ℤ) (n : ℕ), (v ^ a) n = v n ^ a) ∧
  (∀ (v : Phase) (n : ℕ), (v.conj n : ℂ) = star (v n : ℂ))

end PhaseSpec

end
end ShiftLimits
