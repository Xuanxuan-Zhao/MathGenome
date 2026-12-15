import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Compatible
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Probability.ProductMeasure

open MeasureTheory
open scoped BigOperators Function

namespace OrdinaryV89

noncomputable section

instance primeFact (p : Nat.Primes) : Fact (Nat.Prime p.val) := ⟨p.property⟩

/-- The local ring at a prime index. -/
abbrev PrimeIntegers (p : Nat.Primes) : Type := ℤ_[p.val]

/-- The profinite integers, as the product of the local rings over all primes. -/
abbrev ProfiniteInt : Type := (p : Nat.Primes) → PrimeIntegers p

namespace ProfiniteInt

/-- The product probability of the normalized additive Haar laws. -/
def haar : Measure ProfiniteInt :=
  Measure.infinitePi fun p : Nat.Primes => @LocalUniformity.Compatible.haar p.val ⟨p.property⟩

/-- A prime-power modulus in the factorization of a positive modulus. -/
abbrev primePower (q p : ℕ) : ℕ := p ^ q.factorization p

theorem primePower_ne_zero (q : ℕ) (p : q.primeFactors) :
    primePower q p ≠ 0 :=
  pow_ne_zero _ (Nat.prime_of_mem_primeFactors p.property).ne_zero

theorem primePower_dvd (q : ℕ) [NeZero q] (p : q.primeFactors) :
    primePower q p ∣ q := by
  exact (Nat.prime_of_mem_primeFactors p.property).pow_dvd_iff_le_factorization
    (NeZero.ne q) |>.mpr le_rfl

private theorem primePowers_coprime (q : ℕ) :
    Set.Pairwise (q.primeFactors : Set ℕ) (Nat.Coprime on primePower q) := by
  intro p hp r hr hpr
  exact Nat.coprime_pow_primes _ _ (Nat.prime_of_mem_primeFactors hp)
    (Nat.prime_of_mem_primeFactors hr) hpr

private def reductions (q : ℕ) [NeZero q] :
    ZMod q →+* ((p : q.primeFactors) → ZMod (primePower q p)) :=
  RingHom.pi fun p => ZMod.castHom (primePower_dvd q p) _

private theorem reductions_bijective (q : ℕ) [NeZero q] :
    Function.Bijective (reductions q) := by
  classical
  constructor
  · intro x y h
    have hcop := q.primeFactors.nodup_toList.pairwise_of_forall_ne
      (fun p hp r hr => primePowers_coprime q (Finset.mem_toList.mp hp) (Finset.mem_toList.mp hr))
    rw [← ZMod.natCast_zmod_val x, ← ZMod.natCast_zmod_val y, ZMod.natCast_eq_natCast_iff]
    have hprod : (q.primeFactors.toList.map (primePower q)).prod = q :=
      (Finset.prod_map_toList _ _).trans
        (Nat.prod_primeFactors_pow_factorization (NeZero.ne q)).symm
    refine Nat.ModEq.of_dvd (dvd_of_eq hprod.symm) ?_
    apply (Nat.modEq_list_map_prod_iff hcop).mpr
    intro p hp
    let j : q.primeFactors := ⟨p, Finset.mem_toList.mp hp⟩
    have he := congrFun h j
    change (ZMod.castHom (primePower_dvd q j) _ x : ZMod (primePower q p)) =
      ZMod.castHom (primePower_dvd q j) _ y at he
    simpa only [ZMod.castHom_apply, ZMod.cast_eq_val, ZMod.natCast_eq_natCast_iff] using he
  · intro r
    let a (p : ℕ) : ℕ := if hp : p ∈ q.primeFactors then (r ⟨p, hp⟩).val else 0
    let k := Nat.chineseRemainderOfFinset a (primePower q) q.primeFactors
      (fun p hp => primePower_ne_zero q ⟨p, hp⟩) (primePowers_coprime q)
    refine ⟨(k.val : ZMod q), funext fun p => ?_⟩
    let : NeZero (primePower q p) := ⟨primePower_ne_zero q p⟩
    change (ZMod.castHom (primePower_dvd q p) _ (k.val : ZMod q)
      : ZMod (primePower q p)) = r p
    rw [map_natCast, ← ZMod.natCast_zmod_val (r p), ZMod.natCast_eq_natCast_iff]
    simpa only [a, dite_eq_left p.property] using k.property p p.property

/-- Chinese remainder equivalence, with the empty product at modulus one. -/
def crt (q : ℕ) [NeZero q] :
    ZMod q ≃+* ((p : q.primeFactors) → ZMod (primePower q p)) :=
  RingEquiv.ofBijective (reductions q) (reductions_bijective q)

theorem crt_apply (q : ℕ) [NeZero q] (r : ZMod q) (p : q.primeFactors) :
    crt q r p = ZMod.castHom (primePower_dvd q p) _ r := rfl

/-- The corresponding prime index for a prime divisor of the modulus. -/
def primeIndex {q : ℕ} (p : q.primeFactors) : Nat.Primes :=
  ⟨p.val, Nat.prime_of_mem_primeFactors p.property⟩

/-- The prime-power coordinates needed for one finite modulus. -/
def localResidues (q : ℕ) : ProfiniteInt →+* ((p : q.primeFactors) → ZMod (primePower q p)) :=
  RingHom.pi fun p : q.primeFactors =>
    (LocalUniformity.Compatible.residue (primeIndex p).val (q.factorization p.val)).comp
      (Pi.evalRingHom PrimeIntegers (primeIndex p))

/-- Reduction modulo a positive integer, by combining the prime-power residues. -/
def residue (q : ℕ) [NeZero q] : ProfiniteInt →+* ZMod q :=
  (crt q).symm.toRingHom.comp (localResidues q)

/-- Divisibility by a positive integer in the profinite integers. -/
def Divides (q : ℕ) [NeZero q] (z : ProfiniteInt) : Prop :=
  residue q z = 0

end ProfiniteInt
end
end OrdinaryV89

namespace OrdinaryV89.ApResiduesSpec

open ProfiniteInt
open scoped ENNReal

def profiniteIntType := Type
def haarType := Measure ProfiniteInt
def residueType := ∀ (q : ℕ) [NeZero q], ProfiniteInt →+* ZMod q
def dividesType := ∀ (q : ℕ) [NeZero q], ProfiniteInt → Prop

def reductionStatement : Prop :=
  ∀ (q : ℕ) [NeZero q] (z : ProfiniteInt) (p : q.primeFactors),
    ZMod.castHom (primePower_dvd q p) (ZMod (primePower q p)) (residue q z) =
      LocalUniformity.Compatible.residue (primeIndex p).val (q.factorization p.val)
        (z (primeIndex p))

def compatibleStatement : Prop :=
  ∀ (m n : ℕ) [NeZero m] [NeZero n] (h : m ∣ n) (z : ProfiniteInt),
    ZMod.castHom h (ZMod m) (residue n z) = residue m z

def continuousStatement : Prop :=
  ∀ (q : ℕ) [NeZero q], Continuous (residue q : ProfiniteInt → ZMod q)

def probabilityStatement : Prop := IsProbabilityMeasure haar

def translationStatement : Prop :=
  ∀ t : ProfiniteInt, Measure.map (fun z : ProfiniteInt => t + z) haar = haar

def residueMassStatement : Prop :=
  ∀ (q : ℕ) [NeZero q] (r : ZMod q),
    haar {z : ProfiniteInt | residue q z = r} = (q : ℝ≥0∞)⁻¹

end OrdinaryV89.ApResiduesSpec
