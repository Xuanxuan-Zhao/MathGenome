import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Residues
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.ApResidueLaws

open Filter Set
open scoped Topology BigOperators

namespace ComplexShiftLimits.ResidueCRTSpec

open ResidueSpec
open OrdinaryV89 (PrimeIntegers)
open OrdinaryV89.ApResidueLawsSpec (Modulus compatibleSystems)

def compatibleRingStatement : Prop :=
  ∃ e : ProfiniteInt ≃+* compatibleSystems,
    Continuous e ∧ Continuous e.symm ∧
    ∀ (z : ProfiniteInt) (q : Modulus), (e z).val q = residue q.val z

def localResidueSystemStatement : Prop :=
  ∀ (p : Nat.Primes) (r : (n : ℕ) → ZMod (p.val ^ n)),
    (∀ m n : ℕ, ∀ h : m ≤ n,
      ZMod.castHom (pow_dvd_pow p.val h) (ZMod (p.val ^ m)) (r n) = r m) →
    ∃! x : PrimeIntegers p, ∀ n, LocalUniformity.Compatible.residue p.val n x = r n

def residueAtPrimePowerStatement : Prop :=
  ∀ (p : Nat.Primes) (a : ℕ) (z : ProfiniteInt),
    residue (p.val ^ a) z = LocalUniformity.Compatible.residue p.val a (z p)

def coprimeCRTStatement : Prop :=
  ∀ {ι : Type} [Fintype ι] (m : ι → ℕ) [∀ i, NeZero (m i)],
    Pairwise (fun i j => (m i).Coprime (m j)) →
    ∃ e : ZMod (∏ i, m i) ≃+* (∀ i, ZMod (m i)),
      ∀ r i, e r i =
        ZMod.castHom (Finset.dvd_prod_of_mem m (Finset.mem_univ i)) (ZMod (m i)) r

def residueKernelStatement : Prop :=
  ∀ (q : ℕ) [NeZero q],
    (RingHom.ker (residue q) : Set ProfiniteInt) =
      Set.range (fun z : ProfiniteInt => (q : ProfiniteInt) * z)

def residueKernelBasisStatement : Prop :=
  (𝓝 (0 : ProfiniteInt)).HasBasis (fun _ : Modulus => True)
    (fun q => (RingHom.ker (residue q.val) : Set ProfiniteInt))

def dividePrimeDigitStatement : Prop :=
  ∀ (p : Nat.Primes) (z : ProfiniteInt), residue p.val z = 0 →
    let y : ProfiniteInt := fun r => divideLocal r p.val (z r)
    (p.val : ProfiniteInt) * y = z ∧
      digit p 0 z = 0 ∧ ∀ k : ℕ, digit p k y = digit p (k + 1) z

def divideLocalDigitStatement : Prop :=
  ∀ (p : Nat.Primes) (x : PrimeIntegers p),
    LocalUniformity.Compatible.residue p.val 1 x = 0 →
    let y := divideLocal p p.val x
    (p.val : PrimeIntegers p) * y = x ∧ ∀ k : ℕ,
      (((LocalUniformity.Compatible.residue p.val (k + 1) y).val / p.val ^ k : ℕ) :
        ZMod p.val) =
      (((LocalUniformity.Compatible.residue p.val (k + 1 + 1) x).val /
        p.val ^ (k + 1) : ℕ) : ZMod p.val)

def localUnitInverseStatement : Prop :=
  ∀ (p : Nat.Primes) (x : PrimeIntegers p),
    LocalUniformity.Compatible.residue p.val 1 x ≠ 0 →
    ∃ u : (PrimeIntegers p)ˣ, (u : PrimeIntegers p) = x ∧
      (∀ a, LocalUniformity.Compatible.residue p.val a x *
        LocalUniformity.Compatible.residue p.val a (↑u⁻¹ : PrimeIntegers p) = 1) ∧
      ∀ a b : ℕ, ∀ h : a ≤ b,
        ZMod.castHom (pow_dvd_pow p.val h) (ZMod (p.val ^ a))
            (LocalUniformity.Compatible.residue p.val b (↑u⁻¹ : PrimeIntegers p)) =
          LocalUniformity.Compatible.residue p.val a (↑u⁻¹ : PrimeIntegers p)

def divideAtOtherPrimeStatement : Prop :=
  ∀ (p r : Nat.Primes), r ≠ p →
    ∃ u : (PrimeIntegers r)ˣ, (u : PrimeIntegers r) = (p.val : PrimeIntegers r) ∧
      ∀ x : PrimeIntegers r,
        divideLocal r p.val x = (↑u⁻¹ : PrimeIntegers r) * x

end ComplexShiftLimits.ResidueCRTSpec
