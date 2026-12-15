import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.ApResidues

open Set MeasureTheory
open scoped ENNReal

namespace OrdinaryV89.ApDivisionSpec

/-- The profinite residue class of zero modulo the positive integer (c). -/
def zeroClass (c : ℕ) [NeZero c] : Set ProfiniteInt :=
  {z | ProfiniteInt.Divides c z}

/-- The residue-coordinate part of a dilation. -/
noncomputable def multiply (c : ℕ) (z : ProfiniteInt) : ProfiniteInt :=
  (c : ProfiniteInt) * z

def imageStatement : Prop :=
  ∀ (c : ℕ) [NeZero c],
    Continuous (multiply c) ∧ Function.Injective (multiply c) ∧
      range (multiply c) = zeroClass c ∧ IsClopen (zeroClass c)

def massStatement : Prop :=
  ∀ (c : ℕ) [NeZero c], ProfiniteInt.haar (zeroClass c) = (c : ℝ≥0∞)⁻¹

/-- The scalar times the restriction is conditioning, since the class has
positive mass (1/c). -/
def pushforwardStatement : Prop :=
  ∀ (c : ℕ) [NeZero c], Measure.map (multiply c) ProfiniteInt.haar =
    (c : ℝ≥0∞) • ProfiniteInt.haar.restrict (zeroClass c)

/-- The inverse here belongs to the residue space. Its value at each prime
is the unique local solution of multiplication by (c). -/
def inverseStatement : Prop :=
  ∀ (c : ℕ) [NeZero c], ∃ e : ProfiniteInt ≃ₜ zeroClass c,
    (∀ z, (e z : ProfiniteInt) = multiply c z) ∧
    ∀ (z : zeroClass c) (p : Nat.Primes) (x : PrimeIntegers p),
      e.symm z p = x ↔ (c : PrimeIntegers p) * x = z.val p

end OrdinaryV89.ApDivisionSpec
