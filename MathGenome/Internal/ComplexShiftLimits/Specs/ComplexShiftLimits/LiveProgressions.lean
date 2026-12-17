import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.LiveModulus

open MeasureTheory Set

namespace ComplexShiftLimits.LiveProgressionsSpec

open ResidueSpec (ProfiniteInt residue residueHaar translate)
open LiveModulusSpec (liveModulus liveResidues)
open RadialSpec (radialLiveSet)

/-- The live sites in a progression of the given length and step, starting at the sample. -/
def liveRun (B : Set Nat.Primes) (L : ℕ+) (j : ℕ) : Set ProfiniteInt :=
  {z | ∀ i : Fin j, translate ((i.val : ℤ) * (L.val : ℤ)) z ∈ radialLiveSet B}

abbrev liveRunType := type_of% @liveRun

def existsLiveProgressionStatement : Prop :=
  ∀ (B : Set Nat.Primes) (k : ℕ) (q : ℕ+),
    Summable (fun p : B => 1 / (p.val.val : ℝ)) →
    ∀ᵐ z ∂residueHaar, ∀ x ∈ liveResidues B k q, ∃ h : ℤ,
      residue (liveModulus B k q : ℕ) (translate h z) = x ∧
      translate h z ∈ liveRun B (liveModulus B k q) (k + 1)

def liveProgressionConditionalPosStatement : Prop :=
  ∀ (B : Set Nat.Primes) (k : ℕ) (q : ℕ+),
    Summable (fun p : B => 1 / (p.val.val : ℝ)) →
    ∀ (h : ℤ) (x : ZMod (liveModulus B k q : ℕ)), x ∈ liveResidues B k q →
      let C := {z : ProfiniteInt | residue (liveModulus B k q : ℕ) (translate h z) = x}
      let A := {z : ProfiniteInt | translate h z ∈ liveRun B (liveModulus B k q) (k + 2)}
      0 < residueHaar (C ∩ A) / residueHaar C

end ComplexShiftLimits.LiveProgressionsSpec
