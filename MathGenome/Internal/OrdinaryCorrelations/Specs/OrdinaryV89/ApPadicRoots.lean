import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Compatible

open Filter MeasureTheory
open scoped ENNReal Topology

namespace OrdinaryV89.ApPadicRootsSpec

open LocalUniformity.Compatible

/-- Every point lies in a residue class of mass `p⁻ᵐ` at each depth `m`. -/
def singletonMassBoundStatement : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (x : ℤ_[p]) (m : ℕ),
    haar p {x} ≤ ((p : ℝ≥0∞) ^ m)⁻¹

def singletonNullStatement : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (x : ℤ_[p]), haar p {x} = 0

def finiteRootsStatement : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (P : Polynomial ℤ), P ≠ 0 →
    Set.Finite {x : ℚ_[p] | P.eval₂ (Int.castRingHom ℚ_[p]) x = 0}

def polynomialNullStatement : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (d : ℕ) (P : MvPolynomial (Fin d) ℤ), P ≠ 0 →
    haarPower p d {x | P.eval₂ (Int.castRingHom ℤ_[p]) x = 0} = 0

/-- The Haar mass of the congruence event equals its probability on uniform residue tuples. -/
def congruenceMassStatement : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (d : ℕ) (P : MvPolynomial (Fin d) ℤ) (m : ℕ),
    haarPower p d {x | residue p m (P.eval₂ (Int.castRingHom ℤ_[p]) x) = 0} =
      rootProportion p d P m

def rootProportionLimitStatement : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (d : ℕ) (P : MvPolynomial (Fin d) ℤ), P ≠ 0 →
    Tendsto (fun m => (rootProportion p d P m).toReal) atTop (𝓝 0)

end OrdinaryV89.ApPadicRootsSpec
