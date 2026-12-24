import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.AttractingBasin

open Set

namespace Specs.YeChenExp.OmittedAttraction

/-- The omitted value is attracted to every attracting cycle of the exponential map. -/
def omittedValue_attracted_type : Prop :=
  ∀ (c : ℂ), c ≠ 0 → ∀ (k : ℕ) (p : ℂ), Exp.Attracting c k p →
    Exp.AttractedToCycle c k p 0

/-- Hyperbolicity is equivalent to attraction of the omitted value to an attracting cycle. -/
def hyperbolic_iff_omittedValue_attracted_type : Prop :=
  ∀ (c : Exp.Parameter), Exp.Hyperbolic c ↔
    ∃ (k : ℕ) (p : ℂ), Exp.Attracting c k p ∧ Exp.AttractedToCycle c k p 0

/-- The closure of the orbit, with time zero included, is compact and lies in the Fatou set. -/
def hyperbolic_orbitClosure_type : Prop :=
  ∀ (c : Exp.Parameter), Exp.Hyperbolic c →
    IsCompact (closure (range (Exp.a c))) ∧ closure (range (Exp.a c)) ⊆ Julia.Fatou c

end Specs.YeChenExp.OmittedAttraction
