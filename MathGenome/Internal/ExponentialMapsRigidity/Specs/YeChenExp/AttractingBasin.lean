import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.Julia

open Filter Function Set
open scoped Topology

namespace Specs.YeChenExp.AttractingBasin

/-- The set of points whose orbits tend in distance to the specified cycle. -/
def cycleBasin_type := ℂ → ℕ → ℂ → Set ℂ

def cycleBasin : cycleBasin_type := fun c k p =>
  {x | Exp.AttractedToCycle c k p x}

/-- Local uniform convergence of the successive returns to the periodic point. -/
def attracting_iff_locallyUniform_type : Prop :=
  ∀ (c : ℂ) (k : ℕ) (p : ℂ), Exp.PeriodicPoint c k p →
    (Exp.Attracting c k p ↔ ∃ r : ℝ, 0 < r ∧
      TendstoLocallyUniformlyOn (fun n : ℕ => ((Exp.f c)^[k])^[n])
        (fun _ => p) atTop (Base.disk p r))

def attracting_cycle_basin_type : Prop :=
  ∀ (c : ℂ), c ≠ 0 → ∀ (k : ℕ) (p : ℂ), Exp.Attracting c k p →
    p ∈ cycleBasin c k p ∧ IsOpen (cycleBasin c k p) ∧
      Exp.f c ⁻¹' cycleBasin c k p = cycleBasin c k p ∧
      cycleBasin c k p ⊆ Julia.Fatou c

def attracting_conjugacy_type : Prop :=
  ∀ (c d : Exp.Parameter) (h : ℂ ≃ₜ ℂ), Semiconj h (Exp.f c) (Exp.f d) →
    ∀ (k : ℕ) (p : ℂ), Exp.Attracting c k p ↔ Exp.Attracting d k (h p)

def hyperbolic_conjugacy_type : Prop :=
  ∀ (c d : Exp.Parameter) (h : ℂ ≃ₜ ℂ), Semiconj h (Exp.f c) (Exp.f d) →
    (Exp.Hyperbolic c ↔ Exp.Hyperbolic d)

end Specs.YeChenExp.AttractingBasin
