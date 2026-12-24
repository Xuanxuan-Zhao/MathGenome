import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Foundations.JuliaExist
import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Foundations.LocalAttract
import Mathlib.Topology.Perfect

namespace YeChenII.JuliaSpec

open Set
open DiskSpec (S)
open RatdefsSpec (Rat ratIterate)
open DegreeDefsSpec (localDegree)
open DynSpec (fatouSet juliaSet backwardOrbit HasExactPeriod)
open CyclesSpec (returnMultiplier)

/-- A finite completely invariant set is permuted, with each of its points
totally ramified and on a superattracting cycle. -/
def finiteInvariantSet_type : Prop :=
  ∀ {d : ℕ} (f : Rat d), 2 ≤ d →
    ∀ {E : Set S}, E.Nonempty → E.Finite → f.val ⁻¹' E = E →
      BijOn f.val E E ∧ (∀ x ∈ E, localDegree f.val x = d) ∧
      (∀ x ∈ E, ∃ p, HasExactPeriod f x p ∧ returnMultiplier f x p = 0) ∧
      E ⊆ fatouSet f

def juliaSet_infinite_type : Prop :=
  ∀ {d : ℕ} (f : Rat d), 2 ≤ d → (juliaSet f).Infinite

def juliaSet_perfect_type : Prop :=
  ∀ {d : ℕ} (f : Rat d), 2 ≤ d → Perfect (juliaSet f)

def juliaSet_iterate_hits_type : Prop :=
  ∀ {d : ℕ} (f : Rat d), 2 ≤ d →
    ∀ {U V : Set S}, IsOpen U → (U ∩ juliaSet f).Nonempty → IsOpen V → V.Nonempty →
      ∃ n : ℕ, (ratIterate f n '' U ∩ V).Nonempty

def juliaSet_power_hits_type : Prop :=
  ∀ {d : ℕ} (f : Rat d), 2 ≤ d → ∀ {m : ℕ}, 0 < m →
    ∀ {U V : Set S}, IsOpen U → (U ∩ juliaSet f).Nonempty → IsOpen V → V.Nonempty →
      ∃ n : ℕ, (ratIterate f (m * n) '' U ∩ V).Nonempty

def julia_backwardOrbit_infinite_type : Prop :=
  ∀ {d : ℕ} (f : Rat d), 2 ≤ d →
    ∀ {x : S}, x ∈ juliaSet f → (backwardOrbit f x).Infinite

def julia_backwardOrbit_closure_type : Prop :=
  ∀ {d : ℕ} (f : Rat d), 2 ≤ d →
    ∀ {x : S}, x ∈ juliaSet f → closure (backwardOrbit f x) = juliaSet f

def repellingPoint_mem_juliaSet_type : Prop :=
  ∀ {d : ℕ} (f : Rat d), 2 ≤ d →
    ∀ {x : S} {p : ℕ}, HasExactPeriod f x p → 1 < ‖returnMultiplier f x p‖ →
      x ∈ juliaSet f

def fatouSet_dense_type : Prop :=
  ∀ {d : ℕ} (f : Rat d), 2 ≤ d → (fatouSet f).Nonempty → Dense (fatouSet f)

end YeChenII.JuliaSpec
