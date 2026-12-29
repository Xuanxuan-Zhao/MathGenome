import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.Stein
import Mathlib.RingTheory.LocalRing.MaximalIdeal.Defs
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Topology.DiscreteSubset

noncomputable section
namespace FourVolumes.AN05
namespace Jets
variable {X : TopCat.{0}} (A : ComplexSpace X) (x : X)

abbrev St : Type := analyticStalk A.ring x

abbrev stalkComm : CommRing (St A x) where
  __ := (inferInstance : Ring (analyticStalk A.ring x))
  mul_comm := by
    intro a b
    obtain ⟨n,e,hx⟩ := A.cover x
    obtain ⟨s,rfl⟩ := e.onto ⟨x,hx⟩ a
    obtain ⟨t,rfl⟩ := e.onto ⟨x,hx⟩ b
    rw [← map_mul, ← map_mul, mul_comm s t]

attribute [local instance] stalkComm

def power (k : ℕ) : Ideal (St A x) :=
  letI : IsLocalRing (St A x) := A.localRing x
  IsLocalRing.maximalIdeal (St A x) ^ k

abbrev Jet (k : ℕ) := St A x ⧸ power A x k
end Jets

open Jets
attribute [local instance] Jets.stalkComm

def Expected.discreteJets : Prop :=
  ∀ {X : TopCat.{0}} (A : ComplexSpace X), IsStein A →
    ∀ (S : Set X), IsClosed S → IsDiscrete S →
    ∀ (k : S → ℕ), (∀ x, 0 < k x) →
    ∀ t : (x : S) → Jet A x.val (k x), ∃ s : GlobalHolomorphic A,
      ∀ x : S, Ideal.Quotient.mk (power A x.val (k x)) (globalGerm A s x.val) = t x

end FourVolumes.AN05
