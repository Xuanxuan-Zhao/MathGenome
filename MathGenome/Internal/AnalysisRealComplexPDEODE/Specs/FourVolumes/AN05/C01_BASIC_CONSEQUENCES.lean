import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.Identity
import Mathlib.Topology.CompactOpen

noncomputable section
open Filter Topology
namespace FourVolumes.AN05

/-- Extend by zero solely to use the ambient power-series predicate on U. -/
def ambientFunction {n : ℕ} {U : Set (Cn n)} (f : C(U, ℂ)) (z : Cn n) : ℂ := by
  classical
  exact if h : z ∈ U then f ⟨z, h⟩ else 0

/-- Compact-open closure in continuous maps. The conclusion includes
holomorphy of every member, so this also gives the relative closure. -/
def Expected.normalFamilies : Prop :=
  ∀ {n : ℕ} {U : Set (Cn n)}, IsOpen U → ∀ A : Set C(U, ℂ),
    (∀ f ∈ A, HolomorphicOn (ambientFunction f) U) →
    (∀ x : U, ∃ V ∈ 𝓝 x, ∃ M : ℝ, ∀ f ∈ A, ∀ y ∈ V, ‖f y‖ ≤ M) →
    (∀ g ∈ closure A, HolomorphicOn (ambientFunction g) U) ∧
    ∀ F : ℕ → C(U, ℂ), (∀ i, F i ∈ A) ∨ (∀ i, F i ∈ closure A) →
      ∃ g ∈ closure A, HolomorphicOn (ambientFunction g) U ∧
        ∃ φ : ℕ → ℕ, StrictMono φ ∧
          TendstoCompactOpenOn (fun i => ambientFunction (F (φ i))) (ambientFunction g) atTop U

def Expected.basicConsequences : Prop :=
  Expected.identityOnDomain ∧ Expected.maximumModulus ∧ Expected.normalFamilies

end FourVolumes.AN05
