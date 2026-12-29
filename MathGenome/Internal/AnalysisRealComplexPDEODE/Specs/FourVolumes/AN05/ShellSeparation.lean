import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.Frames
import Mathlib.Topology.Connected.Basic

noncomputable section
open Filter Topology
universe u
namespace FourVolumes.AN05

variable {k : ℕ}

/-- The shortened tuple, evaluated on residue values. -/
def shellPowers (r : ℝ) (N : ℕ) (v : Fin (k+1) → ℂ) : Fin k → ℂ :=
  fun i => (r * v i.succ)^N - (r * v 0)^N

/-- Components in the full open sublevel, without truncation at the old boundary. -/
def shellUnion {X : Type u} [TopologicalSpace X] (K : Set X)
    (g : X → Fin (k+1) → ℂ) (r : ℝ) (N : ℕ) : Set X :=
  ⋃ x ∈ K, connectedComponentIn {y | ‖shellPowers r N (g y)‖ < 1} x

/-- AN-05, 4750–4810. The continuous tuple g records the point values of
the global sections s. Only the fiber condition over the closure is needed. -/
def Expected.shellSeparation : Prop :=
  ∀ {X : TopCat.{u}} (A : ComplexSpace X) {k : ℕ}
    (s : Fin (k+1) → Scalars A.ring ⊤) (g : X → Fin (k+1) → ℂ),
    Continuous g → (∀ x, HasTupleValue A s x (g x)) →
    ∀ (K P : Set X), K.Nonempty → IsCompact K → K ⊆ P →
    IsOpen P → IsCompact (closure P) →
    (∀ x ∈ K, ‖g x‖ < 1) → (∀ x ∈ frontier P, 1 ≤ ‖g x‖) →
    (∀ w : Fin k → ℂ, Set.Countable ((fun x => g x 0) ''
      {x ∈ closure P | g x 0 ≠ 0 ∧ ∀ i : Fin k, g x i.succ / g x 0 = w i})) →
    ∃ r c b : ℝ, 1 < r ∧ (∀ x ∈ K, ‖g x‖ < r⁻¹) ∧ r⁻¹ < c ∧ c < b ∧ b < 1 ∧
      ∀ᶠ N : ℕ in atTop, K ⊆ shellUnion K g r N ∧
        shellUnion K g r N ⊆ {x ∈ P | ‖g x‖ < b} ∧
        closure (shellUnion K g r N) ⊆ P ∧
        IsFrame A (shellUnion K g r N)
          (fun i : Fin k => (A.scalar ⊤ (r : ℂ) * s i.succ)^N -
            (A.scalar ⊤ (r : ℂ) * s 0)^N)

end FourVolumes.AN05
