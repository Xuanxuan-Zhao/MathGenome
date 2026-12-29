import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.OTCycles
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.OTPotential
import Mathlib.Topology.Semicontinuity.Basic

noncomputable section
open scoped RealInnerProductSpace
namespace A056.Rockafellar
open OTPotential

variable {d : ℕ}

/-- A finite chain starting at the chosen pair, with n further pairs. -/
def Chain (Γ : Set (E d × E d)) (p : E d × E d) :=
  Σ n : ℕ, {z : Fin (n+1) → E d × E d // z 0 = p ∧ ∀ i, z i ∈ Γ}

def value {n : ℕ} (z : Fin (n+1) → E d × E d) (x : E d) : ℝ :=
  (∑ i : Fin n, ⟪(z i.castSucc).2, (z i.succ).1 - (z i.castSucc).1⟫) +
    ⟪(z (Fin.last n)).2, x - (z (Fin.last n)).1⟫

def potential (Γ : Set (E d × E d)) (p : E d × E d) (x : E d) : EReal :=
  ⨆ c : Chain Γ p, (value c.2.val x : EReal)

def constructionSpec : Prop :=
  ∀ {d : ℕ} {Γ : Set (E d × E d)}, InnerCyclicallyMonotone Γ →
    ∀ {p}, p ∈ Γ →
    ProperConvex (potential Γ p) ∧ LowerSemicontinuous (potential Γ p) ∧
    potential Γ p p.1 = 0 ∧
    (∀ x, (⟪p.2, x - p.1⟫ : EReal) ≤ potential Γ p x) ∧
    ∀ q ∈ Γ, q.2 ∈ subdifferential (potential Γ p) q.1

def characterizationSpec : Prop :=
  ∀ {d : ℕ} {Γ : Set (E d × E d)}, Γ.Nonempty →
    (InnerCyclicallyMonotone Γ ↔
      ∃ φ : E d → EReal, ProperConvex φ ∧ LowerSemicontinuous φ ∧
        ∀ q ∈ Γ, q.2 ∈ subdifferential φ q.1)

end A056.Rockafellar
