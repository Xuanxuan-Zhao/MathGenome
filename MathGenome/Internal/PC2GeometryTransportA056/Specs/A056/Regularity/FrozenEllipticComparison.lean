import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.DiskSobolevData

noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace A056.Frozen
variable {m : ℕ}

def grad {B : Disk m} (u : B.Pair 1) (x : E m) : E m :=
  WithLp.toLp 2 (fun i => u.snd x i 0)

def energy (B : Disk m) (T : E m →L[ℝ] E m) (u : B.Pair 1) :=
  ∫ x, ⟪T (grad u x), grad u x⟫_ℝ ∂B.measure

def comparison : Prop :=
  ∀ (m : ℕ) (a H σ : ℝ), 0 < a → 0 ≤ H → 0 < σ → σ < 1 →
  ∃ C : ℝ, 0 < C ∧
    ∀ (D : Disk m) (A : E m → E m →L[ℝ] E m) (F : E m → E m)
      (w : D.Pair 1), D.SolvesDiv A F w →
    ∀ B : Disk m, B.domain ⊆ D.domain →
    (∀ x ∈ B.domain, ∀ u v, ⟪A x u, v⟫_ℝ = ⟪A x v, u⟫_ℝ) →
    (∀ x ∈ B.domain, ∀ u, a * ‖u‖ ^ 2 ≤ ⟪A x u, u⟫_ℝ) →
    (∀ x ∈ B.domain, ∀ y ∈ B.domain, ‖A x - A y‖ ≤ H * dist x y ^ σ) →
    (∀ x ∈ B.domain, ∀ y ∈ B.domain, ‖F x - F y‖ ≤ H * dist x y ^ σ) →
    ∃ u v : B.Pair 1, u ∈ B.W12 1 ∧ u.fst =ᵐ[B.measure] w.fst ∧
      u.snd =ᵐ[B.measure] w.snd ∧ u - v ∈ B.W012 1 ∧
      (∀ z : B.Pair 1, u - z ∈ B.W012 1 →
        energy B (A B.center) v ≤ energy B (A B.center) z) ∧
      B.SolvesDiv (fun _ => A B.center) (fun _ => 0) v ∧
      (∫ x, ‖grad w x - grad v x‖ ^ 2 ∂B.measure) ≤
        C * B.radius ^ (2 * σ) * (∫ x, ‖grad w x‖ ^ 2 ∂B.measure) +
        C * B.radius ^ ((m : ℝ) + 2 * σ)
end A056.Frozen
