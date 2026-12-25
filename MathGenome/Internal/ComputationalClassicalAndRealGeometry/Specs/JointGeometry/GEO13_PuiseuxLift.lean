import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_ComplexBranches
import MathGenome.Internal.ComplexAnalysis.Specs.D12Complex.Ch20.PunctureCompletion

namespace JointGeometry.Specs

open Set D12Complex D12Complex.Surfaces
open D12Complex.Ch20.PuncturedDiskLoops D12Complex.Ch20.PunctureCompletion
open JointGeometry.ComplexBranches

/-- The component selected by the positive real branch has a holomorphic
power parametrization whose second coordinate agrees with that branch. -/
def puiseuxLift : Prop :=
  ∀ (ε : ℝ) (f : ℝ → ℝ) (P : Equation),
    0 < ε → ContinuousOn f (Ico 0 ε) → P ≠ 0 →
    (∀ t ∈ Ioo 0 ε, (specialize (RingHom.id ℝ) t P).eval (f t) = 0) →
    ∃ (ρ : ℝ) (Q : Equation), 0 < ρ ∧ ρ < ε ∧ 0 < Q.natDegree ∧
      (∀ t : Disk ρ,
        let q := specialize Complex.ofRealHom (t : ℂ) Q
        q.natDegree = Q.natDegree ∧ q.Separable ∧
        ∀ w : ℂ, (specialize Complex.ofRealHom (t : ℂ) P).eval w = 0 ↔ q.eval w = 0) ∧
      ∃ (a : RootLocus Q ρ) (S : RiemannSurface (Component a)) (m : ℕ),
        0 < m ∧
        (∀ t : Disk ρ,
          Nat.card ((fun x : Component a => projection x.val) ⁻¹' {t}) = m) ∧
        ∃ (Φ : Disk (rootRadius ρ m) ≃ₜ Component a) (W : ℂ → ℂ),
          ScalarHolomorphic S (fun x => (Φ.symm x : ℂ)) ∧
          HolomorphicOn {s : ℂ | 0 < ‖s‖ ∧ ‖s‖ < rootRadius ρ m} W ∧
          (∀ s : Disk (rootRadius ρ m),
            (projection (Φ s).val : ℂ) = (s : ℂ) ^ m ∧
            (Φ s).val.val.2 = W s) ∧
          ∀ s ∈ Ioo (0 : ℝ) (rootRadius ρ m), W (s : ℂ) = (f (s ^ m) : ℂ)

end JointGeometry.Specs
