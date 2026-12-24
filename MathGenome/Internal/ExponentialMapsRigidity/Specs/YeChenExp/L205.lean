import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.L204
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.LRotationEntry

open Set Filter
open scoped Topology

namespace Specs.YeChenExp.L205

open CAnnulusDef CReturnDef Limits LReturns LRotationEntry LAut

/-- The record-arrival hypothesis of Proposition 20.2. -/
def RecordArrival (c : ℂ) (μ : ℂ → ℂ) (U : FreeUltrafilter) (r : ℕ → ℝ)
    (A : Set ℂ) : Prop :=
  ∃ (x : ℕ → ℂ) (w : ℂ) (k : ℕ → ℕ),
    (∃ E : Set ℂ, Bornology.IsBounded E ∧ (∀ n, x n ∈ E) ∧
      (∀ p ∈ E, Field.IsLebesguePoint μ p ∧ ‖μ p‖ = 1) ∧
      ∀ ε > 0, ∃ δ > 0, ∀ p ∈ E, ∀ t : ℝ, 0 < t → t < δ →
        Field.meanNormError μ p t < ε) ∧
    w ∈ A ∧ Tendsto (fun n => normalizedOrbit c r x n (k n)) (freeFilter U) (𝓝 w) ∧
    (∀ ε > 0, ∀ᶠ n in freeFilter U, ∀ j ≤ k n,
      ‖w‖ - ε ≤ ‖normalizedOrbit c r x n j‖)

/-- Proposition 20.5. In the nonelliptic case, including under a record arrival,
all nonidentity automorphisms are parabolic in the common right-half-plane chart.
The annulus from the positive return-time basis has inward sign 1. -/
def limiting_automorphisms_parabolic_type : Prop :=
  ∀ {c μ U r d v}, LComponentData.LComponentData c μ U r d v →
    let A := returnComponent c U r d v
    let G := returnGroup c U r A
    let I := Ioi (0 : ℝ)
    let S := returnStrip I
    ((¬ ∃ P Q, RotationChart c U r A P Q) ∨ RecordArrival c μ U r A) →
    ∃ (T : AddSubgroup (SignedTime U)) (e : Multiplicative T ≃* G)
      (P Q : ℂ → ℂ) (β : T →+ ℝ),
      (T : Set (SignedTime U)) = signedReturnTimes c U r A ∧
      (∀ t : T, (e (Multiplicative.ofAdd t) : Aut A) = returnAutomorphism c U r A t) ∧
      D12Complex.BiholomorphicPair S A P Q ∧ Function.Injective β ∧
      ¬ DiscreteTopology (Set.range β) ∧
      (∀ t : T, EqOn (Q ∘ toPlaneMap (returnAutomorphism c U r A t) ∘ P)
        (fun z => z + (β t : ℂ) * Complex.I) S) ∧
      (∀ H : G, H ≠ 1 → ∃ b : ℝ, b ≠ 0 ∧
        EqOn (Q ∘ toPlaneMap (H : Aut A) ∘ P) (fun z => z + (b : ℂ) * Complex.I) S) ∧
      ∃ (basis : Module.Basis (Fin 2) ℤ T) (p q : ℕ → ℕ),
        (basis 0 : SignedTime U) ∈ positiveReturnTimes c U r A ∧
        (basis 1 : SignedTime U) ∈ positiveReturnTimes c U r A ∧
        signedOfNat U p = (basis 0 : SignedTime U) ∧
        signedOfNat U q = (basis 1 : SignedTime U) ∧
        let a := β (basis 0)
        let b := -β (basis 1)
        let chart := fun n z => (r n : ℂ) * P z
        let Φ := fun (V W : ℕ → Set ℂ) n =>
          annulusPhi (Exp.f c) (chart n) (V n) (W n) (p n) (q n) a b
        ReturnData U.1 (Exp.f c) I chart p q a b ∧
        (∀ x ∈ I, ∃ V W, LInnerKernel.IsSectionAnnulus U (Φ V W)
          chart (Exp.f c) p q a b I x 1) ∧
        (∀ x ∈ I, ∀ V W σ, LInnerKernel.IsSectionAnnulus U (Φ V W)
          chart (Exp.f c) p q a b I x σ → σ = 1)

end Specs.YeChenExp.L205
