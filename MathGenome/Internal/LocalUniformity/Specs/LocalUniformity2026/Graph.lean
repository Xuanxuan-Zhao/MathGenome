import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.SpDivide
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.SpPair
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.SpRecords

open Filter

namespace LocalUniformity.GraphSpec


noncomputable section

open SpecdefSpec SpScaleSpec SpDivideSpec SpRecordsSpec GridDSpec

/-- The directed comparison graph in the positive-dimensional one-centre branch.
The two exponents are fixed before choosing the obstruction threshold or the
moving list. The graph uses the original windows and trajectories. -/
def comparisonGraphStatement.{w, u, v} : Prop :=
  ∀ {ι : Type w} (l : Filter ι) (X P Y h : ι → ℝ) (ν : ι → ℕ → ℝ)
      (ρ α : ι → ArithmeticSequence) (a b B : ℝ) (s D k d : ℕ)
      (second : Option (ℝ × ℝ)) (lo hi hLo F : ℝ),
    IsTerminalScale l B X Y h →
    IsTerminalWeightData l a b B s second X P ν →
    (∀ᶠ i in l, OneBounded (ρ i) ∧ PrimeRelation (logPrimeBand (X i) b B) (ρ i) (α i)) →
    ∀ (hlo : 0 < lo) (hhi : lo ≤ hi), 0 < hLo → 0 < F → 0 < k → 0 < d → d ≤ D →
    ∃ C R : ℝ, 0 < C ∧ 0 < R ∧ ∀ᶠ i in l,
      ∀ (h' : ℝ), hLo * h i ≤ h' → h' ≤ h i / hLo →
      ∀ {G : NilpotentLieGroup.{u,v}}
        (M : FilteredNilmanifold G (d * filtrationStretch D k d))
        (basis : AdaptedIntegralBasis M d) (m : ℕ) (V : Fin m → WindowTest M)
        (Z : G.Algebra) (frequency : Fin m → ℤ) (period : ℕ) (R₁ : ℝ),
        let Q := spectralEnvelope F (X i)
        let K := spectralEnvelope C (X i)
        (∀ j, M.layer j = characteristicLayer G D k d j) →
        IsEnlargedBiasedList basis lo hi (Y i) h' Q
          (terminalWeight (X i) (P i) (ν i) s b B second) (ρ i) V →
        (∀ U : G.Algebra, (∀ W : G.Algebra, ⁅U, W⁆ = 0) → ∃ t : ℝ, U = t • Z) →
        (∀ v, HasCentralFrequency M Z (frequency v) (V v).observable ∧
          frequency v ≠ 0 ∧ |(frequency v : ℝ)| ≤ Q) →
        0 < period → (period : ℝ) ≤ Q →
        (∀ v, Function.Periodic (V v).periodicMask (period : ℤ)) →
        spectralEnvelope R (X i) ≤ R₁ →
        (∀ v, ¬ UnitGridObstruction M basis.basis (V v).g (V v).window R₁) →
        ∃ (r j : ℕ) (A : ComparisonGraph M d (Fin m) (Fin r)
          ⟨lo, hi, 4, hlo, hhi, by norm_num⟩) (H : ℝ),
          A.Y = Y i ∧ A.windows.length = h' ∧
          (∀ v, A.windows.left v = (V v).window.v ∧ A.windows.trajectory v = (V v).g) ∧
          A.basis = basis.basis ∧ A.T = (2 : ℝ) ^ j ∧
          L (X i) ^ b / 2 ≤ A.T ∧ A.T ≤ L (X i) ^ B ∧
          N (Y i) h' * (primeCount A.T : ℝ) ^ 2 / K ≤ (r : ℝ) ∧
          A.J₀ ≤ 2 ∧ A.diameter ≤ K ∧ H ≤ K ∧
          ControlledModel M A.lattice A.basis H ∧
          ∀ e, basis.smoothOn (A.error e)
            ((V (A.incidence.src e)).window.divide (A.incidence.q e : ℝ)) K

end

end LocalUniformity.GraphSpec
