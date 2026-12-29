import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.D04_MONOTONE

open TopologicalSpace Filter
namespace FourVolumes.AN05.Expected

/-- Lemma 10.5. The initial current has bidimension n - p. The list
contains the differentiated factors, and m counts the additional potentials. -/
def continuousWeights : Prop :=
  ∀ {n : ℕ}, 1 ≤ n → ∀ {Ω : Opens (Cn n)} {p : ℕ} {T : Current Ω},
    PositiveCurrent p T → ClosedCurrent T →
    ∀ (us : List (PotentialSequence n)), p + us.length ≤ n →
    (∀ b ∈ us, DecreasingPSH Ω b) →
    ∀ {m : ℕ} (a : Fin m → PotentialSequence n), (∀ i, DecreasingPSH Ω (a i)) →
    ∀ F : (Fin m → ℝ) → ℝ, Continuous F →
    ∃ (S W : ℕ → Current Ω) (R M : Current Ω),
      (∀ k, RecursiveProduct T (us.map (fun b => b.1 k)) (S k)) ∧
      RecursiveProduct T (us.map Prod.snd) R ∧
      (∀ k, IsBorelProduct (fun z => ↑(F (fun i => (a i).1 k z))) (S k) (W k)) ∧
      IsBorelProduct (fun z => ↑(F (fun i => (a i).2 z))) R M ∧
      weakCurrentLimit S atTop R ∧ weakCurrentLimit W atTop M

end FourVolumes.AN05.Expected
