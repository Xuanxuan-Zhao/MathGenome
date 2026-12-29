import MathGenome.Internal.RealAnalysis.D11.Ch12.BvOneSided

/-! R057-D11-163. The reciprocal sequence example. -/
open Set D11.Ch12
namespace NotesR057.D11.U163.Sequence

def reciprocals : Set ℝ := {x | ∃ j : ℕ, 1 ≤ j ∧ x = 1 / (j : ℝ)}

noncomputable def spikes : ℝ → ℝ := reciprocals.indicator (fun _ => 1)

def reciprocalExampleSpec : Prop :=
  reciprocals.Countable ∧ EqOn spikes (fun _ => 0) reciprocalsᶜ ∧
  (∀ n : ℕ, ∃ u : ℕ → ℝ, StrictMonoOn u (Iic n) ∧
    (∀ i ≤ n, u i ∈ Icc (0 : ℝ) 1) ∧
    ∀ i < n, edist (spikes (u (i+1))) (spikes (u i)) = 1) ∧
  variation spikes 0 1 = ⊤ ∧ globalVariation spikes = ⊤ ∧ ¬ GloballyBV spikes

end NotesR057.D11.U163.Sequence
