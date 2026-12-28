import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN09.EulerPaths

open Filter Topology
namespace Specs.FourVolumeAnalysis.AN09
universe u

/-- A single ambient representative restricted to nonnegative times and the
closed domain. The same orbit works on every interval, including [0,0]. -/
def crandall_liggettType : Prop :=
  ∀ {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    {B : Set (X × X)}, MAccretive B →
  ∃ S : ℝ → X → X,
    (∀ x ∈ closure (graphDomain B), S 0 x = x) ∧
    (∀ t ≥ 0, ∀ x ∈ closure (graphDomain B), S t x ∈ closure (graphDomain B)) ∧
    (∀ t ≥ 0, ∀ x ∈ closure (graphDomain B), ∀ y ∈ closure (graphDomain B),
      ‖S t x - S t y‖ ≤ ‖x-y‖) ∧
    (∀ r ≥ 0, ∀ t ≥ 0, ∀ x ∈ closure (graphDomain B), S (r+t) x = S t (S r x)) ∧
    (∀ x ∈ closure (graphDomain B), ContinuousOn (fun t => S t x) (Set.Ici 0)) ∧
    (∀ x a, (x,a) ∈ B → ∀ r ≥ 0, ∀ t ≥ 0, ‖S r x - S t x‖ ≤ ‖a‖ * |r-t|) ∧
    (∀ x ∈ closure (graphDomain B), ∀ b ≥ 0, ∀ ε : ℝ, 0 < ε →
      ∃ δ : ℝ, 0 < δ ∧ ∀ (p : ℕ → ℝ) (n : ℕ), EulerPartition p n b →
        eulerMesh p n < δ → ∀ r ∈ Set.Icc (0:ℝ) b,
          ‖eulerStep B x p n r - S r x‖ < ε ∧ ‖eulerLinear B x p n r - S r x‖ < ε) ∧
    (∀ x ∈ closure (graphDomain B), ∀ n : ℕ, (resolvent B 0)^[n] x = x) ∧
    (∀ x ∈ closure (graphDomain B), ∀ t ≥ 0,
      Tendsto (fun n : ℕ => (resolvent B (t/n))^[n] x) atTop (𝓝 (S t x))) ∧
    (∀ x ∈ closure (graphDomain B), ∀ b ≥ 0, ∀ ε : ℝ, 0 < ε →
      ∃ N : ℕ, ∀ n ≥ N, ∀ t ∈ Set.Icc (0:ℝ) b,
        ‖(resolvent B (t/n))^[n] x - S t x‖ < ε) ∧
    (∀ x a, (x,a) ∈ B → ∀ t ≥ 0, ∀ n : ℕ, 0 < n →
      ‖(resolvent B (t/n))^[n] x - S t x‖ ≤ t * ‖a‖ / Real.sqrt n)

end Specs.FourVolumeAnalysis.AN09
