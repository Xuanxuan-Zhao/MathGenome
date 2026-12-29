import MathGenome.Internal.LinearPDE.P201Specs.Common.SpatialInterfaces

open Set Filter P201Specs
open scoped Topology

namespace NotesR057.P201.U116

/-- R057-P2-01-116. Only the values inside Ω are constrained. -/
def ApproximationStatement : Prop :=
  ∀ {n : ℕ}, 1 ≤ n → ∀ (Ω : Domain n) (φ : Space n → ℝ),
    ContDiffOn ℝ 2 φ (Ω : Set _) →
    (∃ S : Set (Space n), IsCompact S ∧ S ⊆ (Ω : Set _) ∧
      ∀ y ∈ Ω, y ∉ S → φ y = 0) →
    let f := (Ω : Set _).indicator φ
    ContDiff ℝ 2 f ∧ HasCompactSupport f ∧ tsupport f ⊆ (Ω : Set _) ∧
    (∀ y ∈ Ω, f y = φ y ∧
      (∀ j : ℕ, iteratedFDeriv ℝ j f y = iteratedFDeriv ℝ j φ y) ∧
      laplacian f y = laplacian φ y) ∧
    ∃ (K : Set (Space n)) (ψ : ℕ → Test ℝ Ω) (C : ℝ),
      IsCompact K ∧ K ⊆ (Ω : Set _) ∧ tsupport f ⊆ K ∧
      (∀ k, tsupport (ψ k : Space n → ℝ) ⊆ K) ∧
      (∀ y, Tendsto (fun k => ψ k y) atTop (𝓝 (f y))) ∧
      (∀ y, Tendsto (fun k => laplacian (ψ k) y) atTop (𝓝 (laplacian f y))) ∧
      (∀ k, ∀ y ∈ K, ‖laplacian (ψ k) y‖ ≤ C) ∧
      (∀ y ∉ K, laplacian f y = 0 ∧ ∀ k, laplacian (ψ k) y = 0)

end NotesR057.P201.U116
