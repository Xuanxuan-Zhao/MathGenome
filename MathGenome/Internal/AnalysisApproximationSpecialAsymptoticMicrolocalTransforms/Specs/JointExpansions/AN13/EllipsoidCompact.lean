import Mathlib.Analysis.InnerProductSpace.Orthonormal

open Filter Topology

namespace Specs.JointExpansions.AN13
universe u v

def ellipsoidCompact : Prop :=
  ∀ (𝕜 : Type u) (H : Type v) [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [CompleteSpace H] (e : ℕ → H) (a : ℕ → ℝ),
    Orthonormal 𝕜 e → (∀ j, 0 ≤ a j) → Antitone a → Tendsto a atTop (𝓝 0) →
    let B := {x : ℕ → 𝕜 | Summable (fun j => ‖x j‖ ^ 2) ∧ (∑' j, ‖x j‖ ^ 2) ≤ 1}
    let f := fun (x : ℕ → 𝕜) (j : ℕ) => ((a j : 𝕜) * x j) • e j
    (∀ x ∈ B, Summable (f x) ∧ ∀ N : ℕ,
      ‖(∑' j, f x j) - (∑ j ∈ Finset.range N, f x j)‖ ≤
        a N) ∧
    IsCompact ((fun x => ∑' j, f x j) '' B)

def finiteEllipsoidCompact : Prop :=
  ∀ (𝕜 : Type u) (H : Type v) [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [CompleteSpace H] (m : ℕ) (e : Fin m → H) (a : Fin m → ℝ),
    Orthonormal 𝕜 e → (∀ j, 0 ≤ a j) → Antitone a →
    let B := {x : Fin m → 𝕜 | Summable (fun j => ‖x j‖ ^ 2) ∧ (∑' j, ‖x j‖ ^ 2) ≤ 1}
    let f := fun (x : Fin m → 𝕜) (j : Fin m) => ((a j : 𝕜) * x j) • e j
    (∀ x ∈ B, Summable (f x) ∧ ∀ N : ℕ,
      ‖(∑' j, f x j) - (∑ j ∈ Finset.univ.filter (fun j : Fin m => j.val < N), f x j)‖ ≤
        if h : N < m then a ⟨N, h⟩ else 0) ∧
    IsCompact ((fun x => ∑' j, f x j) '' B)

end Specs.JointExpansions.AN13
