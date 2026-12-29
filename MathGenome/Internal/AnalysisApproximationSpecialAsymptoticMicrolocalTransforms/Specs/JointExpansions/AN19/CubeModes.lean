import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.CubeEmbedding

noncomputable section
open MeasureTheory
namespace JointExpansions.AN19.Spectral.CubeModes

/-- The positive orthant for Dirichlet, including all coordinate planes for Neumann. -/
abbrev Index (n : ℕ) (d : Bool) :=
  {k : Fin n → ℕ // d = true → ∀ i, 0 < k i}

def mode {n : ℕ} (a : Fin n → ℝ) (t : ℝ) (d : Bool) (k : Fin n → ℕ)
    (x : E n) : ℂ :=
  ∏ i, ((if d then Real.sin else Real.cos) (Real.pi * k i / t * (x i - a i)) : ℝ)

def eigenvalue {n : ℕ} (t h v : ℝ) (k : Fin n → ℕ) : ℝ :=
  v + (Real.pi * h / t)^2 * ∑ i, (k i : ℝ)^2

/-- A complete orthogonal basis, with the products left unnormalized.
The operator graph includes H¹₀ approximation for Dirichlet and the
variational equation on the entire test domain for either condition. -/
def Expected.basis : Prop :=
  ∀ {n : ℕ} (hn : 1 ≤ n) (L h : ℝ) (hL : 0 < L) (hh : 0 < h)
    (M : ℕ) (hM : 0 < M) (c : Fin n → Fin M) (d : Bool) (v : ℝ),
    let t := L / (M : ℝ)
    let a := fun i => ((c i).val : ℝ) * t
    let Q := cube hn L h hL hh M hM c d v
    ∃ u : Index n d → Space Q,
      (∀ k, ∀ᵐ x ∂cellMeasure Q, u k x = mode a t d k.val x) ∧
      (∀ k, u k ≠ 0) ∧
      (∀ k l, k ≠ l → hermitian (u k) (u l) = 0) ∧
      Dense (Submodule.span ℂ (Set.range u) : Set (Space Q)) ∧
      ∀ k, operatorGraph Q (u k) ((eigenvalue t h v k.val : ℂ) • u k)

end JointExpansions.AN19.Spectral.CubeModes
