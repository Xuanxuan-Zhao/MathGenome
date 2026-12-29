import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN15.LaplaceLocalize
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN15.GaussianTaylor

open Metric Filter Topology Set MeasureTheory
open scoped ContDiff RealInnerProductSpace
noncomputable section
namespace JointExpansions.AN15.Laplace

/-- Use the subsingleton alternative for one minimum. All orders share a chart.
The expansion allows any cutoff germ equal to one, including χ itself. -/
def ExpectedExpansion : Prop :=
  ∀ {d : ℕ} (ι : Type),
  let E := Space d
  ∀ (S : ι → Set E) (φ : ι → E → ℝ) (a : ι → E → ℂ) (c : ι → E)
    (H : ι → Op E) (r t M : ℝ), 0 < r → 0 < t →
  let f := fun i z => φ i (c i + z)
  let g := fun i z => a i (c i + z)
  let w := fun i x => Real.exp (-t * (φ i x - φ i (c i))) * ‖a i x‖
  (∀ i, NullMeasurableSet (S i) volume ∧ AEMeasurable (φ i) (volume.restrict (S i)) ∧
    AEMeasurable (a i) (volume.restrict (S i)) ∧
    (∀ z ∈ ball (0 : E) r, c i + z ∈ S i) ∧
    ContDiffOn ℝ ∞ (f i) (ball 0 r) ∧ ContDiffOn ℝ ∞ (g i) (ball 0 r) ∧
    fderiv ℝ (f i) 0 = 0 ∧
    (∀ x y, ⟪H i x,y⟫ = hess (f i) 0 x y) ∧
    (∀ x ≠ 0, 0 < ⟪H i x,x⟫) ∧
    IntegrableOn (w i) (S i) ∧ (∫ x in S i, w i x) ≤ M) →
  (∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∃ k > 0, ∀ i x, x ∈ S i → a i x ≠ 0 →
    ρ ≤ ‖x - c i‖ → k ≤ φ i x - φ i (c i)) →
  (Subsingleton ι ∨
    ((∀ n : ℕ, 0 < n → ∃ C : ℝ, ∀ i z, z ∈ ball (0 : E) r →
        ‖iteratedFDeriv ℝ n (f i) z‖ ≤ C) ∧
      BoundedJets g (ball 0 r) ∧ (∃ C : ℝ, ∀ i, ‖(hess (f i) 0).inverse‖ ≤ C))) →
  ∃ R > 0, ∃ δ > 0, ∃ Y X : ι → E → E, ∃ L : ι → Op E,
    ∃ χ : E → ℝ, ∃ b : ι → E → ℂ,
    ContDiff ℝ ∞ χ ∧ tsupport χ ⊆ ball 0 R ∧
    (∀ u ∈ ball (0 : E) δ, χ u = 1) ∧ BoundedJets b univ ∧
    (∀ i, (∀ x y, ⟪L i x,y⟫ = ⟪x,L i y⟫) ∧ (∀ x, 0 ≤ ⟪L i x,x⟫) ∧
      L i * L i = H i ∧
      Y i 0 = 0 ∧ fderiv ℝ (Y i) 0 = ContinuousLinearMap.id ℝ E ∧
      (∀ z ∈ ball (0 : E) δ, ContDiffAt ℝ ∞ (Y i) z ∧
        X i (L i (Y i z)) = z ∧ f i z = f i 0 + (1/2 : ℝ) * hess (f i) 0 (Y i z) (Y i z)) ∧
      X i 0 = 0 ∧
      (∀ u ∈ ball (0 : E) R, ContDiffAt ℝ ∞ (X i) u ∧ X i u ∈ ball 0 r ∧
        L i (Y i (X i u)) = u ∧ f i (X i u) = f i 0 + ‖u‖^2/2) ∧
      ContDiff ℝ ∞ (b i) ∧ HasCompactSupport (b i) ∧ tsupport (b i) ⊆ ball 0 R ∧
      (∀ u, b i u = χ u • density (a i) (c i) (X i) u) ∧
      b i 0 = a i (c i) / (Real.sqrt (H i).det : ℂ)) ∧
    ∀ N : ℕ, 1 ≤ N → ∃ C > (0 : ℝ), ∀ᶠ l : ℝ in atTop, ∀ i,
      ∃ e : ℂ, ‖e‖ ≤ C / l ^ N ∧
        ∀ ψ : E → ℝ, ψ =ᶠ[𝓝 0] (fun _ => 1) →
          let B := fun u => ψ u • density (a i) (c i) (X i) u
          B 0 = a i (c i) / (Real.sqrt (H i).det : ℂ) ∧
          (∫ x in S i, Real.exp (-l * φ i x) • a i x) =
            Real.exp (-l * φ i (c i)) •
              (((2 * Real.pi / l) ^ ((d : ℝ) / 2)) •
                ((∑ j ∈ Finset.range N, (Laplacian.laplacian^[j] B) 0 /
                  (2 ^ j * (j.factorial : ℂ) * (l : ℂ) ^ j)) + e))
end JointExpansions.AN15.Laplace
