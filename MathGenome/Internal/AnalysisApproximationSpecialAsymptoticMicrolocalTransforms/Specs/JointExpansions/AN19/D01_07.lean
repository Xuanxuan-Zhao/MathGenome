import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.D01_06

noncomputable section
open MeasureTheory
open scoped ContDiff
namespace JointExpansions.AN19.Flat.Green.Perturb
variable {n : ℕ}

/-- Constant, first derivatives and one ordered representative i ≤ j
for each multi-index of degree two. -/
abbrev Index (n : ℕ) := Option (Fin (n+1) ⊕ {p : Fin (n+1) × Fin (n+1) // p.1 ≤ p.2})

def partialAt (u : H2 n) : Index n → L2 n
  | none => u.val.1.val.1
  | some (.inl i) => u.val.1.val.2 i
  | some (.inr p) => u.val.2 p.val.1 p.val.2

def quadratic (ξ : E (n+1)) : Index n → ℝ
  | some (.inr p) => ξ p.val.1 * ξ p.val.2
  | _ => 0

def iso (Y : Transform n) (d : H2 n → ySpace n) (P : H2 n → L2 n) : Prop :=
  (∃ h : ∀ u, Integrable (boundaryDensity 3 (Y (d u))),
    Function.Bijective (fun u => (P u, (⟨d u, h u⟩ : Data Y 3)))) ∧
  (∃ C D : ℝ, ∀ u,
    let r := ‖P u‖^2 + ∫ η, boundaryDensity 3 (Y (d u)) η
    r ≤ C * h2Norm u^2 ∧ h2Norm u^2 ≤ D * r) ∧
  (∀ u v : H2 n, ∃ w : H2 n, w.val.1.val.1 = u.val.1.val.1 - v.val.1.val.1 ∧
    P w = P u - P v ∧ d w = d u - d v) ∧
  ∀ (c : ℂ) (u : H2 n), ∃ w : H2 n, w.val.1.val.1 = c • u.val.1.val.1 ∧
    P w = c • P u ∧ d w = c • d u

/-- Quantify over all essential upper bounds, so the strict smallness
condition is equivalent to smallness of the sum of L∞ norms. -/
def Expected.perturbation : Prop :=
  ∀ n : ℕ, ∃ (Y : Transform n) (d b : H2 n → ySpace n) (ε : ℝ),
    isYTransform Y ∧ (∀ a, ‖Y a‖^2 = (2 * Real.pi)^n * ‖a‖^2) ∧
    traces Y d b ∧ 0 < ε ∧ ε < 1 ∧
    ∀ (a : Index n → E (n+1) → ℂ) (r : Index n → ℝ),
      (∀ i, AEStronglyMeasurable (a i) (volumeX n)) →
      (∀ i, 0 ≤ r i) → (∀ i, ∀ᵐ x ∂volumeX n, ‖a i x‖ ≤ r i) →
      (∑ i, r i) < ε →
      (∃ M : Index n → L2 n →L[ℂ] L2 n,
        (∀ i f, ⇑(M i f) =ᵐ[volumeX n] fun x => a i x * f x) ∧
        iso Y d (fun u => weakL u + ∑ i, M i (partialAt u i))) ∧
      ((∀ i, ContDiffOn ℝ ∞ (a i) (X n)) →
       (∀ i, ∀ x ∈ X n, (a i x).im = 0) →
       ∀ x ∈ X n, ∀ ξ : E (n+1),
         (1 - ε) * ‖ξ‖^2 ≤ ‖ξ‖^2 - ∑ i, (a i x).re * quadratic ξ i)

end JointExpansions.AN19.Flat.Green.Perturb
