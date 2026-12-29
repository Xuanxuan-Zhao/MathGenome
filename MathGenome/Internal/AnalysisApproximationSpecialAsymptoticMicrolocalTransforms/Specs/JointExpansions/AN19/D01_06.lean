import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.GreenCorrection

noncomputable section
open MeasureTheory
namespace JointExpansions.AN19.Flat.Green
variable {n : ℕ}

/-- The spaces are subtypes. Express complex linearity by closure of the
operator graph under subtraction and scalar multiplication in ambient L².
The accompanying solves predicate gives the bounded inverse formula. -/
def boundaryIso (Y : Transform n) (j : ℕ) (B : H2 n → ySpace n) : Prop :=
  (∃ h : ∀ u, Integrable (boundaryDensity j (Y (B u))),
    Function.Bijective (fun u => (weakL u, (⟨B u, h u⟩ : Data Y j)))) ∧
  (∃ C : ℝ, ∀ u, ‖weakL u‖^2 + (∫ η, boundaryDensity j (Y (B u)) η) ≤ C * h2Norm u^2) ∧
  (∀ u v : H2 n, ∃ w : H2 n, w.val.1.val.1 = u.val.1.val.1 - v.val.1.val.1 ∧
    weakL w = weakL u - weakL v ∧ B w = B u - B v) ∧
  ∀ (c : ℂ) (u : H2 n), ∃ w : H2 n, w.val.1.val.1 = c • u.val.1.val.1 ∧
    weakL w = c • weakL u ∧ B w = c • B u

def Expected.boundaryInverses : Prop :=
  ∀ n : ℕ, ∃ (Y : Transform n) (A : L2 n → E n → ℝ → ℂ)
    (T : L2 n → ySpace n) (q : L2 n → H2 n) (d b : H2 n → ySpace n)
    (K : DirichletData Y → H2 n),
    isYTransform Y ∧ (∀ a, ‖Y a‖^2 = (2 * Real.pi)^n * ‖a‖^2) ∧
    transfer Y A T ∧ truncated q ∧ traces Y d b ∧
    (∀ g, hasYTransform Y (K g).val.1.val.1 (poissonProfile (Y g.val))) ∧
    (∀ f, ∀ᵐ η, Y (d (q f)) η = Y (T f) η / (2 * kappa η) ∧
      Y (b (q f)) η = -(Y (T f) η) / 2) ∧
    boundaryIso Y 3 d ∧
    solves Y A q K 3 d (fun _ => 1)
      (fun η t s => -(Real.exp (-kappa η * (t+s)) : ℂ) / (2 * kappa η)) ∧
    ∀ β : ℝ, 0 ≤ β →
      boundaryIso Y 1 (fun u => b u + (β : ℂ) • d u) ∧
      solves Y A q K 1 (fun u => b u + (β : ℂ) • d u)
        (fun η => ((kappa η : ℂ) + β)⁻¹)
        (fun η t s => ((kappa η : ℂ) - β) / (kappa η + (β : ℂ)) *
          Real.exp (-kappa η * (t+s)) / (2 * kappa η))

end JointExpansions.AN19.Flat.Green
