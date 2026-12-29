import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.HalfTrace

noncomputable section
open MeasureTheory Filter
namespace JointExpansions.AN19.Flat
variable {n : ℕ}

/-- H^(3/2) in physical coordinates, for the given Plancherel transform. -/
abbrev DirichletData (T : ySpace n ≃L[ℂ] ySpace n) :=
  {g : ySpace n // Integrable (boundaryDensity 3 (T g))}

def poissonProfile (a : ySpace n) (η : E n) (t : ℝ) : ℂ :=
  (Real.exp (-t * kappa η) : ℂ) * a η

def Expected.tracePoisson : Prop :=
  ∀ n : ℕ, ∃ (T : ySpace n ≃L[ℂ] ySpace n) (d b : H2 n → ySpace n)
    (K : DirichletData T → H2 n),
    isYTransform T ∧ (∀ a, ‖T a‖ ^ 2 = (2 * Real.pi)^n * ‖a‖ ^ 2) ∧
    secondEstimate T ∧
    (∀ u : H2 n,
      (∀ f, compactSmoothUpTo f → representsH2 u f →
        (⇑(d u) =ᵐ[volume] fun y => f (point y 0)) ∧ ⇑(b u) =ᵐ[volume] outward f) ∧
      traceBound 3 (T (d u)) (h2Norm u ^ 2) ∧
      traceBound 1 (T (b u)) (h2Norm u ^ 2) ∧
      ∀ v : H2 n, traceBound 3 (T (d u - d v)) (graphDistSq2 u v) ∧
        traceBound 1 (T (b u - b v)) (graphDistSq2 u v)) ∧
    ∀ g : DirichletData T,
      hasYTransform T (K g).val.1.val.1 (poissonProfile (T g.val)) ∧
      weakL (K g) = 0 ∧ d (K g) = g.val ∧
      (⇑(T (b (K g))) =ᵐ[volume] fun η => (kappa η : ℂ) * T g.val η) ∧
      (2 * Real.pi)^n * h2Norm (K g) ^ 2 ≤ 2 * ∫ η, boundaryDensity 3 (T g.val) η ∧
      ∀ h : DirichletData T,
        (2 * Real.pi)^n * graphDistSq2 (K g) (K h) ≤
          2 * ∫ η, boundaryDensity 3 (T (g.val - h.val)) η

end JointExpansions.AN19.Flat
